import RangeLIS.Short.AdvanceMove

/-!
# Short proof: the store of a profile

**Paper:** `lem:advance`: "we write it as changes of intervals … into the store of this profile".

`RowOk V D k d e δ`: the store under the key `k` holds the change `δ` on `d … e` (no store: no change).  `row_read`: it is read for `≲ 1`; `gain_spec`: the runs of a further change are added.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.BelowHalf.Store (Vec Splits vecGood)
open DynLIS.CubeOuter (Price lg)

def RowOk (V : Dic Vec) (D k : ℕ) (d e : ℤ) (δ : ℤ → ℤ) : Prop := match (V.getT D k).val with
  | none => ∀ z, d ≤ z → z ≤ e → δ z = 0
  | some v => Vec.Is False (fun _ => 0) d e v δ

theorem RowOk.congr {V : Dic Vec} {D k : ℕ} {d e : ℤ} {δ δ' : ℤ → ℤ} (h : RowOk V D k d e δ) (q : ∀ z, d ≤ z → z ≤ e → δ z = δ' z) : RowOk V D k d e δ' := by
  unfold RowOk at h ⊢
  split at h
  · exact fun z a b => (q z a b).symm.trans (h z a b)
  · exact h.congr fun z a b => q z a b

/-- Pieces are not empty, so there are at most as many as places. -/
theorem splits_few {g : ℤ → ℤ} {e : ℤ} : ∀ (A : List Piece) (lo : ℤ), Splits g e lo A → lo ≤ e + 1 → (A.length : ℤ) ≤ e + 1 - lo
  | [], lo, _, h => by simp; omega
  | r :: A, lo, h, _ => by
    obtain ⟨⟨h1, h2, h3⟩, -, h5⟩ := h
    have := splits_few A _ h5 (by omega)
    push_cast [List.length_cons]; omega

/-- The stored numbers of a change of a profile, at the clock `a`. -/
def VSm (a : ℕ) (v : Vec) : Prop := v.Fits a a
theorem VSm.later {a a' : ℕ} {v : Vec} (h : VSm a v) (l : a ≤ a') : VSm a' v := Vec.Fits.mono h (by exact_mod_cast l) (by exact_mod_cast l)

/-- The same with the frame of the store: the heights of the range. -/
def VOk (I : Ind.Place) (a : ℕ) (v : Vec) : Prop := VSm a v ∧ v.lo = I.d ∧ v.hi = I.e ∧ ∀ n : ℕ, I.e - I.d ≤ n → v.d ≤ DynLIS.CubeOuter.lg n + 1
theorem VOk.later {I : Ind.Place} {a a' : ℕ} {v : Vec} (h : VOk I a v) (l : a ≤ a') : VOk I a' v := ⟨h.1.later l, h.2⟩

theorem row_nil (D k : ℕ) (d e : ℤ) : RowOk .nil D k d e fun _ => 0 := by
  unfold RowOk; rw [Dic.getT_nil]; exact fun _ _ _ => rfl

/-- What `prof` does with a store. -/
def rowT (V : Dic Vec) (D k : ℕ) (u z : ℤ) : Steps ℤ := do
  let o ← V.getT D k
  match o with
  | none => return u
  | some v => do
    let w ← v.get zeroCold z
    return u + w

theorem row_read : ∃ P : Price, ∀ (n D k : ℕ) (V : Dic Vec) (d e u z : ℤ) (δ : ℤ → ℤ), RowOk V D k d e δ → e - d ≤ n → d ≤ z → z ≤ e → (rowT V D k u z).val = u + δ z ∧ (rowT V D k u z).cost ≤ D + 1 + P.unit n 0 := by
  obtain ⟨P, h⟩ := vecGood
  refine ⟨P, fun n D k V d e u z δ hV hn z1 z2 => ?_⟩
  unfold RowOk at hV
  have c := Dic.getT_cost D k V
  simp only [rowT, val_bind, cost_bind]
  split at hV
  · simp only [val_pure, cost_pure, hV z z1 z2]; exact ⟨by omega, by omega⟩
  · rename_i v o
    obtain ⟨a, b⟩ := ((h n 0 d e zeroCold _ (by omega) hn zero_reads).2 False v δ (fun h => h.elim) hV).1 z z1 z2
    simp only [val_bind, cost_bind, val_pure, cost_pure, a]
    exact ⟨trivial, by omega⟩

/-- **A change of a profile goes into its store.**  The other stores do not change. -/
theorem gain_spec : ∃ P : Price, ∀ (n a M : ℕ) (s : ASt) (V : Dic Vec) (f : ℕ) (i : ℤ) (g δ : ℤ → ℤ) (L : List Piece), s.I.d ≤ s.I.e → s.I.e - s.I.d ≤ n → s.rowKey f i < 2 ^ (2 * s.d) → RowOk V (2 * s.d) (s.rowKey f i) s.I.d s.I.e δ → Splits g s.I.e s.I.d L →
    V.All (VOk s.I a) → (∀ z, s.I.d ≤ z → z ≤ s.I.e → |g z| ≤ M) →
    let r := s.gainT f i L V
    RowOk r.val (2 * s.d) (s.rowKey f i) s.I.d s.I.e (fun z => δ z + g z) ∧
      (∀ k δ', k < 2 ^ (2 * s.d) → k ≠ s.rowKey f i → RowOk V (2 * s.d) k s.I.d s.I.e δ' → RowOk r.val (2 * s.d) k s.I.d s.I.e δ') ∧ r.val.All (VOk s.I (a + L.length * M)) ∧ r.cost ≤ (P.unit n 0 + 4 * s.d + 4) * (L.length + 1) := by
  obtain ⟨P₁, h₁⟩ := vecGood
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => 2 * P₁.unit n κ + 1 := by cheap
  refine ⟨P, fun n a M s V f i g δ L de hn hk hV hL hz hM => ?_⟩
  have pr := hP n 0
  beta_reduce at pr
  have cg := Dic.getT_cost (2 * s.d) (s.rowKey f i) V
  obtain ⟨v0, v1⟩ := (h₁ n 0 s.I.d s.I.e zeroCold _ de hn zero_reads).1
  obtain ⟨o, eo⟩ : ∃ o, o = (V.getT (2 * s.d) (s.rowKey f i)).val := ⟨_, rfl⟩
  have st : Vec.Is False (fun _ => 0) s.I.d s.I.e (s.vecT o).val δ ∧ (s.vecT o).cost ≤ P₁.unit n 0 := by
    unfold RowOk at hV
    rw [← eo] at hV
    cases o with
    | none => exact ⟨(v0 False).congr fun z a b => (hV z a b).symm, v1⟩
    | some v => exact ⟨hV, Nat.zero_le _⟩
  obtain ⟨a1, a2⟩ := addRuns_spec h₁ de hn zero_reads (mins := False) (fun h => h.elim) 1 L _ _ st.1
  have sm : VSm (a + L.length * M) (addRunsT zeroCold 1 (s.vecT o).val L).val := by
    have v2 : (s.vecT o).val.Fits (a : ℤ) (a : ℤ) := by
      cases o with
      | none => exact Vec.start_size _ _ (by positivity)
      | some v => exact (Dic.All.get _ _ V hz v eo.symm).1
    have r := (Curve.Size.runs_on (C := zeroCold) (C₀ := 0) (M := M) (fun _ _ _ _ _ => by simp [zeroCold]) de abs_one (by positivity) L _ _ _ (by simp) (Curve.Size.on_of_is st.1) v2 fun r hr => by
      obtain ⟨z, z1, z2, z3⟩ := Curve.Size.splits_mem hL r hr
      rw [← z3]; exact hM z z1 z2).2
    exact Vec.Fits.mono r (by push_cast; exact le_rfl) (by push_cast; exact le_rfl)
  have cp := fun v => Dic.putT_cost v (2 * s.d) (s.rowKey f i) V
  intro r
  have rv : r.val = (V.putT (addRunsT zeroCold 1 (s.vecT o).val L).val (2 * s.d) (s.rowKey f i)).val := by simp only [r, ASt.gainT, val_bind, eo]
  have rc : r.cost = (V.getT (2 * s.d) (s.rowKey f i)).cost + ((s.vecT o).cost + ((addRunsT zeroCold 1 (s.vecT o).val L).cost + (V.putT (addRunsT zeroCold 1 (s.vecT o).val L).val (2 * s.d) (s.rowKey f i)).cost)) := by
    simp only [r, ASt.gainT, cost_bind, val_bind, eo]
  rw [rv]
  refine ⟨?_, fun k δ' hk' ne h => ?_, Dic.All.put ⟨sm, a1.lo_eq, a1.hi_eq, a1.small⟩ _ _ _ (hz.imp fun _ q => q.later (Nat.le_add_right _ _)), ?_⟩
  · unfold RowOk
    rw [Dic.getT_putT _ _ _ _ _ hk hk, if_pos rfl]
    exact a1.congr fun z z1 z2 => by beta_reduce; rw [(sumOf_splits 1 hL).1 z z1 z2, one_mul]
  · unfold RowOk at h ⊢
    rw [Dic.getT_putT _ _ _ _ _ hk hk', if_neg ne]
    exact h
  · rw [rc]
    have := cp (addRunsT zeroCold 1 (s.vecT o).val L).val
    have e : (P.unit n 0 + 4 * s.d + 4) * (L.length + 1) = P.unit n 0 * L.length + P.unit n 0 + (4 * s.d + 4) * (L.length + 1) := by ring
    have h1 : (P₁.unit n 0 + 1) * L.length ≤ P.unit n 0 * L.length := Nat.mul_le_mul_right _ (by omega)
    have h2 : 4 * s.d + 4 ≤ (4 * s.d + 4) * (L.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega

end RangeLIS.Short
