import RangeLIS.PaperText.CTimeWalk

/-! # Time, 22: the tests of the bands on the stored copy (§"Bands in short windows")

"By (F1) there are `O(S)` bands. In each band we find by binary search the first column `z` with `λ↑(z) ≥ r₀`, if there is one, and test it." The new copy has the lists of the bands
of the (at most three) short windows with `k*`. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q τ b1 lam κ : ℕ} {b2 : ℕ → ℕ → ℕ} {C : View Q} {Sc : Scores C.S C.M C.Y τ b1 b2} {K0 : Finset ℕ} {ag ag1 ag2 : ℕ} {c : ℕ × ℕ}

/-- What the new copy keeps from (F1) and (F2), with the lower state `C` and the higher state `C + c`. -/
def KeptN (C : View Q) (c : ℕ × ℕ) (b1 : ℕ) {σ1 σ2 : Type} (Gn : List (Array (Win Q σ1 σ2))) : Prop :=
  ∀ a ∈ Gn, ∀ i < a.size, a[i]!.W.1 < c.2 → c.2 ≤ a[i]!.W.2 → match a[i]!.B with
    | .short _ _ bs => F1b C.M (insert c C.P) C.P a[i]!.W c.2 bs ∧ bs.length ≤ b1
    | .long l => ∀ e ∈ l, F2b C.M C.P (insert c C.P) a[i]!.W e.2.1.second.R e.2.2.2

def bandT (prU : ℕ → Steps (Ans Q)) (b : ℕ × ℕ × ℕ) : Steps (List ℕ) := do
  let s ← TreeAlg.searchS (fun z => do let r ← prU z; return decide (b.2.2 ≤ r.lo)) b.1 (b.2.1 + 1)
  return if s ≤ b.2.1 then [s] else []

def bandsW {σ1 σ2 : Type} (prU : ℕ → Steps (Ans Q)) (w : Win Q σ1 σ2) : Steps (List ℕ) :=
  match w.B with
  | .short _ _ bs => do
    let l ← traverseL (bandT prU) bs
    joinL l
  | .long _ => return []

/-- The columns that are tested in the bands. -/
def bandsT {σ1 σ2 : Type} (prU : ℕ → Steps (Ans Q)) (S k : ℕ) (Gn : List (Array (Win Q σ1 σ2))) : Steps (List ℕ) := do
  let a ← findA S Gn
  let A ← near Win.W (fun w => decide (w.W.1 < k ∧ k ≤ w.W.2)) (bandsW prU) a k
  let B ← mapL (fun o => o.getD []) A
  joinL B

theorem bandT_spec (h : IsPair C c) {prU : ℕ → Steps (Ans Q)} (hU : PrOk (C.add c) prU κ) (hlam : C.Y + 1 ≤ 2 ^ lam) {b : ℕ × ℕ × ℕ} (hb : b.1 ≤ b.2.1) (hb' : b.2.1 ≤ C.Y) :
    (∀ s, IsLeast {z | b.1 ≤ z ∧ z ≤ b.2.1 ∧ b.2.2 ≤ (probe (C.add c) z).lo} s → s ∈ (bandT prU b).val) ∧ (∀ t ∈ (bandT prU b).val, t ≤ C.Y) ∧ (bandT prU b).val.length ≤ 1 ∧
      (bandT prU b).cost ≤ (lam + 1) * (κ + 1) + 1 := by
  have hm := (lem_rows (M := C.M) h.uP h.uK h.dn.f).2
  have val := fun z (hz : z ≤ C.Y) => (lem_probe h.up h.covUp (C := C.add c) hz).2 _ (hU z hz).1
  obtain ⟨a1, a2, a3, a4, a5⟩ := search_spec (P := fun z => do let r ← prU z; return decide (b.2.2 ≤ r.lo)) (p := fun z => b.2.2 ≤ Cube.lam C.M (insert c C.P) C.K C.f z)
    (c := κ) (by omega : b.1 ≤ b.2.1 + 1) (fun i _ hi => ⟨by simp only [val_bind, val_pure, decide_eq_true_iff, (val i (by omega)).2.1]; rfl, by
      simp only [cost_bind, cost_pure]; exact (hU i (show i ≤ C.Y by omega)).2⟩) (fun a b _ hab hb h1 => h1.trans (hm a b hab (by omega)).1) (lam := lam) (by omega)
  unfold bandT
  simp only [val_bind, val_pure, cost_bind, cost_pure, add_zero]
  generalize TreeAlg.searchS (fun z => do let r ← prU z; return decide (b.2.2 ≤ r.lo)) b.1 (b.2.1 + 1) = r at *
  refine ⟨fun s hs => ?_, fun t ht => ?_, by split_ifs <;> simp, a5⟩
  · obtain ⟨⟨s1, s2, s3⟩, s4⟩ := hs
    rw [h.upLo (by omega)] at s3
    have h1 : r.val ≤ s := by by_contra h2; exact a3 s s1 (not_le.1 h2) s3
    have h2 : s ≤ r.val := s4 ⟨a1, by omega, by rw [h.upLo (by omega)]; exact a4 _ le_rfl (by omega)⟩
    rw [ite_eq_left (by omega : r.val ≤ b.2.1), le_antisymm h2 h1]; simp
  · split_ifs at ht with h1
    · rw [List.mem_singleton] at ht; omega
    · simp at ht

/-- Each scale has a window. -/
theorem windows_ne (hC : IsView C) {D : ℕ} (hD : IsScale C.S C.M D) : ∃ W, W ∈ windows C.M C.Y C.P0 D := by
  have h1 := (hD.pos hC.hS).1
  have h2 := pieces_pos hC.P0 h1 hC.hY
  by_cases h : pieces C.M C.Y C.P0 D = 1
  · exact ⟨_, mem_windows.2 (Or.inl ⟨h, rfl⟩)⟩
  · exact ⟨_, mem_windows.2 (Or.inr ⟨h, 1, by omega, by omega, rfl⟩)⟩

/-- **The tests of the bands**: each test of `IsBandTest` is in the list, the list has at most `3 b₁` columns, and the time is `Õ(b₁)`. `Gn` is a right copy for the
point set `PN` (one of the two states). -/
theorem bandsT_spec (h : IsPair C c) {PN : Finset (ℕ × ℕ)} {Gn : List (Array (Win Q Sc.σ1 Sc.σ2))} (hG : IsCopy (C.pts PN) Sc ag2 K0 lam Gn) (hK : KeptN C c b1 Gn)
    {prU : ℕ → Steps (Ans Q)} (hU : PrOk (C.add c) prU κ) (hlam : C.Y + 1 ≤ 2 ^ lam) :
    (∀ t, IsBandTest (C.add c) C c.2 t → t ∈ (bandsT prU C.S c.2 Gn).val) ∧ (∀ t ∈ (bandsT prU C.S c.2 Gn).val, t ≤ C.Y) ∧ (bandsT prU C.S c.2 Gn).val.length ≤ 3 * b1 ∧
      (bandsT prU C.S c.2 Gn).cost ≤ 3 * (b1 * ((lam + 1) * (κ + 1) + 5)) + 3 * b1 + Nat.log 2 C.M + 2 * lam + 25 := by
  have hC := h.dn
  have sc : IsScale C.S C.M C.S := ⟨0, by simp, hC.hSM⟩
  obtain ⟨W0, hW0⟩ := windows_ne hC sc
  obtain ⟨a1, a2, a3⟩ := findA_spec (C := C.pts PN) (D := C.S) hC.hS hW0 (fun a ha => by obtain ⟨D', -, h⟩ := hG.sound a ha; exact ⟨D', h⟩) (hG.full C.S sc)
  have hlen : Gn.length ≤ Nat.log 2 C.M + 1 := hG.len
  unfold bandsT
  simp only [val_bind, cost_bind, val_mapL, cost_mapL]
  generalize findA C.S Gn = a at *
  have hWY : ∀ i < a.val.size, a.val[i]!.W.2 ≤ C.Y := fun i hi => (windows_basic hC.P0 hC.hS hC.hY ((a2.set _).2 ⟨i, hi, rfl⟩)).2.1
  set X := (lam + 1) * (κ + 1) with hX
  -- one window
  have win : ∀ i < a.val.size, a.val[i]!.W.1 < c.2 ∧ c.2 ≤ a.val[i]!.W.2 → (∀ t, t ∈ (bandsW prU a.val[i]!).val → t ≤ C.Y) ∧ (bandsW prU a.val[i]!).val.length ≤ b1 ∧
      (bandsW prU a.val[i]!).cost ≤ b1 * (X + 5) + 2 ∧ ∀ s0 s1, IsBand C.M (insert c C.P) C.P a.val[i]!.W c.2 s0 s1 →
        ∀ s, IsLeast {z | s0 ≤ z ∧ z ≤ s1 ∧ sInf (gain C.M (insert c C.P) C.P a.val[i]!.W.1 c.2 s0 : Set ℕ) ≤ (probe (C.add c) z).lo} s → s ∈ (bandsW prU a.val[i]!).val := by
    intro i hi hk
    have k0 := hK a.val a1 i hi hk.1 hk.2
    have bd := (a2.body i hi).2
    have hW := hWY i hi
    generalize a.val[i]! = w at *
    obtain ⟨D, W, B⟩ := w
    rcases B with ⟨t, s, bs⟩ | l
    · obtain ⟨⟨k1, k2⟩, k3⟩ := k0
      have bt := fun b (hb : b ∈ bs) => bandT_spec h hU hlam (k2 b hb).1 ((k2 b hb).2.trans hW)
      obtain ⟨j1, j2, j3⟩ := joinL_spec (m := 1) (bs.map fun b => (bandT prU b).val) fun x hx => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact (bt b hb).2.2.1
      have ct := cost_traverseL_le (bandT prU) bs (X + 1) fun b hb => (bt b hb).2.2.2
      simp only [bandsW, val_bind, cost_bind, val_traverseL, j1]
      rw [List.length_map] at j2 j3
      have m1 := Nat.mul_le_mul_right (X + 5) k3
      have m2 : (X + 1 + 1) * bs.length + (1 + 2) * bs.length = bs.length * (X + 5) := by ring
      refine ⟨fun t ht => ?_, by omega, by omega, fun s0 s1 hb s hs => ?_⟩
      · obtain ⟨x, hx, htx⟩ := List.mem_flatten.1 ht
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact (bt b hb).2.1 t htx
      · have hb' := k1 s0 s1 hb
        exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, hb', rfl⟩, (bt _ hb').1 s hs⟩
    · exfalso; have h1 : 2 * C.S ≤ C.S := bd.1; have := hC.hS; omega
  obtain ⟨n1, n2, n3⟩ := near_spec (t := fun w => decide (w.W.1 < c.2 ∧ c.2 ≤ w.W.2)) (g := bandsW prU) a2.arr (z := c.2) (fun i _ h1 => by have := of_decide_eq_true h1; omega)
    (c := b1 * (X + 5) + 2) (fun i hi h1 => (win i hi (of_decide_eq_true h1)).2.2.1) a2.size
  generalize near Win.W (fun w => decide (w.W.1 < c.2 ∧ c.2 ≤ w.W.2)) (bandsW prU) a.val c.2 = A at *
  have mem : ∀ e ∈ A.val.map fun o => o.getD [], e = [] ∨ ∃ i < a.val.size, (a.val[i]!.W.1 < c.2 ∧ c.2 ≤ a.val[i]!.W.2) ∧ e = (bandsW prU a.val[i]!).val := fun e he => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 he
    rcases o with _ | b
    · exact Or.inl rfl
    · obtain ⟨i, hi, h1, h2⟩ := (n1 b).1 ho; exact Or.inr ⟨i, hi, of_decide_eq_true h1, h2⟩
  obtain ⟨j1, j2, j3⟩ := joinL_spec (m := b1) (A.val.map fun o => o.getD []) fun x hx => by
    rcases mem x hx with rfl | ⟨i, hi, hk, rfl⟩
    · simp
    · exact (win i hi hk).2.1
  rw [j1]
  rw [List.length_map, n2] at j2 j3
  refine ⟨fun t ⟨W, hW, k1, k2, s0, s1, hb, hs⟩ => ?_, fun t ht => ?_, by omega, by rw [n2]; omega⟩
  · obtain ⟨i, hi, rfl⟩ := (a2.set W).1 hW
    exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨some _, (n1 _).2 ⟨i, hi, decide_eq_true ⟨k1, k2⟩, rfl⟩, rfl⟩, (win i hi ⟨k1, k2⟩).2.2.2 s0 s1 hb t hs⟩
  · obtain ⟨x, hx, htx⟩ := List.mem_flatten.1 ht
    rcases mem x hx with rfl | ⟨i, hi, hk, rfl⟩
    · simp at htx
    · exact (win i hi hk).1 t htx

end RangeLIS.PaperText.Cube
