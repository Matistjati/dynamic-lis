module

public import RangeLIS.BelowHalf.SnapStartDefs
public import RangeLIS.BelowHalf.RouteChunks
public import RangeLIS.BelowHalf.StoreVec

/-!
# Parts 8 and 9: the vectors at the cuts of a route and their first values

**`snapStart_good`**, without hypotheses. The programs `Root.rd`, `Root.fix`, `snapFrom` are in `SnapStartDefs.lean`; they are the same for all inputs, and only the number of levels of
the oracle depends on `n`. `Root.Is n r l b w`: the vector `r` stands for `w` on `l … b`. From `snapGood` (one reading of the oracle: one price) and `vecGood` without minima (one
reading or change of a vector: one price over that).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open DynLIS.CubeOuter (Price)
open DynLIS.CubeBlock (snapGood)
open DynLIS.CubeBlock.K3 (Cheap)
open Store (vecGood)

/-- The price of one reading of the oracle. -/
def snapPrice (n : ℕ) : ℕ := snapGood.1.unit n 0

/-- The vector stands for `w` on `l … b`: `f` are its first values, `F` its present ones. -/
def Root.Is (n : ℕ) (r : Root) (l b : ℤ) (w : ℤ → ℤ) : Prop := (l ≤ b ∧ b - l ≤ n) ∧
  ∃ f F, r.cold.Reads (snapPrice n) l b f ∧ Store.Vec.Is False f l b r.v F ∧ ∀ t, l ≤ t → t ≤ b → F t = w t

variable {n : ℕ} {r : Root} {l b : ℤ} {w : ℤ → ℤ}

theorem Root.rd_spec (H : r.Is n l b w) {t : ℤ} (h1 : l ≤ t) (h2 : t ≤ b) :
    (r.rd t).val = w t ∧ (r.rd t).cost ≤ vecGood.1.unit n (snapPrice n) := by
  obtain ⟨⟨a, c⟩, f, F, hC, hv, e⟩ := H
  obtain ⟨g1, g2⟩ := ((vecGood.2 n _ l b r.cold f a c hC).2 False r.v F False.elim hv).1 t h1 h2
  exact ⟨g1.trans (e t h1 h2), g2⟩

theorem Root.fix_spec (H : r.Is n l b w) (e : Wave) :
    (r.fix e).val.Is n l b (fun t => w t + e.at t) ∧ (r.fix e).cost ≤ vecGood.1.unit n (snapPrice n) := by
  obtain ⟨⟨a, c⟩, f, F, hC, hv, h⟩ := H
  obtain ⟨g1, g2⟩ := ((vecGood.2 n _ l b r.cold f a c hC).2 False r.v F False.elim hv).2.1 e.lo e.hi (Piece.sign e.up)
  refine ⟨⟨⟨a, c⟩, f, _, hC, g1, fun t h1 h2 => ?_⟩, by simpa [Root.fix] using g2⟩
  simp only [Wave.at, ← h t h1 h2]
  split_ifs <;> simp

theorem snapFrom_good (n : ℕ) : (snapFrom n).Good (Root.Is n) n (snapPrice n + vecGood.1.unit n 0) := by
  intro ps Z hZ hy anti hb apart
  obtain ⟨g1, g2⟩ := snapGood.2 n ps Z hZ hy anti hb apart
  refine ⟨g1.trans ?_, fun i p x hi hp h1 h2 h3 h4 => ?_⟩
  · rw [Nat.add_comm Z.length]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have p0 := (hb p (List.mem_append_right _ (List.mem_of_getElem? hp))).2.2.1
  have hC : (Root.cold ⟨((snapFrom n).build ps Z).val, i, x, (Store.Vec.start p.2 hi).val⟩).Reads (snapPrice n) p.2 hi (strip Z p.1 x p.2) := by
    have key : ∀ t, p.2 ≤ t → t ≤ hi → _ := fun t t1 t2 => g2 i p (x, t) hp ⟨h1, t1⟩ h2 (t2.trans h4)
    exact ⟨fun t t1 t2 => (key t t1 t2).1, fun t t1 t2 => (key t t1 t2).2, fun _ _ _ _ _ => Nat.zero_le _⟩
  obtain ⟨⟨s1, s2⟩, -⟩ := vecGood.2 n _ p.2 hi _ _ h3 (by omega) hC
  exact ⟨⟨⟨h3, by omega⟩, _, _, hC, s1 False, fun _ _ _ => rfl⟩, by simpa [snapFrom] using s2.trans (Nat.le_add_left _ _)⟩

/-- One price for all operations. -/
def rootPrice : {P : Price // ∀ n, vecGood.1.unit n (snapPrice n) ≤ P.unit n 0 ∧ snapPrice n + vecGood.1.unit n 0 ≤ P.unit n 0} := by
  obtain ⟨P, hP⟩ := Cheap.both (f := fun n _ => vecGood.1.unit n (snapGood.1.unit n 0)) (g := fun n _ => snapGood.1.unit n 0 + vecGood.1.unit n 0)
    (by cheap) (by cheap)
  exact ⟨P, fun n => hP n 0⟩

theorem Start.Good.mono {σ ρ : Type} {S : Start σ ρ} {vec : ρ → ℤ → ℤ → (ℤ → ℤ) → Prop} {n κ κ' : ℕ} (G : S.Good vec n κ) (h : κ ≤ κ') : S.Good vec n κ' :=
  fun ps Z a b c d e => ⟨(G ps Z a b c d e).1.trans (Nat.mul_le_mul_right _ h),
    fun i p x hi h1 h2 h3 h4 h5 => ((G ps Z a b c d e).2 i p x hi h1 h2 h3 h4 h5).imp id (·.trans h)⟩

/-- The two operations of a vector. -/
def rootVecs : Vecs Root := ⟨Root.rd, Root.fix⟩

/-- **Vectors and their first values**: the statement about the programs `rootVecs` and `snapFrom n`. -/
theorem snapStart_good (n : ℕ) : rootVecs.Good (Root.Is n) (rootPrice.1.unit n 0) ∧ (snapFrom n).Good (Root.Is n) n (rootPrice.1.unit n 0) :=
  ⟨{ congr := fun ⟨a, f, F, h1, h2, h3⟩ h => ⟨a, f, F, h1, h2, fun t t1 t2 => (h3 t t1 t2).trans (h t t1 t2)⟩
     rd := fun H h1 h2 => (Root.rd_spec H h1 h2).imp id (·.trans (rootPrice.2 n).1)
     fix := fun e H => (Root.fix_spec H e).imp id (·.trans (rootPrice.2 n).1) },
    (snapFrom_good n).mono (rootPrice.2 n).2⟩

end RangeLIS.BelowHalf.Route
