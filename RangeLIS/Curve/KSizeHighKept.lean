import RangeLIS.Curve.KSizeHighProf
import RangeLIS.Curve.THTrees

/-!
# The size of the stored numbers, high cells 4: what the invariant of the cell does not say about a leg

**Paper:** `sec:formal`, "The size of the numbers".

`Flank.Good` and `Flank.Own` speak of what the readers return.  `Kept` adds what is stored and never read, or read only with a meaning: the array of the vertices, the static oracle, **where** a group is filed, the entries of the versions, the slots of the events.  An event and an adoption keep it (`hit_kept`, `adopt_kept`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size.High

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Tall
open RangeLIS.Curve.Net (Role)
open RangeLIS.BelowHalf.Store (Table tableGood)

variable {A : Maker} {F : Flank A} {B H U : ℤ} {t : ℕ}

/-! ### The place of an entry -/

section
open DynLIS.CubeBlock.K3 (mid)
variable {α : Type} {P : ℤ → α → Prop}

/-- Every entry of the tree over `a … b - 1` is at a place `i`, and `P i` holds for it. -/
def Placed (P : ℤ → α → Prop) : BelowHalf.Store.Arr α → ℤ → ℤ → Prop
  | .nil, _, _ => True
  | .leaf x, a, b => a < b ∧ P a x
  | .node l r, a, b => Placed P l a (mid a b) ∧ Placed P r (mid a b) b

theorem Placed.read : ∀ {t : BelowHalf.Store.Arr α} {a b : ℤ}, Placed P t a b → ∀ x ∈ t.leaves, ∃ i, (a ≤ i ∧ i < b) ∧ P i x ∧ (t.look i a b).val = some x
  | .nil, _, _, _, x, hx => absurd hx List.not_mem_nil
  | .leaf y, a, b, h, x, hx => by
    obtain rfl := List.mem_singleton.1 hx
    exact ⟨a, ⟨le_rfl, h.1⟩, h.2, rfl⟩
  | .node l r, a, b, h, x, hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, ⟨h1, h2⟩, h3, h4⟩ := h.1.read x hx
      by_cases c : a < b
      · refine ⟨i, ⟨h1, by have : mid a b ≤ b := by { unfold mid; omega }
                           omega⟩, h3, ?_⟩
        simp only [BelowHalf.Store.Arr.look, val_bind, val_ite, if_pos h2]; exact h4
      · exact absurd (h1.trans_lt h2) (by unfold mid; omega)
    · obtain ⟨i, ⟨h1, h2⟩, h3, h4⟩ := h.2.read x hx
      by_cases c : a < b
      · refine ⟨i, ⟨by have : a ≤ mid a b := by { unfold mid; omega }
                       omega, h2⟩, h3, ?_⟩
        simp only [BelowHalf.Store.Arr.look, val_bind, val_ite, if_neg (not_lt.2 h1)]; exact h4
      · exact absurd (h1.trans_lt h2) (by unfold mid; omega)

theorem placed_put {i : ℤ} {x : α} (hx : P i x) : ∀ (d : ℕ) (a b : ℤ) (t : BelowHalf.Store.Arr α), Placed P t a b → a ≤ i → i < b → b - a ≤ 2 ^ d → Placed P (t.put i x d a b).val a b
  | 0, a, b, t, _, h1, h2, h3 => by
    obtain rfl : a = i := by rw [pow_zero] at h3; omega
    exact ⟨h2, hx⟩
  | d + 1, a, b, t, h, h1, h2, h3 => by
    have l : Placed P t.left a (mid a b) := by
      cases t with
      | nil => trivial
      | leaf y => trivial
      | node l r => exact h.1
    have r : Placed P t.right (mid a b) b := by
      cases t with
      | nil => trivial
      | leaf y => trivial
      | node l r => exact h.2
    rw [pow_succ] at h3
    simp only [BelowHalf.Store.Arr.put, val_bind, val_ite, val_pure]
    split_ifs with c
    · exact ⟨placed_put hx d _ _ _ l h1 c (by unfold mid; omega), r⟩
    · exact ⟨l, placed_put hx d _ _ _ r (not_lt.1 c) h2 (by unfold mid; omega)⟩

end

/-- Every group is filed under the number of its role. -/
def Filed (R : List Role) (K : Table (Tall.Kid A)) : Prop :=
  (K.lo = 0 ∧ 0 ≤ K.hi) ∧ K.hi + 1 - K.lo ≤ 2 ^ K.d ∧ Placed (fun i x => x.role ∈ R ∧ (x.role.id : ℤ) = i) K.t K.lo (K.hi + 1)

theorem Filed.put {R : List Role} {K : Table (Tall.Kid A)} (h : Filed R K) {r : Role} (hr : r ∈ R) (hi : (r.id : ℤ) ≤ K.hi) (s : A.State) : Filed R (K.put r.id ⟨r, s⟩).val :=
  ⟨h.1, h.2.1, placed_put ⟨hr, rfl⟩ _ _ _ _ h.2.2 (by have := h.1.1; omega) (by omega) h.2.1⟩

/-- A stored group is read under its role. -/
theorem Filed.read {R : List Role} {K : Table (Tall.Kid A)} (h : Filed R K) : ∀ x ∈ K.t.leaves, x.role ∈ R ∧ (K.get x.role.id).val = some x := fun x hx => by
  obtain ⟨i, -, ⟨h1, h2⟩, h3⟩ := h.2.2.read x hx
  subst h2; exact ⟨h1, h3⟩

theorem hits_filed (D : ℕ) (v : Ev) {R : List Role} : ∀ (L : List Role) (K : Table (Tall.Kid A)), Filed R K → (∀ r ∈ L, r ∈ R ∧ (r.id : ℤ) ≤ K.hi) → Filed R (F.hitsT D v L K).val
  | [], _, h, _ => h
  | r :: L, K, h, hL => by
    have hL' : ∀ r ∈ L, r ∈ R ∧ (r.id : ℤ) ≤ K.hi := fun r h => hL r (List.mem_cons_of_mem _ h)
    obtain ⟨a, b⟩ := hL r List.mem_cons_self
    rcases e : (K.get r.id).val with _ | k
    · simp only [Flank.hitsT, val_bind, e]; exact hits_filed D v L K h hL'
    · simp only [Flank.hitsT, val_bind, e]; exact hits_filed D v L _ (h.put a b _) hL'

theorem exposes_filed (D : ℕ) (S : Table (List Shift)) {R : List Role} : ∀ (L : List Role) (K : Table (Tall.Kid A)), Filed R K → (∀ r ∈ L, r ∈ R ∧ (r.id : ℤ) ≤ K.hi) → Filed R (F.exposesT D S L K).val
  | [], _, h, _ => h
  | r :: L, K, h, hL => by
    have hL' : ∀ r ∈ L, r ∈ R ∧ (r.id : ℤ) ≤ K.hi := fun r h => hL r (List.mem_cons_of_mem _ h)
    obtain ⟨a, b⟩ := hL r List.mem_cons_self
    rcases e : (K.get r.id).val with _ | k
    · simp only [Flank.exposesT, val_bind, e]; exact exposes_filed D S L K h hL'
    · simp only [Flank.exposesT, val_bind, e]; exact exposes_filed D S L _ (h.put a b _) hL'

theorem kids_filed (fx : Fix) (P : Array WaveLIS.Point) {R : List Role} : ∀ (L : List Role) (K : Table (Tall.Kid A)), Filed R K → (∀ r ∈ L, r ∈ R ∧ (r.id : ℤ) ≤ K.hi) → Filed R (F.kidsT fx P L K).val
  | [], _, h, _ => h
  | r :: L, K, h, hL => by
    have hL' : ∀ r ∈ L, r ∈ R ∧ (r.id : ℤ) ≤ K.hi := fun r h => hL r (List.mem_cons_of_mem _ h)
    obtain ⟨a, b⟩ := hL r List.mem_cons_self
    by_cases e : r.q < r.p
    · simp only [Flank.kidsT, val_bind, if_pos e]; exact kids_filed fx P L K h hL'
    · simp only [Flank.kidsT, val_bind, if_neg e]; exact kids_filed fx P L _ (h.put a b _) hL'

/-- **What is stored in a leg**: `H` for the places, `U` for the weights that one adoption adds, `B` for all. -/
structure Kept (B H U : ℤ) (t : ℕ) (F : Flank A) : Prop where
  src : ∀ z ∈ F.src.toList, PtIn B z
  base : DynLIS.CubeBlock.Nums.snap B F.base
  ways : F.ways.size ≤ (F.n₁ + 1 - F.n₀).toNat
  kids : Filed F.net.roles F.kids
  log : LogIn' B t F.log.size (verIn B) F.log
  top : ∃ v, F.log.top.val = some v ∧ profIn B H (F.log.size * U) v.prof
  evs : LogIn' B t F.evs.size (fun x : ℤ => |x| ≤ B) F.evs

theorem Kept.later {t' : ℕ} (h : Kept B H U t F) (ht : t ≤ t') : Kept B H U t' F := ⟨h.src, h.base, h.ways, h.kids, h.log.mono ht le_rfl, h.top, h.evs.mono ht le_rfl⟩

/-- **An event.** -/
theorem hit_kept (h : Kept B H U t F) {b D : ℕ} (hD : D ≤ t) {v : Ev} (hv : |v.c.1| ≤ B) (hR : ∀ r ∈ (F.net.atT b v.c.1).val, r ∈ F.net.roles) (hi : ∀ r ∈ F.net.roles, (r.id : ℤ) ≤ F.kids.hi) : Kept B H U t (F.hitT b D v).val :=
  ⟨h.src, h.base, h.ways, hits_filed D v _ _ h.kids fun r hr => ⟨hR r hr, hi r (hR r hr)⟩, h.log, h.top, h.evs.push hD hv⟩

end RangeLIS.Curve.Size.High
