import RangeLIS.Curve.TTree
import RangeLIS.Curve.TCount

/-!
# T5: one summand is added to the tree

**Paper:** `lem:dates`.

`Adds`: what a summand with the domain `D` and the change `N` does to the constants of the boxes: a box outside `D` keeps its constant, a box inside `D` gets the constant of `N` or a flag, a box that meets `D` without containment gets a flag.

`addFullT_spec`: a full life by the exact test of its index.  "This includes the root test and lazy range additions on the sublist.  It does not require visiting each index for that summand": the price has no term for the length of the list.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat)

/-- `D x j = c` on the pairs `x ≤ j` of the box, for the constant that is given, if one is given. -/
def Sure (D : Mat) (b : Box) (o : Option ℤ) : Prop := ∀ c ∈ o, ∀ x j, b.Has x j → x ≤ j → D x j = c

/-- `N` inside `D`, zero outside. -/
def cropped (D : Box) (N : Mat) : Mat := fun x j => if D.Has x j then N x j else 0

/-- From the constant `v` of the box `b` to `v'`, for the summand `N` on `D`; new flags only where `bad`. -/
def Adds (D : Box) (N : Mat) (bad : Box → Prop) (p p' : Box × Option ℤ) : Prop :=
  p'.1 = p.1 ∧ ((¬ p.1.Meets D ∧ p'.2 = p.2) ∨ (p'.2 = none ∧ (p.2 = none ∨ bad p.1)) ∨ (p.1.Within D ∧ ∃ c, Sure N p.1 (some c) ∧ p'.2 = p.2.map (· + c)))

theorem Adds.sure {D : Box} {N F : Mat} {bad : Box → Prop} {p p' : Box × Option ℤ} (h : Adds D N bad p p') (hF : Sure F p.1 p.2) :
    Sure (fun x j => F x j + cropped D N x j) p'.1 p'.2 := by
  obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, _⟩ | ⟨h2, c, h3, h4⟩⟩ := h
  · rw [h1, h3]
    intro c hc x j hb hxj
    have : ¬ D.Has x j := fun hd => h2 (.of_has hb hd)
    simp only [cropped, if_neg this, add_zero]
    exact hF c hc x j hb hxj
  · rw [h2]; intro c hc; cases hc
  · rw [h1, h4]
    intro c' hc x j hb hxj
    rw [Option.mem_def, Option.map_eq_some_iff] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    simp only [cropped, if_pos (h2.has hb)]
    rw [hF a ha x j hb hxj, h3 c rfl x j hb hxj]

/-- The number of flags. -/
def flags (E : List (Box × Option ℤ)) : ℕ := E.countP fun p => p.2.isNone

theorem Adds.flags {D : Box} {N : Mat} {bad : Box → Prop} [DecidablePred bad] {E E' : List (Box × Option ℤ)} (h : List.Forall₂ (Adds D N bad) E E') :
    flags E' ≤ flags E + (E.map Prod.fst).countP fun b => decide (bad b) := by
  unfold RangeLIS.Curve.flags
  induction h with
  | nil => simp
  | @cons p p' E E' hp _ ih =>
    simp only [List.countP_cons, List.map_cons, decide_eq_true_eq]
    have : (if p'.2.isNone = true then 1 else 0) ≤ (if p.2.isNone = true then 1 else 0) + if bad p.1 then 1 else 0 := by
      obtain ⟨_, ⟨_, h3⟩ | ⟨h2, h3 | h3⟩ | ⟨_, c, _, h4⟩⟩ := hp
      · rw [h3]; omega
      · rw [h2, h3]; simp
      · rw [if_pos h3]; split_ifs <;> omega
      · rw [h4, Option.isNone_map]; omega
    omega

theorem Adds.sures {D : Box} {N F : Mat} {bad : Box → Prop} {E E' : List (Box × Option ℤ)} (h : List.Forall₂ (Adds D N bad) E E') (hF : ∀ p ∈ E, Sure F p.1 p.2) :
    ∀ p ∈ E', Sure (fun x j => F x j + cropped D N x j) p.1 p.2 := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro p hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hp.sure (hF _ List.mem_cons_self)
    · exact ih (fun q hq => hF q (List.mem_cons_of_mem _ hq)) p hm

/-- Nothing meets `D`. -/
theorem Adds.none {D : Box} {N : Mat} {bad : Box → Prop} : ∀ E : List (Box × Option ℤ), (∀ p ∈ E, ¬ p.1.Meets D) → List.Forall₂ (Adds D N bad) E E
  | [], _ => .nil
  | p :: E, h => .cons ⟨rfl, Or.inl ⟨h p List.mem_cons_self, rfl⟩⟩ (Adds.none E fun q hq => h q (List.mem_cons_of_mem _ hq))

/-! ### A lazy addition -/

theorem Tree.ent_shift : ∀ (T : Tree) (a c : ℤ), T.ent (a + c) = (T.ent a).map fun p => (p.1, p.2.map (· + c))
  | .leaf b v, a, c => by
    simp only [ent, List.map_cons, List.map_nil, Option.map_map]
    congr 3; funext x; simp only [Function.comp]; ring
  | .node _ d l r, a, c => by
    have e : a + c + d = a + d + c := by ring
    simp only [ent, List.map_append]
    rw [e, l.ent_shift, r.ent_shift]

theorem Tree.ent_mem {T : Tree} {c : ℤ} {p : Box × Option ℤ} (h : p ∈ T.ent c) : p.1 ∈ T.leaves := by
  rw [← T.ent_fst c]; exact List.mem_map_of_mem h

theorem Box.Meets.up {b h D : Box} (hb : b.Within h) (h' : b.Meets D) : h.Meets D := by unfold Box.Meets Box.Within at *; omega

theorem Adds.shift {D : Box} {N : Mat} {bad : Box → Prop} (T : Tree) (a c : ℤ) (h : ∀ b ∈ T.leaves, b.Within D ∧ Sure N b (some c)) : List.Forall₂ (Adds D N bad) (T.ent a) (T.ent (a + c)) := by
  rw [T.ent_shift, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun p hp => ⟨rfl, Or.inr (Or.inr ⟨(h _ (T.ent_mem hp)).1, c, (h _ (T.ent_mem hp)).2, rfl⟩)⟩

/-! ### A full life -/

/-- The search goes on below a hull that meets `D`, if the hull is not inside `D`, or if the test finds it not constant. -/
def goes (D : Box) (test : Box → Steps (Option ℤ)) (b : Box) : Bool := decide (b.Meets D) && !(decide (b.Within D) && (test b).val.isSome)

variable {D : Box} {N : Mat} {test : Box → Steps (Option ℤ)} {κ : ℕ}

/-- "An exact constancy test" for `N` on boxes inside `D`. -/
def ExactOn (test : Box → Steps (Option ℤ)) (D : Box) (N : Mat) (κ : ℕ) : Prop := ∀ b : Box, b.Proper → b.Within D →
  (∀ c, (test b).val = some c → ∀ x j, b.Has x j → N x j = c) ∧ ((test b).val = none → ¬ Flat N b) ∧ (test b).cost ≤ κ

theorem addFullT_val (ht : ExactOn test D N κ) : ∀ (T : Tree), T.Good → ∀ a, (addFullT D test T).val.frame = T.frame ∧
    List.Forall₂ (Adds D N fun b => b.Straddles D ∨ (b.Within D ∧ ¬ Flat N b)) (T.ent a) ((addFullT D test T).val.ent a)
  | .leaf b v, hT, a => by
    unfold addFullT
    by_cases hm : b.Meets D
    · by_cases hw : b.Within D
      · obtain ⟨h1, h2, _⟩ := ht b hT hw
        cases ho : (test b).val with
        | none =>
          simp only [val_bind, hm, hw, not_true_eq_false, if_false, if_true, ho, val_pure]
          exact ⟨by first | rfl | trivial, .cons ⟨rfl, Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨hw, h2 ho⟩)⟩)⟩ .nil⟩
        | some c =>
          simp only [val_bind, hm, hw, not_true_eq_false, if_false, if_true, ho, val_pure]
          refine ⟨by first | rfl | trivial, .cons ⟨rfl, Or.inr (Or.inr ⟨hw, c, ?_, ?_⟩)⟩ .nil⟩
          · intro c' hc x j hb _; rw [Option.mem_def, Option.some.injEq] at hc; subst hc; exact h1 c ho x j hb
          · simp only [Option.map_map]; congr 1; funext x; simp only [Function.comp]; ring
      · simp only [val_bind, hm, hw, not_true_eq_false, if_false, val_pure]
        exact ⟨by first | rfl | trivial, .cons ⟨rfl, Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨hm, hw⟩)⟩)⟩ .nil⟩
    · simp only [val_bind, hm, not_false_eq_true, if_true, val_pure]
      exact ⟨by first | rfl | trivial, .cons ⟨rfl, Or.inl ⟨hm, rfl⟩⟩ .nil⟩
  | .node h d l r, hT, a => by
    have hT' := hT
    obtain ⟨_, _, hl, hr⟩ := hT'
    obtain ⟨l1, l2⟩ := addFullT_val ht l hl (a + d)
    obtain ⟨r1, r2⟩ := addFullT_val ht r hr (a + d)
    unfold addFullT
    by_cases hm : h.Meets D
    · by_cases hw : h.Within D
      · obtain ⟨h1, h2, _⟩ := ht h hT.proper hw
        cases ho : (test h).val with
        | none =>
          simp only [val_bind, hm, hw, not_true_eq_false, if_false, if_true, ho, val_pure]
          exact ⟨by simp [Tree.frame, l1, r1], List.rel_append l2 r2⟩
        | some c =>
          simp only [val_bind, hm, hw, not_true_eq_false, if_false, if_true, ho, val_pure]
          refine ⟨by first | rfl | trivial, ?_⟩
          have key : ∀ b ∈ (Tree.node h d l r).leaves, b.Within D ∧ Sure N b (some c) := fun b hb => by
            have := (hT.leaves_mem b hb).2
            refine ⟨this.trans hw, fun c' hc x j hx _ => ?_⟩
            rw [Option.mem_def, Option.some.injEq] at hc; subst hc
            exact h1 c ho x j (this.has hx)
          have := Adds.shift (bad := fun b => b.Straddles D ∨ (b.Within D ∧ ¬ Flat N b)) (Tree.node h d l r) a c key
          have e : (Tree.node h (d + c) l r).ent a = (Tree.node h d l r).ent (a + c) := by simp only [Tree.ent]; rw [show a + (d + c) = a + c + d by ring]
          rw [e]; exact this
      · simp only [val_bind, hm, hw, not_true_eq_false, if_false, val_pure]
        exact ⟨by simp [Tree.frame, l1, r1], List.rel_append l2 r2⟩
    · simp only [val_bind, hm, not_false_eq_true, if_true, val_pure]
      exact ⟨by first | rfl | trivial, Adds.none _ fun p hp hc => hm (hc.up (hT.leaves_mem _ (Tree.ent_mem hp)).2)⟩

theorem addFullT_cost (ht : ExactOn test D N κ) : ∀ (T : Tree), T.Good → (addFullT D test T).cost ≤ (κ + 1) * T.visits (goes D test)
  | .leaf b v, hT => by
    unfold addFullT
    by_cases hm : b.Meets D
    · by_cases hw : b.Within D
      · have := (ht b hT hw).2.2
        cases ho : (test b).val <;> simp [hm, hw, ho, Tree.visits] <;> omega
      · simp [hm, hw, Tree.visits]
    · simp [hm, Tree.visits]
  | .node h d l r, hT => by
    have hT' := hT
    obtain ⟨_, _, hl, hr⟩ := hT'
    have i1 := addFullT_cost ht l hl
    have i2 := addFullT_cost ht r hr
    unfold addFullT
    by_cases hm : h.Meets D
    · by_cases hw : h.Within D
      · have := (ht h hT.proper hw).2.2
        cases ho : (test h).val with
        | none =>
          have hg : goes D test h = true := by simp [goes, hm, hw, ho]
          simp only [Tree.visits, hg, if_true, cost_bind, cost_tick, val_bind, val_tick, hm, hw, not_true_eq_false, if_false, ho, cost_pure]
          have e : (κ + 1) * (1 + (l.visits (goes D test) + r.visits (goes D test))) = (κ + 1) + ((κ + 1) * l.visits (goes D test) + (κ + 1) * r.visits (goes D test)) := by ring
          omega
        | some c =>
          have hg : goes D test h = false := by simp [goes, hm, hw, ho]
          simp only [Tree.visits, hg, cost_bind, cost_tick, val_bind, val_tick, hm, hw, not_true_eq_false, if_false, if_true, ho, cost_pure, Bool.false_eq_true]
          omega
      · have hg : goes D test h = true := by simp [goes, hm, hw]
        simp only [Tree.visits, hg, if_true, cost_bind, cost_tick, hm, hw, not_true_eq_false, if_false, cost_pure]
        have e : (κ + 1) * (1 + (l.visits (goes D test) + r.visits (goes D test))) = (κ + 1) + ((κ + 1) * l.visits (goes D test) + (κ + 1) * r.visits (goes D test)) := by ring
        omega
    · have hg : goes D test h = false := by simp [goes, hm]
      simp [Tree.visits, hg, hm]

end RangeLIS.Curve
