import RangeLIS.Short.GroupBoxCore

/-!
# Short proof: lem:group-boxes, one layer with its reports, and the vote

* `layB_spec`: the boxes for which the layer has reported at both corners get a job, the others get nothing.
* `countT_spec`, `voteT_spec`: the vote is what `Work.out` says: a number that more than `m` layers return, with (a) or (b) of lem:hull.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Box Ordered full)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass
open OldRow (Old)

/-- The work of one layer for one box, and what it returns. -/
def JobAt (t : Term) (Go G : Group) (lo l : Layer) (p : Pre) (o : Job × Option ℤ) : Prop :=
  o.1.Good t Go.F G.T lo l p.q.B p.q.fst.x p.q.lst.x ∧ o.2 = o.1.ret t Go.F G.F lo l p.q.B p.q.fst.x p.q.lst.x p.q.ξ₁

/-- One layer for one box with its reports. -/
def LayAt (q : ℕ) (t : Term) (Go G : Group) (lo l : Layer) (p : Two) (o : Option (Job × Option ℤ)) : Prop :=
  (o.isSome = true ↔ (p.a₁.getD q none).isSome = true ∧ (p.a₂.getD q none).isSome = true) ∧ ∀ y ∈ o, JobAt t Go G lo l p.p y

theorem both_some {q : ℕ} {p : Two} {e : Pre × ℤ × ℤ} (h : both q p = some e) : e.1 = p.p ∧ p.a₁.getD q none = some e.2.1 ∧ p.a₂.getD q none = some e.2.2 := by
  unfold both at h
  cases a : p.a₁.getD q none <;> cases c : p.a₂.getD q none <;> simp only [a, c] at h
  · cases h
  · cases h
  · cases h
  · cases Option.some.inj h; exact ⟨rfl, rfl, rfl⟩

theorem both_iff {q : ℕ} {p : Two} : (both q p).isSome = true ↔ (p.a₁.getD q none).isSome = true ∧ (p.a₂.getD q none).isSome = true := by
  unfold both
  cases p.a₁.getD q none <;> cases p.a₂.getD q none <;> simp

section
variable {τ : Type} {K : LayDesk τ} {t : Term} {Go G : Group} {nF nT : ℕ} {lo l : Layer} {κ φ ρ : ℕ} {a₀ b₀ : ℤ}

/-- **One layer for all boxes of its term.** -/
theorem layB_spec (S : LaySit K t a₀ b₀ nF nT Go.F G.F Go.T G.T lo l κ φ ρ) {P : List Two} (h : ∀ p ∈ P, PreOk Go G t p.p ∧ a₀ ≤ p.p.q.B.r₁ ∧ p.p.q.B.r₂ ≤ b₀)
    (h₁ : ∀ p ∈ P, ∀ a, p.a₁.getD K.q none = some a → l.First G.T p.p.q.fst.x p.p.q.B.c₁ a) (h₂ : ∀ p ∈ P, ∀ a, p.a₂.getD K.q none = some a → l.First G.T p.p.q.lst.x p.p.q.B.c₂ a) (o : P.Pairwise fun p p' => After p.p p'.p) :
    let r := layB P K
    List.Forall₂ (LayAt K.q t Go G lo l) P r.val ∧ r.val.countP (fun o => o.any fun y => y.1.ansA.isNone) ≤ φ ∧ r.val.countP (fun o => o.any fun y => y.1.ansC.isNone) ≤ φ ∧ r.cost ≤ 14 * κ * (P.length + 1) + 2 * ρ + 8 * P.length + 8 := by
  have hE : ∀ e ∈ there (P.map (both K.q)), Two' t Go G l a₀ b₀ e := fun e he => by
    obtain ⟨p, hp, hb⟩ := List.mem_map.1 (mem_there.1 he)
    obtain ⟨b1, b2, b3⟩ := both_some hb
    obtain ⟨g1, g2⟩ := h p hp
    have k1 := h₁ p hp _ b2
    have k2 := h₂ p hp _ b3
    unfold Two'
    rw [b1]
    exact ⟨g1, g2, k1, k2⟩
  have oE : (there (P.map (both K.q))).Pairwise fun e e' => After e.1 e'.1 := by
    unfold there
    rw [List.filterMap_map, List.pairwise_filterMap]
    refine o.imp fun {p p'} hh e he e' he' => ?_
    rw [(both_some he).1, (both_some he').1]; exact hh
  obtain ⟨c1, c2, c3, c4⟩ := coreT_spec S hE oE
  have len : (there (P.map (both K.q))).length ≤ P.length := (List.length_filterMap_le _ _).trans (by simp)
  have c4 : (coreT K (there (P.map (both K.q)))).cost ≤ 14 * κ * (P.length + 1) + 2 * ρ + 5 * P.length + 5 := c4.trans (by
    have := Nat.mul_le_mul_left (14 * κ) (Nat.succ_le_succ len)
    have e : (there (P.map (both K.q))).length.succ = (there (P.map (both K.q))).length + 1 := rfl
    rw [e] at this
    have e' : P.length.succ = P.length + 1 := rfl
    rw [e'] at this
    omega)
  obtain ⟨o1, o2⟩ := optT_spec (R := JobOk K t Go G lo l) (f := coreT K) (U := P.map (both K.q)) fun _ => ⟨c1, c4⟩
  have n1 := opt_count (fun y : Job × Option ℤ => y.1.ansA.isNone) (coreT K) (P.map (both K.q)) fun _ => c2
  have n2 := opt_count (fun y : Job × Option ℤ => y.1.ansC.isNone) (coreT K) (P.map (both K.q)) fun _ => c3
  rw [List.length_map] at o2
  unfold layB
  simp only [val_bind, cost_bind, val_mapL, cost_mapL]
  refine ⟨?_, n1, n2, by omega⟩
  refine List.Forall₂.imp ?_ (List.forall₂_map_left_iff.1 o1)
  rintro p r (⟨rfl, e⟩ | ⟨e, y, k1, rfl, k2⟩)
  · refine ⟨?_, fun y hy => by cases hy⟩
    rw [← both_iff, e]; simp
  · refine ⟨?_, fun y' hy => ?_⟩
    · rw [← both_iff, k1]; simp
    · cases Option.some.inj hy
      have := (both_some k1).1
      unfold JobOk at k2
      rw [this] at k2; exact k2

end

/-! ### The vote -/

theorem countT_spec (ξ : ℤ) : ∀ V : List (Option ℤ), (countT ξ V).val = V.countP (fun a => decide (a = some ξ)) ∧ (countT ξ V).cost = V.length + 1
  | [] => by simp [countT]
  | a :: V => by
    obtain ⟨h1, h2⟩ := countT_spec ξ V
    simp only [countT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, h2, List.length_cons, List.countP_cons, decide_eq_true_eq]
    exact ⟨by split_ifs <;> rfl, by omega⟩

theorem voteT_spec (m : ℕ) (t : Term) (p : Pre) (V : List (Option ℤ)) : ∀ R : List (Option ℤ), ((voteT m t p V R).val = true ↔ ∃ ξ, some ξ ∈ R ∧ m < V.countP (fun a => decide (a = some ξ)) ∧ (p.d₁ = ξ ∨ t.X₁ < p.o₁ ∨ p.o₂ < t.X₀)) ∧
    (voteT m t p V R).cost ≤ R.length * (V.length + 2) + 1
  | [] => by simp [voteT]
  | none :: R => by
    obtain ⟨h1, h2⟩ := voteT_spec m t p V R
    simp only [voteT, val_bind, cost_bind, cost_tick, h1, List.length_cons]
    refine ⟨by simp, ?_⟩
    rw [Nat.succ_mul]; omega
  | some ξ :: R => by
    obtain ⟨h1, h2⟩ := voteT_spec m t p V R
    obtain ⟨c1, c2⟩ := countT_spec ξ V
    simp only [voteT, val_bind, cost_bind, cost_tick, c1, c2, List.length_cons]
    rw [Nat.succ_mul]
    split_ifs with c
    · refine ⟨by simp only [val_pure, true_iff]; exact ⟨ξ, List.mem_cons_self, c⟩, by simp only [cost_pure]; omega⟩
    · refine ⟨?_, by omega⟩
      rw [h1]
      constructor
      · rintro ⟨ξ', a, b⟩; exact ⟨ξ', List.mem_cons_of_mem _ a, b⟩
      · rintro ⟨ξ', a, b⟩
        rcases List.mem_cons.1 a with a | a
        · cases Option.some.inj a; exact absurd b c
        · exact ⟨ξ', a, b⟩

open Classical in
/-- **The decision for one box.** -/
theorem decT_spec (m : ℕ) (t : Term) (p : Pre) (V : List (Option ℤ)) : ((decT m t (p, V)).val = if p.d₁ = p.d₂ ∧ ∃ ξ, m < V.countP (fun a => decide (a = some ξ)) ∧ (p.d₁ = ξ ∨ t.X₁ < p.o₁ ∨ p.o₂ < t.X₀) then some p.d₁ else none) ∧
    (decT m t (p, V)).cost ≤ V.length * (V.length + 2) + 1 := by
  obtain ⟨h1, h2⟩ := voteT_spec m t p V V
  unfold decT
  simp only [val_bind, cost_bind, val_pure, cost_pure]
  refine ⟨?_, by omega⟩
  refine if_congr (and_congr_right fun _ => ?_) rfl rfl
  rw [h1]
  constructor
  · rintro ⟨ξ, -, b⟩; exact ⟨ξ, b⟩
  · rintro ⟨ξ, a, b⟩
    refine ⟨ξ, ?_, a, b⟩
    have : 0 < V.countP (fun a => decide (a = some ξ)) := by omega
    obtain ⟨x, hx, e⟩ := List.countP_pos_iff.1 this
    rw [← of_decide_eq_true e]; exact hx

open Classical in
/-- Counting over the numbers of the layers, as a list and as a set. -/
theorem count_univ {Q : ℕ} (p : Fin Q → Prop) (g : Fin Q → Option ℤ) (ξ : ℤ) (h : ∀ q, p q ↔ g q = some ξ) : (Finset.univ.filter p).card = ((List.finRange Q).map g).countP fun a => decide (a = some ξ) := by
  rw [List.countP_map, List.countP_eq_length_filter]
  have : Finset.univ.filter p = ((List.finRange Q).filter fun q => decide (g q = some ξ)).toFinset := by
    ext q; simp [h]
  rw [this, List.toFinset_card_of_nodup ((List.nodup_finRange Q).filter _)]
  rfl

end RangeLIS.Short.Grp
