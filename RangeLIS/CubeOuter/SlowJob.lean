module

public import RangeLIS.CubeOuter.SlowRow

/-!
# A job: what is left of it, and that it ends with a right copy

Proofs. Two numbers: `F`, the unit in which work is measured, comes from the contracts of a block; `E` is what a round pays. `units e`: what a
logged event may cost, in units. `Leads P l s`: if the events `l` are done on the copy `s`, each stays within its
units, and at the end `P` holds for the copy. This is all that has to be known about the past: a new event is put at the end of the list, and what
is proved about it holds for every copy with `P`. `JobOk P j u`: the job `j` will end with a copy for which `P` holds, and at most `u` rounds are
left if a round pays a unit; an event in `back` counts one more, for turning the list around. `roundS_ok`: a round leaves at most `u - 1` if
`F ≤ E`, and never more than `u`. `JobOk.push`: a new event. `JobOk.take`: with nothing left the copy is ready. `JobOk.done`: a copy that is ready is
right, for every `E`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Slow

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open O7 (Blocks)
open RangeLIS.Corridor (Later)
open RangeLIS.Corridor.Later (within_defer work_cost)

variable {β : Type} {M R : ℕ}

def units (T M : ℕ) : Item → ℕ
  | .inner .. => T + M / T
  | .outer .. => 1

def need (T M : ℕ) (l : List Item) : ℕ := (l.map (units T M)).sum

theorem need_cons (T M : ℕ) (e : Item) (l : List Item) : need T M (e :: l) = units T M e + need T M l := List.sum_cons

theorem need_reverse (T M : ℕ) (l : List Item) : need T M l.reverse = need T M l := by unfold need; rw [List.map_reverse, List.sum_reverse]

theorem units_pos {T : ℕ} (ht : 1 ≤ T) (M : ℕ) (e : Item) : 1 ≤ units T M e := by
  cases e with
  | inner => exact ht.trans (Nat.le_add_right _ _)
  | outer => exact le_rfl

section
variable (O : Blocks β M R) (T N B k F : ℕ)

def Leads (P : β → Prop) : List Item → β → Prop
  | [], s => P s
  | e :: l, s => (applyS O N B k e s).cost ≤ units T M e * F ∧ Leads P l (applyS O N B k e s).val.1

def JobOk (P : β → Prop) (j : Job β) (u : ℕ) : Prop :=
  ∃ (g : Stage β) (r : ℕ), j.now.Within g (r * F) ∧ Leads O T N B k F P (g.rest ++ j.back.reverse) g.st ∧
    r + need T M g.rest + (need T M j.back + j.back.length) ≤ u

end

variable {O : Blocks β M R} {T N B k E F : ℕ} {P P' : β → Prop}

theorem Leads.mono (h : ∀ s, P s → P' s) : ∀ {l : List Item} {s : β}, Leads O T N B k F P l s → Leads O T N B k F P' l s
  | [], s, q => h s q
  | _ :: _, _, q => ⟨q.1, Leads.mono h q.2⟩

theorem Leads.snoc {e : Item} (h : ∀ s, P s → (applyS O N B k e s).cost ≤ units T M e * F ∧ P' (applyS O N B k e s).val.1) :
    ∀ {l : List Item} {s : β}, Leads O T N B k F P l s → Leads O T N B k F P' (l ++ [e]) s
  | [], s, q => h s q
  | _ :: _, _, q => ⟨q.1, Leads.snoc h q.2⟩

theorem JobOk.mono {j : Job β} {u u' : ℕ} (q : JobOk O T N B k F P j u) (h : ∀ s, P s → P' s) (hu : u ≤ u') : JobOk O T N B k F P' j u' := by
  obtain ⟨g, r, h1, h2, h3⟩ := q
  exact ⟨g, r, h1, h2.mono h, h3.trans hu⟩

/-- A new event is logged. -/
theorem JobOk.push {j : Job β} {u : ℕ} (q : JobOk O T N B k F P j u) {e : Item}
    (h : ∀ s, P s → (applyS O N B k e s).cost ≤ units T M e * F ∧ P' (applyS O N B k e s).val.1) :
    JobOk O T N B k F P' ⟨j.now, e :: j.back⟩ (u + (units T M e + 1)) := by
  obtain ⟨g, r, h1, h2, h3⟩ := q
  refine ⟨g, r, h1, ?_, ?_⟩
  · rw [List.reverse_cons, ← List.append_assoc]; exact h2.snoc h
  · simp only [need_cons, List.length_cons]; omega

theorem ready_iff {j : Job β} {st : β} : j.ready = some st ↔ j.now.take? = some ⟨st, []⟩ ∧ j.back = [] := by
  unfold Job.ready
  constructor
  · intro h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨‹_›, ‹_›⟩
    · exact absurd h (by simp)
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- A copy that is ready is right. -/
theorem JobOk.done {j : Job β} {u : ℕ} (q : JobOk O T N B k F P j u) {st : β} (h : j.ready = some st) : P st := by
  obtain ⟨g, r, h1, h2, -⟩ := q
  obtain ⟨h3, h4⟩ := ready_iff.1 h
  have e : g = ⟨st, []⟩ := by
    unfold Later.take? at h3
    split_ifs at h3
    exact h1.1.symm.trans (Option.some.inj h3)
  subst e
  rw [h4] at h2
  exact h2

/-- With nothing left, the new copy is ready. -/
theorem JobOk.take (ht : 1 ≤ T) {j : Job β} (q : JobOk O T N B k F P j 0) : ∃ st, j.ready = some st := by
  obtain ⟨⟨st, rest⟩, r, h1, h2, h3⟩ := q
  simp only at h2 h3
  have hr : r = 0 := by omega
  have hb : j.back = [] := List.eq_nil_of_length_eq_zero (by omega)
  obtain rfl : rest = [] := by
    cases rest with
    | nil => rfl
    | cons x l => rw [need_cons] at h3; have := units_pos ht M x; omega
  exact ⟨st, ready_iff.2 ⟨h1.take (by rw [hr, Nat.zero_mul]), hb⟩⟩

theorem turnS_ok : ∀ l acc : List Item, (turnS l acc).val = l.reverse ++ acc ∧ (turnS l acc).cost = l.length + 1
  | [], acc => ⟨rfl, rfl⟩
  | e :: l, acc => by
    obtain ⟨h1, h2⟩ := turnS_ok l (e :: acc)
    simp only [turnS, val_bind, cost_bind, cost_tick, h1, h2, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, true_and]
    omega

/-- After paying `E` steps for a piece of work of `r` units, `r - p` are left, if `E` is at least `p` units. -/
theorem pay {α : Type} {d : Later α} {g : α} {r p : ℕ} (hp : p * F ≤ E) (h : d.Within g (r * F)) : (Later.work E d).val.Within g ((r - p) * F) := by
  have := h.work E
  rw [Nat.sub_mul]
  exact ⟨this.1, this.2.trans (Nat.sub_le_sub_left hp _)⟩

/-- **One round.** `p` is 1 if a round pays a unit, and 0 otherwise. -/
theorem roundS_ok (ht : 1 ≤ T) (hF : 2 ≤ F) {p : ℕ} (p1 : p ≤ 1) (hp : p * F ≤ E) {j : Job β} {u : ℕ} (q : JobOk O T N B k F P j u) :
    JobOk O T N B k F P (roundS O N B k E j).val (u - p) ∧ (roundS O N B k E j).cost ≤ E + 2 := by
  constructor
  swap
  · simp only [roundS, cost_bind, cost_tick, cost_pure]
    exact (Nat.add_le_add_left (work_cost E _) 1).trans (by omega)
  obtain ⟨⟨st, rest⟩, r, h1, h2, h3⟩ := q
  simp only at h2 h3
  obtain ⟨now, back⟩ := j
  simp only at h1 h2 h3
  cases hn : now.take? with
  | none =>
    have hr : r ≠ 0 := by
      rintro rfl
      rw [h1.take (Nat.zero_mul _)] at hn
      exact absurd hn (by simp)
    simp only [roundS, hn, val_bind, val_pure]
    exact ⟨⟨st, rest⟩, r - p, pay hp h1, h2, by simp only; omega⟩
  | some g =>
    have hz : now.unpaid = 0 ∧ g = ⟨st, rest⟩ := by
      unfold Later.take? at hn
      split_ifs at hn with hz
      exact ⟨hz, (Option.some_inj.1 hn).symm.trans h1.1⟩
    obtain ⟨hz, rfl⟩ := hz
    cases rest with
    | cons e rest =>
      simp only [roundS, hn, val_bind, val_pure]
      rw [need_cons] at h3
      have pos := units_pos ht M e
      refine ⟨⟨(applyS O N B k e st).val.1, rest⟩, units T M e - p, pay hp (within_defer (itemS O N B k st e rest) ?_), h2.2, by simp only; omega⟩
      simp only [itemS, cost_bind, cost_pure]
      exact h2.1
    | nil =>
      cases back with
      | nil =>
        simp only [roundS, hn, val_bind, val_pure]
        have h0 : now.Within ⟨st, []⟩ (0 * F) := ⟨h1.1, by omega⟩
        exact ⟨⟨st, []⟩, 0 - p, pay hp h0, h2, by simp [need]⟩
      | cons e back =>
        simp only [roundS, hn, val_bind, val_pure]
        obtain ⟨t1, t2⟩ := turnS_ok (e :: back) []
        rw [List.append_nil] at t1
        have hv : (flipS st (e :: back)).val = ⟨st, (e :: back).reverse⟩ := by simp only [flipS, val_bind, val_pure, t1]
        have hw : (Later.defer (flipS st (e :: back))).Within ⟨st, (e :: back).reverse⟩ ((back.length + 1) * F) := by
          rw [← hv]
          refine within_defer _ ?_
          simp only [flipS, cost_bind, cost_pure, t2, List.length_cons]
          have : (back.length + 1) * 2 ≤ (back.length + 1) * F := Nat.mul_le_mul_left _ hF
          omega
        refine ⟨⟨st, (e :: back).reverse⟩, back.length + 1 - p, pay hp hw, by simpa using h2, ?_⟩
        simp only [need_reverse, List.length_cons, List.length_nil] at h3 ⊢
        simp only [need, List.map_nil, List.sum_nil] at h3 ⊢
        omega

theorem roundsS_ok (ht : 1 ≤ T) (hF : 2 ≤ F) {p : ℕ} (p1 : p ≤ 1) (hp : p * F ≤ E) : ∀ (m : ℕ) {j : Job β} {u : ℕ}, JobOk O T N B k F P j u →
    JobOk O T N B k F P (roundsS O N B k E m j).val (u - m * p) ∧ (roundsS O N B k E m j).cost ≤ m * (E + 3) + 1
  | 0, _, _, q => ⟨by rw [Nat.zero_mul]; exact q, by simp [roundsS]⟩
  | m + 1, j, u, q => by
    obtain ⟨h1, h2⟩ := roundS_ok ht hF p1 hp q
    obtain ⟨h3, h4⟩ := roundsS_ok ht hF p1 hp m h1
    simp only [roundsS, val_bind, cost_bind, cost_tick]
    refine ⟨by rw [Nat.sub_sub, Nat.add_comm p, ← Nat.add_one_mul] at h3; exact h3, ?_⟩
    rw [Nat.add_one_mul]
    omega

end DynLIS.CubeOuter.Slow
