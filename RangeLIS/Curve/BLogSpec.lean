import RangeLIS.Curve.BSpec

/-!
# B1, chronological versions: the log of a term through its life

**Paper:** `sec:versions`.

`price₂`: the prices of `at_`, `top`, `seg`, `between`.  **`Track`**: the log of a term has one version for the birth and one for every event on its span; the version as of the date `s` has the number `evs ev s₀ s` of the events since the birth.
`Track.start`, `Track.keep`, `Track.push`: this stays true along the dates.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {α : Type} {n : ℕ} {L : Log α} {date : ℕ → ℕ} {ver : ℕ → α}

namespace Log

/-- `k` versions in a row. -/
theorem seg_spec {κ : ℕ} (h : ∀ i ≤ L.size, (L.get i).val = some (date i, ver i) ∧ (L.get i).cost ≤ κ) : ∀ k i, i + k ≤ L.size + 1 →
    (L.seg k i).val = (List.range' i k).map ver ∧ (L.seg k i).cost ≤ k * (κ + 1) + 1
  | 0, i, _ => by simp [seg]
  | k + 1, i, hi => by
    obtain ⟨a1, a2⟩ := h i (by omega)
    obtain ⟨b1, b2⟩ := seg_spec h k (i + 1) (by omega)
    simp only [seg, val_bind, cost_bind, cost_tick, a1, b1, List.range'_succ, List.map_cons, val_pure, cost_pure]
    refine ⟨trivial, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Only the versions `0 … size` matter. -/
theorem Is.congr {date' : ℕ → ℕ} {ver' : ℕ → α} (h : L.Is n date ver) (hm : StrictMono date') (hd : ∀ i ≤ L.size, date' i = date i) (hv : ∀ i ≤ L.size, ver' i = ver i) : L.Is n date' ver' :=
  let ⟨F, h1, h2⟩ := h.tab
  ⟨h.few, hm, F, h1, fun i hi => by rw [h2 i hi, hd i hi, hv i hi]⟩

/-- **All prices of a log.** -/
def price₂ : {P : Price // ∀ (α : Type) (n : ℕ), (∀ (s₀ : ℕ) (x : α) (date : ℕ → ℕ) (ver : ℕ → α), StrictMono date → date 0 = s₀ → ver 0 = x →
      (start n s₀ x).val.Is n date ver ∧ (start n s₀ x).val.size = 0 ∧ (start n s₀ x).cost ≤ P.unit n 0) ∧
    ∀ (L : Log α) (date : ℕ → ℕ) (ver : ℕ → α), L.Is n date ver →
      (∀ s x, L.size < n → date (L.size + 1) = s → ver (L.size + 1) = x → (L.push s x).val.Is n date ver ∧ (L.push s x).val.size = L.size + 1 ∧ (L.push s x).cost ≤ P.unit n 0) ∧
      (∀ i ≤ L.size, (L.get i).val = some (date i, ver i) ∧ (L.get i).cost ≤ P.unit n 0) ∧ (L.top.val = some (ver L.size) ∧ L.top.cost ≤ P.unit n 0) ∧
      (∀ s, date 0 ≤ s → ((L.find s).val ≤ L.size ∧ (L.find s).val = Nat.findGreatest (fun i => date i ≤ s) L.size) ∧ (L.find s).cost ≤ P.unit n 0 ∧
        (L.at_ s).val = some (ver (L.find s).val) ∧ (L.at_ s).cost ≤ P.unit n 0) ∧
      ∀ u s, date 0 ≤ u → u ≤ s → let i := (L.find u).val; let j := (L.find s).val
        (L.between u s).val = (List.range' (i + 1) (j - i)).map ver ∧ (L.between u s).cost ≤ P.unit n 0 * (j - i + 1)} := by
  obtain ⟨P, hP⟩ := price
  obtain ⟨Q, hQ⟩ : Cheap fun n κ => 3 * P.unit n κ + 2 := by cheap
  refine ⟨Q, fun α n => ?_⟩
  have le := hQ n 0
  beta_reduce at le
  obtain ⟨h1, h2⟩ := hP α n
  refine ⟨fun s₀ x date ver a b c => let ⟨p, q, r⟩ := h1 s₀ x date ver a b c; ⟨p, q, r.trans (by omega)⟩, fun L date ver H => ?_⟩
  obtain ⟨g1, g2, g3⟩ := h2 L date ver H
  refine ⟨fun s x a b c => let ⟨p, q, r⟩ := g1 s x a b c; ⟨p, q, r.trans (by omega)⟩, fun i hi => ⟨(g2 i hi).1, (g2 i hi).2.trans (by omega)⟩, ?_, fun s hs => ?_, fun u s hu hs => ?_⟩
  · obtain ⟨a, b⟩ := g2 L.size le_rfl
    simp only [top, val_bind, val_pure, cost_bind, cost_pure, a]
    exact ⟨rfl, by omega⟩
  · obtain ⟨⟨a1, -, a3⟩, a4⟩ := g3 s hs
    obtain ⟨b1, b2⟩ := g2 _ a1
    refine ⟨⟨a1, a3⟩, by omega, ?_, ?_⟩
    · simp only [at_, val_bind, val_pure, b1]; rfl
    · simp only [at_, cost_bind, cost_pure]; omega
  · obtain ⟨⟨a1, -, -⟩, a4⟩ := g3 u hu
    obtain ⟨⟨b1, -, -⟩, b4⟩ := g3 s (hu.trans hs)
    intro i j
    have c := seg_spec g2 (j - i) (i + 1) (by omega)
    obtain ⟨c1, c2⟩ := c
    have e : (3 * P.unit n 0 + 2) * (j - i + 1) ≤ Q.unit n 0 * (j - i + 1) := Nat.mul_le_mul_right _ le
    have e' : (3 * P.unit n 0 + 2) * (j - i + 1) = (j - i) * (P.unit n 0 + 1) + (2 * (P.unit n 0 * (j - i)) + (j - i) + 3 * P.unit n 0 + 2) := by ring
    refine ⟨by simp only [between, val_bind]; exact c1, ?_⟩
    have e2 : (L.between u s).cost = (L.find u).cost + ((L.find s).cost + (L.seg (j - i) (i + 1)).cost) := by simp only [between, cost_bind]; rfl
    rw [e2]
    omega

end Log

/-! ### Counting events -/

theorem evs_self (ev : ℕ → ℕ) (u : ℕ) : evs ev u u = 0 := by simp [evs]

theorem evs_succ (ev : ℕ → ℕ) {u t : ℕ} (h : u ≤ t) : evs ev u (t + 1) = evs ev u t + ev t := Finset.sum_Ico_succ_top h _

theorem evs_add (ev : ℕ → ℕ) {u v w : ℕ} (h : u ≤ v) (h' : v ≤ w) : evs ev u v + evs ev v w = evs ev u w := Finset.sum_Ico_consecutive _ h h'

theorem evs_mono (ev : ℕ → ℕ) {u v w : ℕ} (h : u ≤ v) (h' : v ≤ w) : evs ev u v ≤ evs ev u w := by rw [← evs_add ev h h']; exact Nat.le_add_right _ _

theorem evs_le {ev ev' : ℕ → ℕ} (h : ∀ s, ev s ≤ ev' s) (u t : ℕ) : evs ev u t ≤ evs ev' u t := Finset.sum_le_sum fun s _ => h s

theorem evT_le (t : BelowHalf.Term) (act : ℕ → Act) (s : ℕ) : evT t act s ≤ evAll act s := by
  unfold evT evAll; cases act s with
  | none => simp
  | some a => simp only [Option.isSome_some, if_true]; split_ifs <;> omega

theorem evT_one (t : BelowHalf.Term) (act : ℕ → Act) (s : ℕ) : evT t act s ≤ 1 := by
  unfold evT; cases act s with
  | none => simp
  | some a => simp only; split_ifs <;> omega

/-! ### The log of a term -/

/-- **One version for the birth at `s₀` and one for every event until `now`**: number `i` has come by the date `s` exactly if there were `i` events. -/
structure Track (n : ℕ) (L : Log α) (ev : ℕ → ℕ) (s₀ now : ℕ) (date : ℕ → ℕ) (ver : ℕ → α) : Prop where
  is : L.Is n date ver
  zero : date 0 = s₀
  when : ∀ i ≤ L.size, ∀ s, s₀ ≤ s → s ≤ now → (date i ≤ s ↔ i ≤ evs ev s₀ s)
  past : ∀ i ≤ L.size, date i ≤ now
  size : L.size = evs ev s₀ now

variable {ev : ℕ → ℕ} {s₀ now : ℕ}

theorem Track.le (h : Track n L ev s₀ now date ver) : s₀ ≤ now := h.zero ▸ h.past 0 (Nat.zero_le _)

/-- The version as of a date. -/
theorem Track.find (h : Track n L ev s₀ now date ver) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ now) : Nat.findGreatest (fun i => date i ≤ s) L.size = evs ev s₀ s := by
  have le : evs ev s₀ s ≤ L.size := h.size ▸ evs_mono ev h1 h2
  exact Nat.findGreatest_eq_iff.2 ⟨le, fun _ => (h.when _ le s h1 h2).2 le_rfl, fun i h3 h4 h5 => absurd ((h.when i h4 s h1 h2).1 h5) (not_le.2 h3)⟩

/-- Between the date of the version and the date asked for nothing happens. -/
theorem Track.quiet (h : Track n L ev s₀ now date ver) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ now) : s₀ ≤ date (evs ev s₀ s) ∧ date (evs ev s₀ s) ≤ s ∧ evs ev (date (evs ev s₀ s)) s = 0 ∧
    evs ev s₀ (date (evs ev s₀ s)) = evs ev s₀ s := by
  have le : evs ev s₀ s ≤ L.size := h.size ▸ evs_mono ev h1 h2
  have a : date (evs ev s₀ s) ≤ s := (h.when _ le s h1 h2).2 le_rfl
  have b : s₀ ≤ date (evs ev s₀ s) := h.zero ▸ h.is.mono.monotone (Nat.zero_le _)
  have c := (h.when _ le _ b (a.trans h2)).1 le_rfl
  have d := evs_add ev b a
  exact ⟨b, a, by omega, by omega⟩

/-- A date of an event is the date of a version. -/
theorem Track.date_eq (h : Track n L ev s₀ now date ver) {i : ℕ} (hi : i ≤ L.size) : evs ev s₀ (date i) = i := by
  have b : s₀ ≤ date i := h.zero ▸ h.is.mono.monotone (Nat.zero_le _)
  have c := (h.when i hi _ b (h.past i hi)).1 le_rfl
  refine le_antisymm (not_lt.1 fun g => ?_) c
  have k : evs ev s₀ (date i) ≤ L.size := h.size ▸ evs_mono ev b (h.past i hi)
  have := (h.when (i + 1) (by omega) _ b (h.past i hi)).2 g
  exact absurd (h.is.mono (Nat.lt_succ_self i)) (not_lt.2 this)

theorem Track.start (h : L.Is n date ver) (h0 : date 0 = s₀) (hs : L.size = 0) : Track n L ev s₀ s₀ date ver :=
  ⟨h, h0, fun i hi s h1 h2 => by obtain rfl : i = 0 := by omega
                                 simp [h0, h1], fun i hi => by obtain rfl : i = 0 := by omega
                                                               exact h0.le, by rw [hs, evs_self]⟩

/-- A date without an event. -/
theorem Track.keep (h : Track n L ev s₀ now date ver) (h0 : ev now = 0) : Track n L ev s₀ (now + 1) date ver := by
  have e : evs ev s₀ (now + 1) = evs ev s₀ now := by rw [evs_succ ev h.le, h0, Nat.add_zero]
  refine ⟨h.is, h.zero, fun i hi s h1 h2 => ?_, fun i hi => (h.past i hi).trans (Nat.le_succ _), h.size.trans e.symm⟩
  rcases h2.lt_or_eq with h3 | rfl
  · exact h.when i hi s h1 (by omega)
  · rw [e]; exact ⟨fun _ => h.size ▸ hi, fun _ => (h.past i hi).trans (Nat.le_succ _)⟩

/-- The versions with one more at the date `s`. -/
def nextDate (L : Log α) (date : ℕ → ℕ) (s : ℕ) (i : ℕ) : ℕ := if i ≤ L.size then date i else s + (i - (L.size + 1))

theorem next_mono (h : Track n L ev s₀ now date ver) : StrictMono (nextDate L date (now + 1)) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  unfold nextDate
  split_ifs with a b b
  · exact h.is.mono (Nat.lt_succ_self i)
  · have := h.past i a; omega
  · omega
  · omega

/-- **An event**: the log with one more version. -/
theorem Track.push {L' : Log α} {x : α} (h : Track n L ev s₀ now date ver) (h1 : ev now = 1) (hs : L'.size = L.size + 1)
    (h' : L'.Is n (nextDate L date (now + 1)) fun i => if i ≤ L.size then ver i else x) : Track n L' ev s₀ (now + 1) (nextDate L date (now + 1)) fun i => if i ≤ L.size then ver i else x := by
  have e : evs ev s₀ (now + 1) = L.size + 1 := by rw [evs_succ ev h.le, h1, h.size]
  have old : ∀ i ≤ L.size, nextDate L date (now + 1) i = date i := fun i hi => if_pos hi
  have new : nextDate L date (now + 1) (L.size + 1) = now + 1 := by unfold nextDate; rw [if_neg (by omega)]; omega
  refine ⟨h', by rw [old 0 (Nat.zero_le _)]; exact h.zero, fun i hi s h2 h3 => ?_, fun i hi => ?_, hs.trans e.symm⟩
  · rw [hs] at hi
    rcases h3.lt_or_eq with h4 | rfl
    · rcases hi.lt_or_eq with h5 | rfl
      · rw [old i (by omega)]; exact h.when i (by omega) s h2 (by omega)
      · rw [new]; exact ⟨fun g => by omega, fun g => by have := evs_mono ev h2 (show s ≤ now by omega); rw [← h.size] at this; omega⟩
    · rw [e]
      refine ⟨fun _ => hi, fun _ => ?_⟩
      rcases hi.lt_or_eq with h5 | rfl
      · rw [old i (by omega)]; exact (h.past i (by omega)).trans (Nat.le_succ _)
      · exact new.le
  · rw [hs] at hi
    rcases hi.lt_or_eq with h5 | rfl
    · rw [old i (by omega)]; exact (h.past i (by omega)).trans (Nat.le_succ _)
    · exact new.le

end RangeLIS.Curve.Little
