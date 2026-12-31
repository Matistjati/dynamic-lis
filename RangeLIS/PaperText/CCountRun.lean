import RangeLIS.PaperText.CCountCalls
import RangeLIS.PaperText.CTime

/-! # Counts, 8: the whole run ("the text's sum"): local events, external events, builds -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {c : Par} {Q : ℕ}

/-- The sum of a count over a list of calls. -/
def total (g : Call → ℕ) (l : List Call) : ℕ := (l.map g).sum

/-- `1` for a local event. -/
def Call.isLoc : Call → ℕ
  | .loc _ _ => 1
  | .ext _ _ _ => 0

theorem total_append (g : Call → ℕ) (l l' : List Call) : total g (l ++ l') = total g l + total g l' := by simp [total]

/-- With at most `a` for a local event and at most `b` for an external one, a list of calls with `e` local events costs at most `a e + b · length`. -/
theorem total_le {g : Call → ℕ} {a b : ℝ} : ∀ l : List Call, (∀ q ∈ l, (g q : ℝ) ≤ a * q.isLoc + b) → (total g l : ℝ) ≤ a * total Call.isLoc l + b * l.length := by
  intro l; induction l with
  | nil => intro _; simp [total]
  | cons q l ih =>
    intro h
    have h1 := h q (by simp); have h2 := ih fun q' hq' => h q' (by simp [hq'])
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢; push_cast at h2 ⊢; linarith

theorem loop_locs (o : Ops Q) (χ : Fin Q → ℕ) (cop : ℕ → Hist) (up : Bool) : ∀ m k I tl, total Call.isLoc (c.loop o χ cop up m k I tl).2 = 0 := by
  intro m; induction m with
  | zero => intro k I tl; rfl
  | succ m ih =>
    intro k I tl
    rcases I with _ | ⟨a, b⟩
    · rfl
    · rw [Par.loop]; dsimp only
      split_ifs
      · simp only [total, List.map_cons, List.sum_cons, Call.isLoc, Nat.zero_add]; exact ih _ _ _
      · rfl
      · rfl

theorem event_locs (o : Ops Q) (χ : Fin Q → ℕ) (s : St) (h : ℕ) (v : Option ℤ) (up : Bool) :
    total Call.isLoc (c.event o χ s h v up).calls = total Call.isLoc s.calls + 1 := by
  unfold Par.event; dsimp only
  rw [total_append]
  have := loop_locs (c := c) o χ s.cop up (c.n' + 1) (c.blockOf h) (o.loc χ (c.newSet s.toSkel h v :: s.cop (c.blockOf h)) (cnt (s.tl (c.blockOf h - 1)))) s.tl
  simp only [total, List.map_cons, List.sum_cons, Call.isLoc] at this ⊢; omega

/-- "An assignment has at most two events": at most `2 i` local events in `i` assignments. -/
theorem run_locs (o : Ops Q) (χ : Fin Q → ℕ) (A : Arr) (adv : List ℕ → ℕ × ℤ) (i : ℕ) : total Call.isLoc (c.run o χ A adv i).1.calls ≤ 2 * i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    change total Call.isLoc (c.assign o χ (c.run o χ A adv i).1 (adv (c.run o χ A adv i).2)).calls ≤ _
    unfold Par.assign; split_ifs <;> simp only [event_locs] <;> omega

/-- **The builds of the run, counted exactly.** After `i` assignments let `e` be the number of the calls of `Local`, so of the events. The list of pairs
(copy, point set) got one pair for each event and one more for each build. So `b` below is the number of builds after the first `n'` ones, and
`b·⌊S/2⌋ ≤ e`: "an event builds a new copy after `⌊S/2⌋` local events". -/
theorem builds_exact (hS : 2 ≤ c.S) {A : Arr} (hA : Small c.n c.U A) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv c.n c.U adv) {t : ℕ} {χ : Fin Q → ℕ}
    (hχ : c.AllCov A adv t χ) : ∀ i ≤ t,
    let s := (c.run (textOps c.S c.M c.Y Q) χ A adv i).1
    ∃ b, s.pairs.length = c.n' + total Call.isLoc s.calls + b ∧ ages c s.toSkel + b * (c.S / 2) = total Call.isLoc s.calls ∧
      b * c.M ≤ 3 * total Call.isLoc s.calls * c.S := by
  have T := lem_true_history_text c hS hA hadv t Q χ hχ
  have main : ∀ i ≤ t, ∃ b, (c.run (textOps c.S c.M c.Y Q) χ A adv i).1.toSkel.pairs.length =
        c.n' + total Call.isLoc (c.run (textOps c.S c.M c.Y Q) χ A adv i).1.calls + b ∧
      ages c (c.run (textOps c.S c.M c.Y Q) χ A adv i).1.toSkel + b * (c.S / 2) = total Call.isLoc (c.run (textOps c.S c.M c.Y Q) χ A adv i).1.calls := by
    intro i
    induction i with
    | zero => intro _; exact ⟨0, by simp [Par.run, Par.init, Par.skInit, total], by simp [ages, Par.run, Par.init, Par.skInit, total]⟩
    | succ i ih =>
      intro hi
      obtain ⟨b, h2, h3⟩ := ih (by omega)
      obtain ⟨-, r2, -⟩ := T i (by omega)
      have hs : SkInv c (c.run (textOps c.S c.M c.Y Q) χ A adv i).1.toSkel := by rw [r2]; exact (true_inv hS hA hadv i).1
      change ∃ b, (c.assign (textOps c.S c.M c.Y Q) χ (c.run (textOps c.S c.M c.Y Q) χ A adv i).1 (adv (c.run (textOps c.S c.M c.Y Q) χ A adv i).2)).toSkel.pairs.length =
        c.n' + total Call.isLoc (c.assign (textOps c.S c.M c.Y Q) χ (c.run (textOps c.S c.M c.Y Q) χ A adv i).1 (adv (c.run (textOps c.S c.M c.Y Q) χ A adv i).2)).calls + b ∧
        ages c (c.assign (textOps c.S c.M c.Y Q) χ (c.run (textOps c.S c.M c.Y Q) χ A adv i).1 (adv (c.run (textOps c.S c.M c.Y Q) χ A adv i).2)).toSkel + b * (c.S / 2) =
        total Call.isLoc (c.assign (textOps c.S c.M c.Y Q) χ (c.run (textOps c.S c.M c.Y Q) χ A adv i).1 (adv (c.run (textOps c.S c.M c.Y Q) χ A adv i).2)).calls
      generalize (c.run (textOps c.S c.M c.Y Q) χ A adv i).1 = s at *
      obtain ⟨a1, a2, a3⟩ := hadv (c.run (textOps c.S c.M c.Y Q) χ A adv i).2
      generalize adv (c.run (textOps c.S c.M c.Y Q) χ A adv i).2 = a at *
      obtain ⟨l1, l2⟩ := legal_one (s := s.toSkel) a1 a2 a3
      obtain ⟨k1, k2, -, -⟩ := Par.blockOf_spec c (by omega) a1 a2
      have ne : ∀ {s : Skel}, SkInv c s → s.cop (c.blockOf a.1) ≠ [] := fun hs e => by
        have := (hs.cop _ k1 k2).1; rw [e] at this; simp at this
      have ev : ∀ (s : St) h v up, (c.event (textOps c.S c.M c.Y Q) χ s h v up).toSkel = c.skEvent s.toSkel h v := fun _ _ _ _ => rfl
      unfold Par.assign
      by_cases h : (s.A a.1).isSome
      · rw [ite_eq_left h, event_locs, event_locs, ev, ev]
        obtain ⟨b1, p1, p2⟩ := event_ages (v := none) (mem_Icc.2 ⟨k1, k2⟩) (ne hs)
        obtain ⟨b2, q1, q2⟩ := event_ages (v := some a.2) (mem_Icc.2 ⟨k1, k2⟩) (ne (skEvent_inv hS hs (l1 h).1).1)
        exact ⟨b + b1 + b2, by omega, by rw [add_mul, add_mul]; omega⟩
      · rw [ite_eq_right h, event_locs, ev]
        obtain ⟨b1, p1, p2⟩ := event_ages (v := some a.2) (mem_Icc.2 ⟨k1, k2⟩) (ne hs)
        exact ⟨b + b1, by omega, by rw [add_mul]; omega⟩
  intro i hi s
  obtain ⟨b, h1, h2⟩ := main i hi
  refine ⟨b, h1, h2, ?_⟩
  have h4 : c.S ≤ 3 * (c.S / 2) := by omega
  have h5 : b * (c.S / 2) ≤ total Call.isLoc s.calls := by rw [← h2]; exact Nat.le_add_left _ _
  calc b * c.M = b * c.S * c.S := by unfold Par.M; ring
    _ ≤ b * (3 * (c.S / 2)) * c.S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
    _ = 3 * (b * (c.S / 2)) * c.S := by ring
    _ ≤ 3 * total Call.isLoc s.calls * c.S := Nat.mul_le_mul_right _ (by omega)

/-- **The sum of the text**, `S + M/S` for the local events, `n'` for the external ones, `M/S` for the builds, for any run in which all point sets of the true
history are covered; `M = S²`, so `M/S = S`. After `i` assignments: the number of all probes, of all seams, and of the rows of all trees that were built
again; and, with `e ≤ 2i` events (the calls of `Local`), the number `b` of the builds, which have at most `b M ≤ 3 e S` points. `lg = ⌊log₂(Y+1)⌋+1`. -/
theorem run_counts (hS : 2 ≤ c.S) {A : Arr} (hA : Small c.n c.U A) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv c.n c.U adv) {t : ℕ} {χ : Fin Q → ℕ}
    (hχ : c.AllCov A adv t χ) {i : ℕ} (hi : i ≤ t) :
    let s := (c.run (textOps c.S c.M c.Y Q) χ A adv i).1
    let X : ℝ := 20000 * (Q + 1) * (c.S + c.n') * (lgY c.Y + (Nat.log 2 c.M + 1))
    (total (Call.probes c.S c.M c.Y χ) s.calls : ℝ) ≤ i * X ∧ (total (Call.seams c.S c.M c.Y χ) s.calls : ℝ) ≤ i * X ∧
    (total (Call.rows c.S c.M c.Y χ) s.calls : ℝ) ≤ i * X ∧
    let e := total Call.isLoc s.calls
    e ≤ 2 * i ∧ ∃ b, s.pairs.length = c.n' + e + b ∧ b * c.M ≤ 3 * e * c.S := by
  intro s X
  have hS1 : 1 ≤ c.S := by omega
  have hSM : c.S ≤ c.M := by unfold Par.M; rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hY : 1 ≤ c.Y := Nat.mul_pos (by omega) (Nat.succ_pos _)
  obtain ⟨-, r2, r3⟩ := lem_true_history_text c hS hA hadv t Q χ hχ i hi
  have s0 : (2 : ℝ) ≤ c.S := by exact_mod_cast hS
  have eM : (c.M : ℝ) = (c.S : ℝ) * c.S := by unfold Par.M; push_cast; ring
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ c.n' := Nat.cast_nonneg _
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have l1 : (1 : ℝ) ≤ lgY c.Y := by unfold lgY; push_cast; have : (0 : ℝ) ≤ (Nat.log 2 (c.Y + 1) : ℕ) := Nat.cast_nonneg _
                                    linarith
  have l2 : (1 : ℝ) ≤ Nat.log 2 c.M + 1 := by have : (0 : ℝ) ≤ (Nat.log 2 c.M : ℕ) := Nat.cast_nonneg _
                                              linarith
  set L : ℝ := ((lgY c.Y : ℕ) : ℝ)
  set m : ℝ := ((Nat.log 2 c.M : ℕ) : ℝ) + 1
  have sne : (c.S : ℝ) ≠ 0 := by linarith
  have d1 : (4 * c.M * Q / c.S : ℝ) = 4 * c.S * Q := by rw [eM]; field_simp
  have d2 : (8 * c.M * Q / c.S : ℝ) = 8 * c.S * Q := by rw [eM]; field_simp
  have d3 : (c.M / (400 * c.S) : ℝ) = c.S / 400 := by rw [eM]; field_simp
  have cl : (total Call.isLoc s.calls : ℝ) ≤ 2 * i := by exact_mod_cast run_locs (c := c) (textOps c.S c.M c.Y Q) χ A adv i
  have cn : (s.calls.length : ℝ) ≤ 2 * i * c.n' := by exact_mod_cast run_calls hS1 (textOps c.S c.M c.Y Q) χ A hadv i
  have sq : 0 ≤ (c.S : ℝ) * Q := by positivity
  have sum : ∀ {g : Call → ℕ} {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ 10000 * (Q + 1) * c.S * (L + m) → b ≤ 10000 * (Q + 1) * (L + m) →
      (∀ q ∈ s.calls, (g q : ℝ) ≤ a * q.isLoc + b) → (total g s.calls : ℝ) ≤ i * X := fun {g a b} ha hb ha' hb' h => by
    calc (total g s.calls : ℝ) ≤ a * total Call.isLoc s.calls + b * s.calls.length := total_le _ h
      _ ≤ (10000 * (Q + 1) * c.S * (L + m)) * (2 * i) + (10000 * (Q + 1) * (L + m)) * (2 * i * c.n') :=
          add_le_add (mul_le_mul ha' cl (Nat.cast_nonneg _) (ha.trans ha')) (mul_le_mul hb' cn (Nat.cast_nonneg _) (hb.trans hb'))
      _ = i * X := by simp only [X]; ring
  have loc0 : ∀ {g : Call → ℕ} {a b : ℝ}, 0 ≤ b → (∀ H f, (Call.loc H f).Good c.S c.M c.Y χ → (g (.loc H f) : ℝ) ≤ a) →
      (∀ H f f', (Call.ext H f f').Good c.S c.M c.Y χ → (g (.ext H f f') : ℝ) ≤ b) → ∀ q ∈ s.calls, (g q : ℝ) ≤ a * q.isLoc + b := fun hb h1 h2 q hq => by
    have := r3 q hq
    cases q with
    | loc H f => have := h1 H f this; simp only [Call.isLoc]; push_cast; linarith
    | ext H f f' => have := h2 H f f' this; simp only [Call.isLoc]; push_cast; linarith
  have p1 : 0 ≤ (c.S : ℝ) * L := by positivity
  have p2 : 0 ≤ (c.S : ℝ) * Q * L := by positivity
  have p3 : 0 ≤ (c.S : ℝ) * m := by positivity
  have p4 : 0 ≤ (c.S : ℝ) * Q * m := by positivity
  have p5 : 0 ≤ (Q : ℝ) * L := by positivity
  have p6 : 0 ≤ (Q : ℝ) * m := by positivity
  have u1 : (c.S : ℝ) ≤ c.S * L := le_mul_of_one_le_right (by linarith) l1
  have u2 : (c.S : ℝ) * Q ≤ c.S * Q * L := le_mul_of_one_le_right sq l1
  have u3 : 2 * L ≤ c.S * L := mul_le_mul_of_nonneg_right s0 (by linarith)
  have u4 : (c.S : ℝ) ≤ c.S * m := le_mul_of_one_le_right (by linarith) l2
  have u5 : (c.S : ℝ) * Q ≤ c.S * Q * m := le_mul_of_one_le_right sq l2
  have e1 : 10000 * (Q + 1) * c.S * (L + m) = 10000 * (c.S * Q * L) + 10000 * (c.S * Q * m) + 10000 * (c.S * L) + 10000 * (c.S * m) := by ring
  have e2 : 10000 * (Q + 1) * (L + m) = 10000 * (Q * L) + 10000 * (Q * m) + 10000 * L + 10000 * m := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine sum (a := (3204 * c.S + 2) * (L + 2) + (4 * c.M * Q / c.S + c.M / (400 * c.S) + 2) * (L + 7) + 4 * L) (b := 2 * L) (by positivity) (by positivity) ?_ ?_
      (loc0 (by positivity) (fun H f h => (loc_counts hS1 hSM hY h).1) fun H f f' h => by have := (Nat.cast_le (α := ℝ)).2 (ext_counts hS1 hSM hY h).1; push_cast at this; exact this)
    · rw [d1, d3, e1]
      have : (3204 * c.S + 2) * (L + 2) + (4 * c.S * Q + c.S / 400 + 2) * (L + 7) + 4 * L =
          (3204 + 1 / 400) * (c.S * L) + (6408 + 7 / 400) * c.S + 4 * (c.S * Q * L) + 28 * (c.S * Q) + 8 * L + 18 := by ring
      rw [this]; linarith
    · rw [e2]; linarith
  · refine sum (a := 6408 * c.S + 4 + 8 * c.M * Q / c.S) (b := 16 + 24 * (Q : ℝ) * m) (by positivity) (by positivity) ?_ ?_
      (loc0 (by positivity) (fun H f h => (loc_counts hS1 hSM hY h).2.1) fun H f f' h => by have := (Nat.cast_le (α := ℝ)).2 (ext_counts hS1 hSM hY h).2.1; push_cast at this; exact this)
    · rw [d2, e1]; linarith
    · rw [e2]; linarith
  · refine sum (a := 4 * c.S + 4 * Q * c.S * m + 4 * c.M * Q / c.S) (b := 0) (by positivity) le_rfl ?_ (by positivity)
      (loc0 le_rfl (fun H f h => (loc_counts hS1 hSM hY h).2.2) fun H f f' h => by rw [(ext_counts hS1 hSM hY h).2.2]; simp)
    rw [d1, e1]; linarith
  · obtain ⟨b, b1, -, b2⟩ := builds_exact hS hA hadv hχ i hi
    exact ⟨run_locs (c := c) (textOps c.S c.M c.Y Q) χ A adv i, b, b1, b2⟩

end RangeLIS.PaperText.Cube
