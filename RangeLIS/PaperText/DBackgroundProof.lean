import RangeLIS.PaperText.DBackground

/-!
# `lem:background`: the proof

The invariant is the one of the text: `R = M+1` at the order, an external event does not increase `R`, each local event
reduces it by `X` or to `0`, and `q·X ≥ M+1`.
-/

namespace RangeLIS.PaperText.Background

variable {b S M : ℕ} {G : ℕ}

/-! ### The claims of the text before the lemma -/

/-- Every piece of the queue has a unit left, and at most `G` steps for each unit; and the logged local events are
those that the new copy has not done. -/
structure Good (G : ℕ) (B : Block) : Prop where
  pos : ∀ x ∈ B.queue, 1 ≤ x.units
  cost : ∀ x ∈ B.queue, x.steps ≤ G * x.units
  log : B.fresh + B.queue.countP (fun x => x.kind = Kind.loc) = B.count

theorem Good.queue_nil {B : Block} (h : Good G B) (h0 : units B = 0) : B.queue = [] := by
  rcases e : B.queue with _ | ⟨x, l⟩
  · rfl
  · have := h.pos x (by rw [e]; exact List.mem_cons_self ..)
    unfold units at h0
    rw [e, List.map_cons, List.sum_cons] at h0
    omega

/-- "So a round reduces `R` by at least `1` unless `R = 0`." -/
theorem round_units (hb : G ≤ b) {B : Block} (h : Good G B) :
    Good G (round b B) ∧ units (round b B) ≤ units B - 1 ∧ (round b B).count = B.count ∧
      (round b B).present = B.present := by
  obtain ⟨q, c, pr, fr⟩ := B
  obtain ⟨h1, h2, h3⟩ := h
  rcases q with _ | ⟨x, l⟩
  · exact ⟨⟨h1, h2, h3⟩, by simp [round, units], rfl, rfl⟩
  · have x1 := h1 x (List.mem_cons_self ..)
    have x2 := h2 x (List.mem_cons_self ..)
    simp only [List.countP_cons] at h3
    by_cases hs : x.steps ≤ b
    · rw [show round b ⟨x :: l, c, pr, fr⟩ = ⟨l, c, pr, fr + if x.kind = Kind.loc then 1 else 0⟩ from
        ite_eq_left hs]
      refine ⟨⟨fun y hy => h1 y (List.mem_cons_of_mem _ hy), fun y hy => h2 y (List.mem_cons_of_mem _ hy), ?_⟩,
        ?_, rfl, rfl⟩
      · simp only
        by_cases hk : x.kind = Kind.loc
        · simp only [hk, ↓reduceIte, decide_true] at h3 ⊢; omega
        · simp only [hk, ↓reduceIte, decide_false, Bool.false_eq_true] at h3 ⊢; omega
      · simp only [units, List.map_cons, List.sum_cons]; omega
    · rw [show round b ⟨x :: l, c, pr, fr⟩ = ⟨⟨x.kind, x.steps - b, x.units - 1⟩ :: l, c, pr, fr⟩ from
        ite_eq_right hs]
      have x3 : 2 ≤ x.units := by
        by_contra hc
        have : x.units = 1 := by omega
        rw [this] at x2; omega
      have x4 : G * x.units = G * (x.units - 1) + G := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' x1
        rw [hk, Nat.add_sub_cancel]; ring
      refine ⟨⟨?_, ?_, ?_⟩, ?_, rfl, rfl⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp only; omega
        · exact h1 y (List.mem_cons_of_mem _ hy)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp only; omega
        · exact h2 y (List.mem_cons_of_mem _ hy)
      · simp only [List.countP_cons]; exact h3
      · simp only [units, List.map_cons, List.sum_cons]; omega

theorem rounds_units (hb : G ≤ b) (k : ℕ) : ∀ {B : Block}, Good G B →
    Good G ((round b)^[k] B) ∧ units ((round b)^[k] B) ≤ units B - k ∧ ((round b)^[k] B).count = B.count ∧
      ((round b)^[k] B).present = B.present := by
  induction k with
  | zero => intro B h; exact ⟨h, by simp, rfl, rfl⟩
  | succ k ih =>
    intro B h
    obtain ⟨a1, a2, a3, a4⟩ := round_units hb h
    obtain ⟨b1, b2, b3, b4⟩ := ih a1
    rw [Function.iterate_succ_apply]
    exact ⟨b1, by omega, b3.trans a3, b4.trans a4⟩

/-- "An external event adds `1` to `R` and pays for one round, so `R` is not larger than before: external events never
delay the job." -/
theorem external_units (hb : G ≤ b) {B : Block} (h : Good G B) {w : ℕ} (hw : w ≤ G) :
    Good G (paid b S M B (.ext w)) ∧ units (paid b S M B (.ext w)) ≤ units B ∧
      (paid b S M B (.ext w)).count = B.count ∧ (paid b S M B (.ext w)).present = B.present := by
  have g : Good G { B with queue := B.queue ++ [⟨Kind.ext, w, 1⟩] } := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.pos x hx
      · rw [List.mem_singleton.mp hx]
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.cost x hx
      · rw [List.mem_singleton.mp hx]; simpa using hw
    · simpa [List.countP_append] using h.log
  obtain ⟨a1, a2, a3, a4⟩ := round_units hb g
  refine ⟨a1, a2.trans ?_, a3, a4⟩
  simp [units]

/-- "A local event adds `V` to `R` and pays for `V+X` rounds.  So `R` falls by `X`, or becomes `0`." -/
theorem local_units (hb : G ≤ b) (hS : 2 ≤ S) {B : Block} (h : Good G B) {w w' : ℕ} (hw : w ≤ G * VV S M) :
    Good G (paid b S M B (.loc w w')) ∧ units (paid b S M B (.loc w w')) ≤ units B - XX S M ∧
      (paid b S M B (.loc w w')).count = B.count + 1 ∧ (paid b S M B (.loc w w')).present = B.present + 1 := by
  have g : Good G ⟨B.queue ++ [⟨Kind.loc, w, VV S M⟩], B.count + 1, B.present + 1, B.fresh⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.pos x hx
      · rw [List.mem_singleton.mp hx]; exact le_trans (by omega : 1 ≤ S) (Nat.le_add_right _ _)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.cost x hx
      · rw [List.mem_singleton.mp hx]; exact hw
    · have := h.log
      simp only [List.countP_append, List.countP_singleton, decide_true, ↓reduceIte]
      omega
  obtain ⟨a1, a2, a3, a4⟩ := rounds_units hb (VV S M + XX S M) g
  refine ⟨a1, a2.trans ?_, a3, a4⟩
  simp only [units, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- "Since `qX ≥ M+1`". -/
theorem q_mul_X (hS : 2 ≤ S) : M + 1 < qq S * XX S M := by
  have hq : 0 < qq S := by unfold qq; omega
  exact Nat.lt_mul_div_succ (M + 1) hq

/-- "At the order `R = M+1`.  External events do not increase `R`, and each of the `q` local events reduces it by `X`
or to `0`."  And the copy that answers has seen `q` local events before the order, or none if it is the first. -/
structure Inv (S M G : ℕ) (B : Block) : Prop extends Good G B where
  left : units B = 0 ∨ units B + B.count * XX S M ≤ M + 1
  young : B.count < qq S
  age : B.present ≤ qq S + B.count

theorem inv_order (hS : 2 ≤ S) {w' pr : ℕ} (hw : w' ≤ G * (M + 1)) (hp : pr ≤ qq S) : Inv S M G (order M w' pr) := by
  refine ⟨⟨?_, ?_, ?_⟩, Or.inr ?_, ?_, ?_⟩
  · intro x hx; rw [List.mem_singleton.mp hx]; simp only; omega
  · intro x hx; rw [List.mem_singleton.mp hx]; exact hw
  · simp [order]
  · simp [order, units]
  · simp only [order, qq]; omega
  · simpa [order] using hp

theorem Inv.units_le {B : Block} (h : Inv S M G B) : units B ≤ M + 1 := by
  rcases h.left with e | e
  · omega
  · exact (Nat.le_add_right _ _).trans e

/-- One local event, before the test. -/
theorem inv_local (hb : G ≤ b) (hS : 2 ≤ S) {B : Block} (h : Inv S M G B) {w w' : ℕ} (hw : w ≤ G * VV S M) :
    let B' := paid b S M B (.loc w w')
    Good G B' ∧ (units B' = 0 ∨ units B' + B'.count * XX S M ≤ M + 1) ∧ B'.count = B.count + 1 ∧
      B'.present ≤ qq S + B'.count ∧ (B'.count = qq S → B'.queue = [] ∧ B'.fresh = qq S) := by
  obtain ⟨a1, a2, a3, a4⟩ := local_units (w' := w') hb hS h.toGood hw
  have hl : units (paid b S M B (.loc w w')) = 0 ∨
      units (paid b S M B (.loc w w')) + (paid b S M B (.loc w w')).count * XX S M ≤ M + 1 := by
    rw [a3]
    have e : (B.count + 1) * XX S M = B.count * XX S M + XX S M := by ring
    rcases h.left with h' | h'
    · left; omega
    · by_cases h'' : units B ≤ XX S M
      · left; omega
      · right; omega
  refine ⟨a1, hl, a3, by rw [a4, a3]; have := h.age; omega, fun hq => ?_⟩
  have h0 : units (paid b S M B (.loc w w')) = 0 := by
    rcases hl with h' | h'
    · exact h'
    · rw [hq] at h'
      have := q_mul_X (M := M) hS; omega
  have hn := a1.queue_nil h0
  refine ⟨hn, ?_⟩
  have := a1.log
  rw [hn] at this
  simp only [List.countP_nil] at this
  omega

theorem inv_event (hb : G ≤ b) (hS : 2 ≤ S) {B : Block} (h : Inv S M G B) {e : Event} (he : Allowed S M G e) :
    Inv S M G (event b S M B e) := by
  cases e with
  | ext w =>
    obtain ⟨a1, a2, a3, a4⟩ := external_units (S := S) (M := M) hb h.toGood he
    refine ⟨a1, ?_, by rw [event, a3]; exact h.young, by rw [event, a4, a3]; exact h.age⟩
    change units (paid b S M B (.ext w)) = 0 ∨ units (paid b S M B (.ext w)) + _ ≤ _
    rw [show (event b S M B (.ext w)).count = B.count from a3]
    rcases h.left with h' | h' <;> omega
  | loc w w' =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := inv_local (w' := w') hb hS h he.1
    unfold event
    simp only
    split_ifs with hq
    · exact inv_order hS he.2 (a5 hq).2.le
    · exact ⟨a1, a2, by have := h.young; omega, a4⟩

/-- **lem:background.**  "Let the budget of a round be at least `G`.  When a new copy takes over, its job is
finished: it has done all logged events.  No copy ever sees more than `S` local events.  After every event a job
has at most `M+1` units left."
Difference: none.  Said for every list `l` of events and the event `e` that follows; `paid` is the block before the
test, where the old copy has seen its last event and the new one takes over. -/
theorem lem_background (hb : G ≤ b) (hS : 2 ≤ S) (w₀ : ℕ) (hw₀ : w₀ ≤ G * (M + 1)) (l : List Event)
    (hl : ∀ e ∈ l, Allowed S M G e) :
    (∀ w w', Allowed S M G (.loc w w') →
      (paid b S M (after b S M w₀ l) (.loc w w')).count = qq S →
        (paid b S M (after b S M w₀ l) (.loc w w')).queue = [] ∧
        (paid b S M (after b S M w₀ l) (.loc w w')).fresh = qq S) ∧
    (∀ e, Allowed S M G e → (paid b S M (after b S M w₀ l) e).present ≤ S) ∧
    (after b S M w₀ l).present ≤ S ∧ (after b S M w₀ l).fresh ≤ S ∧
    units (after b S M w₀ l) ≤ M + 1 := by
  have h : Inv S M G (after b S M w₀ l) := by
    unfold after
    have key : ∀ (l : List Event) (B : Block), (∀ e ∈ l, Allowed S M G e) → Inv S M G B →
        Inv S M G (l.foldl (event b S M) B) := by
      intro l
      induction l with
      | nil => intro B _ h; exact h
      | cons e l ih =>
        intro B hl h
        exact ih _ (fun e' h' => hl e' (List.mem_cons_of_mem _ h')) (inv_event hb hS h (hl e (List.mem_cons_self ..)))
    exact key l _ hl (inv_order hS hw₀ (Nat.zero_le _))
  have hq : 2 * qq S ≤ S := by unfold qq; omega
  have h1 := h.young; have h2 := h.age; have h3 := h.log
  refine ⟨fun w w' ha hc => (inv_local (w' := w') hb hS h ha.1).2.2.2.2 hc, fun e he => ?_, by omega, by omega,
    h.units_le⟩
  cases e with
  | ext w => rw [(external_units (S := S) (M := M) hb h.toGood he).2.2.2]; omega
  | loc w w' =>
    obtain ⟨_, _, a3, a4, _⟩ := inv_local (w' := w') hb hS h he.1
    omega

/-- The hypotheses are possible, and the branch of the take over is reached: `S = 2`, `M = 2`, `G = b = 1`. -/
example : (after 1 2 2 3 [.loc 3 3, .ext 1, .loc 3 3]).present = 1 ∧
    units (after 1 2 2 3 [.loc 3 3]) = 3 := by decide

end RangeLIS.PaperText.Background
