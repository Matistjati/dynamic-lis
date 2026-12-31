import RangeLIS.PaperText.FTransfer

/-!
# The turned grid (a section of an earlier version of the text, "Turning")

"The *turned* grid has the point `(X+1-c₁, n+1-c₂)` for each point `c`.  A vertex `u` becomes `ū = (X-u₁, n-u₂)`, and
`ch(u,v)` is the turned score from `v̄` to `ū`" (`ch_turn`).  Events and conditions are turned, too.
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P : Finset Pt} {X n : ℤ}

theorem turnPt_turnPt (c : Pt) : turnPt X n (turnPt X n c) = c := by
  unfold turnPt; ext <;> simp

theorem turnPt_inj : Function.Injective (turnPt X n) := fun c d h => by
  rw [← turnPt_turnPt (X := X) (n := n) c, h, turnPt_turnPt]

theorem turn_slt {c d : Pt} : turnPt X n c ≺ turnPt X n d ↔ d ≺ c := by
  unfold Slt turnPt; simp only; omega

theorem turn_between {u v c : Pt} : turnV X n v ≺ turnPt X n c ∧ turnPt X n c ≤ turnV X n u ↔ u ≺ c ∧ c ≤ v := by
  simp only [Slt, turnPt, turnV, Prod.le_def]; omega

theorem mem_turn {c : Pt} : turnPt X n c ∈ turn X n P ↔ c ∈ P := by
  unfold turn; rw [mem_image]
  exact ⟨fun ⟨d, hd, e⟩ => turnPt_inj e ▸ hd, fun h => ⟨c, h, rfl⟩⟩

theorem turn_turn (P : Finset Pt) : turn X n (turn X n P) = P := by
  unfold turn; rw [image_image]
  have : (turnPt X n) ∘ (turnPt X n) = id := funext fun c => turnPt_turnPt c
  rw [this, image_id]

theorem turn_one (h : OneEach P) : OneEach (turn X n P) := by
  intro c hc d hd e
  unfold turn at hc hd
  rw [mem_image] at hc hd
  obtain ⟨c', hc', rfl⟩ := hc
  obtain ⟨d', hd', rfl⟩ := hd
  rw [h c' hc' d' hd' (by unfold turnPt at e; simp only at e; omega)]

theorem turn_one_iff : OneEach (turn X n P) ↔ OneEach P :=
  ⟨fun h => by have := turn_one (X := X) (n := n) h; rwa [turn_turn] at this, turn_one⟩

/-- "`ch(u,v)` is the turned score from `v̄` to `ū`." -/
theorem ch_turn (P : Finset Pt) (u v : Pt) : ch (turn X n P) (turnV X n v) (turnV X n u) = ch P u v := by
  have key : ∀ (P : Finset Pt) (u v : Pt), ch P u v ≤ ch (turn X n P) (turnV X n v) (turnV X n u) := by
    intro P u v
    obtain ⟨C, hC, hc, e⟩ := exists_len (btw P u v)
    unfold ch; rw [← e, ← card_image_of_injective C (turnPt_inj (X := X) (n := n))]
    refine le_len (fun d hd => ?_) ?_
    · obtain ⟨c, hc', rfl⟩ := mem_image.1 hd
      have := mem_btw.1 (hC hc')
      exact mem_btw.2 ⟨mem_turn.2 this.1, turn_between.2 this.2⟩
    · intro c hc1 d hd1 hne
      obtain ⟨c, hc', rfl⟩ := mem_image.1 hc1
      obtain ⟨d, hd', rfl⟩ := mem_image.1 hd1
      rw [turn_slt, turn_slt]
      exact (hc c hc' d hd' (fun h => hne (by rw [h]))).symm
  refine le_antisymm ?_ (key P u v)
  have := key (turn X n P) (turnV X n v) (turnV X n u)
  rw [turn_turn] at this
  have e : ∀ w : Pt, turnV X n (turnV X n w) = w := fun w => by unfold turnV; ext <;> simp
  rwa [e, e] at this

/-- The event in the turned grid. -/
def Ev.turn (X n : ℤ) (e : Ev) : Ev := ⟨turnPt X n e.c, e.ins⟩

theorem turn_app (e : Ev) (P : Finset Pt) : Below.turn X n (e.app P) = (e.turn X n).app (Below.turn X n P) := by
  unfold Ev.app Ev.turn Below.turn
  split_ifs
  · exact image_insert _ _ _
  · exact image_erase turnPt_inj _ _

theorem turn_ok {e : Ev} (h : e.Ok P) : (e.turn X n).Ok (Below.turn X n P) := by
  unfold Ev.Ok at *
  unfold Ev.turn
  simp only
  split_ifs at h ⊢
  · refine ⟨fun h1 => h.1 (mem_turn.1 h1), ?_⟩
    have := turn_one (X := X) (n := n) h.2
    unfold Below.turn at *
    rwa [image_insert] at this
  · exact mem_turn.2 h

theorem turn_run : ∀ (es : List Ev) (P : Finset Pt),
    Below.turn X n (runEv P es) = runEv (Below.turn X n P) (es.map (Ev.turn X n))
  | [], _ => rfl
  | e :: es, P => by
    have := turn_run es (e.app P)
    rw [turn_app] at this
    exact this

theorem turn_okRun : ∀ {es : List Ev} {P : Finset Pt}, OkRun P es →
    OkRun (Below.turn X n P) (es.map (Ev.turn X n))
  | [], _, _ => trivial
  | e :: es, P, h => ⟨turn_ok h.1, by rw [← turn_app]; exact turn_okRun h.2⟩

/-! ### Dates -/

theorem runEv_append (P : Finset Pt) (es fs : List Ev) : runEv P (es ++ fs) = runEv (runEv P es) fs :=
  List.foldl_append

theorem okRun_append : ∀ {es fs : List Ev} {P : Finset Pt},
    OkRun P (es ++ fs) ↔ OkRun P es ∧ OkRun (runEv P es) fs
  | [], fs, P => by simp [OkRun, runEv]
  | e :: es, fs, P => by
    have := okRun_append (es := es) (fs := fs) (P := e.app P)
    simp only [List.cons_append, OkRun, this, and_assoc]
    rfl

/-- The events between the dates `d₀ ≤ d` lead from the points at `d₀` to those at `d`. -/
theorem between_dates {P : Finset Pt} {es : List Ev} (h : OkRun P es) {d₀ d : ℕ} (hd : d₀ ≤ d) :
    OkRun P (es.take d₀) ∧ OkRun (runEv P (es.take d₀)) ((es.take d).drop d₀) ∧
    runEv P (es.take d) = runEv (runEv P (es.take d₀)) ((es.take d).drop d₀) := by
  have e1 : (es.take d).take d₀ = es.take d₀ := by rw [List.take_take, min_eq_left hd]
  have e2 : es.take d = es.take d₀ ++ (es.take d).drop d₀ := by
    conv_lhs => rw [← List.take_append_drop d₀ (es.take d), e1]
  have h1 : OkRun P (es.take d) := by
    rw [← List.take_append_drop d es] at h; exact (okRun_append.1 h).1
  rw [e2] at h1
  have h2 := okRun_append.1 h1
  exact ⟨h2.1, h2.2, by conv_lhs => rw [e2, runEv_append]⟩

end RangeLIS.PaperText.Below
