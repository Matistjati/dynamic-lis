import RangeLIS.PaperText.CHistory

/-! # §"The true history": the loop of `Event`, the run, and `lem:true-history` -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {c : Par} {Q : ℕ} {A A' : Arr}

theorem IsProf.congr {Y : ℕ} {f g : ℕ → ℕ} (hf : IsProf Y f) (h : ∀ z ≤ Y, g z = f z) : IsProf Y g :=
  ⟨by rw [h 0 (Nat.zero_le _)]; exact hf.1, fun z hz => by rw [h z hz.le, h (z+1) hz]; exact hf.2 z hz⟩

/-- The profile that the true tails at boundary `k` describe is the true profile `f_k`. -/
theorem cnt_tails (hS : 1 ≤ c.S) (hA : Small c.n c.U A) (k : ℕ) :
    IsProf c.Y (cnt (c.tails A k)) ∧ ∀ z ≤ c.Y, cnt (c.tails A k) z = prof c.M (pts c.n c.U A) k z := by
  have h1 := isProf_prof (isPts_all hS hA) k
  have h2 : ∀ z ≤ c.Y, cnt (c.tails A k) z = prof c.M (pts c.n c.U A) k z := cnt_tailsOf h1
  exact ⟨h1.congr h2, h2⟩

/-- "The array is that of the true history and all profiles are right": what we know about an event from `A` to `A'` in block `k0`. -/
structure Change (c : Par) (up : Bool) (k0 : ℕ) (A A' : Arr) : Prop where
  small : Small c.n c.U A
  small' : Small c.n c.U A'
  blk : ∀ k, 1 ≤ k → k ≠ k0 → blk c.M (pts c.n c.U A') k = blk c.M (pts c.n c.U A) k
  before : ∀ k < k0, ∀ z, prof c.M (pts c.n c.U A') k z = prof c.M (pts c.n c.U A) k z
  inc : up = true → ∀ k ≤ c.n', ∀ z ≤ c.Y, prof c.M (pts c.n c.U A) k z ≤ prof c.M (pts c.n c.U A') k z ∧
    prof c.M (pts c.n c.U A') k z ≤ prof c.M (pts c.n c.U A) k z + 1
  dec : up = false → ∀ k ≤ c.n', ∀ z ≤ c.Y, prof c.M (pts c.n c.U A') k z ≤ prof c.M (pts c.n c.U A) k z ∧
    prof c.M (pts c.n c.U A) k z ≤ prof c.M (pts c.n c.U A') k z + 1

/-- One step at boundary `k`: if the interval is right, then the moved tail gives the true tails after the event. -/
theorem Change.move {up : Bool} {k0 k a b : ℕ} (hS : 1 ≤ c.S) (h : Change c up k0 A A') (hk : k ≤ c.n') (hab : a ≤ b) (hb : b ≤ c.Y)
    (hI : ∀ z ≤ c.Y, InI (some (a, b)) z ↔ prof c.M (pts c.n c.U A') k z ≠ prof c.M (pts c.n c.U A) k z) :
    moveTail c.Y up a b (c.tails A k) = c.tails A' k ∧
    ∃ x1 x2, (∀ x ≤ c.Y, cnt (c.tails A' k) x = cnt (c.tails A k) x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) ∨
      (∀ x ≤ c.Y, cnt (c.tails A k) x = cnt (c.tails A' k) x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) := by
  have p1 := isProf_prof (isPts_all hS h.small) k; have p2 := isProf_prof (isPts_all hS h.small') k
  have hI' : ∀ z ≤ c.Y, (a ≤ z ∧ z ≤ b) ↔ prof c.M (pts c.n c.U A') k z ≠ prof c.M (pts c.n c.U A) k z := fun z hz => by
    rw [← hI z hz]
    exact ⟨fun h => ⟨a, b, rfl, h.1, h.2⟩, fun ⟨a', b', e, h1, h2⟩ => by simp only [Option.some.injEq, Prod.mk.injEq] at e; omega⟩
  cases up with
  | true =>
    have e : ∀ z ≤ c.Y, prof c.M (pts c.n c.U A') k z = prof c.M (pts c.n c.U A) k z + if a ≤ z ∧ z ≤ b then 1 else 0 := fun z hz => by
      have h1 := h.inc rfl k hk z hz; have h2 := hI' z hz
      by_cases h3 : a ≤ z ∧ z ≤ b
      · have := h2.1 h3; rw [ite_eq_left h3]; omega
      · have := mt h2.2 h3; rw [ite_eq_right h3]; omega
    refine ⟨(tail_moves p1 p2 hab hb e).2.1, a, b, Or.inl fun x hx => ?_⟩
    rw [(cnt_tails hS h.small k).2 x hx, (cnt_tails hS h.small' k).2 x hx, e x hx]
  | false =>
    have e : ∀ z ≤ c.Y, prof c.M (pts c.n c.U A) k z = prof c.M (pts c.n c.U A') k z + if a ≤ z ∧ z ≤ b then 1 else 0 := fun z hz => by
      have h1 := h.dec rfl k hk z hz; have h2 := hI' z hz
      by_cases h3 : a ≤ z ∧ z ≤ b
      · have := h2.1 h3; rw [ite_eq_left h3]; omega
      · have := mt h2.2 h3; rw [ite_eq_right h3]; omega
    refine ⟨(tail_moves p2 p1 hab hb e).2.2, a, b, Or.inr fun x hx => ?_⟩
    rw [(cnt_tails hS h.small k).2 x hx, (cnt_tails hS h.small' k).2 x hx, e x hx]

/-- The profile after block `k` is `f̂` of block `k` for the profile before it, read from the tails. -/
theorem fo_tails (hS : 1 ≤ c.S) (hA : Small c.n c.U A) {k z : ℕ} (hk : 1 ≤ k) (hz : z ≤ c.Y) :
    fo c.M (blk c.M (pts c.n c.U A) k) (cnt (c.tails A (k-1))) z = prof c.M (pts c.n c.U A) k z := by
  rw [eq_profile (isPts_all hS hA) hk]
  exact fo_congr fun x hx => by rw [(cnt_tails hS hA (k-1)).2 x (hx.trans hz)]

/-- **The loop of `Event`**: "`Event` stops when an `I_k` is empty. This is right by `lem:profile-interval`." -/
theorem loop_spec {o : Ops Q} (ho : Right c.S c.M c.Y o) {χ : Fin Q → ℕ} {cop : ℕ → Hist} {up : Bool} {k0 : ℕ} (hS : 1 ≤ c.S)
    (h : Change c up k0 A A')
    (hcop : ∀ k, k0 < k → k ≤ c.n' → (cop k).head? = some (blk c.M (pts c.n c.U A) k) ∧ GoodHist c.S c.M c.Y χ (cop k)) :
    ∀ m k I (tl : ℕ → Finset ℕ), k0 ≤ k → k ≤ c.n' → c.n' < k + m → (∀ j < k, tl j = c.tails A' j) → (∀ j, k ≤ j → j ≤ c.n' → tl j = c.tails A j) →
      (∀ a b, I = some (a, b) → a ≤ b ∧ b ≤ c.Y) →
      (∀ z ≤ c.Y, InI I z ↔ prof c.M (pts c.n c.U A') k z ≠ prof c.M (pts c.n c.U A) k z) →
      (∀ j ≤ c.n', (c.loop o χ cop up m k I tl).1 j = c.tails A' j) ∧ ∀ q ∈ (c.loop o χ cop up m k I tl).2, q.Good c.S c.M c.Y χ := by
  intro m; induction m with
  | zero => intro k I tl _ h2 h3; omega
  | succ m ih =>
    intro k I tl h1 h2 h3 h4 h5 h6 h7
    rcases I with _ | ⟨a, b⟩
    · refine ⟨fun j hj => ?_, fun H hH => by simp [Par.loop] at hH⟩
      change tl j = _
      rcases lt_or_ge j k with h8 | h8
      · exact h4 j h8
      · rw [h5 j h8 hj]
        have : ∀ d, k + d ≤ c.n' → ∀ z ≤ c.Y, prof c.M (pts c.n c.U A) (k+d) z = prof c.M (pts c.n c.U A') (k+d) z := by
          intro d; induction d with
          | zero =>
            intro _ z hz; by_contra h9
            obtain ⟨a, b, e, -⟩ := (h7 z hz).2 (Ne.symm h9); simp at e
          | succ d ihd =>
            intro h9 z hz
            have e1 := eq_profile (isPts_all hS h.small) (k := k+(d+1)) (by omega) z
            have e2 := eq_profile (isPts_all hS h.small') (k := k+(d+1)) (by omega) z
            rw [show k + (d+1) - 1 = k + d by omega] at e1 e2
            rw [h.blk _ (by omega) (by omega)] at e2
            have e3 : fo c.M (blk c.M (pts c.n c.U A) (k+(d+1))) (prof c.M (pts c.n c.U A') (k+d)) z =
                fo c.M (blk c.M (pts c.n c.U A) (k+(d+1))) (prof c.M (pts c.n c.U A) (k+d)) z :=
              fo_congr fun x hx => by rw [ihd (by omega) x (hx.trans hz)]
            rw [e3, ← e1] at e2
            exact_mod_cast e2.symm
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h8
        exact tailsOf_congr (this d hj)
    · obtain ⟨h8, h9⟩ := h6 a b rfl
      have hm := h.move hS h2 h8 h9 h7
      have e0 : tl k = c.tails A k := h5 k le_rfl h2
      have e1 : Function.update tl k (moveTail c.Y up a b (tl k)) = Function.update tl k (c.tails A' k) := by rw [e0, hm.1]
      have h4' : ∀ j < k + 1, Function.update tl k (c.tails A' k) j = c.tails A' j := fun j hj => by
        by_cases h10 : j = k
        · subst h10; rw [Function.update_self]
        · rw [Function.update_of_ne h10]; exact h4 j (by omega)
      by_cases hk : k + 1 ≤ c.n'
      · have e : c.loop o χ cop up (m+1) k (some (a, b)) tl =
            ((c.loop o χ cop up m (k+1) (o.ext χ (cop (k+1)) (cnt (c.tails A k)) (cnt (c.tails A' k))) (Function.update tl k (c.tails A' k))).1,
              .ext (cop (k+1)) (cnt (c.tails A k)) (cnt (c.tails A' k)) :: (c.loop o χ cop up m (k+1) (o.ext χ (cop (k+1)) (cnt (c.tails A k)) (cnt (c.tails A' k))) (Function.update tl k (c.tails A' k))).2) := by
          rw [Par.loop, ite_eq_left h2]; dsimp only; rw [ite_eq_left hk, e1, e0, Function.update_self]
        obtain ⟨g1, g2⟩ := hcop (k+1) (by omega) hk
        obtain ⟨r, hr⟩ : ∃ r, cop (k+1) = blk c.M (pts c.n c.U A) (k+1) :: r := by
          rcases hq : cop (k+1) with _ | ⟨x, r⟩
          · rw [hq] at g1; simp at g1
          · rw [hq] at g1; exact ⟨r, by rw [Option.some.inj g1]⟩
        have R := ho.ext χ _ _ r _ _ g2 hr (cnt_tails hS h.small k).1 (cnt_tails hS h.small' k).1 hm.2
        have I2 := ih (k+1) _ (Function.update tl k (c.tails A' k)) (by omega) hk (by omega) h4'
          (fun j h10 h11 => by rw [Function.update_of_ne (by omega)]; exact h5 j (by omega) h11) R.1 fun z hz => by
            rw [R.2 z hz]
            have f1 := fo_tails hS h.small (k := k+1) (by omega) hz
            have f2 := fo_tails hS h.small' (k := k+1) (by omega) hz
            rw [h.blk _ (by omega) (by omega)] at f2
            rw [Nat.add_sub_cancel] at f1 f2
            rw [f1, f2]; exact_mod_cast Iff.rfl
        rw [e]
        refine ⟨I2.1, fun H hH => ?_⟩
        rcases List.mem_cons.1 hH with rfl | hH
        · exact ⟨g2, (cnt_tails hS h.small k).1, (cnt_tails hS h.small' k).1, hm.2⟩
        · exact I2.2 H hH
      · have e : c.loop o χ cop up (m+1) k (some (a, b)) tl = (Function.update tl k (c.tails A' k), []) := by
          rw [Par.loop, ite_eq_left h2]; dsimp only; rw [ite_eq_right hk, e1]
        rw [e]; exact ⟨fun j hj => h4' j (by omega), fun H hH => by simp at hH⟩

theorem good_of {χ : Fin Q → ℕ} {H : Hist} (h1 : H ≠ []) (h2 : Plain c H) (h3 : ∀ P ∈ H, Covered c.S c.M c.Y (Hist.base H) χ P) :
    GoodHist c.S c.M c.Y χ H := ⟨h1, h2.pts, h2.ev, h2.age, h3⟩

/-- What holds between two events: the skeleton is right, the tails are the true tails, and all calls so far met all hypotheses of `thm:block`. -/
structure RunInv (c : Par) (χ : Fin Q → ℕ) (s : St) : Prop where
  sk : SkInv c s.toSkel
  tl : ∀ k ≤ c.n', s.tl k = c.tails s.A k
  calls : ∀ q ∈ s.calls, q.Good c.S c.M c.Y χ

/-- One event of the procedure. -/
theorem event_inv {o : Ops Q} (ho : Right c.S c.M c.Y o) {χ : Fin Q → ℕ} (hS : 2 ≤ c.S) {s : St} (hs : RunInv c χ s) {h : ℕ} {v : Option ℤ}
    {up : Bool} (hl : Legal c.n c.U s.A h v up)
    (hcov : ∀ p ∈ (c.skEvent s.toSkel h v).pairs, Covered c.S c.M c.Y p.1 χ p.2) : RunInv c χ (c.event o χ s h v up) := by
  have hS1 : 1 ≤ c.S := by omega
  obtain ⟨k1, k2, -, -⟩ := Par.blockOf_spec c hS1 hl.1 hl.2.1
  obtain ⟨i1, i2, -, i4, i5, i6⟩ := skEvent_inv hS hs.sk hl
  obtain ⟨p1, p2, p3⟩ := hl.profs hS1 hs.sk.small
  have hC : Change c up (c.blockOf h) s.A (Function.update s.A h v) :=
    ⟨hs.sk.small, hl.small hs.sk.small, (hl.blocks hS1).1, p1, p2, p3⟩
  have g0 : GoodHist c.S c.M c.Y χ (c.newSet s.toSkel h v :: s.cop (c.blockOf h)) := good_of (by simp) i5 fun P hP => hcov _ (i6 P hP)
  obtain ⟨r, hr⟩ : ∃ r, s.cop (c.blockOf h) = blk c.M (pts c.n c.U s.A) (c.blockOf h) :: r := by
    have g1 := (hs.sk.cop _ k1 k2).1
    rcases hq : s.cop (c.blockOf h) with _ | ⟨x, r⟩
    · rw [hq] at g1; simp at g1
    · rw [hq] at g1; exact ⟨r, by rw [Option.some.inj g1]⟩
  have t0 : s.tl (c.blockOf h - 1) = c.tails s.A (c.blockOf h - 1) := hs.tl _ (by omega)
  have R := ho.loc χ _ _ _ r (cnt (s.tl (c.blockOf h - 1))) g0 (by rw [hr]) (by rw [t0]; exact (cnt_tails hS1 hs.sk.small _).1)
  have L := loop_spec ho (χ := χ) (cop := s.cop) hS1 hC (fun k h1 h2 => by
      have := hs.sk.cop k (by omega) h2
      exact ⟨this.1, good_of (fun e => by rw [e] at this; simp at this) this.2.1 fun P hP => hcov _ (i2 (this.2.2.2 P hP))⟩)
    (c.n' + 1) (c.blockOf h) (o.loc χ (c.newSet s.toSkel h v :: s.cop (c.blockOf h)) (cnt (s.tl (c.blockOf h - 1)))) s.tl
    le_rfl k2 (by omega) (fun j hj => by
      rw [hs.tl j (by omega)]
      exact tailsOf_congr fun z _ => (p1 j hj z).symm) (fun j _ hj => hs.tl j hj) R.1 fun z hz => by
        rw [R.2 z hz, t0]
        have f1 := fo_tails hS1 hs.sk.small k1 hz
        have f2 := fo_tails hS1 hC.small' k1 hz
        have : fo c.M (blk c.M (pts c.n c.U (Function.update s.A h v)) (c.blockOf h)) (cnt (c.tails (Function.update s.A h v) (c.blockOf h - 1))) z =
            fo c.M (c.newSet s.toSkel h v) (cnt (c.tails s.A (c.blockOf h - 1))) z := by
          have : c.tails (Function.update s.A h v) (c.blockOf h - 1) = c.tails s.A (c.blockOf h - 1) := tailsOf_congr fun z _ => p1 _ (by omega) z
          rw [this]; rfl
        rw [this] at f2
        rw [f1, f2]; exact_mod_cast Iff.rfl
  refine ⟨i1, fun k hk => ?_, fun H hH => ?_⟩
  · change _ = c.tails (c.skEvent s.toSkel h v).A k
    rw [i4]; exact L.1 k hk
  · change H ∈ (_ :: _) ++ s.calls at hH
    rcases List.mem_append.1 hH with hH | hH
    · rcases List.mem_cons.1 hH with rfl | hH
      · exact ⟨g0, by rw [t0]; exact (cnt_tails hS1 hs.sk.small _).1, _, _, _, by rw [hr]⟩
      · exact L.2 H hH
    · exact hs.calls H hH

end RangeLIS.PaperText.Cube
