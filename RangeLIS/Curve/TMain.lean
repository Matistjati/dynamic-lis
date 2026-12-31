import RangeLIS.Curve.TValue

/-!
# T5: the program `lostT` is right, with its flags and its price (12)

**Paper:** `lem:dates`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat)
open DynLIS.CubeOuter (Price lg)

variable {G : History} {w κ φ n : ℕ} {P : Term → ℕ} {Q : Services} {u t : ℕ}

/-- The state of the tree: the boxes and hulls are those of `T₀`, the constants are right for `F`, and there are at most `f` flags. -/
structure State (T₀ : Tree) (F : Mat) (f : ℕ) (T : Tree) : Prop where
  frame : T.frame = T₀.frame
  sure : ∀ p ∈ T.ent 0, Sure F p.1 p.2
  few : flags (T.ent 0) ≤ f

theorem State.good {T₀ T : Tree} {F : Mat} {f : ℕ} (h : State T₀ F f T) (h₀ : T₀.Good) : T.Good := by rw [← T.good_frame, h.frame, T₀.good_frame]; exact h₀

theorem State.leaves {T₀ T : Tree} {F : Mat} {f : ℕ} (h : State T₀ F f T) : T.leaves = T₀.leaves := by rw [← T.leaves_frame, h.frame, T₀.leaves_frame]

theorem State.height {T₀ T : Tree} {F : Mat} {f : ℕ} (h : State T₀ F f T) : T.height = T₀.height := by rw [← T.height_frame, h.frame, T₀.height_frame]

/-! ### One full life -/

/-- "Charge `≲ c` for this summand's `c ≥ 1` events, both for extra work and for flags." -/
theorem full_step (h : G.Good w) (hQ : Q.Good G n κ φ P) {T₀ T : Tree} {F : Mat} {f H : ℕ} (h₀ : T₀.Good) (hH : T₀.height ≤ H) (hT : State T₀ F f T) {g : Gen}
    (hg : g ∈ G.lives u t) (hb : u ≤ g.birth) (hn : g ∉ G.V t) : let c := G.count g.dom (g.first u) (G.last g t)
    State T₀ (fun x j => F x j + cropped g.dom (gained G u t g) x j) (f + 6 * c) (addFullT g.dom (Q.index g) T).val ∧ 1 ≤ c ∧ (addFullT g.dom (Q.index g) T).cost ≤ 13 * (κ + 1) * H * c := by
  classical
  intro c
  have hc : 1 ≤ c := (h.lives_events.1 g hg)
  obtain ⟨s, hs, h1, _⟩ := History.Good.mem_lives.1 hg
  obtain ⟨v, he, h2, h3⟩ := (stop_spec h hQ hs h1).2 hn
  have hfst : g.first u = g.birth := max_eq_right hb
  have hN : gained G u t g = fun x j => G.T v x j - G.T g.birth x j := by unfold gained; rw [h3, hfst]
  have hc' : c = G.count g.dom g.birth v := by simp only [c]; rw [h3, hfst]
  have ht := hQ.index g v he
  have gT := hT.good h₀
  have hbad := fun {L : List Box} (hL : Ordered L) (hD : ∀ b ∈ L, b.Proper ∧ b.Within g.dom) => h.nonflat_le g.dom (h.ends_birth he).le hL fun b hb' => ⟨(hD b hb').1.1, (hD b hb').2⟩
  obtain ⟨a1, a2⟩ := addFullT_val ht T gT 0
  rw [← hN] at a2 ht hbad
  refine ⟨⟨a1.trans hT.frame, Adds.sures a2 hT.sure, ?_⟩, hc, ?_⟩
  · refine (Adds.flags a2).trans ?_
    rw [T.ent_fst]
    have ho := gT.level_ordered
    have hL : Ordered T.leaves ∧ ∀ b ∈ T.leaves, b.Proper := ⟨Tree.ordered gT, fun b hb' => (gT.leaves_mem b hb').1⟩
    have k1 : T.leaves.countP (fun b => decide (b.Straddles g.dom ∨ (b.Within g.dom ∧ ¬ Flat (gained G u t g) b))) ≤
        T.leaves.countP (fun b => decide (b.Straddles g.dom)) + T.leaves.countP (fun b => decide (b.Within g.dom) && decide (¬ Flat (gained G u t g) b)) :=
      countP_two (fun b hb' => by simpa using hb') _
    have k2 : T.leaves.countP (fun b => decide (b.Within g.dom) && decide (¬ Flat (gained G u t g) b)) = (insides g.dom T.leaves).countP fun b => decide (¬ Flat (gained G u t g) b) := by
      rw [insides, List.countP_filter]; congr 1; funext b; rw [Bool.and_comm]
    have k3 := hbad (L := insides g.dom T.leaves) (List.Pairwise.filter _ hL.1) fun b hb' => by
      rw [insides, List.mem_filter, decide_eq_true_eq] at hb'; exact ⟨hL.2 b hb'.1, hb'.2⟩
    have k4 := straddles_le g.dom hL.1
    have := hT.few
    omega
  · have k1 := addFullT_cost ht T gT
    have k2 := search_le gT (hT.height.le.trans hH) (c := c) ht fun L hL hD p hp => by
      refine (List.countP_mono_left fun b hb' hpb => ?_).trans ((hbad hL hD).trans (by rw [hc']))
      simpa using hp b hb' hpb
    have hH1 : 1 ≤ H := le_trans (by cases T₀ <;> simp [Tree.height]) hH
    have k3 : 1 + 2 * (H * (4 + 2 * c)) ≤ 13 * (H * c) := by nlinarith [Nat.mul_le_mul hH1 hc, Nat.mul_le_mul_left H hc]
    calc _ ≤ (κ + 1) * T.visits (goes g.dom (Q.index g)) := k1
      _ ≤ (κ + 1) * (13 * (H * c)) := Nat.mul_le_mul_left _ (k2.trans k3)
      _ = _ := by ring

/-! ### One touched term of a partial life -/

/-- "Compare **backwards from that retirement** to `u`"; "compare **forward from birth** to `t`": `≲ c` flags, "and cost the incident lengths plus `≲ c + Σ P_C`". -/
theorem part_step (h : G.Good w) (hQ : Q.Good G n κ φ P) {T₀ T : Tree} {F : Mat} {f H : ℕ} (h₀ : T₀.Good) (hH : T₀.height ≤ H) (hT : State T₀ F f T) (hn : T₀.leaves.length ≤ n) {q : Touched}
    (hk : PartOf G u t q.g q.back) (hC : Seen G u t q.g q.C) : let c := G.count q.C.dom (q.g.first u) (G.last q.g t)
    State T₀ (fun x j => F x j + cropped q.C.dom (gained G u t q.g) x j) (f + (4 + φ) * c) (touchT Q u t T q).val ∧ 1 ≤ c ∧
      (touchT Q u t T q).cost ≤ (κ + 1) * H * (5 * (insides q.C.dom T₀.leaves).length + P q.C + 20 * c) := by
  intro c
  obtain ⟨hC, s, hs, h1, h2⟩ := hC
  have hc : 1 ≤ c := G.count_pos.2 ⟨s, (h.active_iff hs h1 s).1 ⟨hs, h1⟩, h2⟩
  have gT := hT.good h₀
  have hL : Ordered (insides q.C.dom T.leaves) ∧ ∀ b ∈ insides q.C.dom T.leaves, b.Proper ∧ b.Within q.C.dom := ⟨List.Pairwise.filter _ (Tree.ordered gT), fun b hb => by
    rw [insides, List.mem_filter, decide_eq_true_eq] at hb; exact ⟨(gT.leaves_mem b hb.1).1, hb.2⟩⟩
  -- the screen and its sign
  obtain ⟨N, e, S, hS, hN, hv, hcost⟩ : ∃ (N : Mat) (e : ℤ) (S : List Box → Steps (List (Option ℤ))), Tests n S q.C.dom N κ φ (P q.C) c ∧ (fun x j => e * N x j) = gained G u t q.g ∧
      (touchT Q u t T q).val = (putT q.C.dom e T (S (collectT q.C.dom T []).val).val).val.1 ∧
      (touchT Q u t T q).cost = (collectT q.C.dom T []).cost + (S (collectT q.C.dom T []).val).cost + (putT q.C.dom e T (S (collectT q.C.dom T []).val).val).cost := by
    rcases hk.kind with ⟨hb, hn, hlt⟩ | ⟨hb, hn, hlt⟩
    · obtain ⟨v, he, h3, h4⟩ := (stop_spec h hQ hs h1).2 hn
      have hfst : q.g.first u = u := max_eq_left hlt.le
      have huv : u ≤ v := by
        have := h.first_le_last hs h1; rw [h4, hfst] at this; exact this.le
      refine ⟨fun x j => G.T u x j - G.T v x j, -1, Q.back q.g q.C u, ?_, ?_, ?_, ?_⟩
      · have := hQ.back q.g v u q.C he hlt.le huv hC
        have e : c = G.count q.C.dom u v := by simp only [c]; rw [h4, hfst]
        rw [e]; exact this
      · unfold gained; rw [h4, hfst]; funext x j; ring
      · simp [touchT, hb]
      · simp [touchT, hb]; ring
    · have hfst : q.g.first u = q.g.birth := max_eq_right hlt.le
      have h4 : G.last q.g t = t := History.Good.last_active hn
      refine ⟨fun x j => G.T t x j - G.T q.g.birth x j, 1, Q.fwd q.g q.C t, ?_, ?_, ?_, ?_⟩
      · have := hQ.fwd q.g t q.C hn hC
        have e : c = G.count q.C.dom q.g.birth t := by simp only [c]; rw [h4, hfst]
        rw [e]; exact this
      · unfold gained; rw [h4, hfst]; funext x j; ring
      · simp [touchT, hb]
      · simp [touchT, hb]; ring
  have hga := collectT_spec (D := q.C.dom) T gT []
  rw [List.append_nil] at hga
  rw [hga.1, hga.2] at hcost
  rw [hga.1] at hv
  obtain ⟨s1, s2, s3⟩ := hS (insides q.C.dom T.leaves) ((List.length_filter_le _ _).trans (by rw [hT.leaves]; exact hn)) hL.1 hL.2
  have hput := putT_spec e T gT 0 _ [] s1
  rw [List.append_nil] at hput
  obtain ⟨_, p2, p3, p4, p5⟩ := hput
  rw [hN] at p3
  rw [hv, hcost, p5]
  refine ⟨⟨p2.trans hT.frame, Adds.sures p3 hT.sure, ?_⟩, hc, ?_⟩
  · have k4 := straddles_le q.C.dom (Tree.ordered gT)
    have := hT.few
    have e1 : (4 + φ) * c = 4 * c + φ * c := by ring
    omega
  · have hw := walk_le (D := q.C.dom) gT (hT.height.le.trans hH)
    have hH1 : 1 ≤ H := le_trans (by cases T₀ <;> simp [Tree.height]) hH
    rw [hT.leaves] at s3 hw ⊢
    generalize (insides q.C.dom T₀.leaves).length = m at *
    have e1 : (κ + 1) * H * (5 * m + P q.C + 20 * c) = 5 * (κ * (H * m)) + 5 * (H * m) + κ * (H * P q.C) + H * P q.C + 20 * (κ * (H * c)) + 20 * (H * c) := by ring
    have e2 : κ * (m + 1 + P q.C + c) = κ * m + κ + κ * P q.C + κ * c := by ring
    have e3 : κ * m ≤ κ * (H * m) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hH1)
    have e4 : κ * P q.C ≤ κ * (H * P q.C) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hH1)
    have e5 : κ * c ≤ κ * (H * c) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hH1)
    have e6 : κ * 1 ≤ κ * (H * c) := Nat.mul_le_mul_left _ (Nat.mul_pos hH1 hc)
    have e7 : H * 1 ≤ H * c := Nat.mul_le_mul_left _ hc
    have e8 : H * (4 + m) = 4 * H + H * m := by ring
    omega

end RangeLIS.Curve
