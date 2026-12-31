import RangeLIS.Curve.HCounts

/-!
# Letter H, masks 5: the shared charge of the weights (H4, "The `k` charge is **shared across layers up to logarithms**")

**Paper:** `thm:ordered-maxima`, `lem:star`.

A mask that is uniform on the sites of a layer, for every request of the layer, only adds a scalar to the first maximum of a request.  So a layer pays for the masks that are not uniform there, and in the tree every mask is paid by few layers.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.BelowHalf.Meet (Rising Mat Shape)

variable {ι : Type} {G : Group ι} {T : Tree ι} {n m t k : ℕ} {c : ι} {L : List Seg} {l : ℤ → ℤ} {Λ : ℤ}

/-- Ordered segments of a layer: requests of the layer, windows in `X`, pivots of the layer. -/
structure Group.Fits (G : Group ι) (c : ι) (L : List Seg) : Prop where
  ord : L.Pairwise Seg.Le
  ok : ∀ q ∈ L, ((G.box c).a ≤ q.i ∧ q.i < (G.box c).e) ∧ ((G.box c).x0 ≤ q.s0 ∧ q.s0 ≤ q.s1 ∧ q.s1 ≤ (G.box c).x1) ∧ (G.box c).p0 ≤ q.lo ∧ q.lo ≤ q.hi ∧ q.hi ≤ (G.box c).p1

theorem Group.Fits.sub {L' : List Seg} (h : G.Fits c L) (h' : L'.Sublist L) : G.Fits c L' := ⟨h.ord.sublist h', fun q hq => h.ok q (h'.subset hq)⟩

/-- Weights and a first leg. -/
abbrev plus (N A : Mat) : ℤ → ℤ → ℤ → ℤ := fun i x p => N i x + A x p

theorem Way.last {S : Shape} {M M' : Mat} (h : Way S k M M') : Rising S M' := by cases h <;> assumption
theorem Way.first {S : Shape} {M M' : Mat} (h : Way S k M M') : Rising S M := by induction h <;> assumption

section

variable (h : G.Ok t) (hT : G.InTree T n m)
include h hT

/-- The masks of one step, each with its own rows. -/
theorem parts_spec {N N' : Mat} (hN : Rising (G.dom l) N) (hN' : Rising (G.dom l) N') : ∀ ps : List (ℤ × ℤ), (∀ w ∈ ps, OneStep (rowsOf (G.dom l) w.1 w.2) N N') →
    ∃ kc : ι → ℕ, (∀ c ∈ G.vis, kc c ≤ ps.length) ∧ (∀ c ∈ G.vis, ∀ L, G.Fits c L → (∀ q ∈ L, l q.i ≤ q.s0) → sumL ps (fun w => swing (L.filter fun q => w.1 ≤ q.i ∧ q.i ≤ w.2) (plus N (G.leg c).A0) (plus N' (G.leg c).A0)) ≤ 2 * kc c) ∧
      sumL G.vis kc ≤ 2 * (n * m) * ps.length
  | [], _ => ⟨fun _ => 0, fun _ _ => le_rfl, fun _ _ _ _ _ => by rw [sumL_nil]; exact Nat.zero_le _, by rw [sumL_const, Nat.mul_zero]; exact Nat.zero_le _⟩
  | w :: ps, hs => by
    classical
    obtain ⟨kc, k1, k2, k3⟩ := parts_spec hN hN' ps fun w hw => hs w (List.mem_cons_of_mem _ hw)
    have s := hs w List.mem_cons_self
    -- the mask
    have D : ∃ D : ℤ → ℤ → Prop, BelowHalf.Meet.Boxed D ∧ ∃ σ : ℤ, ∀ i x, (rowsOf (G.dom l) w.1 w.2).Feas i x → N' i x = N i x + if D i x then σ else 0 := by
      obtain ⟨D, hD | hD⟩ := s
      · refine ⟨D, hD.box, 1, fun i x a => ?_⟩
        split_ifs with d
        · exact hD.gain i x d
        · rw [hD.same i x a d]; ring
      · refine ⟨D, hD.box, -1, fun i x a => ?_⟩
        split_ifs with d
        · have := hD.gain i x d; omega
        · rw [hD.same i x a d]; ring
    obtain ⟨D, d1, σ, d2⟩ := D
    set p : ι → Prop := fun c => ∃ i, ((G.box c).a ≤ i ∧ i < (G.box c).e) ∧ ∃ x x', ((G.box c).x0 ≤ x ∧ x ≤ (G.box c).x1) ∧ ((G.box c).x0 ≤ x' ∧ x' ≤ (G.box c).x1) ∧ D i x ∧ ¬ D i x' ∧ l i ≤ x' with hp
    have cnt := touch_count h hT d1 (ok := fun i x => l i ≤ x)
    refine ⟨fun c => (if p c then 1 else 0) + kc c, fun c hc => ?_, fun c hc L hL hl => ?_, ?_⟩
    · have := k1 c hc
      show (if p c then 1 else 0) + kc c ≤ _
      rw [List.length_cons]; split_ifs <;> omega
    · rw [sumL_cons]
      have a := k2 c hc L hL hl
      have g := h.cellX c hc
      have r := h.range c hc
      have hL' := hL.sub (L' := L.filter fun q => w.1 ≤ q.i ∧ q.i ≤ w.2) List.filter_sublist
      have b : swing (L.filter fun q => w.1 ≤ q.i ∧ q.i ≤ w.2) (plus N (G.leg c).A0) (plus N' (G.leg c).A0) ≤ 2 * if p c then 1 else 0 := by
        split_ifs with pc
        · refine one_step (h.first c hc).2 s hN hN' hL'.ord fun q hq => ?_
          obtain ⟨q1, q2⟩ := List.mem_filter.1 hq
          obtain ⟨o1, o2, o3⟩ := hL.ok q q1
          exact ⟨of_decide_eq_true q2, ⟨by show 0 ≤ q.i; omega, by show q.i < G.b; omega⟩, ⟨hl q q1, by show q.s1 < G.e + 1; omega⟩, o2, o3⟩
        · unfold swing
          rw [sumL_congr (g := fun _ => 0) fun q hq => ?_, sumL_const, Nat.mul_zero, Nat.mul_zero]
          obtain ⟨q1, q2⟩ := List.mem_filter.1 hq
          have q2 := of_decide_eq_true q2
          obtain ⟨o1, o2, o3⟩ := hL.ok q q1
          have fe : ∀ x, q.s0 ≤ x → x ≤ q.s1 → (rowsOf (G.dom l) w.1 w.2).Feas q.i x := fun x x1 x2 => ⟨⟨q2.1, by show q.i < w.2 + 1; omega⟩, (hl q q1).trans x1, by show x < G.e + 1; omega⟩
          have uni : ∃ v : ℤ, ∀ x, q.s0 ≤ x → x ≤ q.s1 → N' q.i x = N q.i x + v := by
            by_cases z : ∃ x, q.s0 ≤ x ∧ x ≤ q.s1 ∧ D q.i x
            · obtain ⟨x, x1, x2, x3⟩ := z
              refine ⟨σ, fun x' x1' x2' => ?_⟩
              rw [d2 q.i x' (fe x' x1' x2'), if_pos]
              by_contra nd
              exact pc ⟨q.i, o1, x, x', ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, x3, nd, (hl q q1).trans x1'⟩
            · exact ⟨0, fun x x1 x2 => by rw [d2 q.i x (fe x x1 x2), if_neg fun d => z ⟨x, x1, x2, d⟩]⟩
          obtain ⟨v, hv⟩ := uni
          refine vary_flat (c := v) fun p _ _ => ?_
          have := mx_add (f := fun x => N q.i x + (G.leg c).A0 x p) (g := fun x => N' q.i x + (G.leg c).A0 x p) (c := v) o2.2.1 fun x x1 x2 => by
            have := hv x x1 x2; omega
          show mx q.s0 q.s1 (fun x => N' q.i x + (G.leg c).A0 x p) - mx q.s0 q.s1 (fun x => N q.i x + (G.leg c).A0 x p) = v
          omega
      show _ ≤ 2 * ((if p c then 1 else 0) + kc c)
      omega
    · rw [sumL_add, List.length_cons]
      have e : sumL G.vis (fun c => if p c then 1 else 0) ≤ n * (2 * m) := by rw [← count_eq]; exact cnt
      have e1 : 2 * (n * m) * (ps.length + 1) = 2 * (n * m) * ps.length + n * (2 * m) := by ring
      omega

/-- **The way of the weights, on the real domain.** -/
theorem way_spec {M M' : Mat} (hM : Way (G.dom l) k M M') : ∃ kc : ι → ℕ, (∀ c ∈ G.vis, kc c ≤ k) ∧
    (∀ c ∈ G.vis, ∀ L, G.Fits c L → (∀ q ∈ L, l q.i ≤ q.s0) → swing L (plus M (G.leg c).A0) (plus M' (G.leg c).A0) ≤ 2 * kc c) ∧ sumL G.vis kc ≤ 2 * (n * m) * k := by
  induction hM with
  | refl _ => exact ⟨fun _ => 0, fun _ _ => le_rfl, fun _ _ _ _ _ => by rw [swing_self]; exact Nat.zero_le _, by rw [sumL_const, Nat.mul_zero]; exact Nat.zero_le _⟩
  | @step k M M' M'' ps h1 h2 h3 h4 ih =>
    obtain ⟨kc, a1, a2, a3⟩ := ih
    obtain ⟨kc', b1, b2, b3⟩ := parts_spec h hT h1.last h4 ps h2
    refine ⟨fun c => kc c + kc' c, fun c hc => Nat.add_le_add (a1 c hc) (b1 c hc), fun c hc L hL hl => ?_, by rw [sumL_add, Nat.mul_add]; exact Nat.add_le_add a3 b3⟩
    have g := h.cellX c hc
    have r := h.range c hc
    have x := a2 c hc L hL hl
    have y := b2 c hc L hL hl
    have z := swing_trans (l := L) (plus M (G.leg c).A0) (plus M' (G.leg c).A0) (plus M'' (G.leg c).A0)
    have w : swing L (plus M' (G.leg c).A0) (plus M'' (G.leg c).A0) ≤ sumL ps fun w => swing (L.filter fun q => w.1 ≤ q.i ∧ q.i ≤ w.2) (plus M' (G.leg c).A0) (plus M'' (G.leg c).A0) := by
      have e : (sumL ps fun w => swing (L.filter fun q => w.1 ≤ q.i ∧ q.i ≤ w.2) (plus M' (G.leg c).A0) (plus M'' (G.leg c).A0)) = sumL L fun q => sumL ps fun w => if w.1 ≤ q.i ∧ q.i ≤ w.2 then vary (q.dif (plus M' (G.leg c).A0) (plus M'' (G.leg c).A0)) q.lo q.hi else 0 := by
        rw [sumL_swap]
        exact sumL_congr fun w _ => by unfold swing; rw [sumL_filter]
      rw [e]
      refine sumL_le fun q hq => ?_
      obtain ⟨o1, o2, o3⟩ := hL.ok q hq
      by_cases u : ∃ w ∈ ps, w.1 ≤ q.i ∧ q.i ≤ w.2
      · obtain ⟨w, w1, w2⟩ := u
        refine le_trans (le_of_eq ?_) (le_sumL w1)
        rw [if_pos w2]
      · refine le_trans (le_of_eq (vary_flat (c := 0) fun p _ _ => ?_)) (Nat.zero_le _)
        refine sub_eq_zero.2 (mx_congr fun x x1 x2 => ?_)
        show M'' q.i x + _ = M' q.i x + _
        rw [h3 q.i x ⟨⟨by show 0 ≤ q.i; omega, by show q.i < G.b; omega⟩, (hl q hq).trans x1, by show x < G.e + 1; omega⟩ fun w hw k => u ⟨w, hw, k⟩]
    show _ ≤ 2 * (kc c + kc' c)
    omega

end

/-! ### The clips -/

/-- No site below the clip is better than the clip. -/
theorem low_mx {s0 s1 a : ℤ} {w M : ℤ → ℤ} (hw : ∀ x, s0 ≤ x → x < a → w x = w a - Λ * (a - x)) (hM : ∀ x, s0 ≤ x → x < s1 → M x - Λ ≤ M (x + 1)) (h : s0 ≤ s1) (ha : a ≤ s1) :
    mx s0 s1 (fun x => w x + M x) = mx (max s0 a) s1 fun x => w x + M x := by
  refine le_antisymm (mx_le h fun x x1 x2 => ?_) (mx_sub (le_max_left _ _) le_rfl (max_le h ha))
  by_cases k : a ≤ x
  · exact le_mx (f := fun x => w x + M x) (max_le x1 k) x2
  · have st : ∀ n : ℕ, x + n ≤ s1 → M x - Λ * n ≤ M (x + n) := fun n => by
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro q
        push_cast at q ⊢
        have a1 := ih (by omega)
        have a2 := hM (x + n) (by omega) (by omega)
        have e : Λ * ((n : ℤ) + 1) = Λ * n + Λ := by ring
        rw [e, ← add_assoc]
        omega
    have a1 := st (a - x).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at a1
    have a2 := le_mx (f := fun x => w x + M x) (x := a) (lo := max s0 a) (hi := s1) (max_le (by omega) le_rfl) ha
    have a3 := hw x x1 (by omega)
    omega

/-- **With clips and full matrices**: the change of the weights at the reference leg. -/
theorem weights_spec (h : G.Ok t) (hT : G.InTree T n m) (hl : G.Low l Λ) (hM : Way (G.dom l) k G.fh G.f) :
    ∃ kc : ι → ℕ, (∀ c ∈ G.vis, kc c ≤ k) ∧ (∀ c ∈ G.vis, ∀ L, G.Fits c L → swing L (plus G.fh (G.leg c).A0) (plus G.f (G.leg c).A0) ≤ 2 * kc c) ∧ sumL G.vis kc ≤ 2 * (n * m) * k := by
  obtain ⟨kc, a1, a2, a3⟩ := way_spec h hT hM
  refine ⟨kc, a1, fun c hc L hL => ?_, a3⟩
  have g := h.cellX c hc
  have r := h.range c hc
  let cut : Seg → Seg := fun q => { q with s0 := max q.s0 (l q.i) }
  have fit : G.Fits c ((L.filter fun q => l q.i ≤ q.s1).map cut) := by
    constructor
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {q q'} hq hq' le => ?_) (hL.ord.sublist List.filter_sublist)
      have o := (hL.ok q (List.mem_filter.1 hq).1).1
      have o' := (hL.ok q' (List.mem_filter.1 hq').1).1
      exact ⟨le.1, ⟨max_le_max le.2.1.1 (hl.up q.i q'.i (by omega) le.1 (by omega)), le.2.1.2⟩, le.2.2⟩
    · intro q' hq'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
      obtain ⟨q1, q2⟩ := List.mem_filter.1 hq
      obtain ⟨o1, o2, o3⟩ := hL.ok q q1
      exact ⟨o1, ⟨o2.1.trans (le_max_left _ _), max_le o2.2.1 (of_decide_eq_true q2), o2.2.2⟩, o3⟩
  refine le_trans ?_ (a2 c hc _ fit fun q' hq' => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hq'; exact le_max_right _ _)
  unfold swing
  rw [sumL_map, sumL_filter]
  refine sumL_le fun q hq => ?_
  obtain ⟨o1, o2, o3⟩ := hL.ok q hq
  have q0 : 0 ≤ q.i := by omega
  have qb : q.i < G.b := by omega
  split_ifs with k
  · refine le_of_eq (vary_congr fun p p1 p2 => ?_)
    have leg : ∀ x, q.s0 ≤ x → x < q.s1 → (G.leg c).A0 x p - Λ ≤ (G.leg c).A0 (x + 1) p := fun x x1 x2 => hl.leg c hc x p (by omega) (by omega) (by omega) (by omega)
    have e1 := low_mx (w := G.f q.i) (M := fun x => (G.leg c).A0 x p) (fun x x1 x2 => hl.f q.i x q0 qb (by omega) x2) leg o2.2.1 k
    have e2 := low_mx (w := G.fh q.i) (M := fun x => (G.leg c).A0 x p) (fun x x1 x2 => hl.fh q.i x q0 qb (by omega) x2) leg o2.2.1 k
    show mx _ _ _ - mx _ _ _ = mx _ _ _ - mx _ _ _
    exact congrArg₂ _ e1 e2
  · refine le_of_eq (vary_flat (c := G.f q.i (l q.i) - G.fh q.i (l q.i)) fun p _ _ => ?_)
    have e1 := mx_add (f := fun x => (G.leg c).A0 x p - Λ * (l q.i - x)) (g := fun x => G.f q.i x + (G.leg c).A0 x p) (c := G.f q.i (l q.i)) o2.2.1 fun x x1 x2 => by
      have := hl.f q.i x q0 qb (by omega) (by omega); omega
    have e2 := mx_add (f := fun x => (G.leg c).A0 x p - Λ * (l q.i - x)) (g := fun x => G.fh q.i x + (G.leg c).A0 x p) (c := G.fh q.i (l q.i)) o2.2.1 fun x x1 x2 => by
      have := hl.fh q.i x q0 qb (by omega) (by omega); omega
    show mx q.s0 q.s1 (fun x => G.f q.i x + (G.leg c).A0 x p) - mx q.s0 q.s1 (fun x => G.fh q.i x + (G.leg c).A0 x p) = _
    omega

end RangeLIS.Curve.High
