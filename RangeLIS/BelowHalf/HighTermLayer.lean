module

public import RangeLIS.BelowHalf.HighTermFam

/-!
# Range LIS with both operations below `√n`, 7 and: one layer of a high term

* `Marks`: what is used of a layer: points of the span at the birth, in the order northwest, at most `R ^ 3`.
* **`LayerAt.make`**: the installation. The first vectors of the forward family come from the grid without the heads of the marks (`strip_without`: no way from a mark can use one of them), those of
  the other family from the reflected grid, where points are odd and marks even (`turn_even`).
* **`LayerAt.push`**, `LayerAt.idle`: one phase. **`LayerAt.reads`**: the last vectors give `A(i, p)` (by `score_turn`) and `B(p, j)`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS
open Route (Duo Layer Rooted)
open Odds (gridAt gridN headAt)
open Scale (side)

variable {a c : ℕ} {E : Gear} {M : Tools a c E} {C : Ctx a c} {l w : ℤ} {t : ℕ} {ps : List Point}

/-! ### The grid and its reflection -/

theorem Ctx.mem_view (C : Ctx a c) {z : Point} : z ∈ C.view false l w t ↔ z ∈ C.pts t ∧ (0 < z.1 ∧ z.1 ≤ wide C.f) ∧ l < z.2 ∧ z.2 ≤ w := by
  unfold Ctx.view Route.Frame.box boxOf
  rw [List.mem_filter]
  simp only [WaveLIS.interior, decide_eq_true_eq]
  change z ∈ C.pts t ∧ _ ↔ _
  tauto

theorem Ctx.view_band (C : Ctx a c) (l w : ℤ) (t : ℕ) : C.view false l w t = band (C.pts t) l w := by
  unfold Ctx.view Route.Frame.box boxOf band
  refine List.filter_congr fun z hz => ?_
  have := (C.inside t z hz).1
  simp only [WaveLIS.interior, decide_eq_decide]
  tauto

theorem Ctx.view_turn (C : Ctx a c) (l w : ℤ) (t : ℕ) :
    C.view true (2 * C.n - w) (2 * C.n - l) t = turn (wide C.f) (2 * C.n) (C.view false l w t) := by
  change boxOf (0, 2 * (C.n : ℤ) - w) (wide C.f, 2 * (C.n : ℤ) - l) (turn (wide C.f) (2 * C.n) (C.pts t)) = turn _ _ (boxOf (0, l) (wide C.f, w) (C.pts t))
  rw [Odds.turn_box]
  simp only [turnV, sub_self, sub_zero, sub_sub_cancel]

theorem Ctx.even (C : Ctx a c) (t : ℕ) : ∀ z ∈ C.pts t, Even z.1 ∧ Even z.2 := fun z hz => (gridOf_bounds (C.legal.proper C.proper t) z hz).2

theorem Ctx.sorted_view (C : Ctx a c) (o : Bool) (l w : ℤ) (t : ℕ) : Sorted (C.view o l w t) := sorted_box _ _ (Odds.sorted_gridAt ..)

theorem Ctx.view_heights (C : Ctx a c) (o : Bool) (l w : ℤ) (t : ℕ) : ((C.view o l w t).map Prod.snd).Nodup := (C.heights o t).sublist (List.filter_sublist.map _)

theorem Ctx.grid_top (C : Ctx a c) : wide C.f ≤ gridN C.n ∧ (2 * C.n : ℤ) ≤ gridN C.n := ⟨C.wide_lt.le, by unfold gridN; push_cast; omega⟩

/-! ### Marks -/

/-- The marks of a layer at the birth `s`. -/
structure Marks (C : Ctx a c) (l w : ℤ) (s : ℕ) (ps : List Point) : Prop where
  sub : ∀ p ∈ ps, p ∈ C.view false l w s
  chain : ps.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2
  few : ps.length ≤ side C.n ^ 3

theorem Marks.inn (H : Marks C l w t ps) : ∀ p ∈ ps, (0 ≤ p.1 ∧ p.1 ≤ wide C.f) ∧ l ≤ p.2 ∧ p.2 ≤ w := fun p hp => by
  have := C.mem_view.1 (H.sub p hp); omega

theorem turned_mem {q : Point} : q ∈ C.turned ps ↔ ∃ p ∈ ps, turnV (wide C.f) (2 * C.n) p = q := by simp [Ctx.turned]

theorem turned_length : (C.turned ps).length = ps.length := by simp [Ctx.turned]

theorem turned_chain (h : ps.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2) : (C.turned ps).Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2 := by
  unfold Ctx.turned
  rw [List.pairwise_map, List.pairwise_reverse]
  refine h.imp fun {p q} h => ?_
  simp only [turnV]; omega

/-- **The heads of the marks do not matter** for ways that begin at a mark. -/
theorem strip_without {Z : List Point} (chain : ps.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2) {p : Point} (hp : p ∈ ps) (x j : ℤ) :
    strip (Z.filter fun z => decide (z ∉ ps)) p.1 x p.2 j = strip Z p.1 x p.2 j := by
  unfold strip score
  rw [List.filter_filter]
  congr 3
  refine List.filter_congr fun z _ => ?_
  rw [Bool.and_eq_left_iff_imp]
  simp only [WaveLIS.interior, decide_eq_true_eq]
  rintro ⟨h1, h2, -⟩ hz
  by_cases e : p = z
  · rw [e] at h1; exact lt_irrefl _ h1
  · have sy : Std.Symm fun p q : Point => q.1 < p.1 ∧ p.2 < q.2 ∨ p.1 < q.1 ∧ q.2 < p.2 := ⟨fun _ _ h => h.symm⟩
    have := (chain.imp (S := fun p q : Point => q.1 < p.1 ∧ p.2 < q.2 ∨ p.1 < q.1 ∧ q.2 < p.2) fun h => Or.inl h).forall hp hz e
    omega

/-! ### The installation -/

theorem rooted_fwd (H : Marks C l w t ps) (hy : 0 ≤ l ∧ l ≤ w ∧ w ≤ 2 * C.n) : let o := (E.start C.env).build ps ((C.view false l w t).filter fun z => decide (z ∉ ps))
    Rooted (M.inv C) (M.u C) w (wide C.f) (C.view false l w t) ps ((E.start C.env).root w o.val) ∧ o.cost ≤ M.u C * (ps.length + (C.view false l w t).length + 1) := by
  intro o
  have T := C.grid_top
  have sub : ∀ z ∈ (C.view false l w t).filter (fun z => decide (z ∉ ps)), z ∈ C.view false l w t ∧ z ∉ ps := fun z hz => by simpa using List.mem_filter.1 hz
  obtain ⟨b1, b2⟩ := M.begins C ps ((C.view false l w t).filter fun z => decide (z ∉ ps)) ((C.sorted_view ..).filter _) ((C.view_heights ..).sublist (List.filter_sublist.map _)) H.chain
    (fun z hz => by
      have : z ∈ C.view false l w t := by
        rcases List.mem_append.1 hz with h | h
        exacts [(sub z h).1, H.sub z h]
      have := C.mem_view.1 this; omega)
    (fun z hz p hp => by
      obtain ⟨z1, z2⟩ := sub z hz
      have ne : z ≠ p := fun e => z2 (e ▸ hp)
      exact ⟨fun e => ne (Route.sorted_unique (C.sorted_view false l w t) z1 (H.sub p hp) e), fun e => ne (List.inj_on_of_nodup_map (C.view_heights false l w t) z1 (H.sub p hp) e)⟩)
  refine ⟨fun i p x hi h1 h2 => ?_, b1.trans (Nat.mul_le_mul_left _ (by have := List.length_filter_le (fun z => decide (z ∉ ps)) (C.view false l w t); omega))⟩
  have hp := List.mem_of_getElem? hi
  obtain ⟨v1, v2⟩ := b2 i p x w hi h1 (h2.trans T.1) (H.inn p hp).2.2 (hy.2.2.trans T.2)
  exact ⟨(M.good C).vec_congr v1 fun j _ _ => strip_without H.chain hp x j, v2⟩

theorem rooted_rot (H : Marks C l w t ps) (hy : 0 ≤ l ∧ l ≤ w ∧ w ≤ 2 * C.n) : let o := (E.start C.env).build (C.turned ps) (C.view true (2 * C.n - w) (2 * C.n - l) t)
    Rooted (M.inv C) (M.u C) (2 * C.n - l) (wide C.f) (C.view true (2 * C.n - w) (2 * C.n - l) t) (C.turned ps) ((E.start C.env).root (2 * C.n - l) o.val) ∧
      o.cost ≤ M.u C * (ps.length + (C.view false l w t).length + 1) := by
  intro o
  have T := C.grid_top
  have eX : Even (wide C.f) := even_two_mul _
  have eY : Even (2 * C.n : ℤ) := even_two_mul _
  have ev := turn_even (Z := C.view false l w t) eX eY fun z hz => C.even t z (C.mem_view.1 hz).1
  have len : (C.view true (2 * C.n - w) (2 * C.n - l) t).length = (C.view false l w t).length := by rw [C.view_turn]; simp [turn]
  obtain ⟨b1, b2⟩ := M.begins C (C.turned ps) (C.view true (2 * C.n - w) (2 * C.n - l) t) (C.sorted_view ..) (C.view_heights ..) (turned_chain H.chain)
    (fun z hz => by
      rcases List.mem_append.1 hz with h | h
      · have := of_decide_eq_true (List.mem_filter.1 h).2
        simp only at this; omega
      · obtain ⟨p, hp, rfl⟩ := turned_mem.1 h
        have := H.inn p hp
        simp only [turnV]; omega)
    (fun z hz q hq => by
      rw [C.view_turn] at hz
      obtain ⟨p, hp, rfl⟩ := turned_mem.1 hq
      obtain ⟨z1, z2⟩ := ev.1 z hz
      obtain ⟨e1, e2⟩ := C.even t p (C.mem_view.1 (H.sub p hp)).1
      obtain ⟨p1, p2⟩ := ev.2 p e1 e2
      exact ⟨fun e => Int.not_even_iff_odd.2 z1 (e ▸ p1), fun e => Int.not_even_iff_odd.2 z2 (e ▸ p2)⟩)
  rw [turned_length, len] at b1
  refine ⟨fun i p x hi h1 h2 => ?_, b1⟩
  obtain ⟨q, hq, rfl⟩ := turned_mem.1 (List.mem_of_getElem? hi)
  have := H.inn q hq
  exact b2 i _ x _ hi h1 (h2.trans T.1) (by simp only [turnV]; omega) (by omega)

theorem sum_bound {u m Q r k w o F o' F' : ℕ} (hu : 1 ≤ u) (hQ : 1 ≤ Q) (hr : r ≤ Q) (hw : w ≤ r + m + 1) (ho : o ≤ u * (r + m + 1)) (hF : F ≤ 30 * u * (m + 81 * Q))
    (ho' : o' ≤ u * (r + m + 1)) (hF' : F' ≤ 30 * u * (m + 81 * Q)) (hk : k = r + 1) : k + w + o + F + (2 * m + 2) + o' + F' + r + r + 2 ≤ 10000 * u * (m + Q) := by
  have a1 : m ≤ u * m := Nat.le_mul_of_pos_left _ hu
  have a2 : Q ≤ u * Q := Nat.le_mul_of_pos_left _ hu
  have a3 : u * (r + m + 1) ≤ u * m + 2 * (u * Q) := by
    calc _ ≤ u * (m + 2 * Q) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have a4 : 30 * u * (m + 81 * Q) = 30 * (u * m) + 2430 * (u * Q) := by ring
  have a5 : 10000 * u * (m + Q) = 10000 * (u * m) + 10000 * (u * Q) := by ring
  rw [a5]; rw [a4] at hF hF'
  omega

theorem layer_build_eq {ρ σ γ τ ν : Type} (K : Route.Kit ρ γ τ ν) (S : Route.Start σ ρ) (R : ℕ) (d X Y lo hi : ℤ) {Z ps qs Zo Zr : List Point} (k1 : (Route.back ps []).val = qs)
    (w1 : (Route.without qs Z).val = Zo) (t1 : (Route.turnS X Y Z).val = Zr) : let r := Layer.build K S R d X Y lo hi Z ps
    let o := S.build ps Zo; let o' := S.build (qs.map (turnV X Y)) Zr; let F := Duo.build K (S.root hi o.val) lo hi d X (R * R) ps qs Z
    let B := Duo.build K (S.root (Y - lo) o'.val) (Y - hi) (Y - lo) d X (R * R) (qs.map (turnV X Y)) (ps.map (turnV X Y)) Zr
    r.val = ⟨F.val, B.val⟩ ∧ r.cost = (Route.back ps []).cost + (Route.without qs Z).cost + o.cost + F.cost + (Route.turnS X Y Z).cost + o'.cost + B.cost + qs.length + ps.length + 2 := by
  subst k1 w1 t1
  simp only [Layer.build, val_bind, val_pure, val_mapL, cost_bind, cost_pure, cost_mapL, true_and]
  ring

/-- **The installation of a layer.** -/
theorem LayerAt.make (H : Marks C l w t ps) (hy : 0 ≤ l ∧ l ≤ w ∧ w ≤ 2 * C.n) (ht : t ≤ C.zs.length) :
    let r := Layer.build (E.kit C.env) (E.start C.env) (side C.n) (((side C.n ^ 4) ^ 2 : ℕ) : ℤ) (wide C.f) (2 * C.n) l w (C.view false l w t) ps
    LayerAt M C l w t ps r.val ∧ layerPot (M.u C) (side C.n ^ 4) r.val = 0 ∧ r.cost ≤ 10000 * M.u C * ((C.view false l w t).length + side C.n ^ 7) := by
  intro r
  have cols : ps.reverse.Pairwise fun p q => p.1 < q.1 := List.pairwise_reverse.2 (H.chain.imp fun h => h.1)
  have inn := H.inn
  obtain ⟨k1, k2⟩ := Route.back_spec ps []
  obtain ⟨w1, w2⟩ := Route.without_spec _ ps.reverse (C.view false l w t) le_rfl cols (C.sorted_view ..)
  obtain ⟨t1, t2⟩ := Route.turnS_spec (wide C.f) (2 * C.n) (C.view false l w t)
  rw [← C.view_turn] at t1
  rw [List.append_nil] at k1
  simp only [List.mem_reverse] at w1
  obtain ⟨o1, o2⟩ := rooted_fwd (M := M) H hy
  obtain ⟨o3, o4⟩ := rooted_rot (M := M) H hy
  obtain ⟨f1, f2, f3⟩ := FamAt.make hy ht o1 H.few H.chain (fun p hp => (inn p hp).2) fun p hp => (inn p hp).1
  obtain ⟨g1, g2, g3⟩ := FamAt.make (lo := 2 * C.n - w) (hi := 2 * C.n - l) (o := true) ⟨by omega, by omega, by omega⟩ ht o3
    (by rw [turned_length]; exact H.few) (turned_chain H.chain)
    (fun q hq => by obtain ⟨p, hp, rfl⟩ := turned_mem.1 hq; have := inn p hp; simp only [turnV]; omega)
    fun q hq => by obtain ⟨p, hp, rfl⟩ := turned_mem.1 hq; have := inn p hp; simp only [turnV]; omega
  have er : (C.turned ps).reverse = ps.map (turnV (wide C.f) (2 * C.n)) := by rw [Ctx.turned, ← List.map_reverse, List.reverse_reverse]
  rw [er] at g1 g2 g3
  have len : (C.view true (2 * C.n - w) (2 * C.n - l) t).length = (C.view false l w t).length := by rw [C.view_turn]; simp [turn]
  rw [len] at g3
  obtain ⟨hv, hc⟩ := layer_build_eq (E.kit C.env) (E.start C.env) (side C.n) (((side C.n ^ 4) ^ 2 : ℕ) : ℤ) (wide C.f) (2 * C.n) l w k1 w1 t1
  change r.val = _ at hv
  change r.cost = _ at hc
  rw [hv]
  refine ⟨⟨f1, g1, inn⟩, by rw [layerPot]; exact Nat.add_eq_zero_iff.2 ⟨f2, g2⟩, ?_⟩
  rw [k2, t2, List.length_reverse] at hc
  rw [List.length_reverse] at w2
  have few : ps.length ≤ side C.n ^ 7 := H.few.trans (Nat.pow_le_pow_right (side_pos _) (by norm_num))
  have one : 1 ≤ side C.n ^ 7 := Nat.one_le_pow _ _ (side_pos _)
  have u1 : 1 ≤ M.u C := by have := M.one_le C; omega
  rw [hc]
  exact sum_bound u1 one few w2 o2 f3 o4 g3 rfl

end RangeLIS.BelowHalf.Frame
