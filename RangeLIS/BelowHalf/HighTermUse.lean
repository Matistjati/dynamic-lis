module

public import RangeLIS.BelowHalf.HighTermLayer

/-!
# Range LIS with both operations below `√n`: phases and queries of the layers of a high term

* **`LayerAt.push`**: one phase in the span, `2670 u T` steps on average. `LayerAt.idle`: a phase outside of it. `layers_push`: all layers.
* `LayerAt.reads`: the last vectors give `A(i, p)` (by `score_turn`) and `B(p, j)`.
* **`askLayers_spec`**: the result is at least the best way through every mark between `i` and `j`, and never more than the score; `(2 u + 3) (R ^ 3 + 2)` steps for each layer.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS
open Route (Duo Layer Line)
open Odds (gridAt gridN headAt)
open Scale (side)

variable {a c : ℕ} {E : Gear} {M : Tools a c E} {C : Ctx a c} {l w : ℤ} {t : ℕ} {ps : List Point}

/-! ### Phases -/

/-- The same span on the reflected grid. -/
theorem turned_sees (C : Ctx a c) (l w : ℤ) (z : Phase) : (2 * C.n - w < (headAt C.n C.f true z).2 ∧ (headAt C.n C.f true z).2 ≤ 2 * C.n - l) ↔ (l < z.head.2 ∧ z.head.2 ≤ w) := by
  change (2 * (C.n : ℤ) - w < 2 * C.n + 1 - z.head.2 ∧ 2 * (C.n : ℤ) + 1 - z.head.2 ≤ 2 * C.n - l) ↔ _
  omega

theorem LayerAt.idle {L : Layer E.ρ E.γ E.ν} (H : LayerAt M C l w t ps L) (h : t < C.zs.length) (see : ¬ (l < C.zs[t].head.2 ∧ C.zs[t].head.2 ≤ w)) :
    LayerAt M C l w (t + 1) ps L := ⟨H.fwd.idle h see, H.rot.idle h (mt (turned_sees C l w _).1 see), H.inn⟩

/-- **One phase in the span, one layer.** -/
theorem LayerAt.push {L : Layer E.ρ E.γ E.ν} (H : LayerAt M C l w t ps L) (hy : 0 ≤ l ∧ l ≤ w ∧ w ≤ 2 * C.n) (h : t < C.zs.length)
    (see : l < C.zs[t].head.2 ∧ C.zs[t].head.2 ≤ w) : let r := L.push (E.kit C.env) (side C.n ^ 4) (wide C.f) (2 * C.n) C.zs[t].head C.zs[t].fill
    LayerAt M C l w (t + 1) ps r.val ∧ r.cost + layerPot (M.u C) (side C.n ^ 4) r.val ≤ layerPot (M.u C) (side C.n ^ 4) L + 2670 * M.u C * side C.n ^ 4 := by
  intro r
  obtain ⟨a1, a2⟩ := H.fwd.push hy h see
  obtain ⟨b1, b2⟩ := H.rot.push ⟨by omega, by omega, by omega⟩ h ((turned_sees C l w _).2 see)
  refine ⟨⟨a1, b1, H.inn⟩, ?_⟩
  have hc : r.cost = (L.fwd.push (E.kit C.env) (side C.n ^ 4) (headAt C.n C.f false C.zs[t]) C.zs[t].fill).cost +
      (L.rot.push (E.kit C.env) (side C.n ^ 4) (headAt C.n C.f true C.zs[t]) C.zs[t].fill).cost := by
    simp only [r, Layer.push, cost_bind, cost_pure, add_zero]; rfl
  have hp : layerPot (M.u C) (side C.n ^ 4) r.val = famPot (M.u C) (side C.n ^ 4) (L.fwd.push (E.kit C.env) (side C.n ^ 4) (headAt C.n C.f false C.zs[t]) C.zs[t].fill).val +
      famPot (M.u C) (side C.n ^ 4) (L.rot.push (E.kit C.env) (side C.n ^ 4) (headAt C.n C.f true C.zs[t]) C.zs[t].fill).val := rfl
  have e : 2670 * M.u C * side C.n ^ 4 = 1335 * M.u C * side C.n ^ 4 + 1335 * M.u C * side C.n ^ 4 := by ring
  rw [hc, hp, e]
  unfold layerPot
  omega

/-- **One phase in the span, all layers.** -/
theorem layers_push (hy : 0 ≤ l ∧ l ≤ w ∧ w ≤ 2 * C.n) (h : t < C.zs.length) (see : l < C.zs[t].head.2 ∧ C.zs[t].head.2 ≤ w) :
    ∀ {Ls : List (List Point)} {xs : List (Layer E.ρ E.γ E.ν)}, Route.Match (LayerAt M C l w t) Ls xs →
    let r := traverseL (fun L => Layer.push (E.kit C.env) (side C.n ^ 4) (wide C.f) (2 * C.n) C.zs[t].head C.zs[t].fill L) xs
    Route.Match (LayerAt M C l w (t + 1)) Ls r.val ∧ r.cost + (r.val.map (layerPot (M.u C) (side C.n ^ 4))).sum ≤
      (xs.map (layerPot (M.u C) (side C.n ^ 4))).sum + (2670 * M.u C * side C.n ^ 4 + 1) * Ls.length + 1
  | _, _, .nil => ⟨.nil, by simp [traverseL]⟩
  | _, _, .cons (a := ps) (b := L) (l₁ := Ls) (l₂ := xs) h1 h2 => by
    obtain ⟨a1, a2⟩ := h1.push hy h see
    obtain ⟨b1, b2⟩ := layers_push hy h see h2
    simp only [val_traverseL, cost_traverseL] at b1 b2
    simp only [val_traverseL, cost_traverseL, List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨.cons a1 b1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-! ### Queries -/

theorem LayerAt.reads {L : Layer E.ρ E.γ E.ν} (H : LayerAt M C l w t ps L) {i j : ℤ} (hi : l ≤ i) (hj : j ≤ w) :
    (∀ F ∈ L.fwd.main.lines, F.src.2 ≤ j → ((E.kit C.env).rd F.run.out j).val = score (C.pts t) F.src (wide C.f, j) ∧ ((E.kit C.env).rd F.run.out j).cost ≤ M.u C) ∧
    (∀ B ∈ L.rot.main.lines.reverse, ∀ p, B.src = turnV (wide C.f) (2 * C.n) p → i ≤ p.2 →
      ((E.kit C.env).rd B.run.out (2 * C.n - i)).val = score (C.pts t) (0, i) p ∧ ((E.kit C.env).rd B.run.out (2 * C.n - i)).cost ≤ M.u C) ∧
    Route.Match (fun F B : Line E.ρ E.γ E.ν => B.src = turnV (wide C.f) (2 * C.n) F.src) L.fwd.main.lines L.rot.main.lines.reverse := by
  refine ⟨fun F hF h => ?_, fun B hB p e h => ?_, ?_⟩
  · obtain ⟨r1, r2⟩ := H.fwd.is.read (M.good C) (C.sorted_view ..) hF h hj
    have hp : F.src ∈ ps := by rw [← H.fwd.is.main.srcs]; exact List.mem_map_of_mem hF
    have b := H.inn _ hp
    exact ⟨r1.trans (score_box (Z := C.pts t) (u := (0, l)) (v := (wide C.f, w)) (p := F.src) (q := (wide C.f, j)) ⟨b.1.1, b.2.1⟩ ⟨le_rfl, hj⟩), r2⟩
  · have hB' := List.mem_reverse.1 hB
    have ht : turnV (wide C.f) (2 * C.n) p ∈ C.turned ps := by rw [← e, ← H.rot.is.main.srcs]; exact List.mem_map_of_mem hB'
    obtain ⟨q, hq, e'⟩ := turned_mem.1 ht
    have e2 : q = p := by have := congrArg (turnV (wide C.f) (2 * C.n)) e'; rwa [turnV_turnV, turnV_turnV] at this
    subst e2
    have b := H.inn _ hq
    obtain ⟨r1, r2⟩ := H.rot.is.read (M.good C) (j := 2 * C.n - i) (C.sorted_view ..) hB' (by rw [e]; simp only [turnV]; omega) (by omega)
    refine ⟨r1.trans ?_, r2⟩
    rw [e]
    have b1 : score (C.view true (2 * C.n - w) (2 * C.n - l) t) (turnV (wide C.f) (2 * C.n) q) (wide C.f, 2 * C.n - i) =
        score (turn (wide C.f) (2 * C.n) (C.pts t)) (turnV (wide C.f) (2 * C.n) q) (wide C.f, 2 * C.n - i) :=
      score_box (u := (0, 2 * C.n - w)) (v := (wide C.f, 2 * C.n - l)) ⟨by simp only [turnV]; omega, by simp only [turnV]; omega⟩ ⟨le_rfl, by simp only; omega⟩
    refine b1.trans ?_
    have := score_turn (wide C.f) (2 * C.n) (C.pts t) (0, i) q
    rwa [show turnV (wide C.f) (2 * C.n) (0, i) = (wide C.f, 2 * C.n - i) by simp [turnV]] at this
  · have e : List.Forall₂ Eq (L.rot.main.lines.reverse.map Line.src) (L.fwd.main.lines.map fun F => turnV (wide C.f) (2 * C.n) F.src) := by
      rw [List.forall₂_eq_eq_eq, List.map_reverse, H.rot.is.main.srcs, Ctx.turned, List.map_reverse, List.reverse_reverse,
        show (fun F : Line E.ρ E.γ E.ν => turnV (wide C.f) (2 * C.n) F.src) = turnV (wide C.f) (2 * C.n) ∘ Line.src from rfl, ← List.map_map, H.fwd.is.main.srcs]
    exact (List.forall₂_map_left_iff.1 (List.forall₂_map_right_iff.1 e)).flip

/-- The marks of one layer. `A`, `D`: the two parts of a way. -/
theorem askLines_spec {ρ γ τ ν : Type} {K : Route.Kit ρ γ τ ν} {i i' j V : ℤ} {u : ℕ} {A D : Point → ℤ} {f : Point → Point} : ∀ {Fs Bs : List (Line ρ γ ν)} (m : ℤ),
    Route.Match (fun F B => B.src = f F.src) Fs Bs → (∀ F ∈ Fs, F.src.2 ≤ j → (K.rd F.run.out j).val = D F.src ∧ (K.rd F.run.out j).cost ≤ u) →
    (∀ B ∈ Bs, ∀ p, B.src = f p → i ≤ p.2 → (K.rd B.run.out i').val = A p ∧ (K.rd B.run.out i').cost ≤ u) → (∀ F ∈ Fs, i ≤ F.src.2 → F.src.2 ≤ j → A F.src + D F.src ≤ V) → m ≤ V →
    let r := Route.askLines K i i' j Fs Bs m
    m ≤ r.val ∧ r.val ≤ V ∧ (∀ F ∈ Fs, i ≤ F.src.2 → F.src.2 ≤ j → A F.src + D F.src ≤ r.val) ∧ r.cost ≤ (2 * u + 1) * Fs.length + 1
  | _, _, m, .nil, _, _, _, hm => by simp [Route.askLines, hm]
  | _, _, m, .cons (a := F) (b := B) (l₁ := Fs) (l₂ := Bs) h1 h2, hF, hB, hV, hm => by
    have ih := fun m' => askLines_spec (V := V) m' h2 (fun F h => hF F (List.mem_cons_of_mem _ h)) (fun B h => hB B (List.mem_cons_of_mem _ h)) fun F h => hV F (List.mem_cons_of_mem _ h)
    rw [List.length_cons, Nat.mul_add, Nat.mul_one]
    by_cases q : i ≤ F.src.2 ∧ F.src.2 ≤ j
    · obtain ⟨f1, f2⟩ := hF F List.mem_cons_self q.2
      obtain ⟨b1, b2⟩ := hB B List.mem_cons_self _ h1 q.1
      obtain ⟨g1, g2, g3, g4⟩ := ih (max m (A F.src + D F.src)) (max_le hm (hV F List.mem_cons_self q.1 q.2))
      simp only [Route.askLines, q, and_self, ↓reduceIte, val_bind, cost_bind, cost_tick, f1, b1]
      refine ⟨(le_max_left _ _).trans g1, g2, fun G hG => ?_, by omega⟩
      rcases List.mem_cons.1 hG with rfl | hG
      · exact fun _ _ => (le_max_right _ _).trans g1
      · exact g3 G hG
    · obtain ⟨g1, g2, g3, g4⟩ := ih m hm
      simp only [Route.askLines, q, ↓reduceIte, val_bind, cost_bind, cost_tick]
      refine ⟨g1, g2, fun G hG => ?_, by omega⟩
      rcases List.mem_cons.1 hG with rfl | hG
      · exact fun h h' => absurd ⟨h, h'⟩ q
      · exact g3 G hG

theorem ask_price {u R r n k L e : ℕ} (hr : r ≤ R) (hL : L ≤ (2 * u + 1) * r + 1) (hk : k = r + 1) (he : e ≤ (2 * u + 3) * (R + 1) * n + 1) :
    1 + (k + (L + e)) ≤ (2 * u + 3) * (R + 1) * (n + 1) + 1 := by
  have b := Nat.mul_le_mul_left (2 * u + 1) hr
  have ex : (2 * u + 3) * (R + 1) * (n + 1) = (2 * u + 3) * (R + 1) * n + ((2 * u + 1) * R + 2 * R + 2 * u + 3) := by ring
  omega

/-- **One layer.** -/
theorem askLayer_spec {i j : ℤ} (hi : l ≤ i) (hj : j ≤ w) {L : Layer E.ρ E.γ E.ν} (H : LayerAt M C l w t ps L) {m : ℤ} (hm : m ≤ C.H t i j) {r : Steps ℤ}
    (hr : r = Route.askLines (E.kit C.env) i (2 * C.n - i) j L.fwd.main.lines L.rot.main.lines.reverse m) :
    m ≤ r.val ∧ r.val ≤ C.H t i j ∧ (∀ p ∈ ps, i ≤ p.2 → p.2 ≤ j → through (C.pts t) 0 (wide C.f) p i j ≤ r.val) ∧ r.cost ≤ (2 * M.u C + 1) * ps.length + 1 := by
  obtain ⟨r1, r2, r3⟩ := H.reads hi hj
  have len : L.fwd.main.lines.length = ps.length := by rw [← H.fwd.is.main.srcs, List.length_map]
  have src : ∀ F ∈ L.fwd.main.lines, F.src ∈ ps := fun F hF => by rw [← H.fwd.is.main.srcs]; exact List.mem_map_of_mem hF
  have low : ∀ F ∈ L.fwd.main.lines, i ≤ F.src.2 → F.src.2 ≤ j → score (C.pts t) (0, i) F.src + score (C.pts t) F.src (wide C.f, j) ≤ C.H t i j := fun F hF q1 q2 =>
    through_le (C.sorted t) (H.inn _ (src F hF)).1.1 (H.inn _ (src F hF)).1.2 q1 q2
  have g := askLines_spec (A := fun p => score (C.pts t) (0, i) p) (D := fun p => score (C.pts t) p (wide C.f, j)) (V := C.H t i j) m r3 r1 r2 low hm
  rw [← hr] at g
  obtain ⟨g1, g2, g3, g4⟩ := g
  rw [len] at g4
  refine ⟨g1, g2, fun p hp q1 q2 => ?_, g4⟩
  rw [← H.fwd.is.main.srcs] at hp
  obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hp
  exact g3 F hF q1 q2

theorem LayerAt.back {L : Layer E.ρ E.γ E.ν} (H : LayerAt M C l w t ps L) : (Route.back L.rot.main.lines []).val = L.rot.main.lines.reverse ∧ (Route.back L.rot.main.lines []).cost = ps.length + 1 := by
  obtain ⟨k1, k2⟩ := Route.back_spec L.rot.main.lines []
  rw [List.append_nil] at k1
  exact ⟨k1, k2.trans (by rw [← turned_length (C := C), ← H.rot.is.main.srcs, List.length_map])⟩

/-- **All layers.** -/
theorem askLayers_spec {i j : ℤ} (hi : l ≤ i) (hj : j ≤ w) {Ls : List (List Point)} {xs : List (Layer E.ρ E.γ E.ν)} (H : Route.Match (LayerAt M C l w t) Ls xs) :
    ∀ m : ℤ, m ≤ C.H t i j → let r := Route.askLayers (E.kit C.env) (2 * C.n) i j xs m
    m ≤ r.val ∧ r.val ≤ C.H t i j ∧ (∀ ps ∈ Ls, ∀ p ∈ ps, i ≤ p.2 → p.2 ≤ j → through (C.pts t) 0 (wide C.f) p i j ≤ r.val) ∧
      r.cost ≤ (2 * M.u C + 3) * (side C.n ^ 3 + 1) * Ls.length + 1 := by
  induction H with
  | nil => intro m hm; simp [Route.askLayers, hm]
  | @cons ps L Ls xs h1 h2 ih =>
    intro m hm
    obtain ⟨k', k⟩ := h1.back
    obtain ⟨g1, g2, g3, g4⟩ := askLayer_spec hi hj h1 hm rfl
    obtain ⟨e1, e2, e3, e4⟩ := ih _ g2
    simp only [Route.askLayers, val_bind, cost_bind, cost_tick, List.length_cons, k']
    refine ⟨g1.trans e1, e2, fun qs hqs p hp q1 q2 => ?_, ask_price h1.fwd.few g4 k e4⟩
    rcases List.mem_cons.1 hqs with rfl | hqs
    · exact (g3 p hp q1 q2).trans e1
    · exact e3 qs hqs p hp q1 q2

end RangeLIS.BelowHalf.Frame
