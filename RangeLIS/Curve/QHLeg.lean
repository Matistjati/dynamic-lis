import RangeLIS.Curve.QHScreen
import RangeLIS.Curve.PCellStatements

/-!
# Both legs of a layer in the coordinates of the cell

**Paper:** `lem:row-screen`, `cor:row-long`.

`Layer.true_` is written with the listed points of the span and with the steep extension; `Flank.kept` with the whole file, and for the first leg in the turned grid.

* `true_two`: on an allowed place the second leg is the score of the flank `two`; below its clip it is the slope, which no date changes (S4, "the extension").
* `true_one`: the same for the first leg: the name of the pivot `p` is `-p`, the start `x` is the exit `n - x`.
* `leg_screen`: `Layer.legScreen` is right for the change of the extended leg, on all places of the cell.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below
open WaveLIS (Point Sorted score)

/-- A screen on fewer places. -/
theorem Screen.Good.within {S S' : Shape} {D D' : Mat} {Q : Screen} {κ φ ρ : ℕ} (h : Q.Good S D κ φ ρ) (hS : ∀ i x, S'.Feas i x → S.Feas i x) (hD : ∀ i x, S'.Feas i x → D' i x = D i x) : Q.Good S' D' κ φ ρ := by
  refine Screen.Good.congr (D := D) ⟨fun L hL o => h.points L (fun x hx => hS _ _ (hL x hx)) o, fun L hL o => h.test L (fun b hb => ⟨(hL b hb).1, fun p j q => hS _ _ ((hL b hb).2 p j q)⟩) o⟩ hD

/-- **The score of a list is that of the file**, if both have the same points in the rectangle. -/
theorem score_file {Z : List Point} {P : Finset PaperText.Below.Pt} {u v : PaperText.Below.Pt} (hZ : Sorted Z) (hP : SlotInj P) (h : ∀ c, u ≺ c → c ≤ v → (c ∈ Z ↔ c ∈ P)) : score Z u v = ch P u v := by
  rw [ch_eq_score hP]
  apply le_antisymm
  · obtain ⟨C, hC, e⟩ := WaveLIS.realize hZ u v
    rw [e]; exact WaveLIS.fits_le (pl_sorted hP) ⟨hC.1, fun z hz => ⟨mem_pl.2 ((h z (hC.2 z hz).2.1 (hC.2 z hz).2.2).1 (hC.2 z hz).1), (hC.2 z hz).2⟩⟩
  · obtain ⟨C, hC, e⟩ := WaveLIS.realize (pl_sorted hP) u v
    rw [e]; exact WaveLIS.fits_le hZ ⟨hC.1, fun z hz => ⟨(h z (hC.2 z hz).2.1 (hC.2 z hz).2.2).2 (mem_pl.1 (hC.2 z hz).1), (hC.2 z hz).2⟩⟩

namespace Ind

/-- The turned place sees the same number of events. -/
theorem Place.own_turn (W : Truth) (I : Place) (u t : ℕ) : ((I.turn W).own W u t).length = (I.own W u t).length := by
  unfold Place.own Place.turn
  dsimp only
  rw [Low.evsAt_not, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun e _ => ?_
  rw [Function.comp, decide_eq_decide]
  show (W.X - I.b < W.X + 1 - e.c.1 ∧ W.X + 1 - e.c.1 ≤ W.X - I.a ∧ W.n - I.e < W.n + 1 - e.c.2 ∧ W.n + 1 - e.c.2 ≤ W.n - I.d) ↔ (I.a < e.c.1 ∧ e.c.1 ≤ I.b ∧ I.d < e.c.2 ∧ e.c.2 ≤ I.e)
  omega

namespace Tall

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B D κ : ℕ} {I : Place} {q : Plot} {L : Layer A} {T : ℕ → ℕ} {N : Num} {v : ℕ}

theorem mem_span {t : ℕ} {c : Point} : c ∈ row W I q t ↔ c ∈ (home I q).pop W t := by
  unfold row; rw [List.mem_insertionSort, Finset.mem_toList]

theorem span_sorted (hW : W.Ok B) (t : ℕ) : Sorted (row W I q t) := by
  have nd : (row W I q t).Nodup := by unfold row; exact (List.perm_insertionSort _ _).nodup_iff.2 (Finset.nodup_toList _)
  have one : OneEach ((home I q).file W t) := (Low.file_run (I := home I q) hW.one hW.run (le_refl t)).1
  have s : (row W I q t).Pairwise fun c c' => c.1 ≤ c'.1 := by unfold row; exact List.pairwise_insertionSort _ _
  exact (s.and nd).imp_of_mem fun {c c'} hc hc' h => lt_of_le_of_ne h.1 fun e => h.2 (one c (Finset.mem_filter.1 (mem_span.1 hc)).1 c' (Finset.mem_filter.1 (mem_span.1 hc')).1 (Or.inl e))

section
variable (hS : Site W I N q v) (hW : W.Ok B) (h : L.Good Z W p k κ₀ B κ I q T D)
include hS hW h

theorem Layer.Good.pivot {r : ℤ} (r0 : 0 ≤ r) (r1 : r ≤ L.lay.last) : (I.a ≤ (L.lay.pt r).1 ∧ (L.lay.pt r).1 ≤ I.b) ∧ q.dom.r₁ < (L.lay.pt r).2 ∧ (L.lay.pt r).2 ≤ q.dom.c₂ := by
  have hr : r.toNat < L.lay.ps.size := by unfold Little.Lay.last at r1; omega
  have e : L.lay.pt r = L.lay.ps[r.toNat] := by unfold Little.Lay.pt; simp [Array.getD_eq_getD_getElem?, hr]
  rw [e]; exact h.lay.inside _ (Array.getElem_mem_toList hr)

theorem Layer.Good.true_two {t : ℕ} {r j : ℤ} (r0 : 0 ≤ r) (r1 : r ≤ L.lay.last) (hj : j ≤ q.dom.c₂) : L.true_ W I q true t r j = if (L.lay.pt r).2 ≤ j then L.two.kept W t L.two.J.b r j else -(slope q.fx) * ((L.lay.pt r).2 - j) := by
  obtain ⟨⟨a1, -⟩, a3, -⟩ := h.pivot hS hW r0 r1
  show (if (L.lay.pt r).2 ≤ j then score (row W I q t) (L.lay.pt r) (I.b, j) else _) = _
  split_ifs with c
  · obtain ⟨l1, -, -, l4⟩ := h.linked.two
    show _ = ((ch (L.two.J.file W t) (L.two.at_ r) (L.two.J.b, j) : ℕ) : ℤ)
    rw [l4 r r0 r1, l1, hS.fix]
    refine score_file (span_sorted hW t) (Low.file_run (I := I) hW.one hW.run (le_refl t)).1.slotInj fun c c1 c2 => ?_
    rw [mem_span]
    refine ⟨fun x => (Finset.mem_filter.1 x).1, fun x => Finset.mem_filter.2 ⟨x, ⟨lt_of_le_of_lt a1 c1.1, c2.1⟩, a3.trans c1.2, c2.2.trans hj⟩⟩
  · rfl

theorem Layer.Good.true_one {t : ℕ} {r x : ℤ} (r0 : 0 ≤ r) (r1 : r ≤ L.lay.last) (hx : q.dom.r₁ ≤ x) : L.true_ W I q false t x r = if x ≤ (L.lay.pt r).2 then L.one.kept W t L.one.J.b (-r) (W.n - x) else -(slope q.fx) * (x - (L.lay.pt r).2) := by
  obtain ⟨⟨-, a2⟩, -, a4⟩ := h.pivot hS hW r0 r1
  show (if x ≤ (L.lay.pt r).2 then score (row W I q t) (I.a, x) (L.lay.pt r) else _) = _
  split_ifs with c
  · obtain ⟨l1, -, -, l4⟩ := h.linked.one
    show _ = ((ch (L.one.J.file W t) (L.one.at_ (-r)) (L.one.J.b, W.n - x) : ℕ) : ℤ)
    rw [l4 r r0 r1, l1, hS.fix]
    show _ = ((ch (ptsAt W.X W.n W.P W.es (!I.g) t) (turnV W.X W.n (L.lay.pt r)) (turnV W.X W.n (I.a, x)) : ℕ) : ℤ)
    rw [Low.ptsAt_not, ch_turn]
    refine score_file (span_sorted hW t) (Low.file_run (I := I) hW.one hW.run (le_refl t)).1.slotInj fun c c1 c2 => ?_
    rw [mem_span]
    refine ⟨fun y => (Finset.mem_filter.1 y).1, fun y => Finset.mem_filter.2 ⟨y, ⟨c1.1, c2.1.trans a2⟩, lt_of_le_of_lt hx c1.2, c2.2.trans a4⟩⟩
  · rfl

/-- **The screen of a leg between two dates of a period**, in the coordinates of the cell and with the extension. -/
theorem Layer.Good.leg_screen (two : Bool) {N' : Num} {K m u t : ℕ} {scr : Net.Role → Script A} (hT : (L.side two).Team N' K Z W p k κ₀ (BelowHalf.Store.tableGood.1.unit (16 * W.n) 0) T D scr) (hf : 1 ≤ q.fx.N.F ∧ q.fx.N.F ≤ W.n)
    (hu : (L.side two).Within T D m u) (ht : (L.side two).Within T D m t) (hut : u ≤ t) :
    let F := L.side two
    let C := screenC W.n B K κ₀
    (L.legScreen q.fx two (T m) u t).Good (L.shape q.dom two) (fun a b => L.true_ W I q two t a b - L.true_ W I q two u a b) (5 * C + 25) (C * ((home I q).own W u t).length)
      (C * ((1 + F.net.width + q.fx.N.F) * (((home I q).own W (T m) t).length + 1) + (F.loads Z W scr (T m) + F.loads Z W scr u + F.loads Z W scr t))) := by
  intro F C
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := hS.box
  have eb : q.fx.b = bits W.n := by rw [hS.fix]
  have en : q.fx.sd.n = W.n := by rw [hS.fix]; rfl
  cases two
  · obtain ⟨R, -⟩ := (h.legs false).1.screen hW hT hf hu ht hut
    obtain ⟨l1, ⟨l2, l3⟩, -, l4⟩ := h.linked.one
    have J : L.one.J = (home I q).turn W := by rw [l1, hS.fix]; rfl
    have own : ∀ a b, ((L.side false).J.own W a b).length = ((home I q).own W a b).length := fun a b => by
      show (L.one.J.own W a b).length = _
      rw [J]; exact Place.own_turn W _ a b
    rw [own, own] at R
    set D₁ := wide (L.side false).shape (gap fun s => (L.side false).kept W (if s then t else u) (L.side false).J.b) with hD
    have R2 : (L.one.screen (bits W.n) (T m) u t).Good ((full (-L.lay.last) 0 (-q.dom.c₂) (-q.dom.r₁)).move W.n) (Pass.matUp W.n fun i y => D₁ i (y + W.n)) _ _ _ := R.within (fun i x f => by
      have f := Pass.feas_up.1 f
      obtain ⟨⟨f1, f2⟩, f3, f4⟩ := f
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · show L.one.n₀ ≤ i; rw [l2]; exact f1
      · show i < L.one.n₁ + 1 - 1 + 1; rw [l3]; exact f2
      · show L.one.J.d ≤ x; rw [J]; change -q.dom.c₂ ≤ x - W.n at f3; show W.n - q.dom.c₂ ≤ x; omega
      · show x < L.one.J.e + 1 - 1 + 1; rw [J]; change x - W.n < -q.dom.r₁ + 1 at f4; show x < W.n - q.dom.r₁ + 1 - 1 + 1; omega) fun i x _ => by unfold Pass.matUp; beta_reduce; rw [sub_add_cancel]
    have R3 := back_good _ _ _ _ _ _ _ _ _ (Pass.screen_down R2)
    simp only [neg_neg, neg_zero] at R3
    refine Screen.Good.looser (κ := 5 * (C + 1) + 20) ?_ (by omega) le_rfl le_rfl
    · show Screen.Good ((L.one.screen q.fx.b (T m) u t).move q.fx.sd.n).back _ _ _ _ _
      rw [eb, en]
      refine R3.within (fun i x f => ⟨⟨f.1.1, lt_of_lt_of_le f.1.2 (by show q.dom.r₂ + 1 ≤ q.dom.c₂ + 1; omega)⟩, f.2.1, f.2.2⟩) fun x r f => ?_
      have r0 : 0 ≤ r := f.2.1
      have r1 : r ≤ L.lay.last := Int.lt_add_one_iff.1 f.2.2
      have x0 : q.dom.r₁ ≤ x := f.1.1
      rw [h.true_one hS hW r0 r1 x0, h.true_one hS hW r0 r1 x0]
      show _ = D₁ (-r) (-x + W.n)
      rw [hD]
      show _ = if (L.one.at_ (-r)).2 ≤ -x + W.n then _ else _
      have e : (L.one.at_ (-r)).2 = W.n - (L.lay.pt r).2 := by rw [l4 r r0 r1, hS.fix]; rfl
      rw [e]
      by_cases c : x ≤ (L.lay.pt r).2
      · rw [if_pos c, if_pos c, if_pos (by omega), show (W.n : ℤ) - x = -x + W.n by ring]; rfl
      · rw [if_neg c, if_neg c, if_neg (by omega), sub_self]
  · obtain ⟨R, -⟩ := (h.legs true).1.screen hW hT hf hu ht hut
    obtain ⟨l1, ⟨l2, l3⟩, -, l4⟩ := h.linked.two
    have J : L.two.J = home I q := by rw [l1, hS.fix]; rfl
    have own : ∀ a b, ((L.side true).J.own W a b).length = ((home I q).own W a b).length := fun a b => by
      show (L.two.J.own W a b).length = _
      rw [J]
    rw [own, own] at R
    refine Screen.Good.looser (κ := C) ?_ (by omega) le_rfl le_rfl
    · show Screen.Good (L.two.screen q.fx.b (T m) u t) _ _ _ _ _
      rw [eb]
      refine R.within (fun i x f => ?_) fun r j f => ?_
      · obtain ⟨⟨f1, f2⟩, f3, f4⟩ := f
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · show L.two.n₀ ≤ i; rw [l2]; exact f1
        · show i < L.two.n₁ + 1 - 1 + 1; rw [l3, add_sub_cancel_right]; exact f2
        · show L.two.J.d ≤ x; rw [J]; change q.dom.c₁ ≤ x at f3; show q.dom.r₁ ≤ x; omega
        · show x < L.two.J.e + 1 - 1 + 1; rw [J, add_sub_cancel_right]; exact f4
      · have r0 : 0 ≤ r := f.1.1
        have r1 : r ≤ L.lay.last := Int.lt_add_one_iff.1 f.1.2
        have j1 : j ≤ q.dom.c₂ := Int.lt_add_one_iff.1 f.2.2
        rw [h.true_two hS hW r0 r1 j1, h.true_two hS hW r0 r1 j1]
        show _ = if (L.two.at_ r).2 ≤ j then _ else _
        rw [l4 r r0 r1]
        by_cases c : (L.lay.pt r).2 ≤ j
        · rw [if_pos c, if_pos c, if_pos c]; rfl
        · rw [if_neg c, if_neg c, if_neg c, sub_self]

end

end Tall

end Ind

end RangeLIS.Curve
