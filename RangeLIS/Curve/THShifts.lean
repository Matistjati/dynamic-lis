import RangeLIS.Curve.THClose
import RangeLIS.Curve.TKitPart

/-!
# What a cell reports after an adoption: `ShiftsOk`

**Paper:** `lem:adoptions`, `lem:edges`, `lem:endpoints`.

D4, "move the actual profiles from the preceding adoption to this date".  Where each part comes from:

| part of `ShiftsOk` | source |
|---|---|
| `now` is an adoption date, so its event is in the span | `tms` is the first date of a value of the clock (`tms_first`) |
| `c.turned = some …` | the clock is a multiple of `H`, so `age = 0` (`Cell.Good.clock`, `turned`) |
| the number of the adoption is that of the last version, for both legs | `clock`, `Layer.Good.size` |
| the values, the ranges and the number of the changes | `Layer.Moved` of the last version; it has at most `4 r (H + 1)` intervals, and there are `H` events in between |
| no adoption: `none` | if the changes are there, then `age = 0`, the clock is `m H` with `m ≥ 1`, and this event has set it |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Little (Log)

variable {W : Truth} {I : Place} {q : Plot} {A : Maker}

/-! ### The dates of the adoptions -/

theorem home_loc (t : ℕ) (h : q.D ≤ t) : (home I q).loc W t = (home I q).loc W q.D + ((home I q).own W q.D t).length := Place.loc_add (I := home I q) (le_refl q.D) h

/-- **An adoption date in the history is the first one at which the clock is `i H`.** -/
theorem tms_first {i now : ℕ} (hD : q.D ≤ W.es.length) (hn : now ≤ W.es.length) (h : tms W I q i ≤ now) : q.D ≤ tms W I q i ∧ (home I q).loc W (tms W I q i) = i * q.per ∧ ∀ t, q.D ≤ t → t < tms W I q i → (home I q).loc W t < i * q.per := by
  unfold tms at h ⊢
  by_cases c : i * period q.fx q.p ≤ (home I q).loc W W.es.length
  · rw [if_pos c] at h ⊢
    obtain ⟨a, b, e⟩ := Place.date_spec (I := home I q) hD c
    refine ⟨a, e, fun t h1 h2 => lt_of_not_ge fun h3 => ?_⟩
    exact absurd (Place.date_le (I := home I q) h1 h3) (not_le.2 h2)
  · rw [if_neg c] at h; omega

/-- The other way: a date at which the clock gets the value `i H` is the date of the adoption `i`. -/
theorem tms_eq {i now : ℕ} (h0 : q.D < now) (hn : now ≤ W.es.length) (e : (home I q).loc W now = i * q.per) (h1 : (home I q).loc W (now - 1) < i * q.per) : tms W I q i = now := by
  have a : i * period q.fx q.p ≤ (home I q).loc W W.es.length := e ▸ Place.loc_mono (I := home I q) h0.le hn
  unfold tms
  rw [if_pos a]
  obtain ⟨b1, b2, b3⟩ := Place.date_spec (I := home I q) h0.le (le_of_eq e.symm)
  refine le_antisymm b2 (le_of_not_gt fun c => ?_)
  have c' : (home I q).date W (i * q.per) < now := c
  have b3' : (home I q).loc W ((home I q).date W (i * q.per)) = i * q.per := b3
  have : (home I q).loc W ((home I q).date W (i * q.per)) ≤ (home I q).loc W (now - 1) := Place.loc_mono (I := home I q) b1 (by omega)
  omega

theorem own_last {now : ℕ} (h : q.D < now) : (home I q).loc W now = (home I q).loc W (now - 1) + ((home I q).own W (now - 1) now).length :=
  Place.loc_add (I := home I q) (show q.D ≤ now - 1 by omega) (Nat.sub_le _ _)

/-! ### The changes -/

theorem moved_top {L : Layer A} {T : ℕ → ℕ} {h κ m : ℕ} {two : Bool} (hm : L.Moved W I q T h κ two) (hs : (L.side two).log.size = m + 1) : ∃ V : List Shift, (((L.side two).log.top.val).map Ver.V).getD [] = V ∧
    (∀ v ∈ V, (0 ≤ v.1 ∧ v.1 ≤ L.lay.last) ∧ v.2.1 ≤ v.2.2.1) ∧ V.length ≤ h ∧
      ∀ a b, (L.shape q.dom two).Feas a b → L.true_ W I q two (T (m + 1)) a b = L.true_ W I q two (T m) a b + if two then nameLine V a b else nameLine V b a := by
  obtain ⟨ver, l, -, g⟩ := hm
  obtain ⟨g1, g2, g3, -⟩ := g m (by omega)
  refine ⟨(ver (m + 1)).V, ?_, g1, g2, g3⟩
  rw [l.top_val, hs]; rfl

/-- **`ShiftsOk`.** -/
theorem shifts_ok {B : ℕ} (hP : PicksOk B) : ShiftsOk B := by
  obtain ⟨e₀, hP⟩ := hP
  obtain ⟨b, hP⟩ := hP e₀ le_rfl
  refine ⟨0, fun e _ => ⟨max b 4, fun p st k κ₀ K K₁ K' A Z W I q now E c hc => ?_⟩⟩
  have hn := E.site.dates.2.2
  have h0 : q.D ≤ W.es.length := E.site.dates.2.1.trans hn
  have K16 : 16 ≤ K' := by
    have h := (E.less (le_max_right b 4)).pays (f := fun _ => 16) (by have := Nat.pow_le_pow_left (show 2 ≤ 2 * bits W.n by have := one_le_bits W.n; omega) 4; omega)
    exact h
  have ne : ∃ L, L ∈ c.lays := by
    obtain ⟨len, -⟩ := hP p st k κ₀ K K₁ K' A Z W I q now (E.less (le_max_left b 4))
    refine List.exists_mem_of_length_pos ?_
    rw [← List.length_map (f := fun L : Layer A => L.lay.ps.toList), hc.lays, len, E.truth.1.layers]
    unfold Sample.draws
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (Nat.pow_pos (one_le_bits _))
  constructor
  · intro i hi hi' γ L hL
    have mem := List.mem_of_getElem? hL
    have g := hc.each L mem
    obtain ⟨k1, k2⟩ := hc.clock L mem
    obtain ⟨a1, a2, -⟩ := tms_first (I := I) (q := q) h0 hn hi.le
    obtain ⟨b1, b2, b3⟩ := tms_first (I := I) (q := q) (i := i + 1) h0 hn hi'.symm.le
    rw [← hi'] at b1 b2 b3
    have D : q.D < now := lt_of_le_of_lt a1 hi
    have per : 0 < q.per := by omega
    have prev := b3 (now - 1) (by omega) (by omega)
    have last := own_last (W := W) (I := I) D
    have s : L.two.log.size = i + 1 ∧ c.age = 0 := by
      have r : (i + 1) * q.per = L.two.log.size * q.per + c.age := b2 ▸ k1
      have r1 : L.two.log.size = i + 1 := by
        rcases lt_trichotomy L.two.log.size (i + 1) with h | h | h
        · have := Nat.mul_le_mul_right q.per (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega
        · exact h
        · have := Nat.mul_le_mul_right q.per (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega
      rw [r1] at r; exact ⟨r1, by omega⟩
    have evs : ((home I q).own W (tms W I q i) now).length = q.per := by
      have := Place.loc_add (W := W) (I := home I q) a1 hi.le
      rw [b2, a2, Nat.succ_mul] at this; omega
    obtain ⟨VA, vA, A1, A2, A3⟩ := moved_top (g.moved false) (g.size.trans s.1)
    obtain ⟨VC, vC, C1, C2, C3⟩ := moved_top (g.moved true) s.1
    rw [← hi'] at A3 C3
    refine ⟨by omega, c.lays.map fun L => L.turnedT.val, VA, VC, ?_, ?_, ⟨A1, C1⟩, A3, C3, ?_⟩
    · rw [hc.turned, if_pos ⟨s.2, by rw [b2]; exact Nat.mul_pos (Nat.succ_pos _) per⟩]
    · rw [List.getElem?_map, hL]
      show some (L.turnedT.val) = _
      rw [← vA, ← vC]; rfl
    · rw [evs]
      calc VA.length + VC.length ≤ 8 * (L.lay.ps.size * (q.per + 1)) := by omega
        _ ≤ 16 * (L.lay.ps.size * q.per) := by nlinarith [Nat.mul_le_mul_left L.lay.ps.size per]
        _ ≤ K' * (L.lay.ps.size * q.per) := Nat.mul_le_mul_right _ K16
  · intro D one
    by_cases h : c.age = 0 ∧ 1 ≤ (home I q).loc W now
    · right
      obtain ⟨L, mem⟩ := ne
      obtain ⟨k1, k2⟩ := hc.clock L mem
      obtain ⟨h1, h2⟩ := h
      have last := own_last (W := W) (I := I) D
      obtain ⟨i, hi⟩ : ∃ i, L.two.log.size = i + 1 := ⟨L.two.log.size - 1, by
        rcases Nat.eq_zero_or_pos L.two.log.size with z | z
        · rw [z, h1] at k1; omega
        · omega⟩
      rw [hi, h1, Nat.add_zero] at k1
      have e' := tms_eq (i := i + 1) D hn k1 (by omega)
      have r : i * q.per < (home I q).loc W now := by rw [k1, Nat.succ_mul]; omega
      have low : tms W I q i ≤ now := by
        have a : i * period q.fx q.p ≤ (home I q).loc W W.es.length := r.le.trans (Place.loc_mono (I := home I q) D.le hn)
        unfold tms; rw [if_pos a]
        exact Place.date_le (I := home I q) D.le r.le
      refine ⟨i, lt_of_le_of_ne low fun e => ?_, e'.symm⟩
      have := (tms_first (I := I) (q := q) h0 hn low).2.1
      rw [e] at this; omega
    · left; rw [hc.turned, if_neg h]

/-- At the birth nothing is reported; so `HighTerm.quiet` needs no other case. -/
theorem Cell.Good.born {Z : Spec A} {p : Par} {k : ℕ × ℕ} {κ₀ B κ : ℕ} {c : Cell A} (h : c.Good Z W p k κ₀ B κ I q q.D) : c.turned = none := by
  rw [h.turned, if_neg fun x => ?_]
  have := Place.loc_birth (W := W) (I := home I q)
  have e : (home I q).loc W q.D = 0 := this
  omega

end RangeLIS.Curve.Ind.Tall
