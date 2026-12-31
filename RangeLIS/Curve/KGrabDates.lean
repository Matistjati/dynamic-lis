import RangeLIS.Curve.PCellPass
import RangeLIS.Curve.KBillRoles

/-!
# The capture of a layer: the adoption before the date, and (29) for one role

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| "Every `H = H(y)` events of the cell, move the actual profiles": so a date is at most `H` events after its preceding adoption | `Flank.Good.since`, `events_le` |
| `H = ⌈y⌉`, `y > 1` | `per_le` |
| (26) "a large child ratio is at most `y/A`, with no such child if `y ≤ A`"; (29) "`max P'_G ≲ y`" | `load_role`, for the group of one role at one date |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role)
open Steps

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D K κg κ P : ℕ} {F : Flank A} {T : ℕ → ℕ} {N : Num} {scr : Role → Script A} {I : Place} {q : Plot} {v : ℕ}

/-- **The preceding adoption**, found in the log. -/
theorem Flank.Good.since (h : F.Good Z W p k κ₀ B fan T D) {t : ℕ} (h0 : F.J.D₀ ≤ t) (ht : t ≤ D) :
    ∃ m, F.Within T D m t ∧ t < T (m + 1) ∧ (F.sinceT t).val = T m ∧ (F.sinceT t).cost ≤ 2 * Little.Log.price.1.unit W.n 0 := by
  obtain ⟨ver, l⟩ := h.log
  obtain ⟨d0, d1⟩ := h.dates
  obtain ⟨-, g2, g3⟩ := (Little.Log.price.2 _ W.n).2 F.log T ver l
  obtain ⟨⟨f1, f2, f3⟩, f4⟩ := g3 t (d0.trans_le h0)
  set m := (F.log.find t).val with hm
  have next : t < T (m + 1) := by
    by_cases c : m + 1 ≤ F.log.size
    · by_contra a
      have a' : T (m + 1) ≤ t := not_lt.1 a
      have := Nat.le_findGreatest (P := fun i => T i ≤ t) c a'
      omega
    · have := mt (d1 (m + 1)).1 c
      omega
  obtain ⟨e1, e2⟩ := g2 m f1
  refine ⟨m, ⟨f1, f2, ht, fun _ => next.le⟩, next, ?_, ?_⟩
  · simp only [Flank.sinceT, val_bind, val_pure, ← hm, e1]; rfl
  · simp only [Flank.sinceT, cost_bind, cost_pure, ← hm]; omega

/-- **At most `H` events after the preceding adoption.** -/
theorem events_le {m t : ℕ} (hD : q.D ≤ W.es.length) (h1 : tms W I q m ≤ t) (h2 : t < tms W I q (m + 1)) (h3 : t ≤ W.es.length) : ((home I q).own W (tms W I q m) t).length ≤ q.per := by
  obtain ⟨a, b⟩ : q.D ≤ tms W I q m ∧ (home I q).loc W (tms W I q m) = m * q.per := by
    unfold tms at h1 ⊢
    by_cases c : m * period q.fx q.p ≤ (home I q).loc W W.es.length
    · rw [if_pos c]
      obtain ⟨x, -, y⟩ := Place.date_spec (I := home I q) hD c
      exact ⟨x, y⟩
    · rw [if_neg c] at h1; omega
  have c := Place.loc_add (W := W) (I := home I q) a h1
  have d : (home I q).loc W t ≤ (m + 1) * q.per := by
    by_cases e : (m + 1) * period q.fx q.p ≤ (home I q).loc W W.es.length
    · unfold tms at h2
      rw [if_pos e] at h2
      by_contra f
      exact absurd (Place.date_le (I := home I q) (a.trans h1) (not_le.1 f).le) (not_le.2 h2)
    · exact (Place.loc_mono (I := home I q) (a.trans h1) h3).trans (not_le.1 e).le
  rw [Nat.add_mul, Nat.one_mul] at d
  omega

theorem per_le (s : Site W I N q v) : (q.per + 1) * N.S ^ 2 ≤ 3 * q.p := by
  have l := s.large.1
  have e : q.per = (q.p + N.S ^ 2 - 1) / N.S ^ 2 := by unfold Plot.per period; rw [s.fix]
  have := Nat.div_mul_le_self (q.p + N.S ^ 2 - 1) (N.S ^ 2)
  rw [← e] at this
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- **(26), (29): the load of the group of one role at one date is `≲ y`.** -/
theorem Flank.load_role (h : F.Good Z W p k κ₀ B fan T D) (hW : W.Ok B) (o : F.Own W N P T κ) (hT : F.Team (p.num k.2) K Z W p k κ₀ κg T D scr)
    (hS : N.S = p.S) (h1 : 1 ≤ p.S) (hF : 1 ≤ p.F) (hG : 1 ≤ N.G ∧ 4 * N.G ≤ N.S) (hJ : p.F ^ 3 * p.J k.2 ≤ N.G) (hP : 1 ≤ P) (hq : F.J.loc W D * N.S ≤ P)
    {t : ℕ} (h0 : F.J.D₀ ≤ t) (ht : t ≤ D) {r : Role} (hr : r ∈ F.net.roles) : F.load Z W scr t r * N.S ^ 2 ≤ K ^ 3 * P := by
  unfold Flank.load
  split_ifs with c
  swap
  · rw [Nat.zero_mul]; exact Nat.zero_le _
  obtain ⟨G, -, is, cl⟩ := (hT r hr).2.2 c
  have pl := is.place.1
  have life := cl.life
  obtain ⟨Qs, ru, -, -⟩ := life.ruled
  obtain ⟨a1, a2⟩ := High4.load_le life.good ru life.priced (F.spot r |>.loc W t)
  have rc := High4.records_le ru ((F.spot r).loc W t)
  have st : ((Z.of W (scr r)).recs 0).card ≤ ((F.spot r).pop W F.J.D₀).card := by
    rw [life.start, pl]; exact Finset.card_image_le
  obtain ⟨⟨q1, qq, q2⟩, -, -⟩ := Pass.Nest.Ok.role (h.tree_at (π := F.J.D₀) (t := F.J.D₀)) _ hr
  have ev : (F.spot r).loc W t ≤ F.J.loc W D := ((locs_add W F.J.g F.J.d F.J.e F.J.D₀ t).mono q1 qq q2).trans (Place.loc_mono (I := F.J) h0 ht)
  have sN : (p.num k.2).S = N.S := hS.symm
  rw [sN] at a1 a2
  have E : max (p.num k.2).hi (p.num k.2).lo ≤ N.G := max_le ((Nat.le_mul_of_pos_left _ (Nat.pow_pos hF)).trans hJ) hJ
  set R := ((Z.of W (scr r)).recs ((F.spot r).loc W t)).card
  set m := ((F.spot r).pop W F.J.D₀).card
  set e := (F.spot r).loc W t
  have dv : High4.Division (N := 1) N.S N.G P (m + e + 1) (fun _ => m) fun _ => e := by
    have es : e * N.S ≤ P := (Nat.mul_le_mul_right _ ev).trans hq
    refine ⟨fun _ => o.start r hr, fun _ => es, ?_, ?_⟩
    · simp only [Finset.univ_unique, Finset.sum_singleton]; nlinarith
    · simp only [Finset.univ_unique, Finset.sum_singleton]; nlinarith
  have hR : R ≤ m + e := rc.trans (Nat.add_le_add_right st _)
  show High4.load _ _ e * _ ≤ _
  rcases High4.division_max dv (by omega) hG.2 0 with d | d
  · rw [a2 (hR.trans d), Nat.zero_mul]; exact Nat.zero_le _
  · calc _ ≤ K * K * max (p.num k.2).hi (p.num k.2).lo * ((Z.of W (scr r)).G.levels * R) := a1
      _ ≤ K * K * N.G * (K * (m + e)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ E) (Nat.mul_le_mul life.levels hR)
      _ = K ^ 3 * ((m + e) * N.G) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ d

end RangeLIS.Curve.Ind.Tall
