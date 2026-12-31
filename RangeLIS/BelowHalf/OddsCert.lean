module

public import RangeLIS.BelowHalf.OddsGood

/-!
# Range LIS with both operations below `√n`: from the good event to the certificates of the terms

* `turn_box`, `apart_turn`: differences in a box after half a turn. `apart_dates`: two dates differ in a box in at most as many points as there were phases
  in it, in both orientations.
* **`Good.cert`**: with good words every high term of every right partition of the points of a rectangle at a date `s` has the three-quarter certificate `Cert`
  at every date `t ≥ s`, as long as at most `S` phases were in its span. This is what the parts without chance assume.
* `span_whole`: the whole grid is such a rectangle (outer level). `cert_span`: the certificate for the points of a piece alone is the same.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Odds

open Steps WaveLIS

variable {B S P Q n : ℕ} {f : Slots} {zs : List Phase} {ws : List ℕ}

/-! ### Half a turn -/

theorem interior_turn (X Y : ℤ) (u v z : Point) : interior u v (turnP X Y z) = interior (turnV X Y v) (turnV X Y u) z := by
  refine decide_eq_decide.2 ?_
  simp only [turnP, turnV]
  omega

theorem mem_turn {X Y : ℤ} {Z : List Point} {z : Point} : turnP X Y z ∈ turn X Y Z ↔ z ∈ Z := by
  rw [turn, List.mem_reverse, List.mem_map]
  exact ⟨fun ⟨w, h, e⟩ => by rwa [← Function.LeftInverse.injective (turnP_turnP X Y) e], fun h => ⟨z, h, rfl⟩⟩

theorem turn_box (X Y : ℤ) (u v : Point) (Z : List Point) : boxOf u v (turn X Y Z) = turn X Y (boxOf (turnV X Y v) (turnV X Y u) Z) := by
  unfold boxOf turn
  rw [List.filter_reverse, List.filter_map]
  congr 2
  exact List.filter_congr fun z _ => interior_turn X Y u v z

theorem apart_turn {X Y : ℤ} {u v : Point} {k : ℕ} {Z Z' : List Point} (h : Apart (turnV X Y v) (turnV X Y u) k Z Z') :
    Apart u v k (turn X Y Z) (turn X Y Z') := by
  have e : ∀ W W' : List Point, ((boxOf u v (turn X Y W)).filter fun z => decide (z ∉ turn X Y W')).length =
      ((boxOf (turnV X Y v) (turnV X Y u) W).filter fun z => decide (z ∉ W')).length := fun W W' => by
    rw [turn_box]
    rw [show turn X Y (boxOf (turnV X Y v) (turnV X Y u) W) = ((boxOf (turnV X Y v) (turnV X Y u) W).map (turnP X Y)).reverse from rfl,
      List.filter_reverse, List.length_reverse, List.filter_map, List.length_map]
    congr 1
    exact List.filter_congr fun z _ => decide_eq_decide.2 (not_congr mem_turn)
  unfold Apart at h ⊢
  rw [e, e]; exact h

/-! ### Two dates -/

theorem Legal.right {zs zs' : List Phase} : ∀ {f : Slots}, Legal n f (zs ++ zs') → Legal n (after f zs) zs' := by
  induction zs with
  | nil => intro f h; exact h
  | cons z zs ih => intro f h; exact ih h.2

theorem Legal.left {zs zs' : List Phase} : ∀ {f : Slots}, Legal n f (zs ++ zs') → Legal n f zs := by
  induction zs with
  | nil => intro f _; trivial
  | cons z zs ih => intro f h; exact ⟨h.1, ih h.2⟩

/-- The phases between two dates whose point is in the box, in the given orientation. -/
def between (n : ℕ) (f : Slots) (zs : List Phase) (o : Bool) (s t : ℕ) (u v : Point) : List Phase :=
  ((zs.take t).drop s).filter fun z => interior u v (headAt n f o z)

/-- **Two dates differ in a box in at most as many points as there were phases in it.** -/
theorem apart_dates (hz : Legal n f zs) (o : Bool) {s t : ℕ} (hs : s ≤ t) (u v : Point) :
    Apart u v (between n f zs o s t u v).length (gridAt n f zs o s) (gridAt n f zs o t) := by
  have cut : zs.take t = zs.take s ++ (zs.take t).drop s := by
    conv_lhs => rw [← List.take_append_drop s (zs.take t), List.take_take, min_eq_left hs]
  have leg : Legal n (after f (zs.take s)) ((zs.take t).drop s) := Legal.right (cut ▸ Legal.left (zs' := zs.drop t) ((List.take_append_drop t zs).symm ▸ hz))
  have next : after f (zs.take t) = after (after f (zs.take s)) ((zs.take t).drop s) := by conv_lhs => rw [cut, after_append]
  unfold gridAt between headAt
  rw [next]
  cases o with
  | false => simpa using apart_after u v _ leg
  | true =>
    simp only [if_true, interior_turn]
    exact apart_turn (apart_after _ _ _ leg)

/-! ### The certificates -/

theorem wide_after (f : Slots) (zs : List Phase) : wide (after f zs) = wide f := by
  induction zs generalizing f with
  | nil => rfl
  | cons z zs ih => exact (ih _).trans (by simp [wide, Phase.act])

/-- All points of a date are in the rectangle of the whole grid. -/
theorem span_whole {f : Slots} {zs : List Phase} (hf : Proper n f) (hz : Legal n f zs) (o : Bool) (s : ℕ) :
    span (gridAt n f zs o s) 0 (wide f) 0 (2 * n) = gridAt n f zs o s := by
  have h := gridOf_bounds (hz.proper hf s)
  rw [wide_after] at h
  refine List.filter_eq_self.2 fun z hz' => decide_eq_true ?_
  unfold gridAt at hz'
  split_ifs at hz'
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz')
    have := (h y hy).1
    simp only [turnP]; omega
  · have := (h z hz').1
    simp only; omega

/-- The points of a piece alone give the same certificates as the whole grid. -/
theorem cert_span {Y : List Point} {x₀ x₁ a b : ℤ} {T : Term} {Ls : List (List Point)} (hL : ∀ M ∈ Ls, ∀ p ∈ M, x₀ ≤ p.1 ∧ p.1 ≤ x₁) (hl : a ≤ T.l) (hw : T.w ≤ b) :
    Cert (span Y x₀ x₁ a b) x₀ x₁ T Ls ↔ Cert Y x₀ x₁ T Ls := by
  unfold Cert
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun h => ?_
  rw [List.filter_congr fun M hM => decide_eq_decide.2 (attains_box (hL M hM) (hl.trans h.1) (h.2.2.2.1.trans hw))]

/-- **From the good event to the certificate of a term.** `Z` is what the strip `(x₀, x₁]` has at heights `(a, b]` at the date `s`. -/
theorem Good.cert (good : Good B n f zs ws) (hz : Legal n f zs) (wide_lt : wide f < gridN n) (hBS : 0 < B * S) {o : Bool} {s t : ℕ}
    (hs : s ≤ t) (ht : t ≤ zs.length) {x₀ x₁ a b : ℤ} (hx : 0 ≤ x₀ ∧ x₀ ≤ x₁ ∧ x₁ ≤ wide f) (hy : 0 ≤ a ∧ b ≤ 2 * n) {Z : List Point}
    (hZ : Z = span (gridAt n f zs o s) x₀ x₁ a b) {p : Part} (h : IsPart Z x₀ x₁ B S P Q a b p) {e : Entry} (he : e ∈ p.entries) (hk : e.term.kind = .high)
    (calm : (between n f zs o s t (x₀, e.term.l) (x₁, e.term.w)).length ≤ S) :
    Cert (gridAt n f zs o t) x₀ x₁ e.term (layersS B ws e.pts).val.2 := by
  have sG := sorted_gridAt n f zs o s
  have sZ : Sorted Z := hZ ▸ sorted_box _ _ sG
  have ok := h.entry e he
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ok.bounds
  -- the points of the term are those of the rectangle of its span
  have pts : e.pts = span (gridAt n f zs o s) x₀ x₁ e.term.l e.term.w := by
    rw [ok.pts, hZ]
    unfold BelowHalf.band span boxOf
    rw [List.filter_filter]
    refine List.filter_congr fun z _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [WaveLIS.interior, decide_eq_true_eq, Bool.and_eq_true]
    omega
  have local' : ∀ {i j : ℤ}, a ≤ i → j ≤ b → strip Z x₀ x₁ i j = strip (gridAt n f zs o s) x₀ x₁ i j := fun hi hj => by
    rw [hZ]; exact score_box ⟨le_rfl, hi⟩ ⟨le_rfl, hj⟩
  have eH : strip Z x₀ x₁ e.term.l e.term.w = height e.pts := by rw [local' b1 b4, pts]; rfl
  have big := (ok.high hk).1
  rw [eH] at big
  have big' : B * S ≤ height e.pts := by exact_mod_cast big
  refine cert_of_draws (by rw [ok.pts]; exact sorted_band sZ _ _) ws fun i j hij => ?_
  have old := h.old sZ he hk hij
  rw [eH, local' (b1.trans hij.1) (hij.2.2.2.1.trans b4)] at old
  have fit : Fit B (gridAt n f zs o s) (gridAt n f zs o t) x₀ x₁ e.term.l e.term.w i j :=
    ⟨hij.1, hij.2.2.2.1, by rw [← pts]; omega, by rw [← pts]; exact old, _, apart_dates hz o hs _ _,
      by rw [← pts]; exact (Nat.mul_le_mul_left B calm).trans big'⟩
  have g2 : 2 * (n : ℤ) < gridN n := by unfold gridN; push_cast; omega
  obtain ⟨i1, i2, i3, i4, i5⟩ := hij
  have r := good o s t (hs.trans ht) ht x₀ x₁ e.term.l e.term.w i j ⟨hx.1, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ fit
  rw [Fails, not_le, ← pts] at r
  exact r

end RangeLIS.BelowHalf.Odds
