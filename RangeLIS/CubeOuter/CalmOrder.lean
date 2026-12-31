module

public import RangeLIS.CubeOuter.CalmTable
public import RangeLIS.CubeOuter.Contracts

/-!
# The windows of a block: their order, and how many there are

* `win_order`: of two windows of one scale the one that starts first also ends first; windows with the same start are equal.
* `win_heavy`: a window is unbounded on both sides, or it has at least `T 2^k` points, because it contains a whole chunk.
* `count_scale`, `count_wins`: with `LoadStmt`, at most `3 M / (T 2^k)` windows of scale `k`, so at most `6 M²` in all.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O5

open WaveLIS DirectLIS CubeBlock

variable {T M : ℕ} {X Y : Grid} {l r a b d : ℤ} {cap : ℕ} {es : List ℤ} {w w' : Win}

/-! ### Pairs of neighbouring chunks -/

theorem adjacent_reach {H : ℤ → ℤ → ℕ} (h : Chunks H cap a b d es) : ∀ u ∈ adjacent a d es, d ≤ u.2 := by
  induction h with
  | last _ _ =>
    intro u m
    obtain rfl := Finset.mem_singleton.mp m
    exact le_rfl
  | @next a b d e es _ _ _ tail ih =>
    intro u m
    rw [adjacent, Finset.mem_insert] at m
    rcases m with rfl | m
    · exact tail.head.1
    · split_ifs at m
      · contradiction
      · exact tail.head.1.trans (ih u m)

theorem adjacent_order {H : ℤ → ℤ → ℕ} (h : Chunks H cap a b d es) : ∀ u ∈ adjacent a d es, ∀ v ∈ adjacent a d es,
    u = v ∨ (u.1 < v.1 ∧ u.2 ≤ v.2) ∨ (v.1 < u.1 ∧ v.2 ≤ u.2) := by
  induction h with
  | last _ _ =>
    intro u m v m'
    exact Or.inl ((Finset.mem_singleton.mp m).trans (Finset.mem_singleton.mp m').symm)
  | @next a b d e es ad _ _ tail ih =>
    intro u m v m'
    rw [adjacent, Finset.mem_insert] at m m'
    have far : ∀ u ∈ (if es = [] then ∅ else adjacent d e es), a < u.1 ∧ e ≤ u.2 := by
      intro u m
      split_ifs at m
      · contradiction
      · exact ⟨ad.trans_le (Fixed.inside tail u m).1, adjacent_reach tail u m⟩
    rcases m with rfl | m <;> rcases m' with rfl | m'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (far v m'))
    · exact Or.inr (Or.inr (far u m))
    · split_ifs at m m'
      · contradiction
      · exact ih u m v m'

theorem adjacent_heavy (hX : Sorted X) (h : Chunks (slice X l r) cap a b d es) : ∀ u ∈ adjacent a d es, u = (a, b) ∨ cap ≤ slice X l r u.1 u.2 := by
  induction h with
  | last _ _ => intro u m; exact Or.inl (Finset.mem_singleton.mp m)
  | @next a b d e es _ eq _ tail ih =>
    intro u m
    rw [adjacent, Finset.mem_insert] at m
    rcases m with rfl | m
    · exact Or.inr (eq.symm.le.trans (height_mono hX ⟨le_rfl, le_rfl⟩ ⟨le_rfl, tail.head.1⟩))
    · split_ifs at m with he
      · contradiction
      · rcases ih u m with rfl | h
        · refine Or.inr ?_
          have c := tail.head.2.2.2.resolve_left fun h => he h.1
          exact c.symm.le.trans (height_mono hX ⟨le_rfl, le_rfl⟩ ⟨le_rfl, tail.head.2.1⟩)
        · exact Or.inr h

/-! ### Windows -/

theorem mem_wins : w ∈ winsOf T M Y l r ↔ ∃ k ∈ scales T M, ∃ u ∈ Fixed.pairs Y l r (400 * (T * 2 ^ k)), Win.of Y k u = w := by
  simp [winsOf]

theorem pairs_chunks (hY : Sorted Y) (hc : 0 < cap) (l r : ℤ) : ∃ d es, Fixed.pairs Y l r cap = adjacent (Fixed.bottom Y) d es ∧
    Chunks (slice Y l r) cap (Fixed.bottom Y) (Fixed.top Y) d es :=
  ⟨_, _, rfl, Fixed.greedy_chunks hY hc (Fixed.span Y) (Finset.card_filter_le (Fixed.labels Y) fun u => Fixed.bottom Y < u)⟩

theorem win_scale (h : w ∈ winsOf T M Y l r) (ht : 0 < T) : T * 2 ^ w.k ≤ M := by
  obtain ⟨k, hk, u, _, rfl⟩ := mem_wins.1 h
  exact (mem_scales ht).1 hk

/-- Tiles of a roof. -/
theorem win_order (hY : Sorted Y) (ht : 0 < T) (h : w ∈ winsOf T M Y l r) (h' : w' ∈ winsOf T M Y l r) (hk : w.k = w'.k)
    (hs : startLe w w' = true) : (startLe w' w = true → w = w') ∧ ∀ j, reaches w j = true → reaches w' j = true := by
  obtain ⟨k, _, u, hu, rfl⟩ := mem_wins.1 h
  obtain ⟨k', _, u', hu', rfl⟩ := mem_wins.1 h'
  obtain rfl : k = k' := hk
  obtain ⟨d, es, e, ch⟩ := pairs_chunks (cap := 400 * (T * 2 ^ k)) hY (by positivity) l r
  rw [e] at hu hu'
  have b1 := (Fixed.inside ch u hu).1
  have b2 := (Fixed.inside ch u' hu').1
  rcases adjacent_order ch u hu u' hu' with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => rfl, fun _ h => h⟩
  · constructor
    · intro hs'
      exfalso
      simp only [startLe, Win.of, show ¬ u'.1 ≤ Fixed.bottom Y by omega, ite_false] at hs'
      split_ifs at hs' with h3
      simp at hs'
      omega
    · intro j
      simp only [reaches, Win.of]
      split_ifs <;> simp <;> omega
  · exfalso
    simp only [startLe, Win.of, show ¬ u.1 ≤ Fixed.bottom Y by omega, ite_false] at hs
    split_ifs at hs with h3
    simp at hs
    omega

theorem slice_le_pts (Y : Grid) (k : ℕ) (u : ℤ × ℤ) : slice Y l r u.1 u.2 ≤ ((Win.of Y k u).pts Y l r).length := by
  have e : (Y.filter (WaveLIS.interior (l, u.1) (r, u.2))).Sublist ((Win.of Y k u).pts Y l r) := by
    unfold Win.pts
    apply List.monotone_filter_right
    intro z hz
    simp only [WaveLIS.interior, decide_eq_true_eq] at hz
    refine Bool.and_eq_true_iff.2 ⟨decide_eq_true ⟨hz.1, hz.2.2.1⟩, decide_eq_true ⟨fun a ha => ?_, fun b hb => ?_⟩⟩
    all_goals simp only [Win.of] at *
    · split_ifs at ha <;> simp at ha
      omega
    · split_ifs at hb <;> simp at hb
      omega
  refine le_trans ?_ e.length_le
  change (WaveLIS.score Y (l, u.1) (r, u.2)).toNat ≤ _
  unfold score
  rw [Int.toNat_natCast]
  exact (lis_le_length _).trans (by rw [List.length_map])

theorem win_heavy (hY : Sorted Y) (ht : 0 < T) (h : w ∈ winsOf T M Y l r) :
    (w.a = none ∧ w.b = none) ∨ T * 2 ^ w.k ≤ (w.pts Y l r).length := by
  obtain ⟨k, _, u, hu, rfl⟩ := mem_wins.1 h
  obtain ⟨d, es, e, ch⟩ := pairs_chunks (cap := 400 * (T * 2 ^ k)) hY (by positivity) l r
  rw [e] at hu
  rcases adjacent_heavy hY ch u hu with rfl | h
  · left; simp [Win.of]
  · right
    have := slice_le_pts (l := l) (r := r) Y k u
    change T * 2 ^ k ≤ _
    omega

/-- The points of all windows of a scale, and `T 2^k` more for each window. -/
theorem mass_scale (load : LoadStmt) (hY : Sorted Y) (ht : 0 < T) (lr : l ≤ r) (hM : (r - l).toNat ≤ M) (k : ℕ) :
    (((winsOf T M Y l r).filter fun w => w.k = k).sum fun w => (w.pts Y l r).length + T * 2 ^ w.k) ≤ 5 * M := by
  set W := (winsOf T M Y l r).filter fun w => w.k = k with hW
  rcases W.eq_empty_or_nonempty with h0 | ⟨w₀, hw₀⟩
  · rw [h0]; simp
  have hs : T * 2 ^ k ≤ M := by
    have h := Finset.mem_filter.1 hw₀
    rw [← h.2]; exact win_scale h.1 ht
  have h1 : (W.filter fun w => w.a = none ∧ w.b = none).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro w h w' h'
    simp only [hW, Finset.mem_filter] at h h'
    cases w; cases w'
    simp_all
  have h2 : W.sum (fun w => T * 2 ^ w.k) ≤ W.sum (fun w => (w.pts Y l r).length) +
      (W.filter fun w => w.a = none ∧ w.b = none).card * (T * 2 ^ k) := by
    rw [← smul_eq_mul (_ : ℕ), ← Finset.sum_const, Finset.sum_filter (s := W), ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w hw
    have h := Finset.mem_filter.1 hw
    rcases win_heavy hY ht h.1 with g | g
    · rw [ite_eq_left g, h.2]; exact Nat.le_add_left _ _
    · exact g.trans (Nat.le_add_right _ _)
  have h3 := load T M k Y l r hY ht lr
  rw [← hW] at h3
  rw [Finset.sum_add_distrib]
  have h4 : (W.filter fun w => w.a = none ∧ w.b = none).card * (T * 2 ^ k) ≤ 1 * M := Nat.mul_le_mul h1 hs
  omega

theorem scales_card (T M : ℕ) : (scales T M).card ≤ lg M := by
  have := (Finset.card_filter_le (Finset.range (Nat.log 2 M + 1)) fun k => T * 2 ^ k ≤ M).trans_eq (Finset.card_range _)
  have h : Nat.log 2 M ≤ Nat.log 2 (M + 2) := Nat.log_mono_right (by omega)
  unfold scales lg; omega

theorem mass_wins (load : LoadStmt) (hY : Sorted Y) (ht : 0 < T) (lr : l ≤ r) (hM : (r - l).toNat ≤ M) :
    ((winsOf T M Y l r).sum fun w => (w.pts Y l r).length + T * 2 ^ w.k) ≤ lg M * (5 * M) := by
  have hm : ∀ w ∈ winsOf T M Y l r, w.k ∈ scales T M := fun w hw => (mem_scales ht).2 (win_scale hw ht)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  calc _ ≤ ∑ _k ∈ scales T M, 5 * M := Finset.sum_le_sum fun k _ => mass_scale load hY ht lr hM k
    _ = (scales T M).card * (5 * M) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (scales_card T M)

theorem count_wins (load : LoadStmt) (hY : Sorted Y) (ht : 0 < T) (lr : l ≤ r) (hM : (r - l).toNat ≤ M) :
    (winsOf T M Y l r).card ≤ lg M * (5 * M) := by
  refine le_trans ?_ (mass_wins load hY ht lr hM)
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro w _
  have : 0 < T * 2 ^ w.k := by positivity
  omega

end DynLIS.CubeOuter.O5
