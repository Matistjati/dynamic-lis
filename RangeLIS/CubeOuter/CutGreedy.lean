module

public import RangeLIS.CubeOuter.Contracts

/-!
# The greedy cuts as a list, and `StripStmt`

**Proved here, with no hypotheses:** `stripStmt : StripStmt`.

`DirectLIS.Fixed.pairs` finds the cuts by searching the labels of the whole grid, from `bottom Y` to `top Y`. Here the cuts between the two ends
are a list, described by a relation `Cuts` that determines it (`Cuts.unique`); `greedy_cuts` links it to the reference program. The windows are
read off this list with infinite ends (`wpairs`, `image_wins`), so neither `bottom` nor `top` matters: the relation, and with it the windows,
depends on the points of the strip only. The counted program computes the same list from the sorted points (`CutPass.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS

namespace O2

variable {Y : Grid} {l r a b a' b' d : ℤ} {cap k : ℕ} {H : ℤ → ℤ → ℕ} {es es' : List ℤ}

/-! ### Heights of slices -/

/-- Only the points of the strip matter, and only the ends that they see. -/
theorem slice_congr {Y' : Grid} (h : Y'.filter (fun z => decide (l < z.1 ∧ z.1 ≤ r)) = Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r))
    (e : ∀ z ∈ Y, l < z.1 → z.1 ≤ r → (a' < z.2 ∧ z.2 ≤ b' ↔ a < z.2 ∧ z.2 ≤ b)) : slice Y' l r a' b' = slice Y l r a b := by
  have key (X : Grid) (i j : ℤ) : X.filter (WaveLIS.interior (l, i) (r, j)) =
      (X.filter fun z => decide (l < z.1 ∧ z.1 ≤ r)).filter fun z => decide (i < z.2 ∧ z.2 ≤ j) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro z _
    simp only [WaveLIS.interior, ← Bool.decide_and]
    exact decide_eq_decide.mpr ⟨fun h => ⟨⟨h.2.1, h.2.2.2⟩, h.1, h.2.2.1⟩, fun h => ⟨h.2.1, h.1.1, h.2.2, h.1.2⟩⟩
  unfold slice height score
  rw [key Y', key Y, h]
  refine congrArg (fun L : Grid => ((lis (L.map Prod.snd) : ℤ)).toNat) (List.filter_congr fun z m => ?_)
  obtain ⟨m, s⟩ := List.mem_filter.mp m
  have s := of_decide_eq_true s
  exact decide_eq_decide.mpr (e z m s.1 s.2)

theorem slice_zero (h : b ≤ a) : slice Y l r a b = 0 := by
  have : Y.filter (WaveLIS.interior (l, a) (r, b)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z _
    simp only [WaveLIS.interior, decide_eq_true_eq]
    omega
  unfold slice height score
  rw [this]; rfl

/-- Where the height reaches the cap there is a point of the strip. -/
theorem cut_point (hY : Sorted Y) (ad : a < d) (eq : slice Y l r a d = cap)
    (prev : ∀ y, a ≤ y → y < d → slice Y l r a y < cap) : ∃ z ∈ Y, l < z.1 ∧ z.1 ≤ r ∧ z.2 = d := by
  obtain ⟨C, fit, e⟩ := optimal hY (l, a) (r, d)
  by_contra! no
  have low : C.length ≤ slice Y l r a (d - 1) := by
    apply height_lower hY
    refine ⟨fit.1, fun z m => ?_⟩
    obtain ⟨inside, lo, hi⟩ := fit.2 z m
    have := no z inside lo.1 hi.1
    have h2 : z.2 ≤ d := hi.2
    exact ⟨inside, lo, hi.1, show z.2 ≤ d - 1 by omega⟩
  have := prev (d - 1) (by omega) (by omega)
  have eq' : height Y (l, a) (r, d) = cap := eq
  omega

/-! ### The cuts between the ends -/

/-- The greedy cuts after `a`, below `b`: while more than `cap` is left, cut where the height reaches `cap`. -/
inductive Cuts (H : ℤ → ℤ → ℕ) (cap : ℕ) (b : ℤ) : ℤ → List ℤ → Prop where
  | last {a : ℤ} : H a b ≤ cap → Cuts H cap b a []
  | next {a d : ℤ} {es : List ℤ} : cap < H a b → a < d → H a d = cap → (∀ y, a ≤ y → y < d → H a y < cap) →
      Cuts H cap b d es → Cuts H cap b a (d :: es)

theorem Cuts.unique (h : Cuts H cap b a es) : ∀ {es'}, Cuts H cap b a es' → es = es' := by
  induction h with
  | last le =>
    intro es' h'
    cases h' with
    | last _ => rfl
    | next lt => omega
  | @next a d es lt ad eq prev _ ih =>
    intro es' h'
    cases h' with
    | last le => omega
    | @next _ d' es' _ ad' eq' prev' rest =>
      have : d = d' := by
        rcases lt_trichotomy d d' with h | h | h
        · have := prev' d ad.le h; omega
        · exact h
        · have := prev d' ad'.le h; omega
      subst this
      rw [ih rest]

theorem Cuts.sorted (h : Cuts H cap b a es) : (a :: es).Pairwise (· < ·) := by
  induction h with
  | last _ => simp
  | @next a d es _ ad _ _ _ ih =>
    refine List.pairwise_cons.mpr ⟨fun x m => ?_, ih⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ad
    · exact ad.trans ((List.pairwise_cons.mp ih).1 x m)

/-- Every cut is a value of the strip. -/
theorem Cuts.value (hY : Sorted Y) (h : Cuts (slice Y l r) cap b a es) : ∀ d ∈ es, ∃ z ∈ Y, l < z.1 ∧ z.1 ≤ r ∧ z.2 = d := by
  induction h with
  | last _ => simp
  | next _ ad eq prev _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact cut_point hY ad eq prev
    · exact ih x m

/-- The ends may be moved where there are no points, and the points outside the strip may be changed. -/
theorem Cuts.move {Y' : Grid} (hY : Sorted Y) (hc : 0 < cap)
    (h : Y'.filter (fun z => decide (l < z.1 ∧ z.1 ≤ r)) = Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r))
    (lo : ∀ z ∈ Y, l < z.1 → z.1 ≤ r → a < z.2 ∧ a' < z.2) (hi : ∀ z ∈ Y, l < z.1 → z.1 ≤ r → z.2 ≤ b ∧ z.2 ≤ b')
    (ch : Cuts (slice Y l r) cap b a es) : Cuts (slice Y' l r) cap b' a' es := by
  have low (y : ℤ) : slice Y' l r a' y = slice Y l r a y := slice_congr h fun z m p q => by have := lo z m p q; omega
  have same (x y : ℤ) : slice Y' l r x y = slice Y l r x y := slice_congr h fun z m p q => Iff.rfl
  have high (x : ℤ) : slice Y' l r x b' = slice Y l r x b := slice_congr h fun z m p q => by have := hi z m p q; omega
  have tail : ∀ {x : ℤ} {es : List ℤ}, Cuts (slice Y l r) cap b x es → Cuts (slice Y' l r) cap b' x es := by
    intro x es ch
    induction ch with
    | last le => exact .last (by rw [high]; exact le)
    | next lt ad eq prev _ ih => exact .next (by rw [high]; exact lt) ad (by rw [same]; exact eq) (fun y p q => by rw [same]; exact prev y p q) ih
  have ends : slice Y' l r a' b' = slice Y l r a b := by rw [high, ← same, low]
  cases ch with
  | last le => exact .last (by rw [ends]; exact le)
  | @next _ d es lt ad eq prev rest =>
    obtain ⟨z, m, p, q, rfl⟩ := cut_point hY ad eq prev
    refine .next (by rw [ends]; exact lt) (lo z m p q).2 (by rw [low]; exact eq) (fun y _ yd => ?_) (tail rest)
    rw [low]
    rcases le_or_gt a y with ay | ya
    · exact prev y ay yd
    · rw [slice_zero ya.le]; exact hc

/-- The cuts of the reference program. -/
theorem greedy_cuts (hY : Sorted Y) (hc : 0 < cap) : ∀ (n : ℕ) (a : ℤ), (Fixed.remaining Y a).card ≤ n →
    let g := Fixed.greedy Y l r cap b n a
    ∃ es, Cuts (slice Y l r) cap b a es ∧ g.1 :: g.2 = es ++ [b] := by
  intro n
  induction n with
  | zero =>
    intro a fuel
    refine ⟨[], .last ?_, rfl⟩
    by_contra! high
    have := (Fixed.cut hY hc high).2.2.2.1
    omega
  | succ n ih =>
    intro a fuel
    rw [Fixed.greedy]
    split_ifs with h
    · exact ⟨[], .last h, rfl⟩
    obtain ⟨ad, eq, prev, lt, _⟩ := Fixed.cut hY hc (lt_of_not_ge h)
    obtain ⟨es, ch, e⟩ := ih _ (Nat.le_of_lt_succ (lt.trans_le fuel))
    exact ⟨_ :: es, .next (lt_of_not_ge h) ad eq prev ch, by simpa using e⟩

theorem cuts_exist (hY : Sorted Y) (hc : 0 < cap) (l r : ℤ) :
    ∃ es, Cuts (slice Y l r) cap (Fixed.top Y) (Fixed.bottom Y) es ∧
      let g := Fixed.greedy Y l r cap (Fixed.top Y) (Fixed.labels Y).card (Fixed.bottom Y)
      g.1 :: g.2 = es ++ [Fixed.top Y] :=
  greedy_cuts hY hc _ _ (Finset.card_filter_le _ _)

/-! ### Windows from cuts -/

/-- The windows: pairs of neighbouring chunks, or the only chunk. -/
def wpairs (a : Option ℤ) : List ℤ → List (Option ℤ × Option ℤ)
  | [] => [(a, none)]
  | [_] => [(a, none)]
  | c :: d :: es => (a, some d) :: wpairs (some c) (d :: es)

def mkWin (k : ℕ) (u : Option ℤ × Option ℤ) : Win := ⟨u.1, u.2, k⟩

/-- The end `a` of a window, infinite if it is the first cut. -/
def lowEnd (Y : Grid) (a : ℤ) : Option ℤ := if a ≤ Fixed.bottom Y then none else some a

theorem image_adjacent (k : ℕ) (mid : ∀ e ∈ es, Fixed.bottom Y < e ∧ e < Fixed.top Y) : ∀ (a g : ℤ) (gs : List ℤ), g :: gs = es ++ [Fixed.top Y] →
    (adjacent a g gs).image (Win.of Y k) = ((wpairs (lowEnd Y a) es).map (mkWin k)).toFinset := by
  induction es with
  | nil =>
    intro a g gs e
    obtain ⟨rfl, rfl⟩ : g = Fixed.top Y ∧ gs = [] := by simpa using e
    simp [adjacent, wpairs, Win.of, mkWin, lowEnd]
  | cons c es ih =>
    intro a g gs e
    obtain ⟨rfl, e'⟩ : g = c ∧ gs = es ++ [Fixed.top Y] := by simpa using e
    clear e
    have mg := mid g (by simp)
    cases es with
    | nil =>
      have : gs = [Fixed.top Y] := by simpa using e'
      subst this
      simp [adjacent, wpairs, Win.of, mkWin, lowEnd]
    | cons d es =>
      subst e'
      have md := mid d (by simp)
      have := ih (fun e m => mid e (List.mem_cons_of_mem _ m)) g d (es ++ [Fixed.top Y]) rfl
      have low : lowEnd Y g = some g := ite_eq_right (not_le.mpr mg.1)
      rw [low] at this
      rw [List.cons_append, adjacent, ite_eq_right (by simp), Finset.image_insert, this, wpairs, List.map_cons, List.toFinset_cons]
      congr 1
      simp [Win.of, mkWin, lowEnd, not_le.mpr md.2]

/-- **The windows of a scale from the cuts.** -/
theorem image_wins (hY : Sorted Y) (hc : 0 < cap) (k : ℕ) (ch : Cuts (slice Y l r) cap (Fixed.top Y) (Fixed.bottom Y) es) :
    (Fixed.pairs Y l r cap).image (Win.of Y k) = ((wpairs none es).map (mkWin k)).toFinset := by
  obtain ⟨es', ch', e⟩ := cuts_exist hY hc l r
  obtain rfl := ch.unique ch'
  have mid : ∀ e ∈ es, Fixed.bottom Y < e ∧ e < Fixed.top Y := by
    intro e m
    obtain ⟨z, mz, _, _, rfl⟩ := ch.value hY e m
    exact Fixed.label_span mz
  have := image_adjacent k mid (Fixed.bottom Y) _ _ e
  rwa [show lowEnd Y (Fixed.bottom Y) = none from ite_eq_left le_rfl] at this

end O2

open O2

theorem stripStmt : StripStmt := by
  intro T M Y l r hY hT
  unfold winsOf
  apply Finset.biUnion_congr rfl
  intro k _
  have hc : 0 < 400 * (T * 2 ^ k) := by positivity
  obtain ⟨es, ch, _⟩ := cuts_exist hY hc l r
  rw [image_wins hY hc k ch]
  refine image_wins (hY.filter _) hc k (ch.move hY hc ?_ ?_ ?_)
  · rw [List.filter_filter]; simp
  all_goals
    intro z m p q
    have m' : z ∈ Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r) := List.mem_filter.mpr ⟨m, by simp [p, q]⟩
    have h := Fixed.label_span m
    have h' := Fixed.label_span m'
    omega

end DynLIS.CubeOuter
