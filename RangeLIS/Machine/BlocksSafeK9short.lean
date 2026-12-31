import RangeLIS.Machine.BlocksSafeFrame
import RangeLIS.Machine.BlocksSafeK6g
import RangeLIS.Machine.BlocksSafeToggle

/-!
# The numbers of an operation fit: the short index of a strip

The strip has `n`, its ends and its width up to `P` (`K9.Room`), and there are at most `m` points. After at most `k` events (`K9.Short P m k s`) the numbers of the index are up to `K9.cap P m` and its sums up to
`K9.grown P m k`. For each of the three operations, from the one hypothesis `Room` on the setting:

* `short_build`: safe, for points up to `P`. The end `W.a` of the window is only stored.
* `short_read`: safe, for **any** thresholds (they are clamped). `short_near`: the answer is at most `40 (cap + 1) ^ 2 (grown + 1)`, for all arguments.
* `short_event`: safe, for a point up to `P`. `short_event_near`: it returns at most `2 cap + 4` bands, with numbers up to `3 cap`, for any point.

Not said: that the points of the index are those of a real array, or how many steps the operations take.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS C.DynLIS.CubeBlock RangeLIS.Steps

variable {σ : Setting} {A B D P : ℤ} {m n k : ℕ} {l r : ℤ} {F : DynLIS.CubeBlock.K9.Frame}

/-! ### Build and reading -/

/-- **A new short index.** -/
theorem short_build (R : Room σ (DynLIS.CubeBlock.K9.cap P m) (4 * m)) {l r : ℤ} (h : DynLIS.CubeBlock.K9.Room P n l r) (W : Win) {Z : List WaveLIS.Point} (hZ : ∀ z ∈ Z, Nums.pt P z) (lZ : Z.length ≤ m) : Own.shortBuild σ n l r W Z := by
  have G := R.frame h
  have q := G.sq; have p := G.one; have far := G.far; have t := far_top σ
  have c := cap_sq (P := P) (m := m)
  have s := DynLIS.CubeBlock.K9.size_edge h.num
  have cm : (m : ℤ) ≤ DynLIS.CubeBlock.K9.cap P m := by
    unfold DynLIS.CubeBlock.K9.cap
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ P ^ 2 by omega) (Nat.cast_nonneg (α := ℤ) m)
    nlinarith
  rintro _ rfl -
  refine ⟨mapL_safe σ fun z hz => G.point_safe (hZ z hz), size_safe R h, G.X_safe, G.Y_safe, fun _ _ _ x hx => ⟨G.X_safe, G.Y_safe, ?_⟩, ?_⟩
  · have y := abs_le.1 G.Y_near
    have x' := abs_le.1 (R.half.1 hx)
    fits
  · rintro _ rfl
    refine strip_build R (by omega) (G.X_near.trans (by omega)) (G.Y_near.trans (by omega)) (.inl rfl) (.inr (.inl ⟨DynLIS.CubeBlock.K9.frame n l r, ?_, rfl⟩)) (by rw [val_mapL, List.length_map]; have : (Z.length : ℤ) ≤ m := (by exact_mod_cast lZ); omega)
    exact ⟨G.m.trans (by omega), by have := h.num; change |(n : ℤ) + 1| ≤ _; rw [abs_le]; omega, G.l.trans (by omega)⟩

/-- **Reading.** Any thresholds: they are clamped. -/
theorem short_read (R : Room σ (DynLIS.CubeBlock.K9.cap P m) (DynLIS.CubeBlock.K9.grown P m k)) {l r : ℤ} (h : DynLIS.CubeBlock.K9.Room P n l r) {s : ShortT} (hs : DynLIS.CubeBlock.K9.Short P m k s) (i j : ℤ) : Own.shortRead σ n l r s i j := by
  have G := R.frame h
  have q := G.sq; have p := G.one; have far := G.far; have t := far_top σ
  have x := abs_le.1 G.X_near
  have a := G.key_near i
  have b := abs_le.1 (G.key_near j)
  rintro _ rfl - -
  exact ⟨G.key_safe i, G.key_safe j, G.X_safe, by fits, strip_read R hs.strip (by omega) (abs_le.2 (by omega))⟩

/-- A strip of any setting: only the size of the numbers is used. -/
theorem short_near {l r : ℤ} (h : DynLIS.CubeBlock.K9.Room P n l r) {s : ShortT} (hs : DynLIS.CubeBlock.K9.Short P m k s) (i j : ℤ) :
    |((shortsAt n l r).read s i j).val| ≤ 40 * (DynLIS.CubeBlock.K9.cap P m + 1) ^ 2 * (DynLIS.CubeBlock.K9.grown P m k + 1) := by
  have G := frame_near h
  have q := G.sq; have p := G.one
  have x := abs_le.1 G.X_near
  have c := cap_sq (P := P) (m := m)
  have b := abs_le.1 (G.key_near j)
  have g := DynLIS.CubeBlock.K9.grown_pos (P := P) (m := m) (k := k)
  have a : |(DynLIS.CubeBlock.K9.frame n l r).key ((DynLIS.CubeBlock.K9.frame n l r).clamp j) - (DynLIS.CubeBlock.K9.frame n l r).X| ≤ 24 * P ^ 2 := abs_le.2 (by omega)
  refine (strip_read_near (by omega) g hs.strip _ _).trans ?_
  have := G.key_near i
  have e := mul_nonneg (sq_nonneg (DynLIS.CubeBlock.K9.cap P m + 1)) g
  nlinarith

/-! ### An event -/

theorem next_near {u v e e' : ℤ} (hu : |u| ≤ D) (hv : |v| ≤ D) (he : |e| ≤ D) (he' : |e'| ≤ D) : |DynLIS.CubeBlock.K9.nextU u v e'| ≤ D ∧ |DynLIS.CubeBlock.K9.nextV u v e' e| ≤ D := by
  unfold DynLIS.CubeBlock.K9.nextU DynLIS.CubeBlock.K9.nextV
  constructor <;> split_ifs <;> assumption

/-- The sweep over the pairs of moved cells. -/
theorem sweep9_safe (G : FrameIn σ P F) (hD : D ≤ Far σ) (a : Option ℤ) {ms : List (ℤ × ℤ × ℤ)} (hm : ∀ x ∈ ms, |x.1| + 1 ≤ D ∧ |x.2.1| ≤ D ∧ |x.2.2| ≤ D) {c u v : ℤ} (hc : |c| ≤ D) (hu : |u| ≤ D) (hv : |v| ≤ D) :
    K9.sweepS.Safe σ F a ms c u v := by
  refine ⟨fun F' _ ms c u v => F' = F ∧ (∀ x ∈ ms, |x.1| + 1 ≤ D ∧ |x.2.1| ≤ D ∧ |x.2.2| ≤ D) ∧ |c| ≤ D ∧ |u| ≤ D ∧ |v| ≤ D, ⟨rfl, hm, hc, hu, hv⟩, ?_⟩
  rintro F a ms c u v ⟨rfl, hm, hc, hu, hv⟩
  have t := far_top σ
  refine ⟨?_, ?_, ?_⟩
  · rintro x xs rfl
    obtain ⟨h1, h2, h3⟩ := hm x List.mem_cons_self
    obtain ⟨n1, n2⟩ := next_near hu hv h3 h2
    exact ⟨rfl, fun y hy => hm y (List.mem_cons_of_mem _ hy), (abs_add_le _ _).trans (by rw [abs_one]; exact h1), n1, n2⟩
  · rintro x xs rfl
    have h1 := (hm x List.mem_cons_self).1
    exact fit_abs ((abs_add_le _ _).trans (by rw [abs_one]; have := far_pos (σ := σ); omega))
  · rintro x xs rfl
    have h1 := (hm x List.mem_cons_self).1
    exact G.strip_safe a (hc.trans hD) (by omega) (hu.trans hD) (hv.trans hD)

/-- The numbers of a pair are those of two moves, and there is a pair for each move at most. -/
theorem pairs_near : ∀ {a b : List (ℤ × ℤ × ℤ)}, (∀ x ∈ a, Three D x) → (∀ x ∈ b, Three D x) →
    (∀ x ∈ (DynLIS.CubeBlock.K9.pairS a b).val, Three D x) ∧ (DynLIS.CubeBlock.K9.pairS a b).val.length ≤ a.length
  | [], b => fun _ _ => by rw [DynLIS.CubeBlock.K9.pairS]; simp only [val_bind, val_pure]; exact ⟨fun _ h => (List.not_mem_nil h).elim, le_rfl⟩
  | x :: a, [] => fun _ _ => by rw [DynLIS.CubeBlock.K9.pairS]; simp only [val_bind, val_pure]; exact ⟨fun _ h => (List.not_mem_nil h).elim, Nat.zero_le _⟩
  | x :: a, y :: b => fun ha hb => by
    have ih := pairs_near (fun z hz => ha z (List.mem_cons_of_mem _ hz)) (fun z hz => hb z (List.mem_cons_of_mem _ hz))
    have h1 := ha x List.mem_cons_self
    have h2 := hb y List.mem_cons_self
    rw [DynLIS.CubeBlock.K9.pairS]; simp only [val_bind, val_pure]
    refine ⟨fun z hz => ?_, by simpa using ih.2⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨h1.2.2, h1.1, h2.1⟩
    · exact ih.1 z hz

/-- The bands of the sweep. -/
theorem sweep9_in (G : FrameNear P F) {a : Option ℤ} (ha : ∀ x, a = some x → |x| ≤ D) : ∀ {ms : List (ℤ × ℤ × ℤ)}, (∀ x ∈ ms, |x.1| + 1 ≤ D ∧ |x.2.1| ≤ D ∧ |x.2.2| ≤ D) → ∀ {c u v : ℤ}, |c| ≤ D → |u| ≤ D → |v| ≤ D →
    (∀ b ∈ (DynLIS.CubeBlock.K9.sweepS F a ms c u v).val, BandIn (D + 3 * P + 3) b) ∧ (DynLIS.CubeBlock.K9.sweepS F a ms c u v).val.length ≤ ms.length
  | [] => fun _ _ _ _ _ _ _ => by rw [DynLIS.CubeBlock.K9.sweepS]; simp only [val_bind, val_pure]; exact ⟨fun _ h => (List.not_mem_nil h).elim, le_rfl⟩
  | x :: ms => fun hm c u v hc hu hv => by
    obtain ⟨h1, h2, h3⟩ := hm x List.mem_cons_self
    obtain ⟨n1, n2⟩ := next_near hu hv h3 h2
    have ih := sweep9_in G ha (fun y hy => hm y (List.mem_cons_of_mem _ hy)) (c := x.1 + 1) ((abs_add_le _ _).trans (by rw [abs_one]; exact h1)) n1 n2
    have s := G.strip_in ha hc (show |x.1| ≤ D by omega) hu hv
    rw [DynLIS.CubeBlock.K9.sweepS]; simp only [val_bind]
    split
    · simp only [val_pure]; exact ⟨ih.1, ih.2.trans (by simp)⟩
    · rename_i b e
      simp only [val_pure]
      refine ⟨fun y hy => ?_, by simpa using ih.2⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact s _ e
      · exact ih.1 y hy

theorem turn_three {l : List (ℤ × ℤ × ℤ)} (h : ∀ x ∈ l, Three D x) (add : Bool) : ∀ x ∈ l.map (fun m : ℤ × ℤ × ℤ => if add then m else (m.1, m.2.2, m.2.1)), Three D x := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  cases add
  · exact ⟨(h y hy).1, (h y hy).2.2, (h y hy).2.1⟩
  · exact h y hy

/-- The pairs of an event: both sorted lists have the numbers of the moves. -/
theorem event_pairs {l : List (ℤ × ℤ × ℤ)} (h : ∀ x ∈ l, Three D x) (le le' : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → Bool) (k : ℕ) :
    (∀ x ∈ (DynLIS.CubeBlock.K9.pairS (msort le k l).1 (msort le' k l).1).val, Three D x) ∧ (DynLIS.CubeBlock.K9.pairS (msort le k l).1 (msort le' k l).1).val.length ≤ l.length := by
  have p := pairs_near (fun x hx => h x ((msort_perm le k l).mem_iff.1 hx)) (fun x hx => h x ((msort_perm le' k l).mem_iff.1 hx))
  exact ⟨p.1, p.2.trans (msort_perm le k l).length_eq.le⟩

/-- **An event**: a point comes or goes. -/
theorem short_event (R : Room σ (DynLIS.CubeBlock.K9.cap P m) (DynLIS.CubeBlock.K9.grown P m (k + 1))) {l r : ℤ} (h : DynLIS.CubeBlock.K9.Room P n l r) {s : ShortT} (hs : DynLIS.CubeBlock.K9.Short P m k s) {z : WaveLIS.Point} (hz : Nums.pt P z) (add : Bool) : Own.shortEvent σ n l r s z add := by
  have G := R.frame h
  have q := G.sq; have p := G.one; have far := G.far; have t := far_top σ
  have c := cap_sq (P := P) (m := m)
  have lin := R.lin
  have v := moves_near hs.strip ((DynLIS.CubeBlock.K9.frame n l r).point z)
  have R' : Room σ (DynLIS.CubeBlock.K9.cap P m) (DynLIS.CubeBlock.K9.grown P m k) := R.mono (by omega) le_rfl DynLIS.CubeBlock.K9.grown_pos (by rw [DynLIS.CubeBlock.K9.grown_succ]; have := DynLIS.CubeBlock.K9.step_pos (P := P) (m := m); omega)
  rintro _ rfl - -
  refine ⟨G.point_safe hz, strip_toggle R' hs.strip _ ((G.point_near hz).1.2.trans (by omega)), ?_, ?_, G.X_safe, ?_⟩
  · rintro _ rfl; exact mapL_safe σ fun _ _ => trivial
  · rintro _ rfl _ rfl
    refine lenL_safe σ ?_
    have : ((((stripOps domOps).toggle s.strip ((DynLIS.CubeBlock.K9.frame n l r).point z)).val.2.1.length : ℕ) : ℤ) ≤ (2 : ℤ) ^ (σ.L - 1) := v.1.trans (by change _ ≤ Top σ; omega)
    rw [val_mapL, List.length_map]
    exact_mod_cast this
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    simp only [val_mapL, val_ofPair]
    have w := turn_three v.2.1 add
    refine sweep9_safe G (D := DynLIS.CubeBlock.K9.cap P m + 2) (by omega) _ (fun x hx => ?_) (by rw [abs_neg]; exact G.X_near.trans (by omega)) (by rw [abs_zero]; omega) (by rw [abs_zero]; omega)
    obtain ⟨h1, h2, h3⟩ := (event_pairs w _ _ _).1 x hx
    omega

/-- **The answer of an event**, for any point. -/
theorem short_event_near {l r : ℤ} (h : DynLIS.CubeBlock.K9.Room P n l r) {s : ShortT} (hs : DynLIS.CubeBlock.K9.Short P m k s) (z : WaveLIS.Point) (add : Bool) :
    let o := ((shortsAt n l r).event s z add).val.2.2
    (o.length : ℤ) ≤ 2 * DynLIS.CubeBlock.K9.cap P m + 4 ∧ ∀ b ∈ o, BandIn (3 * DynLIS.CubeBlock.K9.cap P m) b := by
  have G := frame_near h
  have q := G.sq; have p := G.one
  have c := cap_sq (P := P) (m := m)
  have v := moves_near hs.strip ((DynLIS.CubeBlock.K9.frame n l r).point z)
  have w := turn_three v.2.1 add
  intro o
  have e : o = ((shortsAt n l r).event s z add).val.2.2 := rfl
  simp only [shortsAt, DynLIS.CubeBlock.shortOps, DynLIS.CubeBlock.K9.shortEventS, val_bind, val_pure, val_mapL, val_ofPair] at e
  have a := event_pairs w (fun a b => decide (a.2.2 ≤ b.2.2)) (fun a b => decide (a.2.1 ≤ b.2.1))
  have b := fun k : ℕ => sweep9_in G (D := DynLIS.CubeBlock.K9.cap P m + 2) (a := s.a) (fun x hx => (hs.a x hx).trans (by omega)) (fun x hx => by obtain ⟨h1, h2, h3⟩ := (a k).1 x hx; omega)
    (c := -(DynLIS.CubeBlock.K9.frame n l r).X) (u := 0) (v := 0) (by rw [abs_neg]; exact G.X_near.trans (by omega)) (by rw [abs_zero]; omega) (by rw [abs_zero]; omega)
  rw [e]
  refine ⟨?_, fun y hy => ((b _).1 y hy).mono (by omega)⟩
  have v1 := v.1
  refine (Int.ofNat_le.2 ((b _).2.trans (a _).2)).trans ?_
  rw [List.length_map]; omega

end RangeLIS.Machine.BlocksSafe
