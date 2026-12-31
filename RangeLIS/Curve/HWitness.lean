import RangeLIS.Curve.HMasks
import RangeLIS.Curve.HClip

/-!
# Letter H: the hypotheses of `high_terms` can hold together

**Paper:** `thm:ordered-maxima`.

* `ideal_good`: for **every** group with `Ok` and budgets there are reads with all laws of `Reads.Good` and price one (their values are definitions, so this says only that the laws do not contradict each other).
* `tiny_ok`: a group with one request, one layer, a contact, and one mask on the weights that changes the winner's value, has all properties that `high_terms` asks.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Rising Mat Shape Top Wins)
open RangeLIS.BelowHalf.Store (Splits)

/-- Runs with at most one more member than the variation. -/
theorem runs_exist (g : ℤ → ℤ) {hi : ℤ} : ∀ (n : ℕ) (lo : ℤ), hi - lo = n → ∃ rs, Splits g hi lo rs ∧ rs.length ≤ vary g lo hi + 1
  | 0, lo, h => ⟨[(lo, lo, g lo)], ⟨⟨rfl, le_rfl, by show lo ≤ hi; omega⟩, fun i h1 h2 => by have : i = lo := le_antisymm h2 h1; rw [this], by show hi < lo + 1; omega⟩, by simp⟩
  | n + 1, lo, h => by
    obtain ⟨rs, r1, r2⟩ := runs_exist g (hi := hi) n (lo + 1) (by omega)
    have e : vary g lo hi = (g (lo + 1) - g lo).natAbs + vary g (lo + 1) hi := by
      rw [vary_split (by omega : lo ≤ lo + 1) (by omega), vary_succ le_rfl, vary_self, Nat.zero_add]
    rcases rs with - | ⟨r, rs⟩
    · have : hi < lo + 1 := r1
      omega
    obtain ⟨⟨s1, s2, s3⟩, s4, s5⟩ := r1
    by_cases k : g lo = g (lo + 1)
    · refine ⟨(lo, r.2.1, r.2.2) :: rs, ⟨⟨rfl, by show lo ≤ r.2.1; omega, s3⟩, fun i h1 h2 => ?_, s5⟩, by rw [List.length_cons] at r2 ⊢; omega⟩
      rcases eq_or_lt_of_le h1 with q | q
      · rw [← q, k]; exact s4 (lo + 1) le_rfl s2
      · exact s4 i (by omega) h2
    · exact ⟨(lo, lo, g lo) :: r :: rs, ⟨⟨rfl, le_rfl, by show lo ≤ hi; omega⟩, fun i h1 h2 => by have : i = lo := le_antisymm h2 h1; rw [this], ⟨s1, s2, s3⟩, s4, s5⟩, by rw [List.length_cons]; omega⟩

theorem exists_last {lo hi : ℤ} (h : lo ≤ hi) (f : ℤ → ℤ) : ∃ x, Best lo hi f x ∧ ∀ y, Best lo hi f y → y ≤ x := by
  obtain ⟨x, hx⟩ := exists_first (by omega : -hi ≤ -lo) fun x => f (-x)
  refine ⟨-x, ⟨⟨by have := hx.1.1.2; omega, by have := hx.1.1.1; omega⟩, fun y h1 h2 => by have := hx.1.2 (-y) (by omega) (by omega); simpa using this⟩, fun y hy => ?_⟩
  have := hx.2 (-y) ⟨⟨by have := hy.1.2; omega, by have := hy.1.1; omega⟩, fun z z1 z2 => by have := hy.2 (-z) (by omega) (by omega); simpa using this⟩
  omega

variable {ι : Type}

theorem cand_exists (G : Group ι) {q : ℤ × ℤ × ℤ} (hq : G.Slot q) : ∃ o, G.Cand q o := by
  classical
  have s := hq.2.1.2.1
  by_cases k : ∃ x, (q.2.1 ≤ x ∧ x ≤ q.2.2) ∧ G.oth x (G.j q.1)
  · obtain ⟨x, x1, x2⟩ := k
    set u : ℤ → ℤ := fun y => if G.oth y (G.j q.1) then G.goal q.1 y else -mx q.2.1 q.2.2 (fun y => -G.goal q.1 y) - 1 with hu
    obtain ⟨z, hz⟩ := exists_first s u
    have lowest : ∀ y, q.2.1 ≤ y → y ≤ q.2.2 → -mx q.2.1 q.2.2 (fun y => -G.goal q.1 y) - 1 < G.goal q.1 y := fun y h1 h2 => by
      have := le_mx (f := fun y => -G.goal q.1 y) h1 h2; omega
    have zo : G.oth z (G.j q.1) := by
      by_contra n
      have a := hz.1.2 x x1.1 x1.2
      have b := lowest x x1.1 x1.2
      simp only [hu, if_pos x2, if_neg n] at a
      omega
    refine ⟨some (G.goal q.1 z, z), hz.1.1, rfl, fun y y1 y2 yo => ?_⟩
    have a := hz.1.2 y y1 y2
    have b : u y = G.goal q.1 y := if_pos yo
    have c : u z = G.goal q.1 z := if_pos zo
    exact ⟨by omega, fun e => hz.2 y ⟨⟨y1, y2⟩, fun w w1 w2 => by have := hz.1.2 w w1 w2; omega⟩⟩
  · exact ⟨none, fun x x1 x2 xo => k ⟨x, ⟨x1, x2⟩, xo⟩⟩

open Classical in
/-- Reads whose values are the definitions. -/
noncomputable def ideal (G : Group ι) : Reads ι (ℤ → ℤ) where
  old c := {
    ask := fun s j => ⟨(mx (G.box c).p0 (G.box c).p1 fun p => s p + (G.leg c).C0 p j,
      if h : (G.box c).p0 ≤ (G.box c).p1 then ((exists_first h fun p => s p + (G.leg c).C0 p j).choose, (exists_last h fun p => s p + (G.leg c).C0 p j).choose) else (0, 0)), 0⟩
    shift := fun s up v v' => ⟨fun p => if v ≤ p ∧ p ≤ v' then s p + BelowHalf.Dual.sign up else s p, 0⟩ }
  start c i := ⟨G.W c i, 0⟩
  W c i p := ⟨G.W c i p, 0⟩
  site c i p := ⟨if h : (G.box c).x0 ≤ (G.box c).x1 then (exists_first h fun x => G.fh i x + (G.leg c).A0 x p).choose else 0, 0⟩
  R c i s0 s1 p := ⟨G.R c i s0 s1 p, 0⟩
  runs qs := ⟨qs.map fun q => if h : ∃ rs, Splits (G.Y q.c q.i q.s0 q.s1) q.hi q.lo rs ∧ rs.length ≤ vary (G.Y q.c q.i q.s0 q.s1) q.lo q.hi + 1 then h.choose else [], 0⟩
  sites qs := ⟨qs.map fun q => if h : q.s0 ≤ q.s1 then (exists_first h fun x => G.f q.i x + (G.leg q.c).A x q.lo).choose else 0, 0⟩
  other qs := ⟨qs.map fun q => if h : ∃ o, G.Cand q o then h.choose else none, 0⟩

theorem forall_values {α β : Type} {R : α → β → Prop} {f : α → β} {l : List α} (h : ∀ a ∈ l, R a (f a)) : List.Forall₂ R l (l.map f) := by
  rw [List.forall₂_map_right_iff, List.forall₂_same]; exact h

theorem ideal_good [DecidableEq ι] {G : Group ι} {t : ℕ} {A v : ι → ℕ} (h : G.Ok t) (hB : G.Budget A v) : (ideal G).Good G (fun _ s w => s = w) (sumL G.vis v) 1 where
  old c _ := by
    constructor
    · intro s w M hs hT j hj
      subst hs
      have hj : (G.box c).z0 ≤ j ∧ j < (G.box c).z1 + 1 := hj
      obtain ⟨z, z1, z2⟩ := hT.hit j hj
      have zz : (G.box c).p0 ≤ z ∧ z < (G.box c).p1 + 1 := z1.1
      have p : (G.box c).p0 ≤ (G.box c).p1 := by omega
      have top : mx (G.box c).p0 (G.box c).p1 (fun p => s p + (G.leg c).C0 p j) = M j := by
        refine le_antisymm (mx_le p fun x x1 x2 => hT.le x j ⟨⟨x1, by show x < (G.box c).p1 + 1; omega⟩, hj⟩) ?_
        rw [← z2]; exact le_mx (f := fun p => s p + (G.leg c).C0 p j) zz.1 (by omega)
      have W : ∀ q, Wins (G.box c).ends s (G.leg c).C0 M q j ↔ Best (G.box c).p0 (G.box c).p1 (fun p => s p + (G.leg c).C0 p j) q := fun q => by
        rw [best_iff, top]
        exact ⟨fun h => ⟨⟨h.1.1.1, by have : q < (G.box c).p1 + 1 := h.1.1.2; omega⟩, h.2⟩, fun h => ⟨⟨⟨h.1.1, by show q < (G.box c).p1 + 1; omega⟩, hj⟩, h.2⟩⟩
      have a := (exists_first p fun p => s p + (G.leg c).C0 p j).choose_spec
      have b := (exists_last p fun p => s p + (G.leg c).C0 p j).choose_spec
      simp only [ideal, dif_pos p]
      exact ⟨top, ⟨(W _).2 a.1, fun y hy => a.2 y ((W y).1 hy)⟩, ⟨(W _).2 b.1, fun y hy => b.2 y ((W y).1 hy)⟩, Nat.zero_le _⟩
    · intro s w hs up a b
      subst hs
      exact ⟨rfl, Nat.zero_le _⟩
  start c _ i _ _ := ⟨rfl, Nat.zero_le _⟩
  W c _ i _ _ p _ _ := ⟨rfl, Nat.zero_le _⟩
  site c hc i _ _ p _ _ := by
    have g := (h.cellX c hc).2.1
    simp only [ideal, dif_pos g]
    exact ⟨(exists_first g fun x => G.fh i x + (G.leg c).A0 x p).choose_spec, Nat.zero_le _⟩
  R c _ i _ _ s0 s1 _ _ _ p _ _ := ⟨rfl, Nat.zero_le _⟩
  runs qs hq := by
    have ex : ∀ q ∈ qs, ∃ rs, Splits (G.Y q.c q.i q.s0 q.s1) q.hi q.lo rs ∧ rs.length ≤ vary (G.Y q.c q.i q.s0 q.s1) q.lo q.hi + 1 := fun q hq' => by
      have := (hq.2 q hq').2.2.2.2.2.2.2.2.2.2.2.1
      exact runs_exist _ (q.hi - q.lo).toNat q.lo (by omega)
    refine ⟨forall_values fun q hq' => ?_, ?_, Nat.zero_le _⟩
    · rw [dif_pos (ex q hq')]; exact (ex q hq').choose_spec.1
    · have a : sumL ((ideal G).runs qs).val List.length ≤ sumL qs fun q => 1 + vary (G.Y q.c q.i q.s0 q.s1) q.lo q.hi := by
        show sumL (qs.map _) _ ≤ _
        rw [sumL_map]
        refine sumL_le fun q hq' => ?_
        rw [dif_pos (ex q hq')]
        have := (ex q hq').choose_spec.2
        omega
      rw [sumL_add, sumL_const, Nat.mul_one] at a
      exact a.trans (Nat.add_le_add_left (vary_all h hB hq) _)
  sites qs hq _ := by
    refine ⟨forall_values fun q hq' => ?_, Nat.zero_le _⟩
    have s := (hq.2 q hq').2.2.2.2.2.2.2.1
    rw [dif_pos s]
    exact (exists_first s fun x => G.f q.i x + (G.leg q.c).A x q.lo).choose_spec
  other qs hq _ := by
    refine ⟨forall_values fun q hq' => ?_, Nat.zero_le _⟩
    rw [dif_pos (cand_exists G (hq q hq'))]
    exact (cand_exists G (hq q hq')).choose_spec

/-! ### A small group -/

/-- One request with the terminal `1`, the sites `0, 1`, one layer with one pivot.  The weight of the site `0` went up by one. -/
def tiny : Group Unit where
  d := 0
  e := 1
  b := 1
  j _ := 1
  dl _ := 0
  dh _ := 1
  f _ x := if x = 0 then 1 else 0
  fh _ _ := 0
  T _ _ := 0
  box _ := ⟨0, 0, 1, 1, 0, 0, 0, 1⟩
  leg _ := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩
  cell _ := 0
  vis := [()]
  oth _ _ := False

theorem rising_row {b c d : ℤ} (hb : b ≤ 0) (M : Mat) : Rising (full 0 b c d) M := rising_of fun s t j k h1 h2 h3 _ _ _ => by
  have : s = t := by omega
  subst this; omega

theorem rising_zero {a b c d : ℤ} : Rising (full a b c d) fun _ _ => 0 := rising_of fun _ _ _ _ _ _ _ _ _ _ => by simp

theorem tiny_win {i x : ℤ} (h : tiny.Win i x) : x = 0 := by
  have a := h.1.1
  have b := h.1.2 0 le_rfl (by show (0 : ℤ) ≤ 1; omega)
  have a1 : (0 : ℤ) ≤ x := a.1
  by_contra k
  simp only [Group.goal, tiny, if_neg k] at b
  norm_num at b

theorem tiny_ok : tiny.Ok 1 ∧ tiny.Dense 1 0 ∧ tiny.InTree ⟨fun _ => 0, fun _ => 0, fun _ => 1⟩ 1 1 ∧ tiny.Low (fun _ => 0) 0 ∧ Way (tiny.dom fun _ => 0) 1 tiny.fh tiny.f ∧
    tiny.Shared [(0, 0)] 2 ∧ tiny.Events (fun _ => 0) ∧ (∀ c ∈ tiny.vis, (tiny.box c).p1 - (tiny.box c).p0 + 2 ≤ 2 ^ 10 ∧ 100 * (1 + 1) * (2 * 1 + 4 * 0 + 1) ≤ 2 ^ 10) ∧
    ∃ (I : Unit → (ℤ → ℤ) → (ℤ → ℤ) → Prop) (F : ℕ), (ideal tiny).Good tiny I F 1 := by
  have ok : tiny.Ok 1 := {
    sites := by show (0 : ℤ) ≤ 1; omega
    ends := fun _ _ _ _ _ => le_rfl
    f := rising_row (by show (1 : ℤ) - 1 ≤ 0; omega) _
    fh := rising_row (by show (1 : ℤ) - 1 ≤ 0; omega) _
    T := rising_row (by show (1 : ℤ) - 1 ≤ 0; omega) _
    first := fun _ _ => ⟨rising_zero, rising_zero⟩
    second := fun _ _ => ⟨rising_zero, rising_zero⟩
    given := fun i x _ _ h => h.1.1
    cellX := fun _ _ => ⟨le_rfl, le_rfl, by show (0 : ℤ) ≤ 1; omega⟩
    same := fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
    below := fun _ _ _ _ _ _ _ _ => by show (0 : ℤ) + 0 ≤ 0; omega
    range := fun _ _ => ⟨le_rfl, by show (0 : ℤ) < 1; omega, le_rfl, fun i h1 h2 => ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨h1, h2⟩⟩⟩
    nodup := List.nodup_singleton _
    incident := fun i _ _ => List.length_filter_le _ _ }
  have inn : ∀ i, tiny.In () i 0 := fun i => ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have con : ∀ c i x, tiny.In c i x → ∃ p, tiny.Contact c i x p := fun c i x _ => ⟨0, le_rfl, le_rfl, by show (0 : ℤ) + 0 = 0; omega⟩
  have way : Way (tiny.dom fun _ => 0) 1 tiny.fh tiny.f := by
    have r : ∀ M : Mat, Rising (tiny.dom fun _ => 0) M := fun M => rising_row (b := 0) (c := 0) (d := 1) le_rfl M
    refine .step (k := 0) [(0, 0)] (.refl (r _)) (fun w hw => ?_) (fun i x f n => ?_) (r _)
    · rw [List.mem_singleton] at hw; subst hw
      refine ⟨fun i x => i = 0 ∧ x = 0, Or.inl ⟨fun i x h => ?_, fun s t j k z x h1 h2 a1 a2 a3 a4 => ⟨by omega, by omega⟩, fun i x h => ?_, fun i x _ h => ?_⟩⟩
      · rw [h.1, h.2]; exact ⟨⟨le_rfl, by show (0 : ℤ) < 0 + 1; omega⟩, le_rfl, by show (0 : ℤ) < 1 + 1; omega⟩
      · show (if x = 0 then (1 : ℤ) else 0) = 0 + 1; rw [if_pos h.2]; rfl
      · rename_i f
        have f1 : 0 ≤ i ∧ i < 0 + 1 := f.1
        show (if x = 0 then (1 : ℤ) else 0) = 0; rw [if_neg fun e => h ⟨by omega, e⟩]
    · have f1 : 0 ≤ i ∧ i < 1 := f.1
      exact absurd ⟨f1.1, by show i ≤ 0; omega⟩ (n _ (List.mem_singleton_self _))
  have tree : tiny.InTree ⟨fun _ => 0, fun _ => 0, fun _ => 1⟩ 1 1 :=
    ⟨fun _ _ => Nat.zero_lt_one, fun _ _ => ⟨⟨le_rfl, by show (0 : ℤ) ≤ 1; omega⟩, by show (0 : ℤ) ≤ 1; omega, le_rfl⟩, fun _ _ _ _ _ => Or.inl ⟨rfl, rfl⟩, fun _ _ => List.length_filter_le _ _⟩
  have lw : tiny.Low (fun _ => 0) 0 := no_clips tiny ok.sites fun c _ x p h1 h2 => by
    have h1 : (0 : ℤ) ≤ x := h1
    have h2 : x < 0 := h2
    omega
  have sh : tiny.Shared [(0, 0)] 2 := by
    refine ⟨fun i h1 h2 => ⟨(0, 0), List.mem_singleton_self _, h1, by have : i < 1 := h2; show i ≤ 0; omega⟩, fun _ _ _ _ _ _ _ => ⟨⟨rfl, rfl⟩, fun _ _ _ => rfl⟩, ?_⟩
    rw [sumL_cons, sumL_nil]
    have := vary_succ (f := fun x => tiny.f 0 x - tiny.fh 0 x) (le_refl (0 : ℤ))
    rw [vary_self] at this
    have e : vary (fun x => tiny.f 0 x - tiny.fh 0 x) 0 1 = 1 := by rw [show (1 : ℤ) = 0 + 1 by ring, this]; simp [tiny]
    show 1 + vary (fun x => tiny.f 0 x - tiny.fh 0 x) 0 1 + 0 ≤ 2
    rw [e]
  have ev : tiny.Events fun _ => 0 := fun _ _ => ⟨.refl rising_zero, .refl rising_zero⟩
  obtain ⟨kc, hc, -, hB, -⟩ := budget_of_masks ok tree lw way sh ev
  refine ⟨ok, ⟨fun i x h1 h2 hx => Or.inr ⟨(), List.mem_singleton_self _, by rw [tiny_win hx]; exact inn i⟩, fun i x _ _ hx c _ _ => ?_, fun _ _ => ?_⟩, tree, lw, way, sh, ev, fun _ _ => ⟨by show (0 : ℤ) - 0 + 2 ≤ 2 ^ 10; norm_num, by norm_num⟩, _, _, ideal_good ok hB⟩
  · classical
    refine le_of_eq (List.length_eq_zero_iff.2 (List.filter_eq_nil_iff.2 fun c' _ q => ?_))
    exact (of_decide_eq_true q).2 (con c' i x (by rw [tiny_win hx]; exact inn i))
  · show (1 + 1) * 0 < _
    exact List.length_pos_of_mem (a := ()) (List.mem_filter.2 ⟨List.mem_singleton_self _, decide_eq_true rfl⟩)

end RangeLIS.Curve.High
