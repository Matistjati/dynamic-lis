import RangeLIS.Curve.LTextDates

/-!
# The text word for word, §12: **`lem_exchange`** (lem:exchange), **`thm_two_dates`** (thm:two-dates)

**Paper:** `lem:exchange`, `thm:two-dates`.

The words are in `LTextPaths.lean` and `LTextDates.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.BelowHalf.Meet (Mat Shape)

variable {A : ℕ → Shape} {σ : Bool → ℕ → Mat} {q : ℕ} {b : Box} {lo hi : Bool → ℕ → ℤ} {η : ℝ}

/-- **What is given**: `q` factors with ordered scores at both dates and the same feasible pairs, a box "whose first and last corners are feasible", and its four least paths. -/
structure Known (A : ℕ → Shape) (σ : Bool → ℕ → Mat) (q : ℕ) (b : Box) (lo hi : Bool → ℕ → ℤ) : Prop where
  scores : ∀ τ, ∀ f < q, Scored (A f) (σ τ f)
  rows : b.r₁ ≤ b.r₂
  cols : b.c₁ ≤ b.c₂
  /-- the least path from the first corner; so this corner is feasible -/
  low : ∀ τ, LeastPath A (σ τ) q b.r₁ b.c₁ (lo τ)
  /-- the least path from the last corner -/
  high : ∀ τ, LeastPath A (σ τ) q b.r₂ b.c₂ (hi τ)

/-- `g² - g¹`. -/
noncomputable def grow (A : ℕ → Shape) (σ : Bool → ℕ → Mat) (q : ℕ) : Mat := fun i z => best A (σ true) q i z - best A (σ false) q i z

/-- "Monotone in the start": one direction for all starts and ends of the box. -/
def MonoStart (D : Mat) (b : Box) : Prop := (∀ x y z, b.Has x z → b.Has y z → x ≤ y → D x z ≤ D y z) ∨ ∀ x y z, b.Has x z → b.Has y z → x ≤ y → D y z ≤ D x z

/-- "Monotone in the end." -/
def MonoEnd (D : Mat) (b : Box) : Prop := (∀ x z w, b.Has x z → b.Has x w → z ≤ w → D x z ≤ D x w) ∨ ∀ x z w, b.Has x z → b.Has x w → z ≤ w → D x w ≤ D x z

/-- "The corridors of the two dates meet at all cuts." -/
def AllMeet (q : ℕ) (lo hi : Bool → ℕ → ℤ) : Prop := ∀ f ≤ q, ∃ p, (lo false f ≤ p ∧ p ≤ hi false f) ∧ lo true f ≤ p ∧ p ≤ hi true f

theorem Known.canon (h : Known A σ q b lo hi) (τ : Bool) : Canon (fac A σ) q τ b.r₁ b.c₁ (lo τ) ∧ Canon (fac A σ) q τ b.r₂ b.c₂ (hi τ) :=
  ⟨(least_iff (fac_good h.scores)).1 (h.low τ), (least_iff (fac_good h.scores)).1 (h.high τ)⟩

theorem Known.ordered (h : Known A σ q b lo hi) (τ : Bool) : ∀ f ≤ q, lo τ f ≤ hi τ f := canon_ordered (fac_good h.scores) h.rows h.cols (h.canon τ).1 (h.canon τ).2

/-- The first and the last corner of each corridor box are feasible. -/
theorem Known.ends (h : Known A σ q b lo hi) {f : ℕ} (hf : f < q) (τ : Bool) : Ends (A f).Feas (shade lo hi f τ) :=
  ⟨⟨h.ordered τ f hf.le, h.ordered τ (f + 1) hf⟩, (h.low τ).path.2 f hf, (h.high τ).path.2 f hf⟩

/-- "So this corner is feasible, and with it all pairs of the box": a path from the last start to the first end, with another start and another end. -/
theorem feasible_box {σ : ℕ → Mat} (hA : ∀ f < q, Scored (A f) (σ f)) (h1 : Feasible A q b.r₁ b.c₂) (h2 : Feasible A q b.r₂ b.c₁) {i z : ℤ} (hx : b.Has i z) : Feasible A q i z := by
  obtain ⟨⟨x1, x2⟩, x3, x4⟩ := hx
  obtain ⟨P, ⟨p1, p2⟩, p3⟩ := h1
  obtain ⟨Q, ⟨q1, q2⟩, q3⟩ := h2
  cases q with
  | zero =>
    have e1 : P 0 = b.c₂ := p2; have e2 : Q 0 = b.c₁ := q2
    exact ⟨fun _ => i, ⟨rfl, show i = z by omega⟩, fun f hf => absurd hf (Nat.not_lt_zero f)⟩
  | succ n =>
    -- first the start
    obtain ⟨R, ⟨r1, r2⟩, r3⟩ : Feasible A (n + 1) i b.c₁ := by
      refine ⟨fun k => if k = 0 then i else Q k, ⟨if_pos rfl, (if_neg (Nat.succ_ne_zero n)).trans q2⟩, fun f hf => ?_⟩
      beta_reduce
      rw [if_neg (Nat.succ_ne_zero f)]
      by_cases f0 : f = 0
      · subst f0
        rw [if_pos rfl]
        have u := p3 0 hf; have v := q3 0 hf
        rw [p1] at u; rw [q1] at v
        have r : (A 0).Row i := ⟨u.1.1.trans x1, x2.trans_lt v.1.2⟩
        exact ⟨r, ((hA 0 hf).mono _ _ r v.1 x2).trans v.2.1, v.2.2⟩
      · rw [if_neg f0]; exact q3 f hf
    -- then the end
    refine ⟨fun k => if k = n + 1 then z else R k, ⟨(if_neg (Nat.succ_ne_zero n).symm).trans r1, if_pos rfl⟩, fun f hf => ?_⟩
    beta_reduce
    rw [if_neg (show ¬ f = n + 1 by omega)]
    by_cases f0 : f = n
    · subst f0
      rw [if_pos rfl]
      have u := r3 f hf; have v := p3 f hf
      rw [r2] at u; rw [p2] at v
      exact ⟨u.1, u.2.1.trans x3, x4.trans_lt v.2.2⟩
    · rw [if_neg (show ¬ f + 1 = n + 1 by omega)]; exact r3 f hf

/-- **The conclusion of lem:exchange, for all kinds of factors**; `m f` is the relation at the cut that is inserted in the factor `f` (`.eq` if there is none). -/
theorem ways (h : Known A σ q b lo hi) {m : ℕ → Ordering} (link : ∀ f < q, Link (fac A σ f) (shade lo hi f) (m f)) :
    (¬ Apart q lo hi m → FlatOn (Feasible A q) (grow A σ q) b) ∧ (Apart q lo hi m → (∀ i z, b.Has i z → Feasible A q i z) ∧ MonoStart (grow A σ q) b ∧ MonoEnd (grow A σ q) b) := by
  have hf := fac_good h.scores
  have hD := best_value (σ := σ) hf
  have fair : ∀ k < q, (fac A σ k).Fair := fun k hk => (hf k hk).fair
  have c := h.canon
  have zero : CutMeets lo hi 0 := by simp only [CutMeets, Touch, (h.low _).1.1, (h.high _).1.1]; exact ⟨h.rows, h.rows⟩
  have last : CutMeets lo hi q := by simp only [CutMeets, Touch, (h.low _).1.2, (h.high _).1.2]; exact ⟨h.cols, h.cols⟩
  have tubes : Tubes (fac A σ) q b lo hi := fun d i j hb hj => by
    obtain ⟨P, hP⟩ := canon_exists hf d hj
    exact ⟨P, hP.1, fun k hk => ⟨canon_ordered hf hb.1.1 hb.2.1 (c d).1 hP k hk, canon_ordered hf hb.1.2 hb.2.2 hP (c d).2 k hk⟩⟩
  have h1 : b.Has b.r₁ b.c₁ := ⟨⟨le_rfl, h.rows⟩, le_rfl, h.cols⟩
  have h2 : b.Has b.r₂ b.c₂ := ⟨⟨h.rows, le_rfl⟩, h.cols, le_rfl⟩
  have low : Joined (fac A σ) q b.r₁ b.c₁ := ⟨_, (h.low true).path⟩
  have high : Joined (fac A σ) q b.r₂ b.c₂ := ⟨_, (h.high true).path⟩
  refine ⟨fun apart => ?_, fun apart => ?_⟩
  · simp only [Apart, not_exists, not_and, not_or, not_not] at apart
    have meet : ∀ k ≤ q, CutMeets lo hi k := fun k hk => by
      cases k with
      | zero => exact zero
      | succ k => exact (apart k hk).2
    have key : ∀ i j i' j', b.Has i j → b.Has i' j' → Joined (fac A σ) q i j → Joined (fac A σ) q i' j' → best A (σ false) q i j + best A (σ true) q i' j' ≤ best A (σ true) q i j + best A (σ false) q i' j' := fun i j i' j' h1 h2 h3 h4 => by
      obtain ⟨P, hP, tP⟩ := tubes false i j h1 h3
      obtain ⟨Q, hQ, tQ⟩ := tubes true i' j' h2 h4
      have g := even (fun k hk => (link k hk).half (fair k hk)) meet (fun k hk => (apart k hk).1) hP.1 hQ.1 tP tQ
      have g1 := hD.le (d := true) hP.1; have g2 := hD.le (d := false) hQ.1
      rw [hD.eq hP, hD.eq hQ] at g
      omega
    refine ⟨grow A σ q b.r₁ b.c₁, fun x j hb hj => ?_⟩
    have g1 := key _ _ _ _ hb h1 hj low; have g2 := key _ _ _ _ h1 hb low hj
    unfold grow; omega
  · obtain ⟨s1, s2⟩ := start_mono hD tubes (start_way fair link zero apart)
    obtain ⟨-, e2⟩ := start_mono (value_rev hD) (tubes_rev tubes) (end_way fair link last apart)
    obtain ⟨j1, j2⟩ := s1 _ _ _ _ h1 h2 low high h.rows
    -- two crossed corners are feasible, so all pairs of the box
    have all : ∀ x j, b.Has x j → Joined (fac A σ) q x j := fun x j hx => feasible_box (h.scores true) j1 j2 hx
    refine ⟨all, ?_, ?_⟩
    · exact s2.imp (fun g x y j h1 h2 => g x y j h1 h2 (all _ _ h1) (all _ _ h2)) fun g x y j h1 h2 => g x y j h1 h2 (all _ _ h1) (all _ _ h2)
    · exact e2.imp (fun g x j k h1 h2 => g j k x (Box.flip_has.2 h1) (Box.flip_has.2 h2) (joined_rev.2 (all _ _ h1)) (joined_rev.2 (all _ _ h2)))
        fun g x j k h1 h2 => g j k x (Box.flip_has.2 h1) (Box.flip_has.2 h2) (joined_rev.2 (all _ _ h1)) (joined_rev.2 (all _ _ h2))

/-- **lem:exchange (Exchange).**  "Let the first and the last corner of the box be feasible, and let every factor satisfy.  If the corridors of the two dates meet at all cuts, `g² - g¹` is constant on the box.  Otherwise all pairs of the box are feasible, and `g² - g¹` is monotone in the start and monotone in the end." -/
theorem lem_exchange (h : Known A σ q b lo hi) (c1 : ∀ f < q, ∀ τ, FlatOn (A f).Feas (change fun d => σ d f) (shade lo hi f τ)) :
    (AllMeet q lo hi → FlatOn (Feasible A q) (grow A σ q) b) ∧
      (¬ AllMeet q lo hi → (∀ i z, b.Has i z → Feasible A q i z) ∧ MonoStart (grow A σ q) b ∧ MonoEnd (grow A σ q) b) := by
  obtain ⟨w1, w2⟩ := ways h (m := fun _ => .eq) fun f hf => Or.inl ⟨rfl, h.ends hf, fun τ => Or.inl (c1 f hf τ)⟩
  refine ⟨fun a => w1 ?_, fun a => w2 ?_⟩
  · rintro ⟨k, hk, hn | hn⟩
    · exact hn rfl
    · obtain ⟨p, h1, h2⟩ := a (k + 1) hk
      exact hn ⟨h2.1.trans h1.2, h1.1.trans h2.2⟩
  · by_contra hn
    simp only [Apart, not_exists, not_and, not_or, not_not] at hn
    refine a fun f hf => ?_
    have o1 := h.ordered false f hf; have o2 := h.ordered true f hf
    have m : lo true f ≤ hi false f ∧ lo false f ≤ hi true f := by
      cases f with
      | zero => rw [(h.low _).1.1, (h.low _).1.1, (h.high _).1.1, (h.high _).1.1]; exact ⟨h.rows, h.rows⟩
      | succ f => exact (hn f hf).2
    exact ⟨max (lo false f) (lo true f), ⟨le_max_left _ _, max_le o1 m.1⟩, le_max_right _ _, max_le m.2 o2⟩

/-- **thm:two-dates (Two dates).**  "Let all factors be certified for a box whose first and last corners are feasible, and let `g² - g¹` have the same value at all feasible corners of the box.  Then `g² - g¹` is constant on all feasible pairs of the box." -/
theorem thm_two_dates (h : Known A σ q b lo hi) (cert : ∀ f < q, Certified (A f) (fun d => σ d f) η (shade lo hi f))
    (corners : ∃ c, ∀ i z, (i = b.r₁ ∨ i = b.r₂) → (z = b.c₁ ∨ z = b.c₂) → Feasible A q i z → grow A σ q i z = c) : ∃ c, ∀ i z, b.Has i z → Feasible A q i z → grow A σ q i z = c := by
  have link : ∀ k, ∃ m, k < q → Link (fac A σ k) (shade lo hi k) m := fun k => by
    by_cases hk : k < q
    · exact (link_of_certified (h.ends hk) (cert k hk)).imp fun _ h _ => h
    · exact ⟨.eq, fun h => absurd h hk⟩
  choose m link using link
  obtain ⟨w1, w2⟩ := ways h link
  by_cases a : Apart q lo hi m
  · obtain ⟨all, s, e⟩ := w2 a
    obtain ⟨c, hc⟩ := corners
    refine ⟨c, fun x z hb _ => ?_⟩
    have := h.rows; have := h.cols
    have H : ∀ y k, (y = b.r₁ ∨ y = b.r₂) → (k = b.c₁ ∨ k = b.c₂) → b.Has y k := fun y k hy hk => by
      rcases hy with rfl | rfl <;> rcases hk with rfl | rfl <;> exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    -- "It is monotone in the end, so it is `ξ` on the whole lines of the first and of the last start."
    have L : ∀ y, (y = b.r₁ ∨ y = b.r₂) → grow A σ q y z = c := fun y hy => by
      have h1 := H y _ hy (Or.inl rfl); have h2 := H y _ hy (Or.inr rfl)
      have h3 : b.Has y z := ⟨h1.1, hb.2⟩
      have c1 := hc _ _ hy (Or.inl rfl) (all _ _ h1); have c2 := hc _ _ hy (Or.inr rfl) (all _ _ h2)
      rcases e with e | e
      · have := e _ _ _ h1 h3 hb.2.1; have := e _ _ _ h3 h2 hb.2.2; omega
      · have := e _ _ _ h1 h3 hb.2.1; have := e _ _ _ h3 h2 hb.2.2; omega
    -- "It is monotone in the start, so for every end it is `ξ` between these lines."
    have h1 : b.Has b.r₁ z := ⟨⟨le_rfl, h.rows⟩, hb.2⟩
    have h2 : b.Has b.r₂ z := ⟨⟨h.rows, le_rfl⟩, hb.2⟩
    have c1 := L _ (Or.inl rfl); have c2 := L _ (Or.inr rfl)
    rcases s with s | s
    · have := s _ _ _ h1 hb hb.1.1; have := s _ _ _ hb h2 hb.1.2; omega
    · have := s _ _ _ h1 hb hb.1.1; have := s _ _ _ hb h2 hb.1.2; omega
  · exact w1 a

end RangeLIS.Curve.Text
