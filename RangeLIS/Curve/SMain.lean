import RangeLIS.Curve.SChain

/-!
# S2 and S3: the comparison of a product at two dates

**Paper:** `thm:two-dates`, `lem:exchange`.  `screen_ways` belongs to `thm:two-dates`.

**`screen_ways`** and **`screen_right`** (S2, the conclusion) , and `exchange_plain`, the exchange without inserted cuts.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Mat)

variable {f : ℕ → Factor} {n : ℕ} {D : Bool → Mat}

/-! ### The statements' words -/

/-- **The tests have been passed**: the paths `p d`, `q d` are the chosen ones at the two diagonal corners of the exterior box, at both dates, and every factor has passed its test. -/
structure Passes (f : ℕ → Factor) (n : ℕ) (b : Box) (p q : Bool → ℕ → ℤ) : Prop where
  rows : b.r₁ ≤ b.r₂
  cols : b.c₁ ≤ b.c₂
  /-- "its exterior domain is either full or of the form `l_i ≤ j` for nondecreasing `l_i`" (`crossed_ways`) -/
  outer : Crossed (Joined f n)
  low : ∀ d, Canon f n d b.r₁ b.c₁ (p d)
  high : ∀ d, Canon f n d b.r₂ b.c₂ (q d)
  tests : ∀ k < n, Test (f k) (shade p q k)

/-- `g` does not decrease, or does not increase, on `l … h`. -/
def OneWay (g : ℤ → ℤ) (l h : ℤ) : Prop := (∀ x y, l ≤ x → x ≤ y → y ≤ h → g x ≤ g y) ∨ ∀ x y, l ≤ x → x ≤ y → y ≤ h → g y ≤ g x

/-- The four corners of the box, as far as they are feasible, have the difference `c`. -/
def Corners (F : ℤ → ℤ → Prop) (D : Mat) (b : Box) (c : ℤ) : Prop := ∀ x j, (x = b.r₁ ∨ x = b.r₂) → (j = b.c₁ ∨ j = b.c₂) → F x j → D x j = c

/-! ### Without inserted cuts -/

/-- **One exchange, ordinary tests only.**  `V d k` is the interval of cut `k` at the date `d`; both its corners at every factor are feasible.  At cut `t + 1` the interval of date 1 lies before that of date 0, and at all cuts before they meet.  Then for any two paths inside the intervals, `P` at date 0 from `i` to `j` and `Q` at date 1 from `i' ≥ i` to `j'`,
there are paths `Q'` from `i` to `j'` and `P'` from `i'` to `j` whose scores, `Q'` at date 1 and `P'` at date 0, have a sum that is not smaller. -/
theorem exchange_plain (hf : ∀ k < n, (f k).Good) {p q : Bool → ℕ → ℤ} (hle : ∀ d, ∀ k ≤ n, p d k ≤ q d k) (hp : ∀ d, ∀ k < n, (f k).F (p d k) (p d (k + 1)) ∧ (f k).F (q d k) (q d (k + 1)))
    (ht : ∀ k < n, ∀ d, FlatOn (f k).F (f k).gain (shade p q k d)) {t : ℕ} (htn : t < n) (meet : ∀ k ≤ t, p true k ≤ q false k ∧ p false k ≤ q true k) (apart : q true (t + 1) < p false (t + 1))
    {i j i' j' : ℤ} (hi : i ≤ i') {P Q : ℕ → ℤ} (hP : Walk f n i j P) (hQ : Walk f n i' j' Q) (inP : ∀ k ≤ n, p false k ≤ P k ∧ P k ≤ q false k) (inQ : ∀ k ≤ n, p true k ≤ Q k ∧ Q k ≤ q true k) :
    ∃ P' Q', Walk f n i j' Q' ∧ Walk f n i' j P' ∧ walkSum f n false P + walkSum f n true Q ≤ walkSum f n true Q' + walkSum f n false P' := by
  have half : ∀ k < n, Half (f k) (shade p q k) .eq := fun k hk => half_of_sides (hf k hk).fair
    ⟨fun d => ⟨⟨hle d k hk.le, hle d (k + 1) hk⟩, hp d k hk⟩, fun d => Or.inl (ht k hk d)⟩
  exact trade (m := fun _ => .eq) half htn meet (fun _ _ => rfl) (Or.inr ⟨rfl, apart⟩) i j i' j' P Q hP hQ inP inQ hi

/-! ### From the exchange of paths to the values of the product -/

/-- What an exchange says about the product: `(i, j)` at date 0, `(i', j')` at date 1, `i ≤ i'`. -/
theorem trade_gives {p q : Bool → ℕ → ℤ} (h : Trade f n p q) (hD : Value f n D) {i j i' j' : ℤ} {P Q : ℕ → ℤ} (hP : Optimal f n false i j P) (hQ : Optimal f n true i' j' Q) (tP : Tube p q false n P)
    (tQ : Tube p q true n Q) (hi : i ≤ i') : (Joined f n i j' ∧ Joined f n i' j) ∧ D false i j + D true i' j' ≤ D true i j' + D false i' j := by
  obtain ⟨P', Q', h1, h2, h3⟩ := h i j i' j' P Q hP.1 hQ.1 tP tQ hi
  have h4 := hD.le (d := true) h1; have h5 := hD.le (d := false) h2
  rw [hD.eq hP, hD.eq hQ] at h3
  exact ⟨⟨⟨_, h1⟩, _, h2⟩, h3.trans (add_le_add h4 h5)⟩

/-- For every feasible pair of the box there is an optimal path in the intervals of its date. -/
def Tubes (f : ℕ → Factor) (n : ℕ) (b : Box) (p q : Bool → ℕ → ℤ) : Prop := ∀ d i j, b.Has i j → Joined f n i j → ∃ P, Optimal f n d i j P ∧ Tube p q d n P

/-- The conclusion from a trade, for one of the two orders of the dates: off-diagonal pairs are feasible, and the difference is monotone in the start. -/
theorem start_mono {p q : Bool → ℕ → ℤ} {b : Box} (hD : Value f n D) (tubes : Tubes f n b p q) (h : Trade f n p q ∨ Trade (swapF f) n (swapP p) (swapP q)) :
    (∀ i j i' j', b.Has i j → b.Has i' j' → Joined f n i j → Joined f n i' j' → i ≤ i' → Joined f n i j' ∧ Joined f n i' j) ∧
      ((∀ x y j, b.Has x j → b.Has y j → Joined f n x j → Joined f n y j → x ≤ y → D true x j - D false x j ≤ D true y j - D false y j) ∨
        ∀ x y j, b.Has x j → b.Has y j → Joined f n x j → Joined f n y j → x ≤ y → D true y j - D false y j ≤ D true x j - D false x j) := by
  rcases h with h | h
  · have key : ∀ i j i' j', b.Has i j → b.Has i' j' → Joined f n i j → Joined f n i' j' → i ≤ i' → (Joined f n i j' ∧ Joined f n i' j) ∧ D false i j + D true i' j' ≤ D true i j' + D false i' j := fun i j i' j' h1 h2 h3 h4 hi => by
      obtain ⟨P, hP, tP⟩ := tubes false i j h1 h3
      obtain ⟨Q, hQ, tQ⟩ := tubes true i' j' h2 h4
      exact trade_gives h hD hP hQ tP tQ hi
    exact ⟨fun i j i' j' h1 h2 h3 h4 hi => (key i j i' j' h1 h2 h3 h4 hi).1, Or.inr fun x y j h1 h2 h3 h4 hx => by have := (key x j y j h1 h2 h3 h4 hx).2; omega⟩
  · have hD' : Value (swapF f) n (fun d => D !d) := fun d i j => hD (!d) i j
    have key : ∀ i j i' j', b.Has i j → b.Has i' j' → Joined f n i j → Joined f n i' j' → i ≤ i' → (Joined f n i j' ∧ Joined f n i' j) ∧ D true i j + D false i' j' ≤ D false i j' + D true i' j := fun i j i' j' h1 h2 h3 h4 hi => by
      obtain ⟨P, hP, tP⟩ := tubes true i j h1 h3
      obtain ⟨Q, hQ, tQ⟩ := tubes false i' j' h2 h4
      exact trade_gives (D := fun d => D !d) h hD' (P := P) (Q := Q) hP hQ tP tQ hi
    exact ⟨fun i j i' j' h1 h2 h3 h4 hi => (key i j i' j' h1 h2 h3 h4 hi).1, Or.inl fun x y j h1 h2 h3 h4 hx => by have := (key x j y j h1 h2 h3 h4 hx).2; omega⟩

theorem joined_rev {i j : ℤ} : Joined (revF n f) n j i ↔ Joined f n i j := ⟨fun ⟨_, h⟩ => ⟨_, walk_rev' h⟩, fun ⟨_, h⟩ => ⟨_, walk_rev h⟩⟩

theorem value_rev (hD : Value f n D) : Value (revF n f) n fun d j i => D d i j := fun d j i h => by
  obtain ⟨⟨P, h1, h2⟩, h3⟩ := hD d i j (joined_rev.1 h)
  exact ⟨⟨_, walk_rev h1, (sum_rev d P).trans h2⟩, fun s ⟨Q, h4, h5⟩ => h3 ⟨_, walk_rev' h4, (sum_rev' d Q).trans h5⟩⟩

theorem tubes_rev {b : Box} {p q : Bool → ℕ → ℤ} (h : Tubes f n b p q) : Tubes (revF n f) n b.flip (fun d => revP n (p d)) (fun d => revP n (q d)) := fun d j i hb hj => by
  obtain ⟨P, ⟨h1, h2⟩, h3⟩ := h d i j (Box.flip_has.1 hb) (joined_rev.1 hj)
  exact ⟨_, ⟨walk_rev h1, fun Q hQ => by rw [sum_rev, ← sum_rev']; exact h2 _ (walk_rev' hQ)⟩, tube_rev h3⟩

/-! ### S3 and S2 -/

/-- The projected boxes have feasible corners. -/
theorem shade_ends (hf : ∀ k < n, (f k).Good) {b : Box} {p q : Bool → ℕ → ℤ} (h : Passes f n b p q) {k : ℕ} (hk : k < n) (d : Bool) : Ends (f k).F (shade p q k d) :=
  have o := canon_ordered hf h.rows h.cols (h.low d) (h.high d)
  ⟨⟨o k hk.le, o (k + 1) hk⟩, (h.low d).1.1.2 k hk, (h.high d).1.1.2 k hk⟩

/-- **S3.**  After the tests the difference is constant on the feasible pairs of the box, or the whole box is feasible and the difference is monotone in the start and in the end, in one fixed direction each. -/
theorem screen_ways (hf : ∀ k < n, (f k).Good) (hD : Value f n D) {b : Box} {p q : Bool → ℕ → ℤ} (h : Passes f n b p q) :
    FlatOn (Joined f n) (fun x j => D true x j - D false x j) b ∨
      (∀ x j, b.Has x j → Joined f n x j) ∧
        ((∀ x y j, b.Has x j → b.Has y j → x ≤ y → D true x j - D false x j ≤ D true y j - D false y j) ∨ ∀ x y j, b.Has x j → b.Has y j → x ≤ y → D true y j - D false y j ≤ D true x j - D false x j) ∧
        ((∀ x j k, b.Has x j → b.Has x k → j ≤ k → D true x j - D false x j ≤ D true x k - D false x k) ∨ ∀ x j k, b.Has x j → b.Has x k → j ≤ k → D true x k - D false x k ≤ D true x j - D false x j) := by
  have link : ∀ k, ∃ m, k < n → Link (f k) (shade p q k) m := fun k => by
    by_cases hk : k < n
    · exact (link_of_test (shade_ends hf h hk) (h.tests k hk)).imp fun _ h _ => h
    · exact ⟨.eq, fun h => absurd h hk⟩
  choose m link using link
  have fair : ∀ k < n, (f k).Fair := fun k hk => (hf k hk).fair
  have p0 : ∀ d, p d 0 = b.r₁ := fun d => (h.low d).1.1.1.1
  have q0 : ∀ d, q d 0 = b.r₂ := fun d => (h.high d).1.1.1.1
  have pn : ∀ d, p d n = b.c₁ := fun d => (h.low d).1.1.1.2
  have qn : ∀ d, q d n = b.c₂ := fun d => (h.high d).1.1.1.2
  have zero : CutMeets p q 0 := by simp only [CutMeets, Touch, p0, q0]; exact ⟨h.rows, h.rows⟩
  have last : CutMeets p q n := by simp only [CutMeets, Touch, pn, qn]; exact ⟨h.cols, h.cols⟩
  have tubes : Tubes f n b p q := fun d i j hb hj => by
    obtain ⟨P, hP⟩ := canon_exists hf d hj
    exact ⟨P, hP.1, fun k hk => ⟨canon_ordered hf hb.1.1 hb.2.1 (h.low d) hP k hk, canon_ordered hf hb.1.2 hb.2.2 hP (h.high d) k hk⟩⟩
  by_cases apart : Apart n p q m
  · right
    obtain ⟨s1, s2⟩ := start_mono hD tubes (start_way fair link zero apart)
    obtain ⟨-, e2⟩ := start_mono (value_rev hD) (tubes_rev tubes) (end_way fair link last apart)
    have low : Joined f n b.r₁ b.c₁ := ⟨_, (h.low true).1.1⟩
    have high : Joined f n b.r₂ b.c₂ := ⟨_, (h.high true).1.1⟩
    have h1 : b.Has b.r₁ b.c₁ := ⟨⟨le_rfl, h.rows⟩, le_rfl, h.cols⟩
    have h2 : b.Has b.r₂ b.c₂ := ⟨⟨h.rows, le_rfl⟩, h.cols, le_rfl⟩
    obtain ⟨j1, j2⟩ := s1 _ _ _ _ h1 h2 low high h.rows
    -- "hence of the whole exterior box by its specified domain"
    have all : ∀ x j, b.Has x j → Joined f n x j := fun x j hx => h.outer _ _ _ _ h.rows h.cols j1 j2 x j hx.1.1 hx.1.2 hx.2.1 hx.2.2
    refine ⟨all, ?_, ?_⟩
    · exact s2.imp (fun g x y j h1 h2 => g x y j h1 h2 (all _ _ h1) (all _ _ h2)) fun g x y j h1 h2 => g x y j h1 h2 (all _ _ h1) (all _ _ h2)
    · exact e2.imp (fun g x j k h1 h2 => g j k x (Box.flip_has.2 h1) (Box.flip_has.2 h2) (joined_rev.2 (all _ _ h1)) (joined_rev.2 (all _ _ h2)))
        fun g x j k h1 h2 => g j k x (Box.flip_has.2 h1) (Box.flip_has.2 h2) (joined_rev.2 (all _ _ h1)) (joined_rev.2 (all _ _ h2))
  · left
    simp only [Apart, not_exists, not_and, not_or, not_not] at apart
    have meet : ∀ k ≤ n, CutMeets p q k := fun k hk => by
      cases k with
      | zero => exact zero
      | succ k => exact (apart k hk).2
    have key : ∀ i j i' j', b.Has i j → b.Has i' j' → Joined f n i j → Joined f n i' j' → D false i j + D true i' j' ≤ D true i j + D false i' j' := fun i j i' j' h1 h2 h3 h4 => by
      obtain ⟨P, hP, tP⟩ := tubes false i j h1 h3
      obtain ⟨Q, hQ, tQ⟩ := tubes true i' j' h2 h4
      have g := even (fun k hk => (link k hk).half (fair k hk)) meet (fun k hk => (apart k hk).1) hP.1 hQ.1 tP tQ
      have g1 := hD.le (d := true) hP.1; have g2 := hD.le (d := false) hQ.1
      rw [hD.eq hP, hD.eq hQ] at g
      omega
    refine ⟨D true b.r₁ b.c₁ - D false b.r₁ b.c₁, fun x j hb hj => ?_⟩
    have h1 : b.Has b.r₁ b.c₁ := ⟨⟨le_rfl, h.rows⟩, le_rfl, h.cols⟩
    have low : Joined f n b.r₁ b.c₁ := ⟨_, (h.low true).1.1⟩
    have g1 := key _ _ _ _ hb h1 hj low; have g2 := key _ _ _ _ h1 hb low hj
    beta_reduce
    omega

/-- **S2, the conclusion.**  If the feasible corners have one difference `c`, then every feasible pair of the box has it.  (If they have not, the difference is not constant.) -/
theorem screen_right (hf : ∀ k < n, (f k).Good) (hD : Value f n D) {b : Box} {p q : Bool → ℕ → ℤ} (h : Passes f n b p q) {c : ℤ} (hc : Corners (Joined f n) (fun x j => D true x j - D false x j) b c) :
    ∀ x j, b.Has x j → Joined f n x j → D true x j - D false x j = c := by
  intro x j hb hj
  have low : Joined f n b.r₁ b.c₁ := ⟨_, (h.low true).1.1⟩
  have h1 : b.Has b.r₁ b.c₁ := ⟨⟨le_rfl, h.rows⟩, le_rfl, h.cols⟩
  rcases screen_ways hf hD h with ⟨u, hu⟩ | ⟨all, s, e⟩
  · exact (hu x j hb hj).trans ((hu _ _ h1 low).symm.trans (hc _ _ (Or.inl rfl) (Or.inl rfl) low))
  · -- "equality of the four corner differences proves constancy"
    have H : ∀ y k, (y = b.r₁ ∨ y = b.r₂) → (k = b.c₁ ∨ k = b.c₂) → b.Has y k := fun y k hy hk => by
      have := h.rows; have := h.cols
      rcases hy with rfl | rfl <;> rcases hk with rfl | rfl <;> exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    have C : ∀ y k, (y = b.r₁ ∨ y = b.r₂) → (k = b.c₁ ∨ k = b.c₂) → D true y k - D false y k = c := fun y k hy hk => hc y k hy hk (all _ _ (H y k hy hk))
    have L : ∀ k, (k = b.c₁ ∨ k = b.c₂) → D true x k - D false x k = c := fun k hk => by
      have h2 := H _ k (Or.inl rfl) hk; have h3 := H _ k (Or.inr rfl) hk
      have h4 : b.Has x k := ⟨hb.1, h2.2⟩
      have c1 := C _ k (Or.inl rfl) hk; have c2 := C _ k (Or.inr rfl) hk
      rcases s with s | s
      · have := s _ _ k h2 h4 hb.1.1; have := s _ _ k h4 h3 hb.1.2; omega
      · have := s _ _ k h2 h4 hb.1.1; have := s _ _ k h4 h3 hb.1.2; omega
    have h2 : b.Has x b.c₁ := ⟨hb.1, le_rfl, h.cols⟩
    have h3 : b.Has x b.c₂ := ⟨hb.1, h.cols, le_rfl⟩
    have c1 := L _ (Or.inl rfl); have c2 := L _ (Or.inr rfl)
    rcases e with e | e
    · have := e x _ _ h2 hb hb.2.1; have := e x _ _ hb h3 hb.2.2; omega
    · have := e x _ _ h2 hb hb.2.1; have := e x _ _ hb h3 hb.2.2; omega

end RangeLIS.Curve
