module

public import RangeLIS.BelowHalf.StoreVec
public import RangeLIS.BelowHalf.Order

/-!
# Part 3, stores: searches are correct and cheap: `findGood`, `writeGood`, `gainsGood`

* **`findGood`**: `both` (where a test that stays true and one that stays false hold), `around` (an interval of which a member is known), `runs`
  (the intervals on which a monotone function is constant; at most as many as it has values).
* **`WriteGood`**, `writeGood`: a store becomes a given monotone function on an interval, at one price for each value.
* **`GainsGood`**, `gainsGood`: the arguments whose maximum an edit changes. First part: from the extreme best sites of the higher state and
  the ends of the mask. Second part: from one such argument and any test for a change, by `change_between` of `Order.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Store

open Steps DynLIS.CubeBlock Ord
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (first last Up Down first_iff last_iff first_range last_range first_cost_le last_cost_le Cheap)

variable {n κ : ℕ} {lo hi m : ℤ}

/-! ### Two searches -/

theorem both_spec {p q : ℤ → Steps Bool} (hp : Up lo hi p) (hq : Down lo hi q) {i : ℤ} (h1 : lo ≤ i) (h2 : i ≤ hi) :
    ((p i).val = true ∧ (q i).val = true ↔ (both lo hi p q).val.1 ≤ i ∧ i ≤ (both lo hi p q).val.2) := by
  rw [first_iff hp h1 h2, last_iff hq h1 h2]; rfl

theorem both_cost {p q : ℤ → Steps Bool} (hn : hi - lo ≤ n) (hc : ∀ i, lo ≤ i → i ≤ hi → (p i).cost ≤ κ ∧ (q i).cost ≤ κ) :
    (both lo hi p q).cost ≤ 2 * (lg n * (κ + 1) + 1) := by
  have a := first_cost_le hn fun i h1 h2 => (hc i h1 h2).1
  have b := last_cost_le hn fun i h1 h2 => (hc i h1 h2).2
  simp only [both, cost_bind, cost_pure]; omega

theorem around_spec {p : ℤ → Steps Bool} (h1 : lo ≤ m) (h2 : m ≤ hi) (hm : (p m).val = true)
    (hp : ∀ i j k, lo ≤ i → i ≤ j → j ≤ k → k ≤ hi → (p i).val = true → (p k).val = true → (p j).val = true) {i : ℤ} (i1 : lo ≤ i) (i2 : i ≤ hi) :
    ((p i).val = true ↔ (around lo hi m p).val.1 ≤ i ∧ i ≤ (around lo hi m p).val.2) := by
  have up : Up lo m p := fun i j a b c d => hp i j m a b c h2 d hm
  have down : Down m hi p := fun i j a b c d => hp m i j h1 a b c hm d
  have x := first_iff up (i := m) h1 le_rfl
  have y := last_iff down (i := m) le_rfl h2
  simp only [hm, true_iff] at x y
  simp only [around, val_bind, val_pure]
  rcases le_total i m with h | h
  · rw [first_iff up i1 h]; omega
  · rw [last_iff down h i2]; omega

theorem around_cost {p : ℤ → Steps Bool} (hn : hi - lo ≤ n) (h1 : lo ≤ m) (h2 : m ≤ hi) (hc : ∀ i, lo ≤ i → i ≤ hi → (p i).cost ≤ κ) :
    (around lo hi m p).cost ≤ 2 * (lg n * (κ + 1) + 1) := by
  have a := first_cost_le (N := n) (p := p) (κ := κ) (show m - lo ≤ n by omega) fun i a b => hc i a (by omega)
  have b := last_cost_le (N := n) (p := p) (κ := κ) (show hi - m ≤ n by omega) fun i a b => hc i (by omega) b
  simp only [around, cost_bind, cost_pure]; omega

/-! ### Runs -/

theorem Mono.tail {g : ℤ → ℤ} (H : Mono g lo hi) (h : lo ≤ m) : Mono g m hi := by
  rcases H with H | H
  · exact Or.inl fun i j a b c => H i j (h.trans a) b c
  · exact Or.inr fun i j a b c => H i j (h.trans a) b c

theorem runs_spec {g : ℤ → Steps ℤ} (hn : ∀ x, lo ≤ x → hi - x ≤ n) : ∀ (k : ℕ) (l : ℤ) (V : Finset ℤ), (hi + 1 - l).toNat ≤ k → lo ≤ l →
    Mono (fun i => (g i).val) l hi → (∀ i, l ≤ i → i ≤ hi → (g i).val ∈ V ∧ (g i).cost ≤ κ) →
    Splits (fun i => (g i).val) hi l (runs g hi l).val ∧ (runs g hi l).val.length ≤ V.card ∧
      (runs g hi l).cost ≤ (lg n * (κ + 1) + κ + 2) * V.card + 1 := by
  intro k
  induction k with
  | zero =>
    intro l V hk _ _ _
    rw [runs]
    have h : ¬ l ≤ hi := by omega
    simp only [h, ↓reduceDIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_nil]
    exact ⟨by simp only [Splits]; omega, Nat.zero_le _, by omega⟩
  | succ k ih =>
    intro l V hk hl hg hV
    by_cases h : l ≤ hi
    swap
    · rw [runs]
      simp only [h, ↓reduceDIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_nil]
      exact ⟨by simp only [Splits]; omega, Nat.zero_le _, by omega⟩
    have down : Down l hi fun i => do let w ← g i; return decide (w = (g l).val) := fun i j a b c d => by
      simp only [val_bind, val_pure, decide_eq_true_eq] at d ⊢
      rcases hg with hg | hg
      · exact le_antisymm ((hg i j a b c).trans d.le) (hg l i le_rfl a (b.trans c))
      · exact le_antisymm (hg l i le_rfl a (b.trans c)) (d.ge.trans (hg i j a b c))
    have key := fun i a b => last_iff down (i := i) a b
    have rng := last_range (fun i => do let w ← g i; return decide (w = (g l).val)) (show l ≤ hi + 1 by omega)
    have cst := last_cost_le (N := n) (κ := κ) (p := fun i => do let w ← g i; return decide (w = (g l).val)) (hn l hl)
      fun i a b => by simpa using (hV i a b).2
    simp only [val_bind, val_pure, decide_eq_true_eq] at key
    rw [runs]
    simp only [h, ↓reduceDIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons]
    generalize (last l hi fun i => do let w ← g i; return decide (w = (g l).val)) = e at key rng cst
    have he : l ≤ e.val := (key l le_rfl h).1 rfl
    rw [max_eq_right he]
    have hin := (hV l le_rfl h).1
    obtain ⟨s1, s2, s3⟩ := ih (e.val + 1) (V.erase (g l).val) (by omega) (by omega) (hg.tail (by omega)) fun i a b =>
      ⟨Finset.mem_erase.2 ⟨fun hc => by have := (key i (by omega) b).1 hc; omega, (hV i (by omega) b).1⟩, (hV i (by omega) b).2⟩
    have hV1 := (hV l le_rfl h).2
    rw [← Finset.card_erase_add_one hin, Nat.mul_add, Nat.mul_one]
    exact ⟨⟨⟨rfl, he, rng.2⟩, fun i a (b : i ≤ e.val) => (key i a (b.trans rng.2)).2 b, s1⟩, by omega, by omega⟩

/-- **The searches.** -/
def findGood : {P // FindGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => 2 * (lg n * (κ + 1) + 1) + (κ + 2) := by cheap
  have hP' : ∀ n κ, 2 * (lg n * (κ + 1) + 1) + (κ + 2) ≤ P.unit n κ := hP
  refine ⟨P, fun n κ lo hi hn => ⟨fun p q hp hq hc => ⟨fun i h1 h2 => both_spec hp hq h1 h2, fun h => ?_, ?_⟩,
    fun m p h1 h2 hm hp hc => ⟨fun i i1 i2 => around_spec h1 h2 hm hp i1 i2, ?_, ?_⟩, fun g V hg hV => ?_⟩⟩
  · exact ⟨(first_range p h).1, (last_range q h).2⟩
  · have := both_cost hn hc; have := hP' n κ; omega
  · exact ⟨(first_range p (show lo ≤ m + 1 by omega)).1, (last_range p (show m ≤ hi + 1 by omega)).2⟩
  · have := around_cost hn h1 h2 hc; have := hP' n κ; omega
  · obtain ⟨a, b, c⟩ := runs_spec (n := n) (κ := κ) (lo := lo) (fun x hx => by omega) _ lo V le_rfl le_rfl hg hV
    refine ⟨a, b, c.trans ?_⟩
    have := hP' n κ
    calc _ ≤ P.unit n κ * V.card + P.unit n κ := by gcongr <;> omega
      _ = _ := by ring

/-! ### Writing a monotone function into a store -/

def WriteGood (P : Price) : Prop := ∀ (n κ : ℕ) (lo hi : ℤ) (C : Cold) (f : ℤ → ℤ), lo ≤ hi → hi - lo ≤ n → C.Reads κ lo hi f →
  ∀ (mins : Prop) (v : Vec) (F : ℤ → ℤ), (mins → C.Mins lo hi f) → Vec.Is mins f lo hi v F →
    ∀ (l h : ℤ) (g : ℤ → Steps ℤ) (V : Finset ℤ), lo ≤ l → h ≤ hi → Mono (fun i => (g i).val) l h →
      (∀ i, l ≤ i → i ≤ h → (g i).val ∈ V ∧ (g i).cost ≤ κ) →
      Vec.Is mins f lo hi (write C v l h g).val (fun i => if l ≤ i ∧ i ≤ h then (g i).val else F i) ∧ (write C v l h g).cost ≤ P.unit n κ * (V.card + 1)

theorem Vec.Is.congr {mins : Prop} {f F G : ℤ → ℤ} {v : Vec} (H : Vec.Is mins f lo hi v F) (h : ∀ i, lo ≤ i → i ≤ hi → F i = G i) :
    Vec.Is mins f lo hi v G := ⟨H.lo_eq, H.hi_eq, H.wide, H.small, H.dep, fun i a b => (H.val i a b).trans (h i a b), H.right⟩

theorem setAll_spec {C : Cold} {f g : ℤ → ℤ} {mins : Prop} {K : ℕ} (hlo : lo ≤ hi)
    (hS : ∀ v F, Vec.Is mins f lo hi v F → ∀ l h c, Vec.Is mins f lo hi (v.set C l h c).val (fun i => if l ≤ i ∧ i ≤ h then c else F i) ∧
      (v.set C l h c).cost ≤ K) : ∀ (rs : List (ℤ × ℤ × ℤ)) (l h : ℤ) (v : Vec) (F : ℤ → ℤ), Splits g h l rs → Vec.Is mins f lo hi v F →
    Vec.Is mins f lo hi (setAll C v rs).val (fun i => if l ≤ i ∧ i ≤ h then g i else F i) ∧ (setAll C v rs).cost ≤ (K + 1) * rs.length + 1 := by
  intro rs
  induction rs with
  | nil =>
    intro l h v F hs H
    simp only [Splits] at hs
    exact ⟨H.congr fun i _ _ => (ite_eq_right (by omega)).symm, by simp [setAll]⟩
  | cons r rs ih =>
    rintro l h v F ⟨⟨h1, h2, h3⟩, h4, h5⟩ H
    obtain ⟨a, b⟩ := hS v F H r.1 r.2.1 r.2.2
    obtain ⟨c, d⟩ := ih _ h _ _ h5 a
    simp only [setAll, val_bind, cost_bind, cost_tick, List.length_cons, Nat.mul_add, Nat.mul_one]
    refine ⟨c.congr fun i _ _ => ?_, by omega⟩
    split_ifs with e1 e2 e3 e4
    all_goals first | rfl | omega | exact (h4 i (by omega) (by omega)).symm

def writeGood : {P // WriteGood P} := by
  obtain ⟨P₁, h₁⟩ := vecGood
  obtain ⟨P₂, h₂⟩ := findGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₁.unit n κ + P₂.unit n κ + 2 := by cheap
  have hP' : ∀ n κ, P₁.unit n κ + P₂.unit n κ + 2 ≤ P.unit n κ := hP
  refine ⟨P, fun n κ lo hi C f hlo hn hC mins v F hM H l h g V hl hh hg hV => ?_⟩
  obtain ⟨a, b, c⟩ := (h₂ n κ l h (by omega)).2.2 g V hg hV
  obtain ⟨d, e⟩ := setAll_spec hlo (fun v F H => ((h₁ n κ lo hi C f hlo hn hC).2 mins v F hM H).2.2.1) _ l h v F a H
  refine ⟨d, ?_⟩
  simp only [write, cost_bind]
  have := hP' n κ
  calc _ ≤ P₂.unit n κ * (V.card + 1) + ((P₁.unit n κ + 1) * V.card + 1) := Nat.add_le_add c (e.trans (by gcongr))
    _ ≤ (P₁.unit n κ + P₂.unit n κ + 2) * (V.card + 1) := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_right _ this

/-! ### Which maxima change -/

/-- `A`, `B`: the lower and the higher state, arguments against sites; `F`, `F'`: their maxima; `[a, b)`: the slices of the mask, needed only where
entries exist. -/
def GainsGood (P : Price) : Prop := ∀ (n κ : ℕ) (lo hi : ℤ) (A B : PMat) (D : ℤ → ℤ → Prop) (a b F F' : ℤ → ℤ), lo ≤ hi + 1 → hi - lo ≤ n → B.Inc →
  Raised A B D → Antitone a → Antitone b → (∀ j z, A.ok j z → (D j z ↔ a j ≤ z ∧ z < b j)) → (∀ j, lo ≤ j → j ≤ hi → Best A j (F j) ∧ Best B j (F' j)) →
  (∀ ext ends : ℤ → Steps (ℤ × ℤ), (∀ j, lo ≤ j → j ≤ hi → (Least B j (ext j).val.1 ∧ Greatest B j (ext j).val.2) ∧ (ends j).val = (a j, b j) ∧
      (ext j).cost ≤ κ ∧ (ends j).cost ≤ κ) → let r := gains lo hi ext ends
    (∀ j, lo ≤ j → j ≤ hi → F' j = F j + if r.val.1 ≤ j ∧ j ≤ r.val.2 then 1 else 0) ∧ (lo ≤ r.val.1 ∧ r.val.2 ≤ hi) ∧ r.cost ≤ P.unit n κ) ∧
  ∀ (s t m : ℤ) (p : ℤ → Steps Bool), B.Within s t → lo ≤ m → m ≤ hi → (p m).val = true →
    (∀ j, lo ≤ j → j ≤ hi → ((p j).val = true ↔ ∃ z, Win A j z ∧ D j z) ∧ (p j).cost ≤ κ) → let r := around lo hi m p
    (∀ j, lo ≤ j → j ≤ hi → F' j = F j + if r.val.1 ≤ j ∧ j ≤ r.val.2 then 1 else 0) ∧ (lo ≤ r.val.1 ∧ r.val.2 ≤ hi) ∧ r.cost ≤ P.unit n κ

def gainsGood : {P // GainsGood P} := by
  obtain ⟨P₂, h₂⟩ := findGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₂.unit n (2 * κ) + P₂.unit n κ := by cheap
  have hP' : ∀ n κ, P₂.unit n (2 * κ) + P₂.unit n κ ≤ P.unit n κ := hP
  refine ⟨P, fun n κ lo hi A B D a b F F' hlo hn hB hR ha hb hD hF => ⟨fun ext ends hE => ?_, fun s t m p hW m1 m2 hm hp => ?_⟩⟩
  · have fin : ∀ (r : ℤ × ℤ), (∀ j, lo ≤ j → j ≤ hi → (F' j = F j + 1 ↔ r.1 ≤ j ∧ j ≤ r.2)) →
        ∀ j, lo ≤ j → j ≤ hi → F' j = F j + if r.1 ≤ j ∧ j ≤ r.2 then 1 else 0 := fun r hr j h1 h2 => by
      have x := raised_iff hR (hF j h1 h2).1 (hF j h1 h2).2
      have y := hr j h1 h2
      split_ifs with c
      · exact y.2 c
      · have : ¬ F' j = F j + 1 := fun h => c (y.1 h)
        omega
    have up : Up lo hi fun j => do let w ← ext j; let e ← ends j; return decide (e.1 ≤ w.1) := fun i j h1 h2 h3 h => by
      simp only [val_bind, val_pure, decide_eq_true_eq, (hE i h1 (h2.trans h3)).2.1, (hE j (h1.trans h2) h3).2.1] at h ⊢
      exact change_up hB ha h2 (hE i h1 (h2.trans h3)).1.1 (hE j (h1.trans h2) h3).1.1 h
    have down : Down lo hi fun j => do let w ← ext j; let e ← ends j; return decide (w.2 < e.2) := fun i j h1 h2 h3 h => by
      simp only [val_bind, val_pure, decide_eq_true_eq, (hE i h1 (h2.trans h3)).2.1, (hE j (h1.trans h2) h3).2.1] at h ⊢
      exact change_down hB hb h2 (hE i h1 (h2.trans h3)).1.2 (hE j (h1.trans h2) h3).1.2 h
    obtain ⟨x, y, z⟩ := (h₂ n (2 * κ) lo hi hn).1 _ _ up down fun i h1 h2 => by
      have := (hE i h1 h2).2.2
      simp only [cost_bind, cost_pure]; omega
    refine ⟨fin _ fun j h1 h2 => ?_, y hlo, z.trans (by have := hP' n κ; omega)⟩
    have := x j h1 h2
    simp only [val_bind, val_pure, decide_eq_true_eq, (hE j h1 h2).2.1] at this
    exact (change_iff hR (hD j) (hF j h1 h2).1 (hF j h1 h2).2 (hE j h1 h2).1.1 (hE j h1 h2).1.2).trans this
  · have chg : ∀ j, lo ≤ j → j ≤ hi → ((p j).val = true ↔ F' j = F j + 1) := fun j h1 h2 =>
      (hp j h1 h2).1.trans (raised_iff hR (hF j h1 h2).1 (hF j h1 h2).2).2.2.symm
    obtain ⟨x, y, z⟩ := (h₂ n κ lo hi hn).2.1 m p m1 m2 hm (fun i j k h1 h2 h3 h4 h5 h6 => (chg j (by omega) (by omega)).2
      (change_between hR hB hW ha hb hD h2 h3 (fun x x1 x2 => hF x (by omega) (by omega)) ((chg i h1 (by omega)).1 h5) ((chg k (by omega) h4).1 h6)))
      fun j h1 h2 => (hp j h1 h2).2
    refine ⟨fun j h1 h2 => ?_, y, z.trans (by have := hP' n κ; omega)⟩
    have w := raised_iff hR (hF j h1 h2).1 (hF j h1 h2).2
    have u := (chg j h1 h2).symm.trans (x j h1 h2)
    split_ifs with c
    · exact u.2 c
    · have : ¬ F' j = F j + 1 := fun h => c (u.1 h)
      omega

end RangeLIS.BelowHalf.Store
