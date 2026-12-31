module

public import RangeLIS.BelowHalf.RouteBuild
public import RangeLIS.BelowHalf.RouteHighDefs

/-!
# Part 8: the cuts, and small programs on lists

**`cutsOf_spec`**: the cuts after `x` increase strictly up to `X`; two neighbours are at most `d` apart; all given columns are among them; there are at most
`(X - 1) / d - x / d + c + 1` of them for `c` given columns. `back_spec`, `without_spec`, `turnS_spec`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS

/-! ### Cuts -/

theorem next_multiple {d x : ℤ} (hd : 0 < d) : x < (x / d + 1) * d ∧ (x / d + 1) * d ≤ x + d ∧ (x / d + 1) * d / d = x / d + 1 := by
  refine ⟨Int.lt_ediv_add_one_mul_self x hd, ?_, Int.mul_ediv_cancel _ hd.ne'⟩
  have := Int.ediv_mul_le x hd.ne'; linarith

/-- What the list of cuts after `x` satisfies. `N` bounds their number. -/
structure CutsOk (d X x : ℤ) (cs bs : List ℤ) (N : ℤ) : Prop where
  grows : Grows x bs X
  near : ∀ a b, Next x bs a b → b - a ≤ d
  all : ∀ c ∈ cs, c ≤ x ∨ c ∈ bs
  few : (bs.length : ℤ) ≤ N

/-- Given columns after `x`. -/
def later (x : ℤ) (cs : List ℤ) : ℤ := (cs.filter fun c => decide (x < c)).length

theorem later_mono {x y : ℤ} (h : x ≤ y) (cs : List ℤ) : later y cs ≤ later x cs := by
  unfold later
  exact_mod_cast (List.monotone_filter_right cs fun c hc => by simp only [decide_eq_true_eq] at hc ⊢; omega).length_le

/-- The bound for the number of cuts. -/
def cutsNo (d X x : ℤ) (cs : List ℤ) : ℤ := if x < X then (X - 1) / d - x / d + later x cs + 1 else 0

theorem cutsOf_aux {d X : ℤ} (hd : 0 < d) : ∀ (k : ℕ) (x : ℤ) (cs : List ℤ), (X - x).toNat + cs.length ≤ k → x ≤ X → cs.Pairwise (· < ·) → (∀ c ∈ cs, c ≤ X) →
    CutsOk d X x cs (cutsOf d X x cs).val (cutsNo d X x cs) ∧ ((cutsOf d X x cs).cost : ℤ) ≤ cutsNo d X x cs + cs.length + 1 := by
  intro k
  have nil : ∀ x : ℤ, x = X → CutsOk d X x [] (cutsOf d X x []).val (cutsNo d X x []) ∧ ((cutsOf d X x []).cost : ℤ) ≤ cutsNo d X x [] + ([] : List ℤ).length + 1 := by
    rintro x rfl
    rw [cutsOf]
    simp only [lt_irrefl, false_and, ↓reduceDIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, cutsNo, ↓reduceIte]
    exact ⟨⟨rfl, by simp [Next], by simp, by simp⟩, by simp⟩
  induction k with
  | zero =>
    intro x cs hk hx _ _
    have h2 : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h2; exact nil x (by omega)
  | succ k ih =>
    intro x cs hk hx hcs hX
    obtain ⟨m1, m2, m3⟩ := next_multiple (x := x) hd
    have mono : ∀ {a b : ℤ}, a ≤ b → a / d ≤ b / d := fun h => Int.ediv_le_ediv hd h
    -- one more cut `y`, and the rest for the same list
    have step : ∀ y : ℤ, x < y → y ≤ X → y - x ≤ d → (X - y).toNat + cs.length ≤ k → (∀ c ∈ cs, x < c → y ≤ c) → (y < X → - (y / d) + later y cs + 1 ≤ - (x / d) + later x cs) →
        CutsOk d X x cs (y :: (cutsOf d X y cs).val) (cutsNo d X x cs) ∧ (((cutsOf d X y cs).cost : ℤ) + 1 ≤ cutsNo d X x cs + cs.length + 1) := by
      intro y y1 y2 y3 y4 y5 y8
      obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := ih y cs y4 y2 hcs hX
      have h0 : x / d ≤ (X - 1) / d := mono (by omega)
      have h1 : 0 ≤ later x cs := by unfold later; positivity
      have hN : cutsNo d X y cs + 1 ≤ cutsNo d X x cs := by
        unfold cutsNo; rw [if_pos (y1.trans_le y2)]
        split_ifs with h
        · have := y8 h; omega
        · omega
      refine ⟨⟨⟨y1, a1⟩, fun a b h => ?_, fun c hc => ?_, by simp only [List.length_cons]; push_cast; omega⟩, by omega⟩
      · rcases h with ⟨rfl, rfl⟩ | h
        exacts [y3, a2 a b h]
      · rcases a3 c hc with h | h
        · by_cases e' : c ≤ x
          · exact Or.inl e'
          · have := y5 c hc (not_le.1 e')
            exact Or.inr (by rw [le_antisymm h this]; simp)
        · exact Or.inr (by simp [h])
    cases cs with
    | nil =>
      by_cases h : x < X
      · obtain ⟨a, b⟩ := step (min X ((x / d + 1) * d)) (lt_min h m1) (min_le_left _ _) (by have := min_le_right X ((x / d + 1) * d); omega)
          (by simp only [List.length_nil] at hk ⊢; have := lt_min h m1; have := min_le_left X ((x / d + 1) * d); omega) (by simp) fun hy => by
            have : min X ((x / d + 1) * d) = (x / d + 1) * d := min_eq_right (by by_contra hh; rw [min_eq_left (by omega)] at hy; exact lt_irrefl _ hy)
            rw [this, m3]; simp [later]
        rw [cutsOf]
        simp only [h, hd, and_self, ↓reduceDIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
        exact ⟨a, by push_cast; omega⟩
      · exact nil x (by omega)
    | cons c cs =>
      by_cases h1 : c ≤ x
      · obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := ih x cs (by simp only [List.length_cons] at hk; omega) hx (List.Pairwise.of_cons hcs) fun c hc => hX c (by simp [hc])
        have e : cutsNo d X x (c :: cs) = cutsNo d X x cs := by unfold cutsNo later; rw [List.filter_cons_of_neg (by simpa using h1)]
        rw [cutsOf, e]
        simp only [h1, ↓reduceIte, val_bind, cost_bind, cost_tick]
        refine ⟨⟨a1, a2, fun b hb => ?_, a4⟩, by simp only [List.length_cons]; push_cast; omega⟩
        rcases List.mem_cons.1 hb with rfl | hb
        exacts [Or.inl h1, a3 b hb]
      · have hcX := hX c (by simp)
        have h : x < X := by omega
        have hy : x < min (min X ((x / d + 1) * d)) c := lt_min (lt_min h m1) (not_le.1 h1)
        have hy1 : min (min X ((x / d + 1) * d)) c ≤ X := (min_le_left _ _).trans (min_le_left _ _)
        have hy2 : min (min X ((x / d + 1) * d)) c ≤ (x / d + 1) * d := (min_le_left _ _).trans (min_le_right _ _)
        have hy3 : min (min X ((x / d + 1) * d)) c ≤ c := min_le_right _ _
        have hy4 : min (min X ((x / d + 1) * d)) c = X ∨ min (min X ((x / d + 1) * d)) c = (x / d + 1) * d ∨ min (min X ((x / d + 1) * d)) c = c := by
          rcases min_choice (min X ((x / d + 1) * d)) c with h | h
          · rcases min_choice X ((x / d + 1) * d) with h' | h'
            exacts [Or.inl (h.trans h'), Or.inr (Or.inl (h.trans h'))]
          · exact Or.inr (Or.inr h)
        generalize hyy : min (min X ((x / d + 1) * d)) c = y at *
        obtain ⟨a, b⟩ := step y hy hy1 (by omega) (by omega) (fun b hb _ => by
          rcases List.mem_cons.1 hb with rfl | hb
          · exact hy3
          · exact hy3.trans (List.rel_of_pairwise_cons hcs hb).le) fun hyX => by
            have h5 := later_mono hy.le (c :: cs)
            rcases hy4 with rfl | e | rfl
            · exact absurd hyX (lt_irrefl _)
            · rw [e, m3]; rw [e] at h5; omega
            · have h6 : later y (y :: cs) + 1 ≤ later x (y :: cs) := by
                have := later_mono hy.le cs
                unfold later at this ⊢
                rw [List.filter_cons_of_neg (by simp), List.filter_cons_of_pos (by simpa using hy)]
                simp only [List.length_cons]; push_cast; omega
              have := mono hy.le; omega
        rw [cutsOf]
        simp only [h1, h, hd, and_self, ↓reduceIte, ↓reduceDIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, hyy]
        exact ⟨a, by push_cast; omega⟩

/-- **The cuts from column `0`**: at most `g` of them if `X ≤ d g'` and `g' + c ≤ g` for `c` given columns. -/
theorem cutsOf_spec {d X : ℤ} (hd : 0 < d) (hX0 : 0 ≤ X) {cs : List ℤ} (hcs : cs.Pairwise (· < ·)) (hX : ∀ c ∈ cs, c ≤ X) {g' : ℕ} (hg : X ≤ d * g') :
    CutsOk d X 0 cs (cutsOf d X 0 cs).val (g' + cs.length) ∧ (cutsOf d X 0 cs).cost ≤ g' + 2 * cs.length + 1 := by
  obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := cutsOf_aux hd _ 0 cs le_rfl hX0 hcs hX
  have h1 : later 0 cs ≤ cs.length := by unfold later; exact_mod_cast List.length_filter_le _ _
  have h2 : cutsNo d X 0 cs ≤ g' + cs.length := by
    unfold cutsNo
    split_ifs with h
    · have : (X - 1) / d < g' := Int.ediv_lt_of_lt_mul hd (by rw [mul_comm]; omega)
      rw [Int.zero_ediv]; omega
    · positivity
  exact ⟨⟨a1, a2, a3, a4.trans h2⟩, by omega⟩

/-! ### Lists -/

theorem back_spec {α : Type} : ∀ (l acc : List α), (back l acc).val = l.reverse ++ acc ∧ (back l acc).cost = l.length + 1
  | [], acc => by simp [back]
  | x :: l, acc => by
    obtain ⟨a, b⟩ := back_spec l (x :: acc)
    simp only [back, val_bind, a, cost_bind, cost_tick, b, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact ⟨trivial, by omega⟩

theorem turnS_spec (X Y : ℤ) (Z : List Point) : (turnS X Y Z).val = turn X Y Z ∧ (turnS X Y Z).cost = 2 * Z.length + 2 := by
  obtain ⟨a, b⟩ := back_spec (Z.map (turnP X Y)) []
  simp only [turnS, val_bind, val_mapL, a, cost_bind, cost_mapL, b, List.append_nil, List.length_map]
  exact ⟨rfl, by omega⟩

theorem without_spec : ∀ (k : ℕ) (ps Z : List Point), ps.length + Z.length ≤ k → ps.Pairwise (fun p q => p.1 < q.1) → Sorted Z →
    (without ps Z).val = Z.filter (fun z => decide (z ∉ ps)) ∧ (without ps Z).cost ≤ ps.length + Z.length + 1 := by
  intro k
  induction k with
  | zero =>
    intro ps Z hk _ _
    have h1 : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : Z = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1 h2; rw [without]; simp
  | succ k ih =>
    intro ps Z hk hp hZ
    cases Z with
    | nil => rw [without]; simp
    | cons z Z =>
      cases ps with
      | nil => rw [without] <;> simp
      | cons p ps =>
        have hz : ∀ y ∈ Z, z.1 < y.1 := fun y hy => List.rel_of_pairwise_cons hZ hy
        have hq : ∀ q ∈ ps, p.1 < q.1 := fun q hq => List.rel_of_pairwise_cons hp hq
        simp only [List.length_cons] at hk
        rw [without]
        by_cases h1 : p.1 < z.1
        · obtain ⟨a, b⟩ := ih ps (z :: Z) (by simp only [List.length_cons]; omega) (List.Pairwise.of_cons hp) hZ
          simp only [h1, ↓reduceIte, val_bind, cost_bind, cost_tick, a]
          refine ⟨List.filter_congr fun y hy => ?_, by simp only [List.length_cons] at b ⊢; omega⟩
          have : y ≠ p := fun e => by
            rcases List.mem_cons.1 hy with rfl | hy
            · rw [e] at h1; exact lt_irrefl _ h1
            · have := hz y hy; rw [e] at this; omega
          simp [this]
        · have e2 : (p.1 = z.1 ∧ p.2 = z.2) = (p = z) := propext Prod.ext_iff.symm
          simp only [e2]
          by_cases h2 : p = z
          · obtain ⟨a, b⟩ := ih ps Z (by omega) (List.Pairwise.of_cons hp) (List.Pairwise.of_cons hZ)
            simp only [h1, h2, ↓reduceIte, val_bind, cost_bind, cost_tick, a, lt_irrefl]
            rw [List.filter_cons_of_neg (by simp)]
            refine ⟨List.filter_congr fun y hy => ?_, by simp only [List.length_cons]; omega⟩
            have : y ≠ z := fun e => by have := hz y hy; rw [e] at this; exact lt_irrefl _ this
            simp [this]
          · obtain ⟨a, b⟩ := ih (p :: ps) Z (by simp only [List.length_cons]; omega) hp (List.Pairwise.of_cons hZ)
            simp only [h1, h2, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a]
            have hzp : z ∉ p :: ps := fun h => by
              rcases List.mem_cons.1 h with h | h
              · exact h2 h.symm
              · have := hq z h; omega
            rw [List.filter_cons_of_pos (by simpa using hzp)]
            exact ⟨rfl, by simp only [List.length_cons] at b ⊢; omega⟩

end RangeLIS.BelowHalf.Route
