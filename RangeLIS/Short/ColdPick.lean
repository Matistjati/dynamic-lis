import RangeLIS.Curve.RBirthStatements

/-!
# The short proof, §12.6: the best rows of extended scores (for lem:cold-desk)

**Paper:** `lem:cold-desk`: "The scores are extended, so we divide the given interval of rows into those that are feasible at the given column and the others, and compare the best rows of both parts."

| text | here |
|---|---|
| "row `x` is feasible if `x ≤ z` or `x ≤ p₂`" | `x ≤ y`, `y` the answer of `h` at the column |
| the selector for the feasible rows; it can find none | `near`, with an answer in the sense of `NearOk`; `none`: no row is feasible |
| "For rows that are not feasible the sum falls weakly with the site … So the first one is best, and binary search finds the last one with the same sum." | `farT` |
| pivots as rows; feasible: `p₂ ≤ z` | `pivotPickT`: a suffix of the pivots is not feasible, and the first one of it is best |

**The last line is simpler than the text**, which builds another selector for the pivots that are not feasible.  Among them the sums fall weakly with the pivot, too (`ColdLayer.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Ord (PMat offer)
open RangeLIS.BelowHalf.Sel (IsAnswer within)
open DynLIS.CubeBlock
open DynLIS.CubeOuter (lg)

/-- What a selector answers: the largest value, the least and the greatest row where it is attained. -/
abbrev Found := Option (ℤ × ℤ × ℤ)

/-- The rows `s' … t`, none of them feasible: the first one, and the last one with the same sum. -/
def farT (f a : Entry) (i p s' t : ℤ) : Steps (ℤ × ℤ × ℤ) := do
  let u ← scoreT f a i p s'
  let r ← K3.last s' t fun x => do
    let v ← scoreT f a i p x
    return decide (v = u)
  return (u, s', r)

/-- "compare the best rows of both parts". -/
def joinA (r : Found) (u : ℤ × ℤ × ℤ) : ℤ × ℤ := match r with
  | none => u.2
  | some v => if v.1 < u.1 then u.2 else if u.1 < v.1 then v.2 else (v.2.1, u.2.2)

/-- **The least and the greatest best row among `s … t`** of `f_i(x) + a(x,p)`; the rows up to `h p` are feasible. -/
def steepPickT (near : ℤ → ℤ → ℤ → ℤ → Steps Found) (h : ℤ → Steps ℤ) (f a : Entry) : Pick := fun i p s t => do
  let y ← h p
  let r ← near i p s t
  if t ≤ y then return (r.map Prod.snd).getD (s, s)
  else do
    let u ← farT f a i p (max s (y + 1)) t
    return joinA r u

/-- **A best pivot among `q … q'`** at the end `j`; the pivots up to the height `j` are feasible.  Only the first component counts: the least best one. -/
def pivotPickT (near : ℤ → ℤ → ℤ → Steps Found) (h w : ℤ → Steps ℤ) (c : Entry) : Pick₂ := fun j q q' => do
  let m ← K3.first q q' fun p => do
    let y ← h p
    return decide (j < y)
  let r ← near j q q'
  if q' < m then return (r.map Prod.snd).getD (q, q)
  else do
    let u ← w m
    let v ← c m j
    match r with
      | none => return (m, m)
      | some v' => return if v'.1 < u + v then (m, m) else v'.2

/-! ### Right answers -/

/-- The answer `r` of a selector about the rows of `s … t` with `ok`. -/
def NearOk (g : ℤ → ℤ) (ok : ℤ → Prop) (s t : ℤ) : Found → Prop
  | none => ∀ x, s ≤ x → x ≤ t → ¬ ok x
  | some (v, l, m) => ((s ≤ l ∧ l ≤ t) ∧ ok l ∧ g l = v) ∧ ((s ≤ m ∧ m ≤ t) ∧ ok m ∧ g m = v) ∧ ∀ x, s ≤ x → x ≤ t → ok x → g x ≤ v ∧ (g x = v → l ≤ x ∧ x ≤ m)

/-- From the words of the library. -/
theorem near_of {A : PMat} {p s t : ℤ} {r : Found} {g : ℤ → ℤ} {ok : ℤ → Prop} (h : IsAnswer (within A s t) p r) (h1 : ∀ x, s ≤ x → x ≤ t → (A.ok p x ↔ ok x))
    (h2 : ∀ x, s ≤ x → x ≤ t → ok x → A.val p x = g x) : NearOk g ok s t r := by
  have W : ∀ x, (within A s t).ok p x ↔ (s ≤ x ∧ x ≤ t) ∧ ok x := fun x =>
    ⟨fun k => ⟨k.1.2, (h1 x k.1.2.1 k.1.2.2).1 k.2⟩, fun k => ⟨⟨trivial, k.1⟩, (h1 x k.1.1 k.1.2).2 k.2⟩⟩
  rcases r with _ | ⟨v, l, m⟩
  · exact fun x x1 x2 k => h x ((W x).2 ⟨⟨x1, x2⟩, k⟩)
  · obtain ⟨⟨z, z1, z2⟩, ⟨l1, l2⟩, m1, m2⟩ := h
    have ev : ∀ x, (within A s t).ok p x → A.val p x = g x := fun x k => h2 x ((W x).1 k).1.1 ((W x).1 k).1.2 ((W x).1 k).2
    have z2 : A.val p z = v := z2
    have same : ∀ x, BelowHalf.Ord.Win (within A s t) p x → g x = v := fun x k => by
      have a1 : A.val p z ≤ A.val p x := k.2 z z1.1
      have a2 : A.val p x ≤ A.val p z := z1.2 x k.1
      rw [← ev x k.1]; omega
    refine ⟨⟨((W l).1 l1.1).1, ((W l).1 l1.1).2, same l l1⟩, ⟨((W m).1 m1.1).1, ((W m).1 m1.1).2, same m m1⟩, fun x x1 x2 k => ?_⟩
    have o := (W x).2 ⟨⟨x1, x2⟩, k⟩
    have a1 : A.val p x ≤ A.val p z := z1.2 x o
    refine ⟨by rw [← ev x o]; omega, fun e => ?_⟩
    have w : BelowHalf.Ord.Win (within A s t) p x := ⟨o, fun y k' => by
      have b : A.val p y ≤ A.val p z := z1.2 y k'
      show A.val p y ≤ A.val p x
      rw [ev x o, e]; omega⟩
    exact ⟨l2 x w, m2 x w⟩

section
variable {g : ℤ → ℤ} {s t y : ℤ}

theorem join_ok {r : Found} {e : ℤ} (hs : s ≤ t) (hr : NearOk g (fun x => x ≤ y) s t r) (hy : y < t) (anti : ∀ x x', max s (y + 1) ≤ x → x ≤ x' → x' ≤ t → g x' ≤ g x)
    (he : (max s (y + 1) ≤ e ∧ e ≤ t) ∧ ∀ x, max s (y + 1) ≤ x → x ≤ t → (g x = g (max s (y + 1)) ↔ x ≤ e)) :
    IsLeast (Winners s t g) (joinA r (g (max s (y + 1)), max s (y + 1), e)).1 ∧ IsGreatest (Winners s t g) (joinA r (g (max s (y + 1)), max s (y + 1), e)).2 := by
  set c := max s (y + 1) with hc
  have c1 : s ≤ c := le_max_left _ _
  have c2 : y + 1 ≤ c := le_max_right _ _
  have c3 : c ≤ t := max_le hs (by omega)
  have cc : ∀ x, s ≤ x → y < x → c ≤ x := fun x h1 h2 => max_le h1 (by omega)
  obtain ⟨⟨e1, e2⟩, e3⟩ := he
  have ee := (e3 e e1 e2).2 le_rfl
  have far : ∀ x, c ≤ x → x ≤ t → g x ≤ g c ∧ (g x = g c → x ≤ e) := fun x h1 h2 => ⟨anti c x le_rfl h1 h2, fun k => (e3 x h1 h2).1 k⟩
  rcases r with _ | ⟨v, l, m⟩
  · have all : ∀ x, s ≤ x → x ≤ t → c ≤ x := fun x h1 h2 => cc x h1 (not_le.1 (hr x h1 h2))
    have ec : c = s := le_antisymm (all s le_rfl hs) c1
    simp only [joinA]
    exact ⟨⟨⟨⟨c1, c3⟩, fun x h1 h2 => (far x (all x h1 h2) h2).1⟩, fun x hx => all x hx.1.1 hx.1.2⟩,
      ⟨⟨by omega, e2⟩, fun x h1 h2 => by rw [ee]; exact (far x (all x h1 h2) h2).1⟩, fun x hx => (far x (all x hx.1.1 hx.1.2) hx.1.2).2 (le_antisymm (far x (all x hx.1.1 hx.1.2) hx.1.2).1 (hx.2 c c1 c3))⟩
  · obtain ⟨⟨l1, l2, l3⟩, ⟨m1, m2, m3⟩, n⟩ := hr
    have split : ∀ x, s ≤ x → x ≤ t → (x ≤ y ∧ g x ≤ v ∧ (g x = v → l ≤ x ∧ x ≤ m)) ∨ (c ≤ x ∧ g x ≤ g c ∧ (g x = g c → x ≤ e)) := fun x h1 h2 => by
      rcases le_or_gt x y with k | k
      · exact .inl ⟨k, n x h1 h2 k⟩
      · exact .inr ⟨cc x h1 k, far x (cc x h1 k) h2⟩
    simp only [joinA]
    split_ifs with h1 h2
    · refine ⟨⟨⟨⟨c1, c3⟩, fun x x1 x2 => ?_⟩, fun x hx => ?_⟩, ⟨⟨by omega, e2⟩, fun x x1 x2 => ?_⟩, fun x hx => ?_⟩
      · dsimp only; rcases split x x1 x2 with k | k <;> omega
      · have := hx.2 c c1 c3
        rcases split x hx.1.1 hx.1.2 with k | k <;> omega
      · dsimp only; rcases split x x1 x2 with k | k <;> omega
      · have := hx.2 c c1 c3
        rcases split x hx.1.1 hx.1.2 with k | k
        · omega
        · exact k.2.2 (by omega)
    · refine ⟨⟨⟨l1, fun x x1 x2 => ?_⟩, fun x hx => ?_⟩, ⟨m1, fun x x1 x2 => ?_⟩, fun x hx => ?_⟩
      · dsimp only; rcases split x x1 x2 with k | k <;> omega
      · have := hx.2 l l1.1 l1.2
        rcases split x hx.1.1 hx.1.2 with k | k
        · exact (k.2.2 (by omega)).1
        · omega
      · dsimp only; rcases split x x1 x2 with k | k <;> omega
      · have := hx.2 l l1.1 l1.2
        rcases split x hx.1.1 hx.1.2 with k | k
        · exact (k.2.2 (by omega)).2
        · omega
    · refine ⟨⟨⟨l1, fun x x1 x2 => ?_⟩, fun x hx => ?_⟩, ⟨⟨by omega, e2⟩, fun x x1 x2 => ?_⟩, fun x hx => ?_⟩
      · dsimp only; rcases split x x1 x2 with k | k <;> omega
      · have := hx.2 l l1.1 l1.2
        rcases split x hx.1.1 hx.1.2 with k | k
        · exact (k.2.2 (by omega)).1
        · omega
      · dsimp only; rcases split x x1 x2 with k | k <;> omega
      · have := hx.2 l l1.1 l1.2
        rcases split x hx.1.1 hx.1.2 with k | k
        · omega
        · exact k.2.2 (by omega)

/-- No row is left over. -/
theorem only_ok {r : Found} (hs : s ≤ t) (hr : NearOk g (fun x => x ≤ y) s t r) (hy : t ≤ y) :
    IsLeast (Winners s t g) ((r.map Prod.snd).getD (s, s)).1 ∧ IsGreatest (Winners s t g) ((r.map Prod.snd).getD (s, s)).2 := by
  rcases r with _ | ⟨v, l, m⟩
  · exact absurd (hs.trans hy) (hr s le_rfl hs)
  · obtain ⟨⟨l1, l2, l3⟩, ⟨m1, m2, m3⟩, n⟩ := hr
    have n' := fun x x1 x2 => n x x1 x2 (x2.trans hy)
    exact ⟨⟨⟨l1, fun x x1 x2 => l3 ▸ (n' x x1 x2).1⟩, fun x hx => ((n' x hx.1.1 hx.1.2).2 (le_antisymm (n' x hx.1.1 hx.1.2).1 (l3 ▸ hx.2 l l1.1 l1.2))).1⟩,
      ⟨m1, fun x x1 x2 => m3 ▸ (n' x x1 x2).1⟩, fun x hx => ((n' x hx.1.1 hx.1.2).2 (le_antisymm (n' x hx.1.1 hx.1.2).1 (l3 ▸ hx.2 l l1.1 l1.2))).2⟩
end

/-- **Sites as rows**: both best rows are right. -/
theorem steepPick_spec {near : ℤ → ℤ → ℤ → ℤ → Steps Found} {h : ℤ → Steps ℤ} {f a : Entry} {i p s t y : ℤ} {g : ℤ → ℤ} {n κ κ' : ℕ} (hs : s ≤ t) (hn : t - s ≤ n) (hy : (h p).val = y ∧ (h p).cost ≤ κ)
    (hr : NearOk g (fun x => x ≤ y) s t (near i p s t).val ∧ (near i p s t).cost ≤ κ') (rd : ∀ x, s ≤ x → x ≤ t → (scoreT f a i p x).val = g x ∧ (scoreT f a i p x).cost ≤ 2 * κ)
    (anti : ∀ x x', s ≤ x → y < x → x ≤ x' → x' ≤ t → g x' ≤ g x) : let r := steepPickT near h f a i p s t
    IsLeast (Winners s t g) r.val.1 ∧ IsGreatest (Winners s t g) r.val.2 ∧ r.cost ≤ κ' + 3 * κ + lg n * (2 * κ + 1) + 1 := by
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨r1, r2⟩ := hr
  simp only [steepPickT, val_bind, cost_bind, y1]
  by_cases c : t ≤ y
  · simp only [if_pos c, val_pure, cost_pure]
    obtain ⟨a1, a2⟩ := only_ok hs r1 c
    exact ⟨a1, a2, by omega⟩
  · simp only [if_neg c]
    have c1 : s ≤ max s (y + 1) := le_max_left _ _
    have c2 : y + 1 ≤ max s (y + 1) := le_max_right _ _
    have c3 : max s (y + 1) ≤ t := max_le hs (by omega)
    obtain ⟨m, hm⟩ : ∃ m, m = max s (y + 1) := ⟨_, rfl⟩
    rw [← hm] at c1 c2 c3 ⊢
    obtain ⟨u1, u2⟩ := rd m c1 c3
    have tv : ∀ x, m ≤ x → x ≤ t → (((do let v ← scoreT f a i p x; return decide (v = (scoreT f a i p m).val) : Steps Bool)).val = true ↔ g x = g m) := fun x x1 x2 => by
      simp only [val_bind, val_pure, decide_eq_true_eq, u1, (rd x (c1.trans x1) x2).1]
    have dn : K3.Down m t fun x => (do let v ← scoreT f a i p x; return decide (v = (scoreT f a i p m).val) : Steps Bool) := fun x x' h1 h2 h3 h4 => by
      rw [tv x' (h1.trans h2) h3] at h4
      rw [tv x h1 (h2.trans h3)]
      have := anti x x' (c1.trans h1) (by omega) h2 h3
      have := anti m x c1 (by omega) h1 (h2.trans h3)
      omega
    have rg := K3.last_range (fun x => (do let v ← scoreT f a i p x; return decide (v = (scoreT f a i p m).val) : Steps Bool)) (show m ≤ t + 1 by omega)
    have li := fun x h1 h2 => K3.last_iff (i := x) dn h1 h2
    have lc := K3.last_cost_le (N := n) (κ := 2 * κ) (p := fun x => (do let v ← scoreT f a i p x; return decide (v = (scoreT f a i p m).val) : Steps Bool)) (lo := m) (hi := t) (by omega) fun x x1 x2 => by
      simpa only [cost_bind, cost_pure, add_zero] using (rd x (c1.trans x1) x2).2
    have m0 := (li m le_rfl c3).1 ((tv m le_rfl c3).2 rfl)
    have J := join_ok (e := (K3.last m t fun x => (do let v ← scoreT f a i p x; return decide (v = (scoreT f a i p m).val) : Steps Bool)).val) hs r1 (not_le.1 c)
      (fun x x' h1 h2 h3 => anti x x' (by omega) (by omega) h2 h3) (by rw [← hm]; exact ⟨⟨m0, rg.2⟩, fun x x1 x2 => (tv x x1 x2).symm.trans (li x x1 x2)⟩)
    rw [← hm] at J
    simp only [farT, val_bind, val_pure, cost_bind, cost_pure]
    rw [← u1] at J
    refine ⟨J.1, J.2, ?_⟩
    omega

/-- **Pivots as rows**: the least best row is right. -/
theorem pivotPick_spec {near : ℤ → ℤ → ℤ → Steps Found} {h w : ℤ → Steps ℤ} {c : Entry} {H g : ℤ → ℤ} {j q q' : ℤ} {n κ κ' : ℕ} (hs : q ≤ q') (hn : q' - q ≤ n)
    (hh : ∀ p, q ≤ p → p ≤ q' → (h p).val = H p ∧ (h p).cost ≤ κ) (up : ∀ p p', q ≤ p → p ≤ p' → p' ≤ q' → H p ≤ H p')
    (hr : NearOk g (fun p => H p ≤ j) q q' (near j q q').val ∧ (near j q q').cost ≤ κ')
    (rd : ∀ p, q ≤ p → p ≤ q' → (w p).val + (c p j).val = g p ∧ (w p).cost ≤ κ ∧ (c p j).cost ≤ κ) (anti : ∀ p p', q ≤ p → j < H p → p ≤ p' → p' ≤ q' → g p' ≤ g p) :
    let r := pivotPickT near h w c j q q'
    IsLeast (Winners q q' g) r.val.1 ∧ r.cost ≤ κ' + 2 * κ + lg n * (κ + 1) + 1 := by
  obtain ⟨r1, r2⟩ := hr
  have tv : ∀ p, q ≤ p → p ≤ q' → (((do let y ← h p; return decide (j < y) : Steps Bool)).val = true ↔ j < H p) := fun p p1 p2 => by
    simp only [val_bind, val_pure, decide_eq_true_eq, (hh p p1 p2).1]
  have U : K3.Up q q' fun p => (do let y ← h p; return decide (j < y) : Steps Bool) := fun p p' h1 h2 h3 h4 => by
    rw [tv p h1 (h2.trans h3)] at h4
    exact (tv p' (h1.trans h2) h3).2 (h4.trans_le (up p p' h1 h2 h3))
  have fi := fun p h1 h2 => (tv p h1 h2).symm.trans (K3.first_iff (i := p) U h1 h2)
  have fr := K3.first_range (fun p => (do let y ← h p; return decide (j < y) : Steps Bool)) (show q ≤ q' + 1 by omega)
  have fc := K3.first_cost_le (N := n) (κ := κ) (p := fun p => (do let y ← h p; return decide (j < y) : Steps Bool)) (lo := q) (hi := q') hn fun p p1 p2 => by
    simpa only [cost_bind, cost_pure, add_zero] using (hh p p1 p2).2
  simp only [pivotPickT, val_bind, cost_bind]
  obtain ⟨m, hm⟩ : ∃ m, m = (K3.first q q' fun p => (do let y ← h p; return decide (j < y) : Steps Bool)).val := ⟨_, rfl⟩
  simp only [← hm] at fi fr ⊢
  by_cases k : q' < m
  · simp only [if_pos k, val_pure, cost_pure]
    refine ⟨?_, by omega⟩
    rcases e : (near j q q').val with _ | ⟨v, l, x⟩ <;> rw [e] at r1
    · exact absurd (not_lt.1 fun a => by have := (fi q le_rfl hs).1 a; omega) (r1 q le_rfl hs)
    · obtain ⟨⟨l1, l2, l3⟩, -, nn⟩ := r1
      have all : ∀ x, q ≤ x → x ≤ q' → H x ≤ j := fun x x1 x2 => not_lt.1 fun a => by have := (fi x x1 x2).1 a; omega
      exact ⟨⟨l1, fun x x1 x2 => l3 ▸ (nn x x1 x2 (all x x1 x2)).1⟩, fun x hx => ((nn x hx.1.1 hx.1.2 (all x hx.1.1 hx.1.2)).2 (le_antisymm (nn x hx.1.1 hx.1.2 (all x hx.1.1 hx.1.2)).1 (l3 ▸ hx.2 l l1.1 l1.2))).1⟩
  · simp only [if_neg k]
    have mt : m ≤ q' := not_lt.1 k
    obtain ⟨g1, g2, g3⟩ := rd m fr.1 mt
    have hm' := (fi m fr.1 mt).2 le_rfl
    have split : ∀ x, q ≤ x → x ≤ q' → (H x ≤ j ∧ x < m) ∨ (m ≤ x ∧ g x ≤ g m) := fun x x1 x2 => by
      rcases lt_or_ge x m with a | a
      · exact .inl ⟨not_lt.1 fun b => by have := (fi x x1 x2).1 b; omega, a⟩
      · exact .inr ⟨a, anti m x fr.1 hm' a x2⟩
    rcases e : (near j q q').val with _ | ⟨v, l, x⟩ <;> rw [e] at r1 <;> simp only [val_bind, cost_bind, val_pure, cost_pure]
    · refine ⟨⟨⟨⟨fr.1, mt⟩, fun x x1 x2 => ?_⟩, fun x hx => ?_⟩, by omega⟩
      · rcases split x x1 x2 with a | a
        · exact absurd a.1 (r1 x x1 x2)
        · exact a.2
      · rcases split x hx.1.1 hx.1.2 with a | a
        · exact absurd a.1 (r1 x hx.1.1 hx.1.2)
        · exact a.1
    · obtain ⟨⟨l1, l2, l3⟩, -, nn⟩ := r1
      rw [g1]
      refine ⟨?_, by omega⟩
      split_ifs with b
      · refine ⟨⟨⟨fr.1, mt⟩, fun x x1 x2 => ?_⟩, fun x hx => ?_⟩
        · show g x ≤ g m; rcases split x x1 x2 with a | a
          · have := (nn x x1 x2 a.1).1; omega
          · exact a.2
        · have := hx.2 m fr.1 mt
          rcases split x hx.1.1 hx.1.2 with a | a
          · have := (nn x hx.1.1 hx.1.2 a.1).1; omega
          · exact a.1
      · refine ⟨⟨l1, fun x x1 x2 => ?_⟩, fun x hx => ?_⟩
        · rcases split x x1 x2 with a | a
          · have := (nn x x1 x2 a.1).1; show g x ≤ g l; omega
          · show g x ≤ g l; omega
        · have k1 := hx.2 l l1.1 l1.2
          show l ≤ x
          rcases split x hx.1.1 hx.1.2 with a | a
          · have := (nn x hx.1.1 hx.1.2 a.1).1; exact ((nn x hx.1.1 hx.1.2 a.1).2 (by omega)).1
          · have := (split l l1.1 l1.2); have := (fi l l1.1 l1.2); omega

end RangeLIS.Short
