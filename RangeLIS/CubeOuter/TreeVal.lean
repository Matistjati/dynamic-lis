module

public import RangeLIS.CubeOuter.TreeDefs

/-!
# Row trees: `build` and `ask` are right

`RightWins m tie L R j`: some row of `R` beats all rows of `L` in column `j`. For a staircase it stays true to the right (`rightWins_mono`),
and `Fine m t` says that every switch of `t` is the first column where it holds, for every integer column.

* `ask_extreme`: in a fine tree a question returns the extreme best row of its column.
* `join_fine`: two fine trees and the switches found by `least` give a fine tree.
* `grow_spec`: `grow n rows` returns a fine tree of the first `n` rows, of logarithmic height, and the other rows.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open RangeLIS RangeLIS.Steps CubeBlock

namespace RowTree

def rows : RowTree → List ℤ
  | nil => []
  | leaf v => [v]
  | node _ _ _ _ l r => l.rows ++ r.rows

def height : RowTree → ℕ
  | nil => 0
  | leaf _ => 0
  | node _ _ _ _ l r => 1 + max l.height r.height

variable {a b : ℤ} {s w : Option ℤ} {l r : RowTree}

theorem lo_node : (node a b s w l r).lo = a := rfl
theorem hi_node : (node a b s w l r).hi = b := rfl
theorem rows_node : (node a b s w l r).rows = l.rows ++ r.rows := rfl

end RowTree

namespace O1

variable {m m' : ℤ → ℤ → Option ℤ} {rows L R : List ℤ} {cols : Set ℤ} {tie : Bool} {j j' : ℤ}

def RightWins (m : ℤ → ℤ → Option ℤ) (tie : Bool) (L R : List ℤ) (j : ℤ) : Prop :=
  ∃ k ∈ R, ∃ y, m k j = some y ∧ ∀ i ∈ L, ∀ x, m i j = some x → x < y ∨ (x = y ∧ tie = true)

/-- All switches of the tree are right for the matrix. -/
def Fine (m : ℤ → ℤ → Option ℤ) : RowTree → Prop
  | .nil => False
  | .leaf _ => True
  | .node lo hi s w l r => Fine m l ∧ Fine m r ∧ lo = l.lo ∧ hi = r.hi ∧ l.hi < r.lo ∧
      ∀ (tie : Bool) (j : ℤ), reached (if tie then w else s) j = true ↔ RightWins m tie l.rows r.rows j

theorem Fine.bounds {t : RowTree} (h : Fine m t) :
    t.lo ∈ t.rows ∧ t.hi ∈ t.rows ∧ t.lo ≤ t.hi ∧ ∀ v ∈ t.rows, t.lo ≤ v ∧ v ≤ t.hi := by
  induction t with
  | nil => exact h.elim
  | leaf v => simp [RowTree.lo, RowTree.hi, RowTree.rows]
  | node lo hi s w l r il ir =>
    obtain ⟨hl, hr, rfl, rfl, lt, -⟩ := h
    obtain ⟨a1, a2, a3, a4⟩ := il hl
    obtain ⟨b1, b2, b3, b4⟩ := ir hr
    simp only [RowTree.lo_node, RowTree.hi_node, RowTree.rows_node, List.mem_append]
    refine ⟨Or.inl a1, Or.inr b2, by omega, ?_⟩
    rintro v (hv | hv)
    · have := a4 v hv; omega
    · have := b4 v hv; omega

/-! ### One comparison -/

theorem rightWins_mono (h : Staircase m rows cols) (hL : ∀ i ∈ L, i ∈ rows) (hR : ∀ k ∈ R, k ∈ rows) (hLR : ∀ i ∈ L, ∀ k ∈ R, i < k)
    (hj : j ≤ j') (w : RightWins m tie L R j) : RightWins m tie L R j' := by
  obtain ⟨k, hk, y, hy, best⟩ := w
  have hk' := (h.down k (hR k hk) k (hR k hk) j j' le_rfl hj (by simp [hy])).2.1
  obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 hk'
  refine ⟨k, hk, y', hy', fun i hi x' hx' => ?_⟩
  have ik := (hLR i hi k hk).le
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (h.down i (hL i hi) k (hR k hk) j j' ik hj (by simp [hy])).1
  have b := best i hi x hx
  have c := h.cross i (hL i hi) k (hR k hk) j j' ik hj x y x' y' hx hy hx' hy'
  rcases b with b | ⟨b, t⟩
  · left; omega
  · rcases (show x' ≤ y' by omega).lt_or_eq with c | c
    · exact Or.inl c
    · exact Or.inr ⟨c, t⟩

theorem rightWins_congr (h : ∀ v, v ∈ L ∨ v ∈ R → m v j = m v j') : RightWins m tie L R j ↔ RightWins m tie L R j' := by
  unfold RightWins
  constructor <;> rintro ⟨k, hk, y, hy, b⟩
  · exact ⟨k, hk, y, (h k (Or.inr hk)) ▸ hy, fun i hi x hx => b i hi x ((h i (Or.inl hi)).trans hx)⟩
  · exact ⟨k, hk, y, (h k (Or.inr hk)).trans hy, fun i hi x hx => b i hi x ((h i (Or.inl hi)) ▸ hx)⟩

theorem beats_iff {x y : Option (ℤ × ℤ)} (hx : Extreme m L tie j x) (hy : Extreme m R tie j y) :
    beats tie y x = true ↔ RightWins m tie L R j := by
  rcases y with _ | ⟨y, k⟩
  · simp only [beats, Bool.false_eq_true, false_iff]
    rintro ⟨k, hk, y, h, -⟩
    simp [hy k hk] at h
  · obtain ⟨hk, hky, hyb⟩ := hy
    rcases x with _ | ⟨x, i⟩
    · simp only [beats, true_iff]
      exact ⟨k, hk, y, hky, fun i hi x h => by simp [hx i hi] at h⟩
    · obtain ⟨hi, hix, hxb⟩ := hx
      simp only [beats, decide_eq_true_eq]
      constructor
      · intro h
        refine ⟨k, hk, y, hky, fun i' hi' x' hx' => ?_⟩
        have := hxb i' hi' x' hx'
        rcases h with h | ⟨h, t⟩
        · left; omega
        · rcases (show x' ≤ y by omega).lt_or_eq with c | c
          · exact Or.inl c
          · exact Or.inr ⟨c, t⟩
      · rintro ⟨k', hk', y', h', b⟩
        have h1 := hyb k' hk' y' h'
        rcases b i hi x hix with h | ⟨h, t⟩
        · left; omega
        · rcases (show x ≤ y by omega).lt_or_eq with c | c
          · exact Or.inl c
          · exact Or.inr ⟨c, t⟩

theorem extreme_right {o : Option (ℤ × ℤ)} (hLR : ∀ i ∈ L, ∀ k ∈ R, i < k) (h : Extreme m R tie j o) (w : RightWins m tie L R j) :
    Extreme m (L ++ R) tie j o := by
  obtain ⟨k', hk', y', h', b⟩ := w
  rcases o with _ | ⟨y, k⟩
  · simp [h k' hk'] at h'
  · obtain ⟨hk, hky, hyb⟩ := h
    refine ⟨List.mem_append_right _ hk, hky, fun i hi x hx => ?_⟩
    rcases List.mem_append.1 hi with hi | hi
    · have h1 := hyb k' hk' y' h'
      have h2 := hLR i hi k hk
      rcases b i hi x hx with c | ⟨c, rfl⟩
      · left; omega
      · rcases (show x ≤ y by omega).lt_or_eq with d | d
        · exact Or.inl d
        · exact Or.inr ⟨d, by simp only [↓reduceIte]; omega⟩
    · exact hyb i hi x hx

theorem extreme_left {o : Option (ℤ × ℤ)} (hLR : ∀ i ∈ L, ∀ k ∈ R, i < k) (h : Extreme m L tie j o) (w : ¬ RightWins m tie L R j) :
    Extreme m (L ++ R) tie j o := by
  have key : ∀ k ∈ R, ∀ y, m k j = some y → ∃ i ∈ L, ∃ x, m i j = some x ∧ ¬ (x < y ∨ (x = y ∧ tie = true)) := by
    intro k hk y hy
    by_contra hc
    push Not at hc
    exact w ⟨k, hk, y, hy, fun i hi x hx => by
      have := hc i hi x hx
      by_contra hn
      push Not at hn
      rcases this with c | c
      · omega
      · exact hn.2 c.1 c.2⟩
  rcases o with _ | ⟨x, i⟩
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact h v hv
    · by_contra hn
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hn
      obtain ⟨i, hi, x, hx, -⟩ := key v hv y hy
      simp [h i hi] at hx
  · obtain ⟨hi, hix, hxb⟩ := h
    refine ⟨List.mem_append_left _ hi, hix, fun k hk y hy => ?_⟩
    rcases List.mem_append.1 hk with hk | hk
    · exact hxb k hk y hy
    · obtain ⟨i', hi', x', hx', n⟩ := key k hk y hy
      have h1 := hxb i' hi' x' hx'
      have h2 := hLR i hi k hk
      rcases (show y ≤ x by omega).lt_or_eq with c | c
      · exact Or.inl c
      · refine Or.inr ⟨c, ?_⟩
        cases tie
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · exact absurd (Or.inr ⟨by omega, rfl⟩) n

/-! ### Questions -/

theorem ask_extreme {e : ℤ → ℤ → Steps (Option ℤ)} {t : RowTree} (h : Fine m t) (he : ∀ v ∈ t.rows, (e v j).val = m v j) :
    Extreme m t.rows tie j (ask e tie t j).val := by
  induction t with
  | nil => exact h.elim
  | leaf v =>
    have := he v (by simp [RowTree.rows])
    simp only [ask, val_bind, val_pure, this, RowTree.rows]
    cases hv : m v j with
    | none => simpa [Extreme] using hv
    | some x =>
      refine ⟨by simp, hv, fun v' hv' x' hx' => ?_⟩
      rw [List.mem_singleton] at hv'
      subst hv'
      rw [hv, Option.some.injEq] at hx'
      exact Or.inr ⟨hx'.symm, by split <;> exact le_rfl⟩
  | node lo hi s w l r il ir =>
    have hb := h
    obtain ⟨hl, hr, -, -, lt, sw⟩ := h
    have bl := hl.bounds
    have br := hr.bounds
    have hLR : ∀ i ∈ l.rows, ∀ k ∈ r.rows, i < k := fun i hi k hk => by
      have := bl.2.2.2 i hi; have := br.2.2.2 k hk; omega
    simp only [RowTree.rows, List.mem_append] at he ⊢
    simp only [ask, val_bind, val_ite]
    by_cases c : reached (if tie then w else s) j = true
    all_goals simp only [c, ↓reduceIte, Bool.false_eq_true]
    · exact extreme_right hLR (ir hr fun v hv => he v (Or.inr hv)) ((sw tie j).1 c)
    · exact extreme_left hLR (il hl fun v hv => he v (Or.inl hv)) fun hw => c ((sw tie j).2 hw)

/-! ### The search for a switch -/

theorem reached_lower (o o' : Option ℤ) (j : ℤ) : reached (lower o o') j = true ↔ reached o j = true ∨ reached o' j = true := by
  cases o <;> cases o' <;> simp [reached, lower]

theorem least_spec {p : ℤ → Steps Bool} {q : ℤ → Prop} (cs : List (Array ℤ)) (hs : ∀ a ∈ cs, a.toList.Pairwise (· < ·))
    (hp : ∀ a ∈ cs, ∀ c ∈ a.toList, ((p c).val = true ↔ q c)) (hq : ∀ c c', c ≤ c' → q c → q c') (j : ℤ) :
    reached (least p cs).val j = true ↔ ∃ c ∈ colsOf cs, c ≤ j ∧ q c := by
  induction cs with
  | nil => simp [least, reached, colsOf]
  | cons a cs ih =>
    have ih' := ih (fun b hb => hs b (by simp [hb])) fun b hb => hp b (by simp [hb])
    have hget : ∀ i : ℤ, 0 ≤ i → i ≤ (a.size : ℤ) - 1 → ∃ h : i.toNat < a.size, a.getD i.toNat 0 = a[i.toNat] := fun i h1 h2 =>
      ⟨by omega, by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]⟩
    have hsorted : ∀ (x y : ℕ) (hx : x < a.size) (hy : y < a.size), x ≤ y → a[x] ≤ a[y] := fun x y hx hy hxy => by
      rcases hxy.lt_or_eq with h | rfl
      · have := List.pairwise_iff_getElem.1 (hs a (by simp)) x y (by simpa using hx) (by simpa using hy) h
        simpa using this.le
      · exact le_rfl
    have hmem : ∀ (x : ℕ) (hx : x < a.size), a[x] ∈ a.toList := fun x hx => by simp
    set f : ℤ → Steps Bool := fun i => p (a.getD i.toNat 0) with hf
    have hup : K3.Up 0 ((a.size : ℤ) - 1) f := fun i i' h1 h2 h3 h => by
      obtain ⟨k1, e1⟩ := hget i h1 (by omega)
      obtain ⟨k2, e2⟩ := hget i' (by omega) h3
      simp only [hf, e1, e2] at h ⊢
      rw [hp a (by simp) _ (hmem _ _)] at h ⊢
      exact hq _ _ (hsorted _ _ k1 k2 (by omega)) h
    have hr := K3.first_range f (lo := 0) (hi := (a.size : ℤ) - 1) (by omega)
    simp only [least, val_bind, val_pure, reached_lower]
    rw [ih']
    generalize hi : (K3.first 0 ((a.size : ℤ) - 1) f).val = i at hr
    have ha : reached a[i.toNat]? j = true ↔ ∃ c ∈ a.toList, c ≤ j ∧ q c := by
      constructor
      · intro h
        by_cases hlt : i.toNat < a.size
        · rw [Array.getElem?_eq_getElem hlt] at h
          simp only [reached, decide_eq_true_eq] at h
          refine ⟨_, hmem _ hlt, h, ?_⟩
          have := (K3.first_iff hup (i := i) hr.1 (by omega)).2 (by omega)
          obtain ⟨k1, e1⟩ := hget i hr.1 (by omega)
          simp only [hf, e1] at this
          exact (hp a (by simp) _ (hmem _ _)).1 this
        · rw [Array.getElem?_eq_none (by omega)] at h
          simp [reached] at h
      · rintro ⟨c, hc, hcj, hqc⟩
        obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hc
        have hx' : x < a.size := by simpa using hx
        rw [Array.getElem_toList] at hcj hqc
        have : i ≤ x := by
          rw [← hi, ← K3.first_iff hup (by omega) (by omega)]
          simp only [hf, Int.toNat_natCast, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hx', Option.getD_some]
          exact (hp a (by simp) _ (hmem _ _)).2 hqc
        have hlt : i.toNat < a.size := by omega
        rw [Array.getElem?_eq_getElem hlt]
        simp only [reached, decide_eq_true_eq]
        exact (hsorted _ _ hlt hx' (by omega)).trans hcj
    rw [ha]
    constructor
    · rintro (⟨c, hc, h⟩ | ⟨c, ⟨b, hb, hc⟩, h⟩)
      · exact ⟨c, ⟨a, by simp, hc⟩, h⟩
      · exact ⟨c, ⟨b, by simp [hb], hc⟩, h⟩
    · rintro ⟨c, ⟨b, hb, hc⟩, h⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact Or.inl ⟨c, hc, h⟩
      · exact Or.inr ⟨c, ⟨b, hb, hc⟩, h⟩

theorem mem_colsOf {cs : List (Array ℤ)} {a : Array ℤ} {c : ℤ} (ha : a ∈ cs) (hc : c ∈ a.toList) : c ∈ colsOf cs := ⟨a, ha, hc⟩

theorem colsOf_finite (cs : List (Array ℤ)) : (colsOf cs).Finite := by
  have : colsOf cs = ⋃ a ∈ {a | a ∈ cs}, {c | c ∈ a.toList} := by ext; simp [colsOf]
  rw [this]
  exact (List.finite_toSet cs).biUnion fun a _ => List.finite_toSet a.toList

/-- A property of columns that needs a column at or before it, does not change between columns and stays true: seen from the columns. -/
theorem rightWins_cols (h : Staircase m rows cols) (hf : cols.Finite) (hL : ∀ i ∈ L, i ∈ rows) (hR : ∀ k ∈ R, k ∈ rows)
    (hLR : ∀ i ∈ L, ∀ k ∈ R, i < k) (j : ℤ) : (∃ c ∈ cols, c ≤ j ∧ RightWins m tie L R c) ↔ RightWins m tie L R j := by
  constructor
  · rintro ⟨c, -, hcj, w⟩; exact rightWins_mono h hL hR hLR hcj w
  · intro w
    by_cases hc : ∃ c ∈ cols, c ≤ j
    · obtain ⟨c, ⟨hc, hcj⟩, hmax⟩ := (hf.subset (Set.sep_subset cols (· ≤ j))).exists_maximal ⟨hc.choose, hc.choose_spec⟩
      refine ⟨c, hc, hcj, (rightWins_congr fun v hv => h.jump v (hv.elim (hL v) (hR v)) c j hcj fun c' hc' hh => ?_).2 w⟩
      have := hmax ⟨hc', hh.2⟩ hh.1.le
      omega
    · push Not at hc
      obtain ⟨k, hk, y, hy, -⟩ := w
      simp [h.start k (hR k hk) j hc] at hy

end O1

end DynLIS.CubeOuter
