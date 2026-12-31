import RangeLIS.CubeBlock.Wave

/-! # The strip of the point, 1: the search (A) of Section 8 of paper 1

Section 8 of paper 1, "Full columns" and "(A) The search in strip `ν₀`". The programs, and lem:full for them.

* `columnsT`: "`[t₀,t₁]`, those with `c ≤ Γ_ν₀(t)`", by two binary searches.
* `askT`: "We ask two questions about a column `t`, both *at the column* `u(t)`": `Low(t)` for `side = true`, `High(t)` for `side = false`. "If `u(t) = ∞`, both answers are yes."
  "whether all best rows are `≥ r₀`, say, is decided by comparing the maximum over all feasible rows with the maximum over those below `r₀`."
  `look t` gives `u(t)` and `r₀`, `r₁` at this column (`K7.lookS`). **A difference to the text**, which says: "It is found in `Õ(1)` time by binary search in the sorted list of the `O(S)` pieces of lem:strip". The program does not
  make this list. `K7.bothS` sorts the `O(S)` changed steps of lem:strip into two arrays, one with the steps whose column falls and one with those whose column rises, each by the smaller column; so an entry stands for an interval of columns
  and the row of the step. `u(t)` and `r₀` come from a binary search in the first array, and `r₁` from one in the second array, at the column `u(t)`. The values are those of the text, and so is the time: `O(S log S)` once for an event, and `O(log S)` for each `t`.
* `searchT`: "Let `a` and `b` be the first `t ∈ [t₀,t₁]` with the answer yes to `Low` and to `High`, or `t₁+1` if there is none. If `a < b`, then `H_i = [u(a), b-1]`, and otherwise `H_i = ∅`."
* `eachT`: "for each `i` with `p_i < c`: `H_i :=` the `t` at which `d(i,t)` changes, by (A); for all other `i`: `H_i := ∅`".
* `oneT`: "for `ν₀ = 1` this is the row `s_i` alone": the value of this row is `d₁(i,t) = K₁(s_i,t)`, read from the matrix, if the row is in the interval that is asked for.

`searchT_val`: the interval that `searchT` returns consists of the columns that change. It is used for both kinds of rows. -/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Layer

open RangeLIS.Steps WaveLIS DirectLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K7

/-- `Low` (`side = true`) and `High` (`side = false`) of the column `t`, asked at the column `u(t)`. -/
def askT (X Y : ℤ) (pr : ℤ → ℤ → ℤ → Steps (Option ℤ)) (look : ℤ → Steps Guide) (side : Bool) (t : ℤ) : Steps Bool := do
  tick
  let g ← look t
  if Y < g.1 then return true
  else
    let all ← pr g.1 (-X) Y
    if side then
      let out ← pr g.1 (-X) (g.2.1 - 1)
      return less out all
    else
      let out ← pr g.1 (g.2.2 + 1) Y
      return !less out all

/-- The interval `H_i` of one source, by two binary searches over `[t₀,t₁]`. -/
def searchT (X Y t₀ t₁ : ℤ) (pr : ℤ → ℤ → ℤ → Steps (Option ℤ)) (look : ℤ → Steps Guide) : Steps Span := do
  tick
  let a ← firstS (askT X Y pr look true) t₀ (t₁ + 1 - t₀).toNat
  let b ← firstS (askT X Y pr look false) t₀ (t₁ + 1 - t₀).toNat
  if a < b then
    let g ← look a
    return some (g.1, b - 1)
  else return none

/-- The columns `t₀`, `t₁`. Along a staircase the keys grow and the positions fall. -/
def columnsT (X Y : ℤ) (z : Point) (q : ℤ → Steps ℤ) : Steps (ℤ × ℤ) := do
  tick
  let a ← firstS (fun t => do
    tick
    let x ← q t
    return decide (z.2 ≤ x + t)) (-X) (X + Y + 1).toNat
  let b ← firstS (fun t => do
    tick
    let x ← q t
    return decide (x < z.1)) (-X) (X + Y + 1).toNat
  return (a, b - 1)

/-- The best of the rows `a … b` at column `t`, if only the row `s_i = y - x` of the source `(x,y)` counts. `K` reads the matrix. -/
def oneT (K : ℤ → ℤ → Steps ℤ) (p : Point) (t a b : ℤ) : Steps (Option ℤ) := do
  tick
  if a ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ b then
    let x ← K (p.2 - p.1) t
    return some x
  else return none

/-- All sources, from number `i` on. -/
def eachT (X Y t₀ t₁ : ℤ) (z : Point) (pr : ℕ → Point → ℤ → ℤ → ℤ → Steps (Option ℤ)) (look : ℤ → Steps Guide) : ℕ → List Point → Steps (List Span)
  | _, [] => do
    tick
    return []
  | i, p :: ps => do
    tick
    let o ← (if p.1 < z.1 ∧ p.2 < z.2 then searchT X Y t₀ t₁ (pr i p) look else pure none : Steps Span)
    let r ← eachT X Y t₀ t₁ z pr look (i + 1) ps
    return o :: r

/-- The search (A) for all sources. `mv`: the changed values of `π`, from the state without the point to the state with it. -/
def editT (X Y : ℤ) (z : Point) (pr : ℕ → Point → ℤ → ℤ → ℤ → Steps (Option ℤ)) (src : List Point) (q : ℤ → Steps ℤ) (mv : List (ℤ × ℤ × ℤ)) :
    Steps (List Span) := do
  tick
  let c ← columnsT X Y z q
  let r ← bothS mv
  eachT X Y c.1 c.2 z pr (lookS Y r.1 r.2) 0 src

/-! ### lem:full for the program -/

variable {T : Transfer} {X Y t₀ t₁ t : ℤ} {Q : ℤ → ℤ} {p : Point} {pr pr' : ℤ → ℤ → ℤ → Steps (Option ℤ)} {q : ℤ → Steps ℤ} {look : ℤ → Steps Guide}

/-- What the search needs to know about the columns `[t₀,t₁]`. -/
structure RangeT (T : Transfer) (X Y t₀ t₁ : ℤ) (Q : ℤ → ℤ) (p : Point) (g : ℤ → Guide) : Prop where
  lo : -X ≤ t₀
  hi : t₁ ≤ Y
  le : t₀ ≤ t₁ + 1
  vis : ∀ t, t₀ ≤ t → t ≤ t₁ → p ≤ vertex Q t
  near : ∀ t, t₀ ≤ t → t ≤ t₁ → (g t).1 ≤ Y → (g t).1 ≤ t₁
  same : ∀ t, t₀ ≤ t → t < t₁ → t < (g t).1 → (g t).1 ≤ Y → g (t + 1) = g t
  out : ∀ t, IsV X Y t → ¬ (t₀ ≤ t ∧ t ≤ t₁) → T.Reach t → ¬ T.Drop t

/-- The answers of the questions for the maximum are right at the columns that see the source. -/
def PeaksT (T : Transfer) (X Y : ℤ) (pr : ℤ → ℤ → ℤ → Steps (Option ℤ)) : Prop := ∀ c a b, IsV X Y c → T.Reach c → Peak T c a b (pr c a b).val

theorem askT_val (h : Scene T X Y Q p pr' q) (hp : PeaksT T X Y pr) (hg : Leads T X Y fun t => (look t).val) (r : RangeT T X Y t₀ t₁ Q p fun t => (look t).val) (side : Bool)
    (h0 : t₀ ≤ t) (h1 : t ≤ t₁) : (askT X Y pr look side t).val = true ↔ Yes T Y Q p side (look t).val := by
  have ht : IsV X Y t := ⟨r.lo.trans h0, h1.trans r.hi⟩
  have ge := hg.le t ht
  have nr := r.near t h0 h1
  unfold askT Yes
  simp only [val_bind, val_ite]
  generalize (look t).val = g at ge nr ⊢
  by_cases c1 : Y < g.1
  · simp [c1]
  have hv : IsV X Y g.1 := ⟨ht.1.trans ge, by omega⟩
  have le : p ≤ vertex Q g.1 := r.vis _ (h0.trans ge) (nr (not_lt.1 c1))
  have c2 : ¬ Q g.1 < p.1 := not_lt.2 le.1
  have hr := (h.reach _ hv).mpr le
  cases side
  · have := less_after hr (h.rows _) (hp _ (-X) Y hv hr) (hp _ (g.2.2 + 1) Y hv hr)
    simp only [c1, c2, le, ite_false, val_pure, false_or, true_and, Bool.false_eq_true, Bool.not_eq_true']
    rw [← Bool.not_eq_true, this, not_le]
  · have := less_before hr (h.rows _) (hp _ (-X) Y hv hr) (hp _ (-X) (g.2.1 - 1) hv hr)
    simp only [c1, c2, le, ite_true, ite_false, val_pure, false_or, true_and]
    exact this

/-- **lem:full for the program.** `searchT` returns the columns that change; and its interval is a proper interval inside `[t₀,t₁]`. -/
theorem searchT_val (h : Scene T X Y Q p pr' q) (hp : PeaksT T X Y pr) (hg : Leads T X Y fun t => (look t).val) (r : RangeT T X Y t₀ t₁ Q p fun t => (look t).val) :
    (∀ t, IsV X Y t → T.Reach t → (T.Drop t ↔ ∃ I ∈ (searchT X Y t₀ t₁ pr look).val, I.1 ≤ t ∧ t ≤ I.2)) ∧
      ∀ I ∈ (searchT X Y t₀ t₁ pr look).val, t₀ ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ t₁ := by
  have r0 := r.lo
  have r1 := r.hi
  have r2 := r.le
  have len : t₀ + ((t₁ + 1 - t₀).toNat : ℤ) = t₁ + 1 := by omega
  have key : ∀ side : Bool, (t₀ ≤ (firstS (askT X Y pr look side) t₀ (t₁ + 1 - t₀).toNat).val ∧
      (firstS (askT X Y pr look side) t₀ (t₁ + 1 - t₀).toNat).val ≤ t₁ + 1) ∧ ∀ t, t₀ ≤ t → t ≤ t₁ →
      ((firstS (askT X Y pr look side) t₀ (t₁ + 1 - t₀).toNat).val ≤ t ↔ Yes T Y Q p side (look t).val) := by
    intro side
    obtain ⟨a1, a3, a2⟩ := firstS_spec (askT X Y pr look side) t₀ (t₁ + 1 - t₀).toNat (by
      intro t u l1 l2 l3 y
      rw [askT_val h hp hg r side (by omega) (by omega)]
      exact yes_mono h hg side ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ l2 ((askT_val h hp hg r side l1 (by omega)).mp y))
    exact ⟨⟨a1, a3.trans len.le⟩, fun t v1 v2 => (a2 t v1 (by omega)).trans (askT_val h hp hg r side v1 v2)⟩
  obtain ⟨⟨x0, _⟩, hx⟩ := key true
  obtain ⟨⟨_, y1⟩, hy⟩ := key false
  unfold searchT
  simp only [val_bind, val_ite, val_pure]
  generalize (firstS (askT X Y pr look true) t₀ (t₁ + 1 - t₀).toNat).val = x at *
  generalize (firstS (askT X Y pr look false) t₀ (t₁ + 1 - t₀).toNat).val = y at *
  -- the columns from `x` to `y - 1`
  have ends : ∀ s, t₀ ≤ s → x ≤ s → s < y → (look s).val.1 ≤ Y ∧ T.Reach (look s).val.1 ∧ T.Drop (look s).val.1 := by
    intro s s0 xs sy
    have vs : IsV X Y s := ⟨by omega, by omega⟩
    have y1 := (hx s s0 (by omega)).mp xs
    have y2 : ¬ Yes T Y Q p false (look s).val := fun c => absurd ((hy s s0 (by omega)).mpr c) (by omega)
    have near : (look s).val.1 ≤ Y := not_lt.mp fun c => y2 (Or.inl c)
    have re : T.Reach (look s).val.1 := (h.reach _ ⟨vs.1.trans (hg.le s vs), near⟩).mpr (r.vis _ (s0.trans (hg.le s vs)) (r.near s s0 (by omega) near))
    exact ⟨near, re, (drop_yes h hg vs near re).mpr ⟨y1, y2⟩⟩
  -- `b - 1` is full
  have full : x < y → (look (y - 1)).val.1 = y - 1 := fun xy => by
    have vy : IsV X Y (y - 1) := ⟨by omega, by omega⟩
    refine le_antisymm (not_lt.1 fun lt => ?_) (hg.le _ vy)
    obtain ⟨n1, _, _⟩ := ends (y - 1) (by omega) (by omega) (by omega)
    have n2 := r.near (y - 1) (by omega) (by omega) n1
    have e := r.same (y - 1) (by omega) (by omega) lt n1
    rw [sub_add_cancel] at e
    have := (hy y (by omega) (by omega)).1 le_rfl
    rw [e] at this
    exact absurd ((hy (y - 1) (by omega) (by omega)).2 this) (by omega)
  constructor
  · intro t ht hr
    constructor
    · intro d
      have rg : t₀ ≤ t ∧ t ≤ t₁ := by by_contra c; exact r.out t ht c hr d
      have same : (look t).val.1 = t := le_antisymm (not_lt.mp fun lt => hg.skip t ht lt hr d) (hg.le t ht)
      have dy := drop_yes h hg ht (same.le.trans ht.2) (by simp only [same]; exact hr)
      simp only [same] at dy
      obtain ⟨d1, d2⟩ := dy.mp d
      have xt := (hx t rg.1 rg.2).mpr d1
      have ty : t < y := not_le.mp fun c => d2 ((hy t rg.1 rg.2).mp c)
      have m := (hg.mono x t ⟨by omega, by omega⟩ ht xt (same.le.trans ht.2)).1
      simp only [same] at m
      rw [ite_eq_left (by omega)]
      exact ⟨_, rfl, m, by simp only; omega⟩
    · rintro ⟨I, hI, l1, l2⟩
      split_ifs at hI with xy
      · obtain rfl := Option.mem_some.mp hI
        simp only at l1 l2
        obtain ⟨_, r1, e1⟩ := ends x x0 le_rfl xy
        obtain ⟨_, r2, e2⟩ := ends (y - 1) (by omega) (by omega) (by omega)
        exact T.output_interval h.reg r1 hr r2 l1 (l2.trans (full xy).ge) e1 e2
      · simp at hI
  · intro I hI
    split_ifs at hI with xy
    · obtain rfl := Option.mem_some.mp hI
      have vx : IsV X Y x := ⟨by omega, by omega⟩
      have vy : IsV X Y (y - 1) := ⟨by omega, by omega⟩
      have f := full xy
      have m := (hg.mono x (y - 1) vx vy (by omega) (by omega)).1
      have := hg.le x vx
      dsimp only
      omega
    · simp at hI

end RangeLIS.PaperText.Cube.Layer
