import RangeLIS.PaperText.DDefs

/-!
# The definitions of Section 8 of paper 1: relevant points, side ranks, strips, scores, selectors, events

Everything is written from the text of Sections "Strips", "The matrix of a strip", "Selecting the best row" and
"A local event".  Pivots are *vertices* here (the text says "points", but in the block that is turned by 180
degrees they are not points any more, only vertices; see FINDINGS).
-/

namespace RangeLIS.PaperText.Legs

variable {M Y r : ℕ}

instance (Γ : Staircase M Y) (u : Pair) : Decidable (Under Γ u) :=
  decidable_of_iff ((Finset.range (M + Y + 1)).filter fun t => u ≤ Γ t).Nonempty <| by
    simp [Finset.Nonempty, Under]

/-- The pivots `p₁,…,p_r`: an antichain of vertices, sorted by increasing key (so by decreasing position). -/
structure Pivots (M Y : ℕ) {r : ℕ} (p : Fin r → Pair) : Prop where
  vert : ∀ i, IsVertex M Y (p i)
  anti : ∀ i j, i < j → (p j).1 < (p i).1 ∧ (p i).2 < (p j).2

/-- "Only the points `c` with `c > p_i` for some `i` matter … We call them *relevant*." -/
def Relevant (p : Fin r → Pair) (c : Pair) : Prop := ∃ i, p i ≺ c

instance (p : Fin r → Pair) (c : Pair) : Decidable (Relevant p c) :=
  inferInstanceAs (Decidable (∃ i, p i ≺ c))

/-- The relevant points of `P`. -/
def rel (p : Fin r → Pair) (P : Finset Pair) : Finset Pair := P.filter (Relevant p)

/-- "the length of a longest chain of points of `A` that ends there": the *side rank* for `A = rel p P₀`. -/
def rankIn (A : Finset Pair) (c : Pair) : ℕ :=
  (A.powerset.filter fun C => IsCh C ∧ c ∈ C ∧ ∀ c' ∈ C, c' ≤ c).sup Finset.card

/-- The staircases `Γ₀ ≤ Γ₁ ≤ … ≤ Γ_g` of a layer, by the extremal properties of the text:
`g = max(1,⌈Λ/S⌉)`; `Γ₀` is the lowest staircase through all pivots; `Γ_g` is the highest staircase of all; for
`0 < ν < g`, `Γ_ν` is the highest staircase that has all relevant points of side rank `νS+1` past it. -/
structure LayerStairs (p : Fin r → Pair) (P₀ : Finset Pair) (S g : ℕ) (Γ : ℕ → Staircase M Y) : Prop where
  g_eq : g = max 1 ⌈(((rel p P₀).sup (rankIn (rel p P₀)) : ℕ) : ℚ) / S⌉₊
  low_on : ∀ i, OnSt (Γ 0) (p i)
  low_min : ∀ G : Staircase M Y, (∀ i, OnSt G (p i)) → StLe (Γ 0) G
  top : ∀ G : Staircase M Y, StLe G (Γ g)
  mid_past : ∀ ν, 0 < ν → ν < g → ∀ c ∈ rel p P₀, rankIn (rel p P₀) c = ν * S + 1 → ¬ Under (Γ ν) c
  mid_max : ∀ ν, 0 < ν → ν < g → ∀ G : Staircase M Y,
    (∀ c ∈ rel p P₀, rankIn (rel p P₀) c = ν * S + 1 → ¬ Under G c) → StLe G (Γ ν)

/-- *Strip* `ν` (`ν ≥ 1`) of a set `P` of points: the relevant points past `Γ_{ν-1}` and under `Γ_ν`. -/
def strip (p : Fin r → Pair) (Γ : ℕ → Staircase M Y) (P : Finset Pair) (ν : ℕ) : Finset Pair :=
  P.filter fun c => Relevant p c ∧ ¬ Under (Γ (ν - 1)) c ∧ Under (Γ ν) c

/-- `d_ν(i,s) = ch(p_i, Γ_ν(s))`. -/
def dd (p : Fin r → Pair) (Γ : ℕ → Staircase M Y) (P : Finset Pair) (ν : ℕ) (i : Fin r) (s : ℕ) : ℤ :=
  ch P (p i) (Γ ν s)

/-- `K_ν(s,t) = ch_ν(Γ_{ν-1}(s), Γ_ν(t))`, where `ch_ν` counts only points of strip `ν`. -/
def KK (p : Fin r → Pair) (Γ : ℕ → Staircase M Y) (P : Finset Pair) (ν : ℕ) (s t : ℕ) : ℤ :=
  KM (strip p Γ P ν) (Γ (ν - 1)) (Γ ν) s t

/-- The feasible rows of (step): `p_i ≤ Γ(s) ≤ Γ'(t)`. -/
def feas (p : Pair) (Γ Γ' : Staircase M Y) (t : ℕ) : Finset ℕ :=
  (Finset.range (M + Y + 1)).filter fun s => p ≤ Γ s ∧ Γ s ≤ Γ' t

/-- `s` is a *best row* among the rows `R` for the values `v`. -/
def Best (R : Finset ℕ) (v : ℕ → ℤ) (s : ℕ) : Prop := s ∈ R ∧ ∀ s' ∈ R, v s' ≤ v s

/-! ### Selectors -/

/-- `I_κ` for the node `κ = [s₁,s₂]`: the sources for which all rows of the node lie above the pivot. -/
def InI (p : Fin r → Pair) (Γ : Staircase M Y) (s₁ s₂ : ℕ) (i : Fin r) : Prop :=
  ∀ s, s₁ ≤ s → s ≤ s₂ → p i ≤ Γ s

/-- `J_κ`: the columns to which all rows of the node are feasible. -/
def InJ (Γ Γ' : Staircase M Y) (s₁ s₂ t : ℕ) : Prop :=
  t ≤ M + Y ∧ ∀ s, s₁ ≤ s → s ≤ s₂ → Γ s ≤ Γ' t

/-- The best value of the rows `[a,b]` (used only for `a ≤ b`). -/
def bestVal (v : ℕ → ℤ) (a b : ℕ) (h : a ≤ b) : ℤ :=
  (Finset.Icc a b).sup' (Finset.nonempty_Icc.mpr h) v

/-- At a column with values `v`, "the best value in `κ''` is at least the one in `κ'`"; the halves are
`κ' = [s₁,m]` and `κ'' = [m+1,s₂]`.  Written without maxima; `ahead_iff` (file `DSwitch`) is the text's form. -/
def Ahead (v : ℕ → ℤ) (s₁ m s₂ : ℕ) : Prop :=
  ∀ s, s₁ ≤ s → s ≤ m → ∃ s', m + 1 ≤ s' ∧ s' ≤ s₂ ∧ v s ≤ v s'

/-- `θ_κ(i)`: "the first `t ∈ J_κ` at which the best value in `κ''` is at least the one in `κ'`, or `∞`".
`v t s` is the value of row `s` at column `t`. -/
noncomputable def theta (Γ Γ' : Staircase M Y) (v : ℕ → ℕ → ℤ) (s₁ m s₂ : ℕ) : ℕ∞ :=
  sInf ((fun t : ℕ => (t : ℕ∞)) '' {t | InJ Γ Γ' s₁ s₂ t ∧ Ahead (v t) s₁ m s₂})

/-- A step of `Γ` is *marked* for the set `A` if its position or its key belongs to a point of `A`. -/
def Marked (Γ : Staircase M Y) (A : Finset Pair) (ξ : ℕ) : Prop :=
  (∃ c ∈ A, WestAt Γ ξ c.1) ∨ (∃ c ∈ A, NorthAt Γ ξ c.2)

/-! ### An event in a strip -/

/-- Column `t` is *full*: some value `K(s,t)` changes when `c` appears in `A`. -/
def Full (Γ Γ' : Staircase M Y) (A : Finset Pair) (c : Pair) (t : ℕ) : Prop :=
  ∃ s ≤ M + Y, KM (insert c A) Γ Γ' s t ≠ KM A Γ Γ' s t

/-- `[r₀(t), r₁(t)]` is the set of the rows that change at column `t` (Lemma "One point").  Said for all
columns; at a column that is not full the interval is empty. -/
def IsRows (Γ Γ' : Staircase M Y) (A : Finset Pair) (c : Pair) (r₀ r₁ : ℕ → ℕ) : Prop :=
  ∀ t ≤ M + Y, ∀ s ≤ M + Y, KM (insert c A) Γ Γ' s t ≠ KM A Γ Γ' s t ↔ r₀ t ≤ s ∧ s ≤ r₁ t

/-- `[a,b] = {t : Q t}` among the numbers `0,…,N`, with `a ≤ b`. -/
def IsIcc (N : ℕ) (Q : ℕ → Prop) (a b : ℕ) : Prop := a ≤ b ∧ b ≤ N ∧ ∀ t ≤ N, Q t ↔ a ≤ t ∧ t ≤ b

/-- `u` is the first full column in `[t,t₁]`. -/
def IsNextFull (Fu : ℕ → Prop) (t₁ t u : ℕ) : Prop := t ≤ u ∧ u ≤ t₁ ∧ Fu u ∧ ∀ u', t ≤ u' → u' < u → ¬ Fu u'

/-- `Low(t)`: "are all best rows at `u(t)` at least `r₀(u(t))`?"  Yes if `u(t) = ∞`. -/
def Low (Fu : ℕ → Prop) (B : ℕ → ℕ → Prop) (r₀ : ℕ → ℕ) (t₁ t : ℕ) : Prop :=
  ∀ u, IsNextFull Fu t₁ t u → ∀ s, B u s → r₀ u ≤ s

/-- `High(t)`: "is some best row at `u(t)` greater than `r₁(u(t))`?"  Yes if `u(t) = ∞`. -/
def High (Fu : ℕ → Prop) (B : ℕ → ℕ → Prop) (r₁ : ℕ → ℕ) (t₁ t : ℕ) : Prop :=
  ∀ u, IsNextFull Fu t₁ t u → ∃ s, B u s ∧ r₁ u < s

/-- "the first `t ∈ [t₀,t₁]` with the answer yes, or `t₁+1` if there is none". -/
def IsFirst (Q : ℕ → Prop) (t₀ t₁ a : ℕ) : Prop :=
  t₀ ≤ a ∧ a ≤ t₁ + 1 ∧ (∀ t, t₀ ≤ t → t < a → ¬ Q t) ∧ (a ≤ t₁ → Q a)

/-- The rows of search (A): "the feasible rows `s` of (step); for `ν₀ = 1` this is the row `s_i` alone". -/
def rowsA (p : Fin r → Pair) (Γ : ℕ → Staircase M Y) (ν : ℕ) (i : Fin r) (t : ℕ) : Finset ℕ :=
  if ν = 1 then (Finset.range (M + Y + 1)).filter fun s => Γ 0 s = p i
  else feas (p i) (Γ (ν - 1)) (Γ ν) t

end RangeLIS.PaperText.Legs
