import RangeLIS.PaperText.FTimeLayer
import RangeLIS.PaperText.FAnswers
import RangeLIS.PaperText.FTimeLowSizes

/-!
# The times for the division of `lem:tiling`, and the low rectangles of a partition

`lem_route_time_tiling`: a route with the division of the text, from the list of its sources.  `low_given`: every low rectangle of the outer partition satisfies all conditions of `lem_replay_time`.
`low_rectangle_time`: so it has the times of the text, from its shape and its points; the division is computed, too.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Start)
open RangeLIS.BelowHalf.Piece (PieceGood pieceOps innerK pieceGood)
open DynLIS.CubeOuter (lg Price)

variable {ρ γ τ ν σ : Type} {Q R S n m X : ℕ} {χ : Fin Q → ℕ} {P : Finset Pt} {es : List Ev}

/-- **The times for the division of the text** (a section of an earlier version of the text, "Since `R⁴ ≤ S`, an event takes `Õ(S)` time on average"; a section of an earlier version of the text: the route of a layer is built in `Õ(m + R³ S)`).
For sources `vs` with the conditions `Row` (at most `R³`, antichain by increasing heights, `X ≤ 12RS²`) and `R⁴ ≤ S`: the birth takes `u(m + R³S)` steps, any sequence of events since then `uS` steps for each event in the range and one for each other event, and one more, and a value is read in `u` steps.
The program `sideT` gets the sources and the points; it computes the main cuts, the pieces and the test "is this piece on the path of this source?".  Differences: those of `lem_route_time`; the points come by slots, the sources by heights. -/
theorem lem_route_time_tiling : ∃ c e : ℕ, ∀ (Q : ℕ) (χ : Fin Q → ℕ) (R S n : ℕ) (lo hi X : ℤ) (vs : List Pt) (P : Finset Pt), Row R S n lo hi X vs → R ^ 4 ≤ S → OneEach P → (∀ c ∈ P, 0 ≤ c.1 ∧ c.1 ≤ n) →
    let D := rowD R S lo hi X vs; D.GoodAt χ (D.start P) P → let u := polylog c e n Q 2; let b := sideT (kitT n S χ) (staticT n) R S lo hi X vs (D.points P);
    b.cost ≤ u * ((D.points P).length + R ^ 3 * S) ∧
    ∀ es : List Ev, OkRun P es → D.AllGood χ (D.start P) es → (∀ e ∈ es, e.c.1 ≤ X) → let q := runT (kitT n S χ) S lo hi b.val es;
      q.cost ≤ 1 + (es.map fun e => if lo < e.c.2 ∧ e.c.2 ≤ hi then u * S else 1).sum ∧
      List.Forall₂ (fun v l => l.src = v ∧ ∀ z, v.2 ≤ z → z ≤ hi → ((kitT n S χ).rd l.out z).val = ch (runEv P es) v (X, z) ∧ ((kitT n S χ).rd l.out z).cost ≤ u) vs q.val.lines := by
  obtain ⟨Pr, V, hV⟩ := pieceGood
  obtain ⟨c, e, hce⟩ := kitPrice_le Pr
  refine ⟨60 * c, e, ?_⟩
  intro Q χ R S n lo hi X vs P h R4 hP hs D g u b
  have hu : 3600 * kitPrice Pr n Q + 60 ≤ u := by
    have := Nat.mul_le_mul_left 60 (hce n Q 2)
    have e1 : u = 60 * polylog c e n Q 2 := by change polylog (60 * c) e n Q 2 = _; unfold polylog; ring
    omega
  have k3 : 3 ≤ kitPrice Pr n Q := by unfold kitPrice; omega
  obtain ⟨b1, b2⟩ := rowAt_birth hV h hP hs g
  refine ⟨b2.trans ?_, ?_⟩
  · change 60 * kitPrice Pr n Q * ((D.points P).length + 15 * R ^ 3 * S) + 2010 * R ^ 4 ≤ _
    have R34 : R ^ 4 ≤ R ^ 3 * S := by
      calc R ^ 4 = R ^ 3 * R := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.le_self_pow (by norm_num) R).trans R4)
    calc _ ≤ (900 * kitPrice Pr n Q + 670 * kitPrice Pr n Q) * ((D.points P).length + R ^ 3 * S) := by
          rw [Nat.add_mul]
          refine Nat.add_le_add ?_ ?_
          · calc _ ≤ 60 * kitPrice Pr n Q * (15 * ((D.points P).length + R ^ 3 * S)) := Nat.mul_le_mul_left _ (by rw [Nat.mul_add, ← Nat.mul_assoc]; omega)
              _ = _ := by ring
          · exact Nat.mul_le_mul (by omega) (R34.trans (Nat.le_add_left _ _))
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · intro es ok good slots q
    obtain ⟨φ, q1, q2⟩ := rowAt_run hV h hP hs (es := []) ok good slots b1
    refine ⟨?_, (rowAt_read hV h q1).imp fun v l hl => ⟨hl.1, fun z z1 z2 => (hl.2 z z1 z2).imp id (·.trans (by omega))⟩⟩
    have one : 60 * kitPrice Pr n Q * (S + 28 * R ^ 4) + 1 ≤ u * S := by
      calc _ ≤ 60 * kitPrice Pr n Q * (29 * S) + 1 * S := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by have := h.scale; omega)
        _ = (1740 * kitPrice Pr n Q + 1) * S := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    refine (show q.cost ≤ _ from (Nat.le_add_right _ _).trans q2).trans ?_
    rw [Nat.zero_add]
    refine Nat.add_le_add_left (List.sum_le_sum fun e' _ => ?_) _
    split_ifs
    · exact one
    · exact le_rfl

/-! ### The division for a single source in slot 0 -/

/-- "For a single source in slot `0` there are only the main pieces". -/
def singleT (R S : ℕ) (X : ℤ) : Steps (List (ℤ × ℤ)) := do
  let M ← mainT R S X [0]
  pairsT M

theorem singleT_spec {X : ℤ} (hR : 1 ≤ R) (hS : 1 ≤ S) (hX : 0 ≤ X) (hn : X ≤ 12 * (R * S ^ 2 : ℕ)) : (singleT R S X).val = divide R S X {0} 0 ∧ (singleT R S X).cost ≤ 70 * R ^ 3 := by
  obtain ⟨m1, m2, m3⟩ := mainT_spec (T := {0}) hR hS hX hn (by rw [card_singleton]; exact Nat.one_le_pow _ _ hR)
  rw [sort_singleton] at m1 m3
  obtain ⟨p1, p2⟩ := pairsT_spec (mainT R S X [0]).val
  have hT : ∀ t ∈ ({0} : Finset ℤ), 0 ≤ t ∧ t ≤ X := fun t ht => by rw [mem_singleton] at ht; subst ht; exact ⟨le_rfl, hX⟩
  have c : cutsFrom R S X {0} 0 = mainCuts R S X {0} := by
    unfold cutsFrom
    ext c
    rw [mem_filter, mem_union, mem_singleton]
    constructor
    · rintro ⟨h | rfl, -⟩
      · exact h
      · exact zero_mem
    · exact fun h => ⟨.inl h, (main_range hX hT h).1, .inl h⟩
  refine ⟨?_, ?_⟩
  · unfold divide pathOf
    rw [c, ← m1, ← p1]
    simp only [singleT, val_bind]
  · have R3 : R ≤ R ^ 3 := Nat.le_self_pow (by norm_num) R
    have : (singleT R S X).cost = (mainT R S X [0]).cost + (pairsT (mainT R S X [0]).val).cost := by simp only [singleT, cost_bind]
    have l : (mainT R S X [0]).val.length ≤ 15 * R := by rw [m1, length_sort]; exact m2
    omega

/-! ### The low rectangles of the outer partition -/

/-- The low rectangle of the node `[α,β]`: "`x₁` is its smallest start and `z₂` its largest end". -/
noncomputable def lowOf (P : Finset Pt) (X m R S G H : ℕ) (α β : ℤ) : LowData :=
  ⟨X, m, (Term.low α β).x₁ P 0 X H, mid α β, (Term.low α β).z₂ P 0 X H, S, G, divide R S X {0} 0, divide R S X {0} 0⟩

/-- **Every low rectangle of the outer partition satisfies all conditions of `lem_replay_time`** and of `lem_replay_time_sizes`.  Difference: none. -/
theorem low_given {G E H Pm : ℕ} {α β : ℤ} (hz : Sizes m R G S E H) (hX : 1 ≤ X) (hn : X ≤ n ∧ m ≤ n ∧ S ≤ n) (hP : OneEach P) (hs : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X) (h : Term.low α β ∈ terms P 0 X Pm H 0 m) :
    let D := lowOf P X m R S G H α β
    LowGiven D n P ∧ tr P 0 D.X D.x₁ D.μ < 256 * H ∧ ∀ x z, (Term.low α β).Mem P 0 X H x z ↔ D.x₁ ≤ x ∧ x < D.μ ∧ D.μ ≤ z ∧ z ≤ D.z₂ := by
  intro D
  obtain ⟨b1, b2, b3, -, -, -, -, -, b9⟩ := hz.basic
  have S1 : 1 ≤ S := by omega
  have H1 : 1 ≤ H := by rw [hz.hH]; exact Nat.one_le_pow _ _ b9
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := low_shape H1 (by positivity) h
  have hTr : ∀ t ∈ ({0} : Finset ℤ), 0 ≤ t ∧ t ≤ (X : ℤ) := by
    intro t ht; rw [mem_singleton] at ht; subst ht; exact ⟨le_rfl, by positivity⟩
  have hp : PathOk S (X : ℤ) 0 (divide R S X {0} 0) := divide_path S1 (by positivity) hTr (mem_singleton_self 0)
  refine ⟨{ ok := ⟨⟨b9, b3⟩, a2, a3, by change (0:ℤ) < X; exact_mod_cast hX, hp, hp⟩, low := a1, top := a3.trans a4, high := a4.trans (by exact_mod_cast hn.2.1), high' := by change (m : ℤ) ≤ n; exact_mod_cast hn.2.1,
            wide := by change (X : ℤ) ≤ n; exact_mod_cast hn.1, size := hn.2.2, one := hP, slots := hs }, ?_, fun x z => ?_⟩
  · have := (a5 _).2 ⟨le_rfl, a2⟩
    simp only [Term.rows, mem_filter] at this
    exact this.2
  · unfold Term.Mem
    rw [a5, a6]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1.1, h1.2, h2.1, h2.2⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩, by change x < mid α β at h2; change mid α β ≤ z at h3; omega⟩⟩

/-- **The start of a low rectangle** from its shape and its points: the division is computed, then both routes are built, and `Save`. -/
def lowT (K : Kit ρ γ τ ν) (W : Start σ ρ) (R S G : ℕ) (X Y x₁ μ z₂ : ℤ) (Z : List Pt) : Steps (LowData × TLow ρ γ τ ν) := do
  let p ← singleT R S X
  let L ← startT K W ⟨X, Y, x₁, μ, z₂, S, G, p, p⟩ Z
  return (⟨X, Y, x₁, μ, z₂, S, G, p, p⟩, L)

/-- **The low rectangles with their times** (a section of an earlier version of the text, a section of an earlier version of the text), for every low rectangle of the outer partition of the points `P` at the start of an epoch, with `u = Õ(1)`: the start takes `u(m_* + GS)` steps, an event in the span `uS` steps on
average in every sequence of at most `E` events, an event outside one step, and `LowQuery(x,z)` returns `T(x,z)` for each pair of the rectangle in `uS` steps.  `g`, `g'` are the conclusions of "All pairs".
Differences: those of `lem_replay_time`. -/
theorem low_rectangle_time : ∃ c e : ℕ, ∀ (Q : ℕ) (χ : Fin Q → ℕ) (m R G S E H X n Pm : ℕ) (P : Finset Pt) (α β : ℤ), Sizes m R G S E H → 1 ≤ X ∧ X ≤ 12 * m → X ≤ n ∧ m ≤ n ∧ S ≤ n → OneEach P →
    (∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X) → Term.low α β ∈ terms P 0 X Pm H 0 m → let D := lowOf P X m R S G H α β;
    let u := polylog c e n Q 0; let Z := D.fwd.points P; let b := lowT (kitT n S χ) (staticT n) R S G X m D.x₁ D.μ D.z₂ Z;
    ∀ es : List Ev, es.length ≤ E → OkRun P es → (∀ e ∈ es, 0 < e.c.1 ∧ e.c.1 ≤ X) → GoodHist χ X m P es → GoodHist χ X m (turn X m P) (es.map (Ev.turn X m)) →
      let q := runL (kitT n S χ) D b.val.2 es;
      b.val.1 = D ∧ b.cost ≤ u * (Z.length + G * S) ∧ q.cost ≤ 1 + (es.map fun e => if D.fwd.inRange e then u * S else 1).sum ∧
      ∀ x z, (Term.low α β).Mem P 0 X H x z → let a := queryT (kitT n S χ) D.x₁ q.val x z; a.val = tr (runEv P es) 0 X x z ∧ a.cost ≤ u * S := by
  obtain ⟨c, e, T⟩ := lem_replay_time_sizes
  refine ⟨3500 * (c + 1), e, ?_⟩
  intro Q χ m R G S E H X n Pm P α β hz hX hn hP hs hη D u Z b es hE ok slots g g' q
  obtain ⟨h1, h2, h3⟩ := low_given hz hX.1 hn hP hs hη
  obtain ⟨-, b2, b3, -, -, -, -, -, b9⟩ := hz.basic
  have R1 : 1 ≤ R := by have := hz.two; omega
  have S1 : 1 ≤ S := by omega
  have wide : (X : ℤ) ≤ 12 * (R * S ^ 2 : ℕ) := by
    have := hz.hn; have : 12 * m ≤ 12 * (R * S ^ 2) := by omega
    exact_mod_cast hX.2.trans this
  obtain ⟨p1, p2⟩ := singleT_spec R1 S1 (Int.natCast_nonneg X) wide
  have good : D.AllGood χ (D.start χ P) es := low_good h1.ok rfl rfl h1.low (by exact_mod_cast (low_shape (by rw [hz.hH]; exact Nat.one_le_pow _ _ b9) (by positivity) hη).2.2.2.1) g g' (p := []) rfl
  obtain ⟨t1, t2, t3⟩ := T Q χ D n m R E H P hz (by change (X : ℤ) ≤ 12 * m; exact_mod_cast hX.2) rfl rfl h1 h2 es hE ok good slots
  have hu : u = 3500 * (polylog c e n Q 0 + polylog 1 e n Q 0) := by change polylog (3500 * (c + 1)) e n Q 0 = _; unfold polylog; ring
  have pos : 1 ≤ polylog 1 e n Q 0 := by unfold polylog; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos one_pos (Nat.pow_pos (lg_pos n))) (by positivity)) one_pos
  have ev : b.val = (D, (startReal n χ D Z).val) := by simp only [b, lowT, val_bind, val_pure, p1]; rfl
  have ec : b.cost = (singleT R S X).cost + (startReal n χ D Z).cost := by simp only [b, lowT, cost_bind, cost_pure, p1, Nat.add_zero]; rfl
  have eq : q = runL (kitT n S χ) D (startReal n χ D Z).val es := by simp only [q, ev]
  refine ⟨by rw [ev], ?_, ?_, fun x z hm => ?_⟩
  · rw [ec]
    have R3 : R ^ 3 ≤ G * S := hz.big.trans (Nat.le_mul_of_pos_right _ S1)
    have a := Nat.mul_le_mul_right (Z.length + G * S) (show 3400 * polylog c e n Q 0 + 70 ≤ u by omega)
    rw [Nat.add_mul] at a
    change (startReal n χ D Z).cost ≤ 3400 * polylog c e n Q 0 * (Z.length + G * S) at t1
    omega
  · rw [eq]
    refine t2.trans (Nat.add_le_add_left (List.sum_le_sum fun e' _ => ?_) _)
    split_ifs
    · exact Nat.mul_le_mul_right _ (by omega)
    · exact le_rfl
  · obtain ⟨x1, x2, z1, z2⟩ := (h3 x z).1 hm
    intro a
    have : a = queryT (kitT n S χ) D.x₁ (runL (kitT n S χ) D (startReal n χ D Z).val es).val x z := by simp only [a, eq]
    rw [this]
    exact (t3 x z x1 x2 z1 z2).imp id (·.trans (Nat.mul_le_mul_right _ (by omega)))

end RangeLIS.PaperText.Below
