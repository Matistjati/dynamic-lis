import RangeLIS.Curve.PMids
import RangeLIS.Curve.ODivGood

/-!
# From local coordinates to the grid

**Paper:** `lem:low-step`.

The turned row of O2 (`Low.back`) has the heights `0 … μ - a`; the groups of this row live in the grid, on the heights `δ … δ + μ - a` with `δ = n - μ`.  Names, dates and cuts are the same.

* `Row.move δ R`: the row `R` with all heights `δ` higher; `Row.Good.move`, `Near.move`.
* `Desk.move δ Q`: the services `Q` of a group in the grid, for requests in local coordinates.  **`Desk.Good.move`**: right for `R` if `Q` is right for `R.move δ`, for the price `κ + 5` and the same allowance.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Edit)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.High (mx First)

/-! ### The programs -/

/-- `δ` higher. -/
def pieceUp (δ : ℤ) (p : Piece) : Piece := (p.1 + δ, p.2.1 + δ, p.2.2)

def boxUp (δ : ℤ) (b : Box) : Box := ⟨b.r₁, b.r₂, b.c₁ + δ, b.c₂ + δ⟩

def probeUpT (δ : ℤ) (p : Probe) : Steps Probe := do
  let r ← mapL (pieceUp δ) p.runs
  return ⟨p.i, p.j + δ, p.x₀ + δ, p.x₁ + δ, r⟩

def _root_.RangeLIS.Curve.Screen.move (δ : ℤ) (Q : Screen) : Screen where
  points L := do
    let L' ← mapL (fun x : ℤ × ℤ => (x.1, x.2 + δ)) L
    Q.points L'
  test L := do
    let L' ← mapL (boxUp δ) L
    Q.test L'

/-- The services in local coordinates. -/
def Desk.move {ν : Type} (δ : ℤ) (Q : Desk ν) : Desk ν where
  points L := do
    let L' ← traverseL (probeUpT δ) L
    let A ← Q.points L'
    mapL (fun a : Hit ν => ⟨a.val, a.site - δ, a.note⟩) A
  frozen L := do
    let L' ← mapL (fun x : ℤ × ℤ => (x.1, x.2 + δ)) L
    let A ← Q.frozen L'
    mapL (fun a : Hit ν => ⟨a.val, a.site - δ, a.note⟩) A
  before i j := Q.before i (j + δ)
  screen := Q.screen.move δ

/-- The row in the grid. -/
def Row.move (δ : ℤ) (R : Row) : Row := ⟨R.g, R.d + δ, R.e + δ, R.n₁, R.a, fun i => R.l i + δ, fun k s i x => R.F k s i (x - δ), fun k s x j => R.M k s (x - δ) (j - δ)⟩

/-- A shape and a matrix with all columns `δ` higher. -/
def _root_.RangeLIS.BelowHalf.Meet.Shape.move (δ : ℤ) (S : Shape) : Shape := ⟨S.lo, S.hi, S.stop + δ, fun i => S.adm i + δ⟩

def matUp (δ : ℤ) (M : Mat) : Mat := fun i x => M i (x - δ)

/-! ### Shapes and masks -/

variable {δ : ℤ} {S : Shape} {M M' : Mat}

theorem feas_up {i x : ℤ} : (S.move δ).Feas i x ↔ S.Feas i (x - δ) := by
  show (S.Row i ∧ S.adm i + δ ≤ x ∧ x < S.stop + δ) ↔ (S.Row i ∧ S.adm i ≤ x - δ ∧ x - δ < S.stop)
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, by omega⟩

theorem rising_up (h : Rising S M) : Rising (S.move δ) (matUp δ M) := fun s t j k rs st ft jk hk =>
  h s t (j - δ) (k - δ) rs st (feas_up.1 ft) (by omega) (by have : k < S.stop + δ := hk; omega)

theorem edit_up {A : ℤ → ℤ → Prop} (h : Edit S M M' A) : Edit (S.move δ) (matUp δ M) (matUp δ M') fun i x => A i (x - δ) where
  sub p j hA := feas_up.2 (h.sub _ _ hA)
  box s t j k z x h1 h2 a b c d := h.box s t (j - δ) (k - δ) z (x - δ) h1 h2 a b (by omega) (by omega)
  gain p j hA := h.gain _ _ hA
  same p j f hA := h.same _ _ (feas_up.1 f) hA

theorem step_up (h : OneStep S M M') : OneStep (S.move δ) (matUp δ M) (matUp δ M') := by
  obtain ⟨A, h | h⟩ := h
  · exact ⟨_, Or.inl (edit_up h)⟩
  · exact ⟨_, Or.inr (edit_up h)⟩

theorem masks_up {k : ℕ} {D : Mat} (h : Masks S k D) : Masks (S.move δ) k (matUp δ D) := by
  induction h with
  | zero h => exact .zero fun p j f => h _ _ (feas_up.1 f)
  | step _ h ih => exact .step ih (step_up h)

theorem path_up {k : ℕ} (h : Path S k M M') : Path (S.move δ) k (matUp δ M) (matUp δ M') := by
  induction h with
  | refl h => exact .refl (rising_up h)
  | step _ h h' ih => exact .step ih (step_up h) (rising_up h')

theorem near_up {k : ℕ} (h : Low.Near S k M M') : Low.Near (S.move δ) k (matUp δ M) (matUp δ M') := by
  obtain ⟨N, h1, h2⟩ := h
  exact ⟨matUp δ N, path_up h1, fun p j f => h2 _ _ (feas_up.1 f)⟩

/-! ### Maxima -/

theorem best_up {l h x : ℤ} {f : ℤ → ℤ} : High.Best (l + δ) (h + δ) (fun y => f (y - δ)) (x + δ) ↔ High.Best l h f x := by
  unfold High.Best
  refine and_congr (by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega) ⟨fun H y h1 h2 => ?_, fun H y h1 h2 => ?_⟩
  · have := H (y + δ) (by omega) (by omega)
    beta_reduce at this
    rwa [add_sub_cancel_right, add_sub_cancel_right] at this
  · beta_reduce
    rw [add_sub_cancel_right]
    exact H (y - δ) (by omega) (by omega)

theorem first_up {l h x : ℤ} {f : ℤ → ℤ} : First (l + δ) (h + δ) (fun y => f (y - δ)) (x + δ) ↔ First l h f x := by
  unfold First
  refine and_congr best_up ⟨fun H y hy => ?_, fun H y hy => ?_⟩
  · have := H (y + δ) (best_up.2 hy); omega
  · have e : y = (y - δ) + δ := by omega
    rw [e] at hy
    have := H _ (best_up.1 hy); omega

theorem mx_up {l h : ℤ} {f : ℤ → ℤ} (H : l ≤ h) : mx (l + δ) (h + δ) (fun y => f (y - δ)) = mx l h f := by
  obtain ⟨x, hx⟩ := High.exists_first H f
  rw [← (best_up (δ := δ)).2 hx.1 |>.eq, ← hx.1.eq]
  beta_reduce
  rw [add_sub_cancel_right]

theorem splits_up {g : ℤ → ℤ} {hi : ℤ} : ∀ {L : List Piece} {lo : ℤ}, Splits g hi lo L → Splits (fun x => g (x - δ)) (hi + δ) (lo + δ) (L.map (pieceUp δ))
  | [], lo, h => by have h : hi < lo := h; show hi + δ < lo + δ; omega
  | r :: L, lo, ⟨⟨h1, h2, h3⟩, h4, h5⟩ => by
    refine ⟨⟨?_, ?_, ?_⟩, fun i a b => h4 (i - δ) (by omega) ?_, ?_⟩
    · show r.1 + δ = lo + δ; omega
    · show lo + δ ≤ r.2.1 + δ; omega
    · show r.2.1 + δ ≤ hi + δ; omega
    · have : i ≤ r.2.1 + δ := b; omega
    · have := splits_up h5
      show Splits _ _ (r.2.1 + δ + 1) _
      rwa [show r.2.1 + δ + 1 = r.2.1 + 1 + δ by ring]

theorem vary_up' {g : ℤ → ℤ} {l h : ℤ} : vary (fun x => g (x - δ)) (l + δ) (h + δ) = vary g l h := by
  unfold vary
  refine Finset.sum_nbij' (fun x => x - δ) (fun x => x + δ) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => by omega) (fun x _ => by omega) fun x _ => ?_
  · rw [Finset.mem_Ico] at hx ⊢; omega
  · rw [Finset.mem_Ico] at hx ⊢; omega
  · beta_reduce; rw [show x + 1 - δ = x - δ + 1 by ring]

/-! ### The row in the grid -/

variable {R : Row} {k : ℕ}

theorem move_shape : (R.move δ).shape k = (R.shape k).move δ := by
  show (⟨_, _, R.e + δ + 1, _⟩ : Shape) = ⟨_, _, R.e + 1 + δ, _⟩
  rw [show R.e + δ + 1 = R.e + 1 + δ by ring]; rfl

theorem move_feas {i x : ℤ} : ((R.move δ).shape k).Feas i x ↔ (R.shape k).Feas i (x - δ) := by rw [move_shape]; exact feas_up

theorem move_goal {s : Bool} {i j : ℤ} : (R.move δ).goal k s i (j + δ) = fun x => R.goal k s i j (x - δ) := by
  funext x; show R.F k s i (x - δ) + R.M k s (x - δ) (j + δ - δ) = _; rw [add_sub_cancel_right]; rfl

theorem move_iceGoal {i j : ℤ} : (R.move δ).iceGoal k i (j + δ) = fun x => R.iceGoal k i j (x - δ) := by
  funext x; show R.F k false i (x - δ) + R.M k true (x - δ) (j + δ - δ) = _; rw [add_sub_cancel_right]; rfl

theorem move_turn {i : ℤ} : (R.move δ).turn k i = fun x => R.turn k i (x - δ) := rfl

theorem move_Ice {i j : ℤ} (h : R.l i ≤ j) : (R.move δ).Ice k i (j + δ) = R.Ice k i j := by
  show mx (R.l i + δ) (j + δ) ((R.move δ).iceGoal k i (j + δ)) = _
  rw [move_iceGoal, mx_up h]; rfl

theorem move_From {i j x : ℤ} : (R.move δ).From k i (j + δ) (x + δ) ↔ R.From k i j x := by
  show First (R.l i + δ) (j + δ) ((R.move δ).goal k true i (j + δ)) (x + δ) ↔ _
  rw [move_goal]; exact first_up

/-- **A right row stays right.** -/
theorem Row.Good.move {D : ℕ} (h : R.Good D) (δ : ℤ) : (R.move δ).Good D where
  names := h.names
  clip i i' h1 h2 h3 := by
    obtain ⟨a, b, c⟩ := h.clip i i' h1 h2 h3
    exact ⟨by show R.d + δ ≤ R.l i + δ; omega, by show R.l i + δ ≤ R.l i' + δ; omega, by show R.l i' + δ ≤ R.e + δ; omega⟩
  next k hk s i j hj := by
    have f := move_feas.1 hj
    have e : j = j - δ + δ := by omega
    have g : (R.move δ).goal k s i j = fun x => R.goal k s i (j - δ) (x - δ) := by conv_lhs => rw [e]
                                                                                   exact move_goal
    show R.F (k + 1) s i (j - δ) = mx (R.l i + δ) j _
    rw [g, h.next k hk s i _ f]
    have u := mx_up (δ := δ) (f := R.goal k s i (j - δ)) f.2.1
    rw [sub_add_cancel] at u
    exact u.symm
  rises k hk s := by rw [move_shape]; exact rising_up (h.rises k hk s)
  raw k hk s := fun x y j j' rs st ft jk hk' => by
    refine h.raw k hk s (x - δ) (y - δ) (j - δ) (j' - δ) ⟨?_, ?_⟩ (by omega) ⟨⟨?_, ?_⟩, ?_, ?_⟩ (by omega) ?_
    · have := rs.1; change R.d + δ ≤ x at this; show R.d ≤ _; omega
    · have := rs.2; change x < R.e + δ + 1 at this; show _ < R.e + 1; omega
    · have := ft.1.1; change R.d + δ ≤ y at this; show R.d ≤ _; omega
    · have := ft.1.2; change y < R.e + δ + 1 at this; show _ < R.e + 1; omega
    · have := ft.2.1; change y ≤ j at this; show y - δ ≤ j - δ; omega
    · have := ft.2.2; change j < R.e + δ + 1 at this; show _ < R.e + 1; omega
    · change j' < R.e + δ + 1 at hk'; show _ < R.e + 1; omega
  masks k hk := by rw [move_shape]; exact masks_up (h.masks k hk)

/-! ### The services -/

theorem screen_down {Q : Screen} {D : Mat} {κ φ ρ : ℕ} (h : Q.Good (S.move δ) (matUp δ D) κ φ ρ) : (Q.move δ).Good S D (κ + 1) φ ρ where
  points L a b := by
    obtain ⟨h1, h2⟩ := h.points (L.map fun x => (x.1, x.2 + δ)) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      refine feas_up.2 ?_
      show S.Feas y.1 (y.2 + δ - δ)
      rw [add_sub_cancel_right]; exact a y hy) (List.pairwise_map.2 (b.imp fun h => ⟨h.1, by simpa using h.2⟩))
    have ev : ((Q.move δ).points L).val = (Q.points (L.map fun x => (x.1, x.2 + δ))).val := rfl
    have ec : ((Q.move δ).points L).cost = L.length + 1 + (Q.points (L.map fun x => (x.1, x.2 + δ))).cost := rfl
    constructor
    · rw [ev, h1, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      show D x.1 (x.2 + δ - δ) = _; rw [add_sub_cancel_right]
    · rw [ec]; rw [List.length_map] at h2; have : (κ + 1) * (L.length + 1) = κ * (L.length + 1) + (L.length + 1) := by ring
      omega
  test L a b := by
    obtain ⟨h1, h2, h3⟩ := h.test (L.map (boxUp δ)) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨⟨e1, e2⟩, e3⟩ := a y hy
      refine ⟨⟨e1, by show y.c₁ + δ ≤ y.c₂ + δ; omega⟩, fun p j k => feas_up.2 (e3 p (j - δ) ⟨k.1, ?_, ?_⟩)⟩
      · have : y.c₁ + δ ≤ j := k.2.1; omega
      · have : j ≤ y.c₂ + δ := k.2.2; omega) (List.pairwise_map.2 (b.imp fun h => ⟨h.1, by show _ + δ ≤ _ + δ; omega⟩))
    have ev : ((Q.move δ).test L).val = (Q.test (L.map (boxUp δ))).val := rfl
    have ec : ((Q.move δ).test L).cost = L.length + 1 + (Q.test (L.map (boxUp δ))).cost := rfl
    refine ⟨?_, by rw [ev]; exact h2, ?_⟩
    · rw [ev]
      refine (List.forall₂_map_left_iff.1 h1).imp fun x o hx c hc p j k => ?_
      have := hx c hc p (j + δ) ⟨k.1, by show x.c₁ + δ ≤ j + δ; have := k.2.1; omega, by show j + δ ≤ x.c₂ + δ; have := k.2.2; omega⟩
      change D p (j + δ - δ) = c at this
      rwa [add_sub_cancel_right] at this
    · rw [ec]; rw [List.length_map] at h3; have : (κ + 1) * (L.length + 1) = κ * (L.length + 1) + (L.length + 1) := by ring
      omega

variable {ν : Type}

theorem probes_cost (δ : ℤ) (R : Row) (k : ℕ) : ∀ L : List Probe, (traverseL (probeUpT δ) L).cost ≤ (L.map fun p => R.weight k p.i p.x₀ p.x₁ p.runs).sum + 2 * L.length + 1
  | [] => by simp [traverseL]
  | p :: L => by
    have h := probes_cost δ R k L
    have e : (traverseL (probeUpT δ) (p :: L)).cost = 1 + ((p.runs.length + 1) + (traverseL (probeUpT δ) L).cost) := by simp [traverseL, probeUpT]
    have w : p.runs.length ≤ R.weight k p.i p.x₀ p.x₁ p.runs := Nat.le_add_right _ _
    rw [e, List.map_cons, List.sum_cons, List.length_cons]; omega

/-- **The services of a group of the grid serve the local row.** -/
theorem Desk.Good.move {Q : Desk ν} {Note : ℤ → ℤ → ν → Prop} {κ φ D c P : ℕ} (h : Q.Good (R.move δ) Note k κ φ D c P) : (Q.move δ).Good R (fun x j => Note (x + δ) (j + δ)) k (κ + 5) φ D c P where
  points L ord hL := by
    have eq1 : ∀ p : Probe, (probeUpT δ p).val = ⟨p.i, p.j + δ, p.x₀ + δ, p.x₁ + δ, p.runs.map (pieceUp δ)⟩ := fun _ => rfl
    have vL : (traverseL (probeUpT δ) L).val = L.map fun p => (probeUpT δ p).val := val_traverseL _ _
    obtain ⟨h1, h2⟩ := h.points (L.map fun p => (probeUpT δ p).val) (List.pairwise_map.2 (ord.imp fun {p q} h => ⟨h.1, by show p.j + δ ≤ q.j + δ; have := h.2.1; omega, by show p.x₁ + δ ≤ q.x₀ + δ; have := h.2.2; omega⟩)) fun p hp => by
      obtain ⟨p, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨a1, ⟨a2, a3, a4⟩, a5, a6⟩ := hL p hq
      rw [eq1]
      refine ⟨move_feas.2 (by show (R.shape k).Feas p.i (p.j + δ - δ); rwa [add_sub_cancel_right]), ⟨by show R.l p.i + δ ≤ p.x₀ + δ; omega, by show p.x₀ + δ ≤ p.x₁ + δ; omega, by show p.x₁ + δ ≤ R.e + δ; omega⟩, fun x hx => ?_, splits_up a6⟩
      have e : x = x - δ + δ := by omega
      rw [e] at hx
      have := a5 _ (move_From.1 hx)
      show p.x₀ + δ ≤ x ∧ x ≤ p.x₁ + δ; omega
    have ev : ((Q.move δ).points L).val = (Q.points (L.map fun p => (probeUpT δ p).val)).val.map fun a : Hit ν => ⟨a.val, a.site - δ, a.note⟩ := by
      simp only [Desk.move, val_bind, vL, val_mapL]
    have ec : ((Q.move δ).points L).cost = (traverseL (probeUpT δ) L).cost + ((Q.points (L.map fun p => (probeUpT δ p).val)).cost + ((Q.points (L.map fun p => (probeUpT δ p).val)).val.length + 1)) := by
      simp only [Desk.move, cost_bind, vL, cost_mapL]
    constructor
    · rw [ev, List.forall₂_map_right_iff]
      refine (List.forall₂_map_left_iff.1 h1).imp fun p a ⟨b1, b2, b3⟩ => ?_
      rw [eq1] at b1 b2 b3
      have e : a.site = a.site - δ + δ := by omega
      refine ⟨b1.trans ?_, move_From.1 (e ▸ b2), by beta_reduce; rw [← e]; exact b3⟩
      show R.F (k + 1) true p.i (p.j + δ - δ) = _; rw [add_sub_cancel_right]
    · have l1 := h1.length_eq
      have c1 := probes_cost δ R k L
      have ew : ((L.map fun p => (probeUpT δ p).val).map fun p => (R.move δ).weight k p.i p.x₀ p.x₁ p.runs).sum = (L.map fun p => R.weight k p.i p.x₀ p.x₁ p.runs).sum := by
        rw [List.map_map]; congr 1
        refine List.map_congr_left fun p _ => ?_
        have v : vary ((R.move δ).turn k p.i) (p.x₀ + δ) (p.x₁ + δ) = vary (R.turn k p.i) p.x₀ p.x₁ := by rw [move_turn, vary_up']
        change (p.runs.map (pieceUp δ)).length + vary ((R.move δ).turn k p.i) (p.x₀ + δ) (p.x₁ + δ) = p.runs.length + vary (R.turn k p.i) p.x₀ p.x₁
        rw [v, List.length_map]
      rw [List.length_map] at h2 l1
      rw [ew] at h2
      rw [ec, ← l1]
      set w := (L.map fun p => R.weight k p.i p.x₀ p.x₁ p.runs).sum
      have : (κ + 5) * (L.length + w + D + c + 1) = κ * (L.length + w + D + c + 1) + 5 * (L.length + w + D + c + 1) := by ring
      omega
  frozen L ord hL := by
    obtain ⟨h1, h2⟩ := h.frozen (L.map fun x => (x.1, x.2 + δ)) (List.pairwise_map.2 (ord.imp fun h => ⟨h.1, by simpa using h.2⟩)) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      refine move_feas.2 ?_
      show (R.shape k).Feas y.1 (y.2 + δ - δ)
      rw [add_sub_cancel_right]; exact hL y hy
    have ev : ((Q.move δ).frozen L).val = (Q.frozen (L.map fun x => (x.1, x.2 + δ))).val.map fun a : Hit ν => ⟨a.val, a.site - δ, a.note⟩ := rfl
    have ec : ((Q.move δ).frozen L).cost = L.length + 1 + ((Q.frozen (L.map fun x => (x.1, x.2 + δ))).cost + ((Q.frozen (L.map fun x => (x.1, x.2 + δ))).val.length + 1)) := rfl
    constructor
    · rw [ev, List.forall₂_map_right_iff]
      have h3 := forall₂_mem (List.forall₂_map_left_iff.1 h1)
      refine h3.imp fun x a ⟨mx, b1, b2, b3⟩ => ?_
      have f := hL x mx
      have e : a.site = a.site - δ + δ := by omega
      refine ⟨b1.trans (move_Ice f.2.1), ?_, by beta_reduce; rw [← e]; exact b3⟩
      change First (R.l x.1 + δ) (x.2 + δ) ((R.move δ).iceGoal k x.1 (x.2 + δ)) a.site at b2
      rw [move_iceGoal, e] at b2
      exact first_up.1 b2
    · have l1 := h1.length_eq
      rw [List.length_map] at h2 l1
      rw [ec, ← l1]
      have : (κ + 5) * (L.length + c + 1) = κ * (L.length + c + 1) + 5 * (L.length + c + 1) := by ring
      omega
  before i j hj := by
    obtain ⟨h1, h2⟩ := h.before i (j + δ) (move_feas.2 (by rwa [add_sub_cancel_right]))
    refine ⟨h1.trans ?_, h2.trans (Nat.le_add_right _ _)⟩
    show R.F (k + 1) false i (j + δ - δ) = _; rw [add_sub_cancel_right]
  screen := by
    have h1 := h.screen
    rw [move_shape] at h1
    have h2 : Q.screen.Good ((R.shape k).move δ) (matUp δ fun i j => R.Ice k i j - R.F (k + 1) false i j) κ (φ * c) (κ * c + P) := h1.congr fun i j f => by
      have e : j = j - δ + δ := by omega
      have f' := feas_up.1 f
      have u : (R.move δ).Ice k i j = R.Ice k i (j - δ) := by
        conv_lhs => rw [e]
        exact move_Ice f'.2.1
      change R.Ice k i (j - δ) - R.F (k + 1) false i (j - δ) = (R.move δ).Ice k i j - R.F (k + 1) false i (j - δ)
      rw [u]
    exact Low.screen_dearer (screen_down h2) (by omega) le_rfl (by have : (κ + 5) * c = κ * c + 5 * c := by ring
                                                                   omega)

end RangeLIS.Curve.Pass
