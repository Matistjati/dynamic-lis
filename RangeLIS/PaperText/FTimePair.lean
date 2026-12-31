import RangeLIS.PaperText.FTimeRow
import RangeLIS.PaperText.FTimeHigh

/-!
# The two routes of a layer as one program (a section of an earlier version of the text)

"For each layer we keep two routes: the pivots are the sources of a route for the second legs, and the turned pivots are the sources of a route in the turned grid for the first legs."
`twoT` builds both, `twoEv` is one event, `askTwo` reads the offers of the pivots.  `twoAt_birth`, `twoAt_event`, `twoAt_ask`: what they do and their steps.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Start back back_spec turnS turnS_spec)
open RangeLIS.BelowHalf.Piece (PieceInv PieceGood pieceOps innerK pieceGood)
open DynLIS.CubeOuter (lg Price)

structure TPair (ρ γ ν : Type) where
  fwd : TRoute ρ γ ν
  bwd : TRoute ρ γ ν

section programs
variable {ρ γ τ ν σ : Type}

/-- Both routes, from the pivots `vs` ("listed by increasing heights") and the points `Z` of the rectangle (by slots).  `Y` is the last height of the grid. -/
def twoT (K : Kit ρ γ τ ν) (W : Start σ ρ) (R S : ℕ) (Y lo hi X : ℤ) (vs : List Pt) (Z : List Pt) : Steps (TPair ρ γ ν) := do
  let f ← sideT K W R S lo hi X vs Z
  let us ← mapL (turnV X Y) vs
  let us ← back us []
  let Z' ← turnS X Y Z
  let b ← sideT K W R S (Y - hi) (Y - lo) X us Z'
  return ⟨f, b⟩

/-- One event in both routes. -/
def twoEv (K : Kit ρ γ τ ν) (S : ℕ) (Y lo hi X : ℤ) (p : TPair ρ γ ν) (z : Pt) (up : Bool) : Steps (TPair ρ γ ν) := do
  let f ← eventT K S lo hi p.fwd z up
  let b ← eventT K S (Y - hi) (Y - lo) p.bwd (turnPt X Y z) up
  return ⟨f.1, b.1⟩

/-- A pivot with its two profiles. -/
def zipT : List (TLine ρ γ ν) → List (TLine ρ γ ν) → Steps (List (TPivot ρ))
  | f :: fs, b :: bs => do
    tick
    let r ← zipT fs bs
    return ⟨f.src.2, b.out, f.out⟩ :: r
  | _, _ => do tick; return []

/-- The best offer of the pivots of the layer, and `m`. -/
def askTwo (K : Kit ρ γ τ ν) (Y x z : ℤ) (p : TPair ρ γ ν) (m : ℤ) : Steps ℤ := do
  let l ← back p.bwd.lines []
  let ts ← zipT p.fwd.lines l
  offersT K Y x z ts m

end programs

variable {Q R S n : ℕ} {χ : Fin Q → ℕ} {lo hi X Y : ℤ} {vs : List Pt} {P : Finset Pt} {es : List Ev} {e : Ev} {φ : ℕ} {Pr : Price} {V : PInv}

/-- The points of the turned range, by slots. -/
theorem points_turn (hP : OneEach P) : BelowHalf.turn X Y (pl (P.filter fun c => lo < c.2 ∧ c.2 ≤ hi)) = pl ((turn X Y P).filter fun c => Y - hi < c.2 ∧ c.2 ≤ Y - lo) := by
  have s1 : WaveLIS.Sorted (pl (P.filter fun c => lo < c.2 ∧ c.2 ≤ hi)) := pl_sorted (hP.slotInj.subset (filter_subset _ _))
  refine sorted_ext (BelowHalf.sorted_turn _ _ s1) (pl_sorted ((turn_one hP).slotInj.subset (filter_subset _ _))) fun c => ?_
  obtain ⟨d, rfl⟩ : ∃ d, turnPt X Y d = c := ⟨turnPt X Y c, by unfold turnPt; ext <;> simp⟩
  have ml : ∀ l : List Pt, turnPt X Y d ∈ BelowHalf.turn X Y l ↔ d ∈ l := fun l => by
    rw [BelowHalf.turn, List.mem_reverse, List.mem_map]
    exact ⟨fun ⟨w, h, e⟩ => by rwa [← turnPt_inj (show turnPt X Y w = turnPt X Y d from e)], fun h => ⟨d, h, rfl⟩⟩
  rw [ml, mem_pl, mem_pl, mem_filter, mem_filter, mem_turn]
  change d ∈ P ∧ lo < d.2 ∧ d.2 ≤ hi ↔ d ∈ P ∧ Y - hi < Y + 1 - d.2 ∧ Y + 1 - d.2 ≤ Y - lo
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, by omega, by omega⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, by omega, by omega⟩

/-- **The turned pivots satisfy all conditions, too**: "the turned pivots are again an antichain". -/
theorem Row.turned (h : Row R S n lo hi X vs) (h1 : hi ≤ Y) (h2 : Y ≤ n) : Row R S n (Y - hi) (Y - lo) X (vs.map (turnV X Y)).reverse where
  one := h.one
  scale := h.scale
  size := h.size
  width := h.width
  range := by have := h.range; omega
  few := by rw [List.length_reverse, List.length_map]; exact h.few
  order := by
    rw [List.pairwise_reverse, List.pairwise_map]
    exact h.order.imp fun {p q} h => by change X - p.1 < X - q.1 ∧ Y - q.2 < Y - p.2; omega
  slot p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    have := h.slot q hq
    change 0 ≤ X - q.1 ∧ X - q.1 ≤ X; omega
  inside p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    have := h.inside q hq
    change Y - hi ≤ Y - q.2 ∧ Y - q.2 ≤ Y - lo; omega

theorem turn_slots (h : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X) (hn : X ≤ n) : ∀ c ∈ turn X Y P, 0 ≤ c.1 ∧ c.1 ≤ n := fun c hc => by
  obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
  have := h d hd
  change 0 ≤ X + 1 - d.1 ∧ X + 1 - d.1 ≤ n; omega

/-- The state belongs to the two routes of a layer, born at the points `P`, after the events `es`. -/
def TwoAt (V : PInv) (Pr : Price) (χ : Fin Q → ℕ) (R S n : ℕ) (Y lo hi X : ℤ) (vs : List Pt) (P : Finset Pt) (es : List Ev) (p : TPair Twin VerT NmT) (φ : ℕ) : Prop :=
  ∃ φ₁ φ₂, φ = φ₁ + φ₂ ∧ RowAt V Pr χ R S n lo hi X vs P es p.fwd φ₁ ∧ RowAt V Pr χ R S n (Y - hi) (Y - lo) X (vs.map (turnV X Y)).reverse (turn X Y P) (es.map (Ev.turn X Y)) p.bwd φ₂

/-- "since the birth all high rectangles of the pieces are good while they are in use", for both routes. -/
def TwoGood (χ : Fin Q → ℕ) (R S : ℕ) (Y lo hi X : ℤ) (vs : List Pt) (P : Finset Pt) (es : List Ev) : Prop :=
  (rowD R S lo hi X vs).AllGood χ ((rowD R S lo hi X vs).start P) es ∧
  (rowD R S (Y - hi) (Y - lo) X (vs.map (turnV X Y)).reverse).AllGood χ ((rowD R S (Y - hi) (Y - lo) X (vs.map (turnV X Y)).reverse).start (turn X Y P)) (es.map (Ev.turn X Y))

/-- **Birth of both routes**: `Õ(m + R³S)`. -/
theorem twoAt_birth (hV : PieceGood (pieceOps innerK) V Pr) (h : Row R S n lo hi X vs) (h1 : hi ≤ Y) (h2 : Y ≤ n) (hP : OneEach P) (hs : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X)
    (g : TwoGood χ R S Y lo hi X vs P []) : let Z := pl (P.filter fun c => lo < c.2 ∧ c.2 ≤ hi); let q := twoT (kitT n S χ) (staticT n) R S Y lo hi X vs Z
    TwoAt V Pr χ R S n Y lo hi X vs P [] q.val 0 ∧ q.cost ≤ 122 * kitPrice Pr n Q * (Z.length + 15 * R ^ 3 * S) + 4030 * R ^ 4 := by
  intro Z q
  have wn := h.width.2.2
  obtain ⟨a1, a2⟩ := rowAt_birth hV h hP (fun c hc => by have := hs c hc; omega) g.1
  obtain ⟨b1, b2⟩ := rowAt_birth hV (h.turned h1 h2) (turn_one hP) (turn_slots hs wn) g.2
  obtain ⟨r1, r2⟩ := back_spec (vs.map (turnV X Y)) []
  obtain ⟨t1, t2⟩ := turnS_spec X Y Z
  rw [List.append_nil] at r1
  have eZ : BelowHalf.turn X Y Z = (rowD R S (Y - hi) (Y - lo) X (vs.map (turnV X Y)).reverse).points (turn X Y P) := points_turn hP
  have lZ : (BelowHalf.turn X Y Z).length = Z.length := by unfold BelowHalf.turn; rw [List.length_reverse, List.length_map]
  rw [← eZ] at b1 b2
  rw [lZ] at b2
  change RowAt V Pr χ R S n lo hi X vs P [] (sideT (kitT n S χ) (staticT n) R S lo hi X vs Z).val 0 at a1
  change (sideT (kitT n S χ) (staticT n) R S lo hi X vs Z).cost ≤ 60 * kitPrice Pr n Q * (Z.length + 15 * R ^ 3 * S) + 2010 * R ^ 4 at a2
  refine ⟨⟨0, 0, rfl, ?_, ?_⟩, ?_⟩
  · simp only [q, twoT, val_bind, val_pure]; exact a1
  · simp only [q, twoT, val_bind, val_pure, val_mapL, r1, t1]; exact b1
  · simp only [q, twoT, cost_bind, cost_pure, val_mapL, cost_mapL, r1, r2, t1, t2, List.length_map]
    have k1 : 3 ≤ kitPrice Pr n Q := by unfold kitPrice; omega
    have R34 : R ^ 3 ≤ R ^ 4 := Nat.pow_le_pow_right h.one (by norm_num)
    have R04 : 1 ≤ R ^ 4 := Nat.one_le_pow _ _ h.one
    have f := h.few.1
    have m1 : 2 * Z.length ≤ 2 * kitPrice Pr n Q * (Z.length + 15 * R ^ 3 * S) := by
      calc 2 * Z.length ≤ 2 * kitPrice Pr n Q * Z.length := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have m2 : 122 * kitPrice Pr n Q * (Z.length + 15 * R ^ 3 * S) = 60 * kitPrice Pr n Q * (Z.length + 15 * R ^ 3 * S) + 60 * kitPrice Pr n Q * (Z.length + 15 * R ^ 3 * S) + 2 * kitPrice Pr n Q * (Z.length + 15 * R ^ 3 * S) := by ring
    omega

/-- **One event in both routes**, with the account: `Õ(S + R⁴)`, and nothing if the event is outside of the span of the rectangle. -/
theorem twoAt_event (hV : PieceGood (pieceOps innerK) V Pr) (h : Row R S n lo hi X vs) (h1 : hi ≤ Y) (h2 : Y ≤ n) (hP : OneEach P) (hs : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X)
    (ok : OkRun P (es ++ [e])) (g : TwoGood χ R S Y lo hi X vs P (es ++ [e])) (hX : 1 ≤ e.c.1 ∧ e.c.1 ≤ X) {p : TPair Twin VerT NmT} (hp : TwoAt V Pr χ R S n Y lo hi X vs P es p φ) :
    let q := twoEv (kitT n S χ) S Y lo hi X p e.c e.ins
    ∃ φ', TwoAt V Pr χ R S n Y lo hi X vs P (es ++ [e]) q.val φ' ∧ q.cost + φ' ≤ φ + if lo < e.c.2 ∧ e.c.2 ≤ hi then 120 * kitPrice Pr n Q * (S + 28 * R ^ 4) else 0 := by
  intro q
  have wn := h.width.2.2
  obtain ⟨φ₁, φ₂, rfl, a, b⟩ := hp
  have ok' : OkRun (turn X Y P) (es.map (Ev.turn X Y) ++ [e.turn X Y]) := by have := turn_okRun (X := X) (n := Y) ok; rwa [List.map_append] at this
  have g' := g.2
  rw [List.map_append] at g'
  obtain ⟨ψ₁, a1, a2⟩ := rowAt_event hV h hP (fun c hc => by have := hs c hc; omega) ok g.1 hX.2 a
  obtain ⟨ψ₂, b1, b2⟩ := rowAt_event hV (h.turned h1 h2) (turn_one hP) (turn_slots hs wn) ok' g' (by change X + 1 - e.c.1 ≤ X; omega) b
  refine ⟨ψ₁ + ψ₂, ⟨ψ₁, ψ₂, rfl, ?_, ?_⟩, ?_⟩
  · simp only [q, twoEv, val_bind, val_pure]; exact a1
  · rw [List.map_append]; simp only [q, twoEv, val_bind, val_pure]; exact b1
  · have : q.cost = (eventT (kitT n S χ) S lo hi p.fwd e.c e.ins).cost + (eventT (kitT n S χ) S (Y - hi) (Y - lo) p.bwd (e.turn X Y).c (e.turn X Y).ins).cost := by
      simp only [q, twoEv, cost_bind, cost_pure, Nat.add_zero]; rfl
    rw [this]
    have m : 120 * kitPrice Pr n Q * (S + 28 * R ^ 4) = 60 * kitPrice Pr n Q * (S + 28 * R ^ 4) + 60 * kitPrice Pr n Q * (S + 28 * R ^ 4) := by ring
    have ran : (Y - hi < (e.turn X Y).c.2 ∧ (e.turn X Y).c.2 ≤ Y - lo) ↔ (lo < e.c.2 ∧ e.c.2 ≤ hi) := by
      change (Y - hi < Y + 1 - e.c.2 ∧ Y + 1 - e.c.2 ≤ Y - lo) ↔ _; omega
    rw [if_congr ran rfl rfl] at b2
    split_ifs at a2 b2 ⊢ <;> omega

/-- An event outside of the span changes nothing. -/
theorem twoEv_out {ρ γ τ ν : Type} (K : Kit ρ γ τ ν) (S : ℕ) (p : TPair ρ γ ν) {z : Pt} (up : Bool) (h : ¬ (lo < z.2 ∧ z.2 ≤ hi)) : twoEv K S Y lo hi X p z up = pure p := by
  have h' : ¬ (Y - hi < (turnPt X Y z).2 ∧ (turnPt X Y z).2 ≤ Y - lo) := by change ¬ (Y - hi < Y + 1 - z.2 ∧ Y + 1 - z.2 ≤ Y - lo); omega
  unfold twoEv eventT
  rw [ite_eq_right h, ite_eq_right h']; rfl

theorem zipT_spec {ρ γ ν : Type} {A B : Pt → TLine ρ γ ν → Prop} {C : Pt → TPivot ρ → Prop} (hC : ∀ v f b, A v f → B v b → C v ⟨f.src.2, b.out, f.out⟩) : ∀ {vs : List Pt} {fs bs : List (TLine ρ γ ν)},
    List.Forall₂ A vs fs → List.Forall₂ B vs bs → List.Forall₂ C vs (zipT fs bs).val ∧ (zipT fs bs).cost = vs.length + 1
  | [], _, _, .nil, .nil => by simp [zipT]
  | v :: vs, f :: fs, b :: bs, .cons h1 h2, .cons k1 k2 => by
    obtain ⟨a1, a2⟩ := zipT_spec hC h2 k2
    simp only [zipT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a2, List.length_cons]
    exact ⟨.cons (hC v f b h1 k1) a1, by omega⟩

/-- **The offers of the pivots**: what `high_query_time` asks for (`PivotSim`) holds for both profiles of each pivot of the layer. -/
theorem twoAt_ask (hV : PieceGood (pieceOps innerK) V Pr) (h : Row R S n lo hi X vs) (h1 : hi ≤ Y) (h2 : Y ≤ n) {p : TPair Twin VerT NmT} (hp : TwoAt V Pr χ R S n Y lo hi X vs P es p φ) :
    ∃ ts, List.Forall₂ (PivotSim (kitT n S χ) (kitPrice Pr n Q) (runEv P es) X Y lo hi) vs ts ∧
      ∀ x z m, (askTwo (kitT n S χ) Y x z p m).val = (offersT (kitT n S χ) Y x z ts m).val ∧ (askTwo (kitT n S χ) Y x z p m).cost = 2 * vs.length + 2 + (offersT (kitT n S χ) Y x z ts m).cost := by
  obtain ⟨φ₁, φ₂, -, a, b⟩ := hp
  have a' := rowAt_read hV h a
  have b' := rowAt_read hV (h.turned h1 h2) b
  have b2 := List.forall₂_reverse_iff.2 b'
  rw [List.reverse_reverse, List.forall₂_map_left_iff, ← turn_run] at b2
  have lb := b'.length_eq
  rw [List.length_reverse, List.length_map] at lb
  obtain ⟨r1, r2⟩ := back_spec p.bwd.lines []
  rw [List.append_nil] at r1
  obtain ⟨z1, z2⟩ := zipT_spec (C := PivotSim (kitT n S χ) (kitPrice Pr n Q) (runEv P es) X Y lo hi)
    (fun v f b hf hb => ⟨by rw [hf.1], hb.2, hf.2⟩) a' b2
  refine ⟨_, z1, fun x z m => ⟨by simp only [askTwo, val_bind, r1], ?_⟩⟩
  simp only [askTwo, cost_bind, r1, r2, z2, ← lb]
  omega

end RangeLIS.PaperText.Below
