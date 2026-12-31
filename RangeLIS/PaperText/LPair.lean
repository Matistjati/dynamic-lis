import RangeLIS.PaperText.LRow

/-!
# The two routes of a layer with any small piece

The statements `twoAt_birth`, `twoAt_event`, `twoAt_ask` of `FTimePair.lean` for any small piece `O` with the contract `PieceGood O V Pr`.
-/

namespace RangeLIS.PaperText.Below.All
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Start back back_spec turnS turnS_spec)
open RangeLIS.BelowHalf.Piece (PieceInv PieceGood PieceOps)
open DynLIS.CubeOuter (lg Price)

variable {Q R S n : ℕ} {χ : Fin Q → ℕ} {lo hi X Y : ℤ} {vs : List Pt} {P : Finset Pt} {es : List Ev} {e : Ev} {φ : ℕ} {Pr : Price} {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν}

/-- The state belongs to the two routes of a layer, born at the points `P`, after the events `es`. -/
def TwoAt (V : PieceInv ι γ τ ν) (Pr : Price) (χ : Fin Q → ℕ) (R S n : ℕ) (Y lo hi X : ℤ) (vs : List Pt) (P : Finset Pt) (es : List Ev) (p : TPair Twin (VerO ι γ) (NmO ν)) (φ : ℕ) : Prop :=
  ∃ φ₁ φ₂, φ = φ₁ + φ₂ ∧ RowAt V Pr χ R S n lo hi X vs P es p.fwd φ₁ ∧ RowAt V Pr χ R S n (Y - hi) (Y - lo) X (vs.map (turnV X Y)).reverse (turn X Y P) (es.map (Ev.turn X Y)) p.bwd φ₂

/-- **Birth of both routes**: `Õ(m + R³S)`. -/
theorem twoAt_birth (hV : PieceGood O V Pr) (h : Row R S n lo hi X vs) (h1 : hi ≤ Y) (h2 : Y ≤ n) (hP : OneEach P) (hs : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X)
    (g : TwoGood χ R S Y lo hi X vs P []) : let Z := pl (P.filter fun c => lo < c.2 ∧ c.2 ≤ hi); let q := twoT (kitO O n S χ) (staticT n) R S Y lo hi X vs Z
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
  change RowAt V Pr χ R S n lo hi X vs P [] (sideT (kitO O n S χ) (staticT n) R S lo hi X vs Z).val 0 at a1
  change (sideT (kitO O n S χ) (staticT n) R S lo hi X vs Z).cost ≤ 60 * kitPrice Pr n Q * (Z.length + 15 * R ^ 3 * S) + 2010 * R ^ 4 at a2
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
theorem twoAt_event (hV : PieceGood O V Pr) (h : Row R S n lo hi X vs) (h1 : hi ≤ Y) (h2 : Y ≤ n) (hP : OneEach P) (hs : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X)
    (ok : OkRun P (es ++ [e])) (g : TwoGood χ R S Y lo hi X vs P (es ++ [e])) (hX : 1 ≤ e.c.1 ∧ e.c.1 ≤ X) {p : TPair Twin (VerO ι γ) (NmO ν)} (hp : TwoAt V Pr χ R S n Y lo hi X vs P es p φ) :
    let q := twoEv (kitO O n S χ) S Y lo hi X p e.c e.ins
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
  · have : q.cost = (eventT (kitO O n S χ) S lo hi p.fwd e.c e.ins).cost + (eventT (kitO O n S χ) S (Y - hi) (Y - lo) p.bwd (e.turn X Y).c (e.turn X Y).ins).cost := by
      simp only [q, twoEv, cost_bind, cost_pure, Nat.add_zero]; rfl
    rw [this]
    have m : 120 * kitPrice Pr n Q * (S + 28 * R ^ 4) = 60 * kitPrice Pr n Q * (S + 28 * R ^ 4) + 60 * kitPrice Pr n Q * (S + 28 * R ^ 4) := by ring
    have ran : (Y - hi < (e.turn X Y).c.2 ∧ (e.turn X Y).c.2 ≤ Y - lo) ↔ (lo < e.c.2 ∧ e.c.2 ≤ hi) := by
      change (Y - hi < Y + 1 - e.c.2 ∧ Y + 1 - e.c.2 ≤ Y - lo) ↔ _; omega
    rw [if_congr ran rfl rfl] at b2
    split_ifs at a2 b2 ⊢ <;> omega

/-- **The offers of the pivots**: what `high_query_time` asks for (`PivotSim`) holds for both profiles of each pivot of the layer. -/
theorem twoAt_ask (hV : PieceGood O V Pr) (h : Row R S n lo hi X vs) (h1 : hi ≤ Y) (h2 : Y ≤ n) {p : TPair Twin (VerO ι γ) (NmO ν)} (hp : TwoAt V Pr χ R S n Y lo hi X vs P es p φ) :
    ∃ ts, List.Forall₂ (PivotSim (kitO O n S χ) (kitPrice Pr n Q) (runEv P es) X Y lo hi) vs ts ∧
      ∀ x z m, (askTwo (kitO O n S χ) Y x z p m).val = (offersT (kitO O n S χ) Y x z ts m).val ∧ (askTwo (kitO O n S χ) Y x z p m).cost = 2 * vs.length + 2 + (offersT (kitO O n S χ) Y x z ts m).cost := by
  obtain ⟨φ₁, φ₂, -, a, b⟩ := hp
  have a' := rowAt_read hV h a
  have b' := rowAt_read hV (h.turned h1 h2) b
  have b2 := List.forall₂_reverse_iff.2 b'
  rw [List.reverse_reverse, List.forall₂_map_left_iff, ← turn_run] at b2
  have lb := b'.length_eq
  rw [List.length_reverse, List.length_map] at lb
  obtain ⟨r1, r2⟩ := back_spec p.bwd.lines []
  rw [List.append_nil] at r1
  obtain ⟨z1, z2⟩ := zipT_spec (C := PivotSim (kitO O n S χ) (kitPrice Pr n Q) (runEv P es) X Y lo hi)
    (fun v f b hf hb => ⟨by rw [hf.1], hb.2, hf.2⟩) a' b2
  refine ⟨_, z1, fun x z m => ⟨by simp only [askTwo, val_bind, r1], ?_⟩⟩
  simp only [askTwo, cost_bind, r1, r2, z2, ← lb]
  omega

end RangeLIS.PaperText.Below.All
