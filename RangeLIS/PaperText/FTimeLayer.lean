import RangeLIS.PaperText.FTimePair
import RangeLIS.PaperText.FFinal
import RangeLIS.PaperText.FCost

/-!
# The conditions of the time theorems hold in the situations of the text

`layer_row`, `layer_given`, `turned_given`: the pivots of a layer of a high rectangle and the turned pivots satisfy all conditions of `lem_route_time`.  `layer_routes_time`: so both routes of a layer have the times of
a section of an earlier version of the text and a section of an earlier version of the text, and give what `high_query_time` asks for.  The low rectangles are in `FTimeFit.lean`.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Start)
open RangeLIS.BelowHalf.Piece (PieceGood pieceOps innerK pieceGood)
open DynLIS.CubeOuter (lg Price)

variable {Q R S n m X : ℕ} {χ : Fin Q → ℕ} {vs : List Pt} {P : Finset Pt} {es : List Ev}

/-- **The pivots of a layer.**  A high rectangle `η` of the outer partition at the start of an epoch, one of its layers, listed by increasing heights: all conditions on sources hold.  `m` is the `n` of the text, and `n` bounds slots,
heights and `S`.  Difference: none. -/
theorem layer_row {G E H Pm ρ : ℕ} {η : Term} (hz : Sizes m R G S E H) (hX : X ≤ 12 * m) (hn : X ≤ n ∧ m ≤ n ∧ S ≤ n) (hP : OneEach P) (hs : ∀ c ∈ P, (1 ≤ c.1 ∧ c.1 ≤ X) ∧ 1 ≤ c.2 ∧ c.2 ≤ m)
    (hη : η ∈ terms P 0 X Pm H 0 m) (hh : η.isHigh) (inc : vs.Pairwise fun p q => p.2 < q.2) (mem : ∀ p, p ∈ vs ↔ p ∈ layerAt P 0 X (η.x₁ P 0 X H) (η.z₂ P 0 X H) ρ) :
    Row R S n (η.x₁ P 0 X H) (η.z₂ P 0 X H) X vs := by
  obtain ⟨b1, b2, b3, b4, b5, -, -, b8, b9⟩ := hz.basic
  have S1 : 1 ≤ S := by rw [hz.hS]; exact Nat.mul_pos (by have := hz.two; omega) b9
  have H1 : 1 ≤ H := by rw [hz.hH]; exact Nat.one_le_pow _ _ b9
  obtain ⟨α, β, -, -, -, hi⟩ := termsAux_high _ _ _ η hη hh
  obtain ⟨x, z, x1, x2, z1, z2, -, e⟩ := mem_highs.1 hi
  have hm : η.Mem P 0 X H x z := by
    subst e
    refine ⟨?_, ?_, by omega⟩
    · simp only [Term.rows, mem_filter, mem_Ico]; exact ⟨⟨x1, x2⟩, trivial⟩
    · simp only [Term.ends, mem_filter, mem_Icc]; exact ⟨⟨z1, z2⟩, trivial⟩
  obtain ⟨l1, -, l3⟩ := high_loss hP.slotInj (by positivity) H1 hη hh hm
  have r1 := termsAux_range _ _ _ _ hη
  have b1' := r1.1 _ (lo_mem ⟨x, hm.1⟩)
  have b2' := r1.2 _ (hi_mem ⟨z, hm.2.1⟩)
  change 0 ≤ η.x₁ P 0 X H ∧ _ at b1'
  change _ ∧ η.z₂ P 0 X H ≤ _ at b2'
  have card : P.card ≤ m := by
    have : P.card ≤ (Icc (1 : ℤ) m).card := card_le_card_of_injOn Prod.snd (fun c hc => mem_coe.2 (mem_Icc.2 (hs c hc).2)) fun c hc d hd e => hP c hc d hd (.inr e)
    rwa [Int.card_Icc, show ((m : ℤ) + 1 - 1).toNat = m by omega] at this
  have nd : vs.Nodup := inc.imp fun h e => by rw [e] at h; exact lt_irrefl _ h
  have len : vs.length ≤ R ^ 3 := by
    rw [← List.toFinset_card_of_nodup nd]
    refine (card_le_card fun p hp => (mem p).1 (List.mem_toFinset.1 hp)).trans (pivots_le H1 l1 card b5 ρ).2
  have inP : ∀ p ∈ vs, p ∈ P ∧ ((0 : ℤ) < p.1 ∧ η.x₁ P 0 X H < p.2) ∧ p.1 ≤ X ∧ p.2 ≤ η.z₂ P 0 X H := fun p hp => by
    have := mem_btw.1 (mem_layerAt ((mem p).1 hp)).1
    exact ⟨this.1, ⟨this.2.1.1, this.2.1.2⟩, this.2.2.1, this.2.2.2⟩
  exact {
    one := by have := hz.two; omega
    scale := S1
    size := hn.2.2
    width := ⟨by positivity, by have := hz.hn; have : 12 * m ≤ 12 * (R * S ^ 2) := by omega
                                exact_mod_cast hX.trans this, by exact_mod_cast hn.1⟩
    range := ⟨b1'.1, l3.le, b2'.2.trans (by exact_mod_cast hn.2.1)⟩
    few := ⟨len, len.trans b8⟩
    order := inc.imp_of_mem fun {p q} hp hq h => ⟨by
      by_contra c
      have a := layer_anti ((mem p).1 hp) ((mem q).1 hq)
      rcases (not_lt.1 c).eq_or_lt with e | e
      · rw [hP p (inP p hp).1 q (inP q hq).1 (.inl e)] at h; exact lt_irrefl _ h
      · exact a ⟨e, h⟩, h⟩
    slot := fun p hp => ⟨(inP p hp).2.1.1.le, (inP p hp).2.2.1⟩
    inside := fun p hp => ⟨(inP p hp).2.1.2.le, (inP p hp).2.2.2⟩ }

/-- The range of a high rectangle ends in the grid. -/
theorem high_top {H Pm : ℕ} {η : Term} (hη : η ∈ terms P 0 X Pm H 0 m) (hh : η.isHigh) : η.z₂ P 0 X H ≤ m := by
  obtain ⟨α, β, -, -, -, hi⟩ := termsAux_high _ _ _ η hη hh
  obtain ⟨x, z, x1, x2, z1, z2, -, rfl⟩ := mem_highs.1 hi
  exact ((termsAux_range _ _ _ _ hη).2 _ (hi_mem ⟨z, by simp only [Term.ends, mem_filter, mem_Icc]; exact ⟨⟨z1, z2⟩, trivial⟩⟩)).2

/-- **The route for the second legs**: all conditions of `lem_route_time` hold, with the pieces that `divideT` returns. -/
theorem layer_given {A : Array ℤ} {Ps : List (ℤ × ℤ)} {lo hi : ℤ} (h : Row R S n lo hi X vs) (hP : OneEach P) (hs : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X) (d : Divided R S X (slotsOf vs) A Ps) :
    Given (rowD R S lo hi X vs) n 2 Ps P (onT A (vs.map Prod.fst).toArray) :=
  (h.given d hP fun c hc => by have := hs c hc; have := h.width.2.2; omega).1

/-- **The route for the first legs**, in the turned grid: all conditions of `lem_route_time` hold for the turned pivots and the turned points. -/
theorem turned_given {A : Array ℤ} {Ps : List (ℤ × ℤ)} {lo hi : ℤ} (h : Row R S n lo hi X vs) (h1 : hi ≤ m) (h2 : m ≤ n) (hP : OneEach P) (hs : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X)
    (d : Divided R S X (slotsOf (vs.map (turnV X m)).reverse) A Ps) :
    Given (rowD R S (m - hi) (m - lo) X (vs.map (turnV X m)).reverse) n 2 Ps (turn X m P) (onT A ((vs.map (turnV X m)).reverse.map Prod.fst).toArray) :=
  ((h.turned h1 (by exact_mod_cast h2)).given d (turn_one hP) (turn_slots hs h.width.2.2)).1

/-- "All pairs" (`lem_below_history`) gives the goodness of all pieces of both routes. -/
theorem twoGood_of_hist {lo hi : ℤ} (h : Row R S n lo hi X vs) (h1 : hi ≤ m) (h2 : m ≤ n) (g : GoodHist χ X m P es) (g' : GoodHist χ X m (turn X m P) (es.map (Ev.turn X m))) :
    TwoGood χ R S m lo hi X vs P es := by
  have t := h.turned h1 (by exact_mod_cast h2)
  exact ⟨RouteData.allGood_of_hist h.ok ⟨rfl, h.range.1, h1, fun i => (h.slot _ (List.getElem_mem i.2)).1⟩ g es [] _ rfl (RouteData.start_birth h.ok []) rfl,
    RouteData.allGood_of_hist t.ok ⟨rfl, t.range.1, by change (m : ℤ) - lo ≤ m; have := h.range.1; omega, fun i => (t.slot _ (List.getElem_mem i.2)).1⟩ g' _ [] _ rfl (RouteData.start_birth t.ok []) rfl⟩

/-- A sequence of events in both routes. -/
def runTwo {ρ γ τ ν : Type} (K : Kit ρ γ τ ν) (S : ℕ) (Y lo hi X : ℤ) : TPair ρ γ ν → List Ev → Steps (TPair ρ γ ν)
  | p, [] => do tick; return p
  | p, e :: es => do
    tick
    let q ← twoEv K S Y lo hi X p e.c e.ins
    runTwo K S Y lo hi X q es

theorem twoAt_run {Pr : Price} {V : PInv} (hV : PieceGood (pieceOps innerK) V Pr) {lo hi : ℤ} (h : Row R S n lo hi X vs) (h1 : hi ≤ m) (h2 : m ≤ n) (hP : OneEach P) (hs : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X) :
    ∀ {es' es : List Ev} {φ : ℕ} {p : TPair Twin VerT NmT}, OkRun P (es ++ es') → TwoGood χ R S m lo hi X vs P (es ++ es') → (∀ e ∈ es', 1 ≤ e.c.1 ∧ e.c.1 ≤ X) → TwoAt V Pr χ R S n m lo hi X vs P es p φ →
    let q := runTwo (kitT n S χ) S m lo hi X p es'
    ∃ φ', TwoAt V Pr χ R S n m lo hi X vs P (es ++ es') q.val φ' ∧ q.cost + φ' ≤ φ + 1 + (es'.map fun e => (if lo < e.c.2 ∧ e.c.2 ≤ hi then 120 * kitPrice Pr n Q * (S + 28 * R ^ 4) else 0) + 1).sum
  | [], es, φ, p, _, _, _, hp => ⟨φ, by rw [List.append_nil]; exact hp, by simp [runTwo]; omega⟩
  | e :: es', es, φ, p, ok, g, hX, hp => by
    have c : es ++ e :: es' = (es ++ [e]) ++ es' := by simp
    rw [c] at ok g ⊢
    have g1 : TwoGood χ R S m lo hi X vs P (es ++ [e]) := ⟨allGood_front g.1, by have := g.2; rw [List.map_append] at this; exact allGood_front this⟩
    obtain ⟨φ₁, a1, a2⟩ := twoAt_event hV h h1 (by exact_mod_cast h2) hP hs (okRun_append.1 ok).1 g1 (hX e List.mem_cons_self) hp
    obtain ⟨φ₂, b1, b2⟩ := twoAt_run hV h h1 h2 hP hs ok g (fun e he => hX e (List.mem_cons_of_mem _ he)) a1
    intro q
    have ev : q.val = (runTwo (kitT n S χ) S m lo hi X (twoEv (kitT n S χ) S m lo hi X p e.c e.ins).val es').val := by simp only [q, runTwo, val_bind]
    have ec : q.cost = 1 + ((twoEv (kitT n S χ) S m lo hi X p e.c e.ins).cost + (runTwo (kitT n S χ) S m lo hi X (twoEv (kitT n S χ) S m lo hi X p e.c e.ins).val es').cost) := by simp only [q, runTwo, cost_bind, cost_tick]
    refine ⟨φ₂, by rw [ev]; exact b1, ?_⟩
    rw [ec, List.map_cons, List.sum_cons]
    omega

/-- **The routes of a layer with their times** (a section of an earlier version of the text: "So the routes of a layer take `Õ(m_*+R³S)` time at the start of the epoch"; "Since `R⁴ ≤ S`, an event takes `Õ(S)` time on average").  For every layer of every high rectangle `η` of the
outer partition of the points `P` at the start of an epoch, both routes as one program: with `u = Õ(1)`,
(birth) `u(m_* + R³S)` steps from the list of the pivots and the points of the rectangle; (events) for the first `k` events of the epoch: `uS` steps for each event in the span of the rectangle, one step for each other event (this is the step that takes it from the list), and one more; (offers) both profiles of each pivot are right for the present points, and each value
is read in `u` steps: this is the hypothesis of `high_query_time`.
The hypothesis `g`, `g'` is the conclusion of "All pairs" (`lem_below_history`, `goodHist_of_use`).  Differences: those of `lem_route_time`. -/
theorem layer_routes_time : ∃ c e : ℕ, ∀ (Q : ℕ) (χ : Fin Q → ℕ) (m R G S E H X n Pm ρ : ℕ) (P : Finset Pt) (η : Term) (vs : List Pt), Sizes m R G S E H → X ≤ 12 * m → X ≤ n ∧ m ≤ n ∧ S ≤ n → OneEach P →
    (∀ c ∈ P, (1 ≤ c.1 ∧ c.1 ≤ X) ∧ 1 ≤ c.2 ∧ c.2 ≤ m) → η ∈ terms P 0 X Pm H 0 m → η.isHigh → (vs.Pairwise fun p q => p.2 < q.2) →
    let x₁ := η.x₁ P 0 X H; let z₂ := η.z₂ P 0 X H; (∀ p, p ∈ vs ↔ p ∈ layerAt P 0 X x₁ z₂ ρ) →
    let u := polylog c e n Q 2; let Z := pl (P.filter fun c => x₁ < c.2 ∧ c.2 ≤ z₂); let b := twoT (kitT n S χ) (staticT n) R S m x₁ z₂ X vs Z;
    ∀ es : List Ev, OkRun P es → (∀ e ∈ es, 1 ≤ e.c.1 ∧ e.c.1 ≤ X) → GoodHist χ X m P es → GoodHist χ X m (turn X m P) (es.map (Ev.turn X m)) →
      let q := runTwo (kitT n S χ) S m x₁ z₂ X b.val es;
      b.cost ≤ u * (Z.length + R ^ 3 * S) ∧ q.cost ≤ 1 + (es.map fun e => if x₁ < e.c.2 ∧ e.c.2 ≤ z₂ then u * S else 1).sum ∧ ∃ ts, List.Forall₂ (PivotSim (kitT n S χ) u (runEv P es) X m x₁ z₂) vs ts ∧
        ∀ x z k, (askTwo (kitT n S χ) m x z q.val k).val = (offersT (kitT n S χ) m x z ts k).val ∧ (askTwo (kitT n S χ) m x z q.val k).cost = 2 * vs.length + 2 + (offersT (kitT n S χ) m x z ts k).cost := by
  obtain ⟨Pr, V, hV⟩ := pieceGood
  obtain ⟨c, e, hce⟩ := kitPrice_le Pr
  refine ⟨60 * c, e, ?_⟩
  intro Q χ m R G S E H X n Pm ρ P η vs hz hX hn hP hs hη hh inc x₁ z₂ mem u Z b es ok slots g g' q
  have h := layer_row hz hX hn hP hs hη hh inc mem
  have top : z₂ ≤ m := high_top hη hh
  have R4 := hz.basic.2.1
  have hs1 : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X := fun c hc => (hs c hc).1
  have good := twoGood_of_hist h top hn.2.1 g g'
  have hu : 3600 * kitPrice Pr n Q + 60 ≤ u := by
    have := Nat.mul_le_mul_left 60 (hce n Q 2)
    have e1 : u = 60 * polylog c e n Q 2 := by change polylog (60 * c) e n Q 2 = _; unfold polylog; ring
    omega
  have k3 : 3 ≤ kitPrice Pr n Q := by unfold kitPrice; omega
  obtain ⟨b1, b2⟩ := twoAt_birth hV h top (by exact_mod_cast hn.2.1) hP hs1 ⟨allGood_front (es := []) good.1, allGood_front (es := []) good.2⟩
  obtain ⟨φ, q1, q2⟩ := twoAt_run hV h top hn.2.1 hP hs1 (es := []) ok good slots b1
  obtain ⟨ts, t1, t2⟩ := twoAt_ask hV h top (by exact_mod_cast hn.2.1) q1
  refine ⟨b2.trans ?_, ?_, ts, t1.imp fun p t ht => ⟨ht.height, fun s s1 s2 => (ht.first s s1 s2).imp id (·.trans (by omega)), fun s s1 s2 => (ht.second s s1 s2).imp id (·.trans (by omega))⟩, t2⟩
  · have R34 : R ^ 4 ≤ R ^ 3 * S := by
      calc R ^ 4 = R ^ 3 * R := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.le_self_pow (by norm_num) R).trans R4)
    calc 122 * kitPrice Pr n Q * (Z.length + 15 * R ^ 3 * S) + 4030 * R ^ 4 ≤ (1830 * kitPrice Pr n Q + 1344 * kitPrice Pr n Q) * (Z.length + R ^ 3 * S) := by
          rw [Nat.add_mul]
          refine Nat.add_le_add ?_ ?_
          · calc _ ≤ 122 * kitPrice Pr n Q * (15 * (Z.length + R ^ 3 * S)) := Nat.mul_le_mul_left _ (by rw [Nat.mul_add, ← Nat.mul_assoc]; omega)
              _ = _ := by ring
          · exact Nat.mul_le_mul (by omega) (R34.trans (Nat.le_add_left _ _))
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have one : 120 * kitPrice Pr n Q * (S + 28 * R ^ 4) + 1 ≤ u * S := by
      calc _ ≤ 120 * kitPrice Pr n Q * (29 * S) + 1 * S := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by have := h.scale; omega)
        _ = (3480 * kitPrice Pr n Q + 1) * S := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    refine (show q.cost ≤ _ from (Nat.le_add_right _ _).trans q2).trans ?_
    rw [Nat.zero_add]
    refine Nat.add_le_add_left (List.sum_le_sum fun e' _ => ?_) _
    split_ifs
    · exact one
    · exact le_rfl

end RangeLIS.PaperText.Below
