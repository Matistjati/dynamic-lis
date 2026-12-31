import RangeLIS.PaperText.HOneRun

/-!
# One level: the build, an event, and a query (a section of an earlier version of the text, "The structure with one level")

`oneU` is one unit `Õ(1)`: a power of `lg n` times the square of the number of the sampled layers.

* `one_start`: the build, `Õ(m+1)`.
* `one_event`: an event, `Õ(S)` on average: its steps and the steps paid in advance after it are at most those paid in advance before it and `2S` units.
* `one_ask`: a query, right for every pair of the range, `Õ(√(M/S))`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.BelowHalf.Piece (Spot Setup Turns Keep Imported Covered)
open RangeLIS.BelowHalf.Frame (noInk)
open DynLIS.CubeOuter (Price lg)

variable {σs σl τ : Type} {a b xm xp : ℤ} {S M n Q : ℕ} {P₀ : Finset Pt} {es : List Ev} {χ : Fin Q → ℕ} {K : BelowHalf.Piece.Inner σs σl} {O : PickOps σl τ} {V : Keep σs σl} {inv : RowInvQ σl τ}
  {PL PS PB R : Price} {k r φ : ℕ} {fresh : Bool} {y : LeafQ σs σl τ}

/-- The steps of the inner partition, one unit. -/
def oneW (PL PS PB R : Price) (n Q : ℕ) : ℕ := (nestS PL PS PB R n + nestEditU PL PS R n + nestAskU PL PS R n) * (Q + 1) ^ 2

/-- One unit of the structure. -/
def oneU (PL PS PB R : Price) (n Q : ℕ) : ℕ := 4 * (oneW PL PS PB R n Q + 4 * lg n) + 300 * lg n

theorem oneSpot_words : (oneSpot n χ a b xm xp S).ws.length = Q := List.length_ofFn

theorem oneW_le (f : ℕ → ℕ) (h : f n ≤ nestS PL PS PB R n + nestEditU PL PS R n + nestAskU PL PS R n) (r t : ℕ) :
    f (oneSet n χ a b xm xp S P₀ es r).q.n * ((oneSet n χ a b xm xp S P₀ es r).q.ws.length + 1) ^ 2 * t ≤ oneW PL PS PB R n Q * t := by
  change f n * ((oneSpot n χ a b xm xp S).ws.length + 1) ^ 2 * t ≤ _
  rw [oneSpot_words]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

theorem slot_in (χ : Fin Q → ℕ) (h : OneGiven a b xm xp S M n P₀ es) (k : ℕ) : ∀ z ∈ (partAt a b xm xp S P₀ es 0).list (runEv P₀ (es.take k)), a < z.1 ∧ z.1 ≤ b := fun z hz => ((h.holds (χ := χ) 0 k).inside z hz).1

/-- **The build**: `Õ(m+1)` steps for `m` points. -/
theorem one_start (h : OneGiven a b xm xp S M n P₀ es) (H : Imported K V PL PS) (hB : SharpShort K PB) (hO : LayerPick O inv R) (v : ℕ) :
    let Z := (partAt a b xm xp S P₀ es 0).list P₀; let q := leafStartQ K O (oneSpot n χ a b xm xp S) Z
    OneAt V inv K PL R χ n a b xm xp S P₀ es fresh v 0 q.val 0 ∧ q.cost ≤ oneU PL PS PB R n Q * (Z.length + 1) := by
  intro Z q
  have hS := h.size.1
  have A := h.setup (χ := χ) (Nat.zero_le _)
  have i1 := (nest_new H hO A).1
  have i2 := (nest_sharp H hB hO A).trans (oneW_le (PL := PL) (PS := PS) (PB := PB) (R := R) (nestS PL PS PB R) (by omega) _ _)
  have hz : Z = (partAt a b xm xp S P₀ es 0).list (runEv P₀ (es.take 0)) := rfl
  have srt : Sorted Z := (h.holds (χ := χ) 0 0).sorted
  have len : Z.length ≤ M := h.length_le (Nat.zero_le _)
  obtain ⟨f1, f2⟩ := Shelf.fill_spec (n := n) (x₀ := a) (x₁ := b) h.slab.1 h.slab.2 srt (slot_in χ h 0)
  have e0 : S * (0 / S) = 0 := by rw [Nat.zero_div, Nat.mul_zero]
  change (nestNew K O (oneSpot n χ a b xm xp S) Z).cost ≤ oneW PL PS PB R n Q * (Z.length + 1) at i2
  refine ⟨⟨⟨rfl, (Nat.zero_mod S).symm⟩, ⟨Z.length, ?_, f1⟩, 0, ?_, by rw [Nat.zero_mod, Nat.zero_mul]⟩, ?_⟩
  · unfold places; have := h.room.2; omega
  · rw [e0, Nat.zero_mod]; exact i1
  · have g := DynLIS.CubeBlock.K3.one_le_lg n
    have c : q.cost = 1 + ((nestNew K O (oneSpot n χ a b xm xp S) Z).cost + (Shelf.fill a b Z).cost) := by
      simp only [q, leafStartQ, cost_bind, cost_tick, cost_pure, Nat.add_zero]; rfl
    rw [c]
    have e : oneU PL PS PB R n Q * (Z.length + 1) = 4 * (oneW PL PS PB R n Q * (Z.length + 1)) + 316 * (lg n * (Z.length + 1)) := by unfold oneU; ring
    have e' : (lg n + 3) * (Z.length + 1) = lg n * (Z.length + 1) + 3 * (Z.length + 1) := by ring
    have g' : 1 * (Z.length + 1) ≤ lg n * (Z.length + 1) := Nat.mul_le_mul_right _ g
    omega

/-- **An event**: `Õ(S)` steps on average. -/
theorem one_event (h : OneGiven a b xm xp S M n P₀ es) (H : Imported K V PL PS) (hB : SharpShort K PB) (hO : LayerPick O inv R) (hk : k < es.length) (hf : fresh = true ∨ k + 1 ≤ S ^ 2)
    (hy : OneAt V inv K PL R χ n a b xm xp S P₀ es fresh (oneU PL PS PB R n Q) k y φ) : let q := oneEventT K O fresh y es[k].c es[k].ins
    ∃ φ', OneAt V inv K PL R χ n a b xm xp S P₀ es fresh (oneU PL PS PB R n Q) (k + 1) q.val φ' ∧ q.cost + φ' ≤ φ + 2 * oneU PL PS PB R n Q * S := by
  obtain ⟨⟨yq, ya⟩, ⟨j, j1, sh⟩, φ₁, hx, rfl⟩ := hy
  have hS := h.size.1
  have g := DynLIS.CubeBlock.K3.one_le_lg n
  have rle : S * (k / S) ≤ k := Nat.mul_div_le k S
  have tn := h.turns (r := 0) hk
  have s0 : Sorted ((partAt a b xm xp S P₀ es 0).list (runEv P₀ (es.take k))) := (h.holds (χ := χ) 0 k).sorted
  have s1 : Sorted ((partAt a b xm xp S P₀ es 0).list (runEv P₀ (es.take (k + 1)))) := (h.holds (χ := χ) 0 (k + 1)).sorted
  have bx := h.box _ (List.getElem_mem hk)
  obtain ⟨p1, p2⟩ := Shelf.put_spec h.slab.2 sh tn s0 s1 ⟨bx.1.le, bx.2.1⟩
  have hu : 4 * (oneW PL PS PB R n Q + 4 * lg n) + 300 * lg n ≤ oneU PL PS PB R n Q := le_rfl
  have hl : lg n ≤ 8 * lg n := by omega
  have qT : (oneSpot n χ a b xm xp S).T = S := rfl
  have lt := Nat.mod_lt k hS
  generalize hv : oneU PL PS PB R n Q = v at hu ⊢
  simp only [oneEventT, yq, ya, qT]
  by_cases hage : k % S + 1 < S
  · obtain ⟨d1, d2⟩ := date_next hage
    have len0 : (oneSet n χ a b xm xp S P₀ es (S * (k / S))).Z₀.length ≤ 2 * (oneSet n χ a b xm xp S P₀ es (S * (k / S))).q.T ^ 2 := (h.length_le (by omega)).trans h.room.2
    obtain ⟨φ', h1, h2⟩ := nest_edit H hO (h.setup (χ := χ) (by omega)) len0 hx lt tn (h.holds (χ := χ) 0 (k + 1))
    have h2 := h2.trans (Nat.add_le_add_left (oneW_le (PL := PL) (PS := PS) (PB := PB) (R := R) (nestEditU PL PS R) (by omega) _ _) _)
    change (nestEdit K O (oneSpot n χ a b xm xp S) y.x es[k].c es[k].ins).cost + φ' ≤ φ₁ + oneW PL PS PB R n Q * S at h2
    simp only [if_pos hage, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    refine ⟨φ' + (k % S + 1) * (v * S), ⟨⟨rfl, d2.symm⟩, ⟨j + 1, ?_, p1⟩, φ', ?_, by rw [d2]⟩, ?_⟩
    · unfold places at j1 ⊢; rw [d2]; split_ifs at j1 ⊢ <;> omega
    · rw [d1, d2]; exact h1
    · have pr := leaf_event_price (u := oneW PL PS PB R n Q) (v := v) hS g hl (by omega)
      have e1 : (k % S + 1) * (v * S) = k % S * (v * S) + v * S := by ring
      have e2 : 2 * v * S = 2 * (v * S) := by ring
      omega
  · have a1 : k % S + 1 = S := by omega
    obtain ⟨d1, d2⟩ := date_new a1
    have len := h.length_le (r := 0) (k := k + 1) (by omega)
    have len2 := len.trans h.room.2
    obtain ⟨q1, q2⟩ := Shelf.list_spec h.slab.1 p1 s1 (slot_in χ h (k + 1))
    have A := h.setup (χ := χ) (r := k + 1) (by omega)
    have i1 := (nest_new H hO A).1
    have i2 := (nest_sharp H hB hO A).trans (oneW_le (PL := PL) (PS := PS) (PB := PB) (R := R) (nestS PL PS PB R) (by omega) _ _)
    obtain ⟨f1, f2⟩ := Shelf.fill_spec (n := n) (x₀ := a) (x₁ := b) h.slab.1 h.slab.2 s1 (slot_in χ h (k + 1))
    have jN : j + 1 ≤ 3 * S ^ 2 := by
      have sq : S ≤ S ^ 2 := Nat.le_self_pow (by norm_num) _
      unfold places at j1
      rcases hf with rfl | hf
      · rw [if_pos rfl] at j1; omega
      · split_ifs at j1 <;> omega
    simp only [if_neg hage, val_bind, val_pure, cost_bind, cost_tick, cost_pure, q1, Nat.add_zero]
    change (nestNew K O (oneSpot n χ a b xm xp S) ((partAt a b xm xp S P₀ es 0).list (runEv P₀ (es.take (k + 1))))).cost ≤ oneW PL PS PB R n Q * (((partAt a b xm xp S P₀ es 0).list (runEv P₀ (es.take (k + 1)))).length + 1) at i2
    generalize hZ : (partAt a b xm xp S P₀ es 0).list (runEv P₀ (es.take (k + 1))) = Z at *
    refine ⟨0, ⟨⟨rfl, d2.symm⟩, ?_, 0, ?_, by rw [d2, Nat.zero_mul]⟩, ?_⟩
    · rw [hZ]
      cases fresh
      · refine ⟨j + 1, ?_, p1⟩
        unfold places at j1 ⊢; simp only [Bool.false_eq_true, if_false] at j1 ⊢; omega
      · exact ⟨Z.length, by unfold places; omega, f1⟩
    · rw [d1, d2, hZ]
      have : oneSet n χ a b xm xp S P₀ es (k + 1) = ⟨oneSpot n χ a b xm xp S, Z, noInk (oneSpot n χ a b xm xp S), 0⟩ := by rw [← hZ]; rfl
      have i1' : NestAt K V inv PL R (oneSet n χ a b xm xp S P₀ es (k + 1)) (nestNew K O (oneSpot n χ a b xm xp S) (oneSet n χ a b xm xp S P₀ es (k + 1)).Z₀).val (oneSet n χ a b xm xp S P₀ es (k + 1)).Z₀ 0 0 := i1
      rw [this] at i1' ⊢; exact i1'
    · have pr := leaf_again_price (u := oneW PL PS PB R n Q + 4 * lg n) (v := v) (N := j + 1) (m' := Z.length) hS g hl hu jN len2
      have fc : (if fresh = true then Shelf.fill (oneSpot n χ a b xm xp S).x₀ (oneSpot n χ a b xm xp S).x₁ Z else pure (y.pts.put es[k].c es[k].ins).val).cost ≤ 4 * lg n * (Z.length + 1) := by
        split_ifs
        · exact f2.trans (Nat.mul_le_mul_right _ (by omega))
        · exact Nat.zero_le _
      have e1 : v * S ^ 2 = k % S * (v * S) + v * S := calc
        v * S ^ 2 = S * (v * S) := by ring
        _ = (k % S + 1) * (v * S) := by rw [a1]
        _ = _ := by ring
      have e2 : 2 * v * S = 2 * (v * S) := by ring
      have e3 : (oneW PL PS PB R n Q + 4 * lg n) * (Z.length + S) = oneW PL PS PB R n Q * (Z.length + S) + 4 * lg n * (Z.length + S) := by ring
      have e4 : oneW PL PS PB R n Q * (Z.length + 1) ≤ oneW PL PS PB R n Q * (Z.length + S) := Nat.mul_le_mul_left _ (by omega)
      have e5 : 4 * lg n * (Z.length + 1) ≤ 4 * lg n * (Z.length + S) := Nat.mul_le_mul_left _ (by omega)
      omega

/-- **A query**: right for every pair `x ≤ z` of the range, `Õ(√(M/S))` steps. -/
theorem one_ask (h : OneGiven a b xm xp S M n P₀ es) (H : Imported K V PL PS) (hO : LayerPick O inv R) (hk : k ≤ es.length) {v : ℕ} (hy : OneAt V inv K PL R χ n a b xm xp S P₀ es fresh v k y φ)
    (good : (partAt a b xm xp S P₀ es (S * (k / S))).Good χ (runEv P₀ (es.take k))) {x z : ℤ} (h1 : xm ≤ x) (h2 : x ≤ z) (h3 : z ≤ xp) : let q := leafAskQ K O y x z
    q.val = tr (runEv P₀ (es.take k)) a b x z ∧ q.cost ≤ 20 * oneU PL PS PB R n Q * Nat.sqrt (M / S) := by
  obtain ⟨⟨yq, ya⟩, -, φ₁, hx, rfl⟩ := hy
  have hS := h.size.1
  have rle : S * (k / S) ≤ k := Nat.mul_div_le k S
  have r1 : 1 ≤ Nat.sqrt (M / S) := Nat.le_sqrt.2 ((Nat.one_le_div_iff hS).2 h.room.1)
  obtain ⟨g1, g2⟩ := nest_ask H hO (h.setup (χ := χ) (by omega)) hx (h.cert (χ := χ) (by omega) good) (i := x) (j := z) h1 h2 h3 (μ := 29 * (Nat.sqrt (M / S) + 1)) fun t ht =>
    leaf_reach hS (le_trans ht (Nat.mul_le_mul_left _ (h.length_le (by omega))))
  have g2 := g2.trans (oneW_le (PL := PL) (PS := PS) (PB := PB) (R := R) (nestAskU PL PS R) (by omega) _ _)
  simp only [leafAskQ, val_bind, cost_bind, cost_tick, yq]
  refine ⟨g1.trans (Piece.strip_list (pc := partAt a b xm xp S P₀ es 0) (h.ones k) h1 h3), ?_⟩
  refine (Nat.add_le_add_left g2 1).trans ?_
  have g := DynLIS.CubeBlock.K3.one_le_lg n
  generalize Nat.sqrt (M / S) = r at r1 ⊢
  calc 1 + oneW PL PS PB R n Q * (1 + 29 * (r + 1)) ≤ 1 + oneW PL PS PB R n Q * (59 * r) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1
    _ ≤ lg n * r + oneW PL PS PB R n Q * (59 * r) := Nat.add_le_add_right (Nat.mul_pos g r1) _
    _ = (59 * oneW PL PS PB R n Q + lg n) * r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold oneU; omega)

end RangeLIS.PaperText.Below.Trade
