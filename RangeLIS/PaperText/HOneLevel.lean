import RangeLIS.PaperText.HOneSteps
import RangeLIS.PaperText.PGood
import RangeLIS.PaperText.FPieceTime

/-!
# `lem:one-level` (a section of an earlier version of the text), with explicit programs

* **`lem_one_level`**: the lemma as the text has it, for any slab, any range of heights, any `M` with `S ≤ M ≤ 2S²` and any number of events.
* **`lem_one_level_leaf`**: the same for `leafEventQ`, the program of the leaves in the whole algorithm, for at most `S²` events.  It keeps its search tree when it builds the rest again (`HOneRun.lean`).  An epoch has `E ≤ S²` events.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Piece (Keep Imported)
open DynLIS.CubeOuter (Price lg)

variable {σs σl τ : Type} {a b xm xp : ℤ} {S M n Q : ℕ} {P₀ : Finset Pt} {es : List Ev} {χ : Fin Q → ℕ} {K : BelowHalf.Piece.Inner σs σl} {O : PickOps σl τ} {V : Keep σs σl} {inv : RowInvQ σl τ}
  {PL PS PB R : Price} {k φ : ℕ} {fresh : Bool} {y : LeafQ σs σl τ}

/-- **The first `k` events** take `Õ(kS)` steps together, and afterwards the state is right. -/
theorem one_days (h : OneGiven a b xm xp S M n P₀ es) (H : Imported K V PL PS) (hB : SharpShort K PB) (hO : LayerPick O inv R) (hf : fresh = true ∨ es.length ≤ S ^ 2)
    (hy : OneAt V inv K PL R χ n a b xm xp S P₀ es fresh (oneU PL PS PB R n Q) 0 y 0) : ∀ k ≤ es.length, let q := oneDays K O fresh y es k
    ∃ φ, OneAt V inv K PL R χ n a b xm xp S P₀ es fresh (oneU PL PS PB R n Q) k q.val φ ∧ q.cost + φ ≤ 2 * oneU PL PS PB R n Q * (k * S)
  | 0, _ => ⟨0, hy, Nat.zero_le _⟩
  | k + 1, hk => by
    obtain ⟨φ, i1, i2⟩ := one_days h H hB hO hf hy k (by omega)
    obtain ⟨φ', j1, j2⟩ := one_event h H hB hO (k := k) (by omega) (hf.imp id fun g => by omega) i1
    have e : es[k]? = some es[k] := List.getElem?_eq_getElem (by omega)
    simp only [oneDays, val_bind, cost_bind, e]
    refine ⟨φ', j1, ?_⟩
    have e2 : 2 * oneU PL PS PB R n Q * ((k + 1) * S) = 2 * oneU PL PS PB R n Q * (k * S) + 2 * oneU PL PS PB R n Q * S := by ring
    omega

/-- One unit is `Õ(1)`, for all `n` and all numbers `Q` of sampled layers. -/
theorem oneU_soft (PL PS PB R : Price) : ∃ c e : ℕ, ∀ n Q, 20 * oneU PL PS PB R n Q ≤ soft c e n 0 Q := by
  obtain ⟨P, hP⟩ := nestS_price PL PS PB R
  refine ⟨240 * P.c + 6320, P.e + 1, fun n Q => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hP n
  have g := DynLIS.CubeBlock.K3.one_le_lg n
  have hw : oneW PL PS PB R n Q ≤ 3 * P.c * lg n ^ P.e * (Q + 1) ^ 2 := by
    unfold oneW
    refine Nat.mul_le_mul_right _ ?_
    have : P.unit n 0 = P.c * lg n ^ P.e := by unfold Price.unit; ring
    rw [this] at h1 h2 h3
    calc _ ≤ 3 * (P.c * lg n ^ P.e) := by omega
      _ = _ := by ring
  have q1 : 1 ≤ (Q + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have p1 : 1 ≤ lg n ^ P.e := Nat.one_le_pow _ _ g
  unfold oneU soft
  calc 20 * (4 * (oneW PL PS PB R n Q + 4 * lg n) + 300 * lg n) ≤ 80 * (3 * P.c * lg n ^ P.e * (Q + 1) ^ 2) + 6320 * lg n := by omega
    _ ≤ 80 * (3 * P.c * (lg n ^ P.e * lg n) * (Q + 1) ^ 2) + 6320 * (lg n ^ P.e * lg n * (Q + 1) ^ 2) := by
        gcongr
        · exact Nat.le_mul_of_pos_right _ g
        · calc lg n = 1 * lg n * 1 := by ring
            _ ≤ _ := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- **What `lem:one-level` says** about the program that starts with `leafStartQ`, has the events `days` and the queries `leafAskQ`, all with the structures `K` of `lem:general` and the selector `O` of `lem:pick`.  `may S N`: a condition on the number `N` of events; it is `True` in the lemma.
"Let a slab and a range of heights be given, and let `M ≥ S` be a number with `M ≤ 2S²`. Suppose that at all dates there are at most `M` points in the slab with heights in the range" (`OneGiven`),
"and that all high rectangles of the partitions that we make are good at all dates while they are in use": a partition is made at the beginning and after every `S` events, and the one that is in use at the date `k` was made at the date `S⌊k/S⌋`.  (The text counts the date at which a partition is replaced as a date of the old one, too; this is not needed.)
"Then there is a structure that finds `T(x,z)` for any heights `x ≤ z` of the range in `Õ(√(M/S))` time. If there are `m` points at the beginning, it is built in `Õ(m+1)` time. An event takes `Õ(S)` time on average": for every `k` the first `k` events take at most `u·kS` steps together.
`P k`: the points after `k` events; `u = Õ(1)`, a constant times a power of `lg n` times `(Q+1)²`, for `Q` sampled layers; `n` bounds the coordinates and `S`. -/
def OneLevel (K : BelowHalf.Piece.Inner σs σl) (O : PickOps σl τ) (days : LeafQ σs σl τ → List Ev → ℕ → Steps (LeafQ σs σl τ)) (may : ℕ → ℕ → Prop) (c e : ℕ) : Prop := ∀ (Q : ℕ) (χ : Fin Q → ℕ) (a b xm xp : ℤ) (S M n : ℕ) (P₀ : Finset Pt) (es : List Ev),
    OneGiven a b xm xp S M n P₀ es → may S es.length →
    (∀ k ≤ es.length, (⟨a, b, xm, xp, runEv P₀ (es.take (S * (k / S))), S⟩ : Piece).Good χ (runEv P₀ (es.take k))) →
    let P : ℕ → Finset Pt := fun k => runEv P₀ (es.take k); let u := soft c e n 0 Q; let m := (btw P₀ (a, xm) (b, xp)).card
    let r := leafStartQ K O (oneSpot n χ a b xm xp S) (pl (btw P₀ (a, xm) (b, xp)))
    r.cost ≤ u * (m + 1) ∧ ∀ k ≤ es.length, let y := days r.val es k
      y.cost ≤ u * (k * S) ∧ ∀ x z : ℤ, xm ≤ x → x ≤ z → z ≤ xp → let q := leafAskQ K O y.val x z
        q.val = tr (P k) a b x z ∧ q.cost ≤ u * Nat.sqrt (M / S)

theorem one_level_both : ∃ c e : ℕ, ∀ fresh, OneLevel innerT pickT (oneDays innerT pickT fresh) (fun S N => fresh = true ∨ N ≤ S ^ 2) c e := by
  obtain ⟨V, H⟩ := innerT_is.2.2
  obtain ⟨inv, hO⟩ := pickT_good.2 _
  obtain ⟨PB, hB⟩ := innerT_sharp
  obtain ⟨c, e, hu⟩ := oneU_soft innerT_is.1 innerT_is.2.1 PB pickT_good.1
  refine ⟨c, e, fun fresh => ?_⟩
  intro Q χ a b xm xp S M n P₀ es h hf good P u m r
  have hu := hu n Q
  obtain ⟨s1, s2⟩ := one_start (χ := χ) (fresh := fresh) h H hB hO (oneU innerT_is.1 innerT_is.2.1 PB pickT_good.1 n Q)
  have len : ((partAt a b xm xp S P₀ es 0).list P₀).length = m := pl_length _
  refine ⟨?_, fun k hk => ?_⟩
  · refine (s2.trans (le_of_eq (by rw [len]))).trans (Nat.mul_le_mul_right _ (by omega))
  · obtain ⟨φ, d1, d2⟩ := one_days h H hB hO hf s1 k hk
    refine ⟨(Nat.le_add_right _ _).trans (d2.trans (Nat.mul_le_mul_right _ (by omega))), fun x z h1 h2 h3 => ?_⟩
    exact (one_ask h H hO hk d1 (good k hk) h1 h2 h3).imp id (·.trans (Nat.mul_le_mul_right _ hu))

/-- **`lem:one-level`**, for any number of events.  Difference to the text: the search tree by slots keeps an empty place for a point that has disappeared, and is made again with the rest after every `S` events. -/
theorem lem_one_level : ∃ c e : ℕ, OneLevel innerT pickT (oneDays innerT pickT true) (fun _ _ => True) c e := by
  obtain ⟨c, e, h⟩ := one_level_both
  exact ⟨c, e, fun Q χ a b xm xp S M n P₀ es g _ => h true Q χ a b xm xp S M n P₀ es g (.inl rfl)⟩

/-! ### The program of the leaves -/

/-- The first `k` events, with the program of the leaves in the whole algorithm. -/
def leafDays (K : BelowHalf.Piece.Inner σs σl) (O : PickOps σl τ) (y : LeafQ σs σl τ) (es : List Ev) : ℕ → Steps (LeafQ σs σl τ)
  | 0 => return y
  | k + 1 => do
    let y ← leafDays K O y es k
    match es[k]? with
    | none => return y
    | some e => leafEventQ K O y e.c e.ins

theorem leafDays_eq (y : LeafQ σs σl τ) (es : List Ev) : ∀ k, (oneDays K O false y es k).val = (leafDays K O y es k).val ∧ (oneDays K O false y es k).cost = (leafDays K O y es k).cost
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := leafDays_eq y es k
    simp only [oneDays, leafDays, val_bind, cost_bind, h1, h2]
    cases es[k]? with
    | none => exact ⟨rfl, rfl⟩
    | some e => exact ⟨(oneEvent_leaf K O _ e.c e.ins).1, congrArg _ (oneEvent_leaf K O _ e.c e.ins).2⟩

/-- **`lem:one-level` for the program of the leaves in the whole algorithm**, for at most `S²` events in the slab. -/
theorem lem_one_level_leaf : ∃ c e : ℕ, OneLevel innerT pickT (leafDays innerT pickT) (fun S N => N ≤ S ^ 2) c e := by
  obtain ⟨c, e, h⟩ := one_level_both
  refine ⟨c, e, fun Q χ a b xm xp S M n P₀ es g f good => ?_⟩
  obtain ⟨h1, h2⟩ := h false Q χ a b xm xp S M n P₀ es g (.inr f) good
  refine ⟨h1, fun k hk => ?_⟩
  obtain ⟨g1, g2⟩ := leafDays_eq (K := innerT) (O := pickT) (leafStartQ innerT pickT (oneSpot n χ a b xm xp S) (pl (btw P₀ (a, xm) (b, xp)))).val es k
  have := h2 k hk
  dsimp only at this ⊢
  rwa [g1, g2] at this

end RangeLIS.PaperText.Below.Trade
