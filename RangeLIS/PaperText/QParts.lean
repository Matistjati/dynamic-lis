import RangeLIS.PaperText.QCases

/-!
# The assembly: from the three kinds of outer terms to the theorem

* **`KindGood O k`**: for every number of operations `n^a` and every error `n^(-c)` there are `K`, `e` with which the terms `O` have the contract `TermGood` of the kind `k`.  This is the form in which the leaf (`TLeafText.lean`), the low (`ULowText.lean`) and the high rectangles (`VHighText.lean`) are handed over.
* `parts_of`: three such programs make one `Parts a c` for each `a`, `c`, with the largest constant.
* **`trade_kinds`**: so the whole program `textQ srv leaf low high` has the theorem for every given `S`, for every power of `n`, and in the words of `thm:below` for `S = ⌈n^(4/9)⌉`.
-/

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Frame (TermOps EpochOps unit)

/-- **One kind of outer terms is done.** -/
def KindGood (O : TermOps) (k : Kind) : Prop := ∀ a c : ℕ, ∃ Inv, ∃ K e : ℕ, TermGood (a := a) (c := c) O Inv k K e

/-- A larger constant and a larger power are allowed. -/
theorem term_up {a c : ℕ} {O : TermOps} {Inv : Run a c → ℕ → ℕ → Entry → O.State → ℕ → Prop} {k : Kind} {K K' e e' : ℕ} (h : TermGood O Inv k K e) (hK : K ≤ K') (he : e ≤ e') : TermGood O Inv k K' e' := by
  have um : ∀ n m, unit K e n * m ≤ unit K' e' n * m := fun n m =>
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hK (Nat.pow_le_pow_right (by have := Account.two_le_lg n; omega) he))
  exact {
    build := fun C s en h1 h2 h3 => (h.build C s en h1 h2 h3).imp id (·.trans (um _ _))
    keep := h.keep
    edit := fun C s t en x φ h1 h2 h3 h4 h5 => by
      obtain ⟨φ', a1, a2⟩ := h.edit C s t en x φ h1 h2 h3 h4 h5
      exact ⟨φ', a1, a2.trans (Nat.add_le_add_left (um _ _) _)⟩
    ask := fun C s t en x φ h1 h2 h3 i j h4 => (h.ask C s t en x φ h1 h2 h3 i j h4).imp id (·.trans (um _ _)) }

theorem parts_of {leaf low high : TermOps} (h1 : KindGood leaf .leaf) (h2 : KindGood low .low) (h3 : KindGood high .high) (a c : ℕ) : ∃ P : Parts a c, P.leaf = leaf ∧ P.low = low ∧ P.high = high := by
  obtain ⟨I1, K1, e1, g1⟩ := h1 a c
  obtain ⟨I2, K2, e2, g2⟩ := h2 a c
  obtain ⟨I3, K3, e3, g3⟩ := h3 a c
  exact ⟨⟨leaf, low, high, I1, I2, I3, K1 + K2 + K3, e1 + e2 + e3, term_up g1 (by omega) (by omega), term_up g2 (by omega) (by omega), term_up g3 (by omega) (by omega)⟩, rfl, rfl, rfl⟩

/-- **The theorem from the three kinds.** -/
theorem trade_kinds {srv : Index (List Bool) → Service (List Bool)} {St : EpochOps → StoredQ} (hS : FileQ srv St) {leaf low high : TermOps} (h1 : KindGood leaf .leaf) (h2 : KindGood low .low) (h3 : KindGood high .high)
    {B : ℝ} (hB : 1 ≤ B) : let P := textQ srv leaf low high; let W := St (epochQ leaf low high)
    TradeText P W B ∧ TradePowers P W B ∧ BelowGiven P W (fun n => ⌈(n : ℝ) ^ (4 / 9 : ℝ)⌉₊) B := by
  obtain ⟨t1, t2⟩ := thm_trade hS leaf low high (parts_of h1 h2 h3) B hB
  exact ⟨t1, t2, below_text t2 hB⟩

end RangeLIS.PaperText.Below.Trade
