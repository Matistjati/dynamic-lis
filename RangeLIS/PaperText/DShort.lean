import RangeLIS.PaperText.DPieces

/-!
# (F1): short windows (Section "The matrix of a strip", last paragraph)

"The points of a short window form one strip between the lowest and the highest staircase of the rectangle
`[0,M]×[α,β]`."  As in the text we write `α = 0`, `β = Y`.  `T(x,z) = ch((0,x),(M,z))`.
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y : ℕ} {P : Finset Pair} {c : Pair}

namespace Legs

/-- The lowest staircase: west along the south side, then north along the west side. -/
def lowest (M Y : ℕ) : Staircase M Y where
  at_ s := if s ≤ M then ((M : ℤ) - s, 0) else (0, (s : ℤ) - M)
  start := by simp
  stop := by
    split_ifs with h
    · exact Prod.ext (by push_cast; omega) (by simp only; omega)
    · exact Prod.ext rfl (by push_cast; omega)
  step s _ := by
    by_cases h : s < M
    · left
      rw [ite_eq_left (show s + 1 ≤ M by omega), ite_eq_left h.le]
      exact Prod.ext (by push_cast; ring) rfl
    · right
      rw [ite_eq_right (show ¬ s + 1 ≤ M by omega)]
      split_ifs
      · exact Prod.ext (by simp only; omega) (by push_cast; omega)
      · exact Prod.ext rfl (by push_cast; ring)

/-- The highest staircase: north along the east side, then west along the north side. -/
def highest (M Y : ℕ) : Staircase M Y where
  at_ t := if t ≤ Y then ((M : ℤ), (t : ℤ)) else ((M : ℤ) + Y - t, (Y : ℤ))
  start := by simp
  stop := by
    split_ifs with h
    · exact Prod.ext (by simp only; omega) (by push_cast; omega)
    · exact Prod.ext (by push_cast; omega) rfl
  step s _ := by
    by_cases h : s < Y
    · right
      rw [ite_eq_left (show s + 1 ≤ Y by omega), ite_eq_left h.le]
      exact Prod.ext rfl (by push_cast; ring)
    · left
      rw [ite_eq_right (show ¬ s + 1 ≤ Y by omega)]
      split_ifs
      · exact Prod.ext (by push_cast; omega) (by simp only; omega)
      · exact Prod.ext (by push_cast; ring) rfl

theorem lowest_start (M Y x : ℕ) : lowest M Y (M + x) = ((0 : ℤ), (x : ℤ)) := by
  change (if M + x ≤ M then _ else _) = _
  split_ifs with h
  · exact Prod.ext (by push_cast; omega) (by simp only; omega)
  · exact Prod.ext rfl (by push_cast; omega)

theorem highest_end {M Y z : ℕ} (hz : z ≤ Y) : highest M Y z = ((M : ℤ), (z : ℤ)) := ite_eq_left hz

/-- They are the lowest and the highest one: every point is past the first and under the second. -/
theorem short_strip (hP : PointSet M Y P) : IsStrip (lowest M Y) (highest M Y) P ∧
    ∀ G : Staircase M Y, StLe (lowest M Y) G ∧ StLe G (highest M Y) := by
  refine ⟨⟨hP, fun c hc hu => ?_, fun c hc => ?_⟩, fun G => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨t, _, h⟩ := hu
    have h1 := (hP.pos c hc).1; have h2 := (hP.key c hc).1
    have h3 := h.1; have h4 := h.2
    change c.1 ≤ (if t ≤ M then _ else _ : Pair).1 at h3
    change c.2 ≤ (if t ≤ M then _ else _ : Pair).2 at h4
    split_ifs at h3 h4 <;> simp only at h3 h4 <;> omega
  · exact ⟨Y, by omega, by rw [highest_end le_rfl]; exact ⟨(hP.pos c hc).2, (hP.key c hc).2⟩⟩
  · have hv := G.vert hs; have hd := G.diag hs
    obtain ⟨a1, a2, a3, a4⟩ := hv
    change (if s ≤ M then _ else _ : Pair) ≤ _
    split_ifs
    · exact ⟨by simp only; omega, a3⟩
    · exact ⟨a1, by simp only; omega⟩
  · have hv := G.vert hs; have hd := G.diag hs
    obtain ⟨a1, a2, a3, a4⟩ := hv
    change _ ≤ (if s ≤ Y then _ else _ : Pair)
    split_ifs
    · exact ⟨a2, by simp only; omega⟩
    · exact ⟨by simp only; omega, a4⟩

/-- The score of a window: `T(x,z) = ch((0,x),(M,z))`. -/
def TT (M : ℕ) (P : Finset Pair) (x z : ℕ) : ℤ := ch P ((0 : ℤ), (x : ℤ)) ((M : ℤ), (z : ℤ))

/-- "The starts `(0,x)` are vertices of the lowest staircase, and the ends `(M,z)` are vertices of the highest." -/
theorem TT_eq (P : Finset Pair) {x z : ℕ} (hz : z ≤ Y) : TT M P x z = KM P (lowest M Y) (highest M Y) (M + x) z := by
  unfold TT KM; rw [lowest_start, highest_end hz]

end Legs

/-- "Its length is at most `800S` at the build and `801S` later", because at most `S` local events follow. -/
theorem short_length {P₀ : Finset Pair} {S : ℕ} (h : len P₀ ≤ 800 * S) (hage : (P \ P₀).card ≤ S) : len P ≤ 801 * S := by
  have h1 : P ⊆ P₀ ∪ P \ P₀ := by intro x hx; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have := (len_mono h1).trans (len_union_le _ _)
  omega

/-- **(F1)**, the part about what the change returns, from Lemma "Strip" with `Λ = 801S`.  The point `c` appears or
disappears (`P` is the set without `c`), `π↑`, `π↓` are the kernels of the two states.
1. "a list of `O(S)` pairs of neighbouring starts `x-1,x` that contains all those for which `T(x,z)-T(x-1,z)` changes at
   some `z`": the `x` with `π↑(M+x) ≠ π↓(M+x)`; at most `1602S+2`.
2. "for all `z`, the interval of all `x` with `T↑(x,z) > T↓(x,z)`": it is `[r₀(z),r₁(z)]`, restricted to the starts
   `M+x`; "as a function of `z` with `O(S)` pieces": see `strip_pieces_count`, at most `3204S+4`. -/
theorem F1_change (hP : PointSet M Y (insert c P)) {S : ℕ} (hS : len (insert c P) ≤ 801 * S) {πu πd : ℕ → ℕ}
    (hu : IsKernel (insert c P) (lowest M Y) (highest M Y) πu) (hd : IsKernel P (lowest M Y) (highest M Y) πd)
    {r₀ r₁ : ℕ → ℕ} (hr : IsRows (lowest M Y) (highest M Y) P c r₀ r₁) :
    (∀ x z : ℕ, 1 ≤ x → x ≤ Y → z ≤ Y →
      TT M (insert c P) x z - TT M (insert c P) (x - 1) z ≠ TT M P x z - TT M P (x - 1) z →
        πu (M + x) ≠ πd (M + x)) ∧
    ((Finset.Icc 1 Y).filter fun x => πu (M + x) ≠ πd (M + x)).card ≤ 1602 * S + 2 ∧
    ∀ x z : ℕ, x ≤ Y → z ≤ Y → (TT M P x z < TT M (insert c P) x z ↔ r₀ z ≤ M + x ∧ M + x ≤ r₁ z) := by
  have hst := (short_strip hP).1
  refine ⟨fun x z h1 h2 hz hne e => hne ?_, ?_, fun x z hx hz => ?_⟩
  · have := strip_diff hu hd (ξ := M + x) (t := z) (by omega) (by omega) (by omega)
    rw [e, sub_self, show M + x - 1 = M + (x - 1) by omega] at this
    rw [TT_eq _ hz, TT_eq _ hz, TT_eq _ hz, TT_eq _ hz]
    omega
  · have h := lem_strip_count ((short_strip hP).2 (highest M Y)).1 hst (801 * S) hS πu πd hu hd
    refine le_trans ?_ (h.trans (by omega))
    refine Finset.card_le_card_of_injOn (fun x => M + x) (fun x hx => ?_) (fun a _ b _ e => by simpa using e)
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Icc] at hx ⊢
    exact ⟨by omega, hx.2⟩
  · have := hr z (by omega) (M + x) (by omega)
    rw [← this, TT_eq (Y := Y) _ hz, TT_eq (Y := Y) _ hz]
    rcases ch_insert P c (lowest M Y (M + x)) (highest M Y z) with e | ⟨e, _⟩ <;> unfold KM <;> rw [e] <;> omega

end RangeLIS.PaperText
