import RangeLIS.PaperText.FApply

/-!
# Lemma "Small piece" (a section of an earlier version of the text, `lem:piece`)

A *version* of an input is the function `ω` on the heights from `l` on, together with the points `P` of the state to which
it belongs.  All operations are functions of `(P, ω)`; so every old version can be used again.  No theorem has a
condition on `ω`: "The conditions of the lemma on `ω_i` are needed only at the birth", for the selectors.

What is not here: the live maxima, patches and selectors with which the operations are carried out in `Õ(1)` time
(Lemmas "Live maximum", "Shared selector").  The step counts are `RangeLIS.BelowHalf.Piece.pieceGood`.
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {Q : ℕ} {χ : Fin Q → ℕ} {pc : Piece} {P : Finset Pt} {l z : ℤ} {ω : ℤ → ℤ}

namespace Piece

/-- The value one higher, in `WithBot`. -/
theorem out_up {R : Finset ℤ} {w w' : ℤ → ℤ} (h : Up R w w') (hne : maxW R w' ≠ maxW R w) :
    maxW R w' = maxW R w + ((1 : ℤ) : WithBot ℤ) := (gain_unit h).resolve_left hne

theorem add_neg_one {A B : WithBot ℤ} (h : A = B + ((1 : ℤ) : WithBot ℤ)) : B = A + ((-1 : ℤ) : WithBot ℤ) := by
  cases B with
  | bot => rw [h]; rfl
  | coe b => rw [h, ← WithBot.coe_add, ← WithBot.coe_add]; congr 1; ring

/-- "In both cases this is an interval": an input change by `±1` gives an interval of changed ends. -/
theorem input_interval (h : pc.Valid) (hP : OneEach P) {y₁ y₂ τ z₁ z₂ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (h1 : out P pc.a pc.b l (bump ω y₁ y₂ τ) z₁ ≠ out P pc.a pc.b l ω z₁)
    (h2 : out P pc.a pc.b l (bump ω y₁ y₂ τ) z₂ ≠ out P pc.a pc.b l ω z₂) (c1 : z₁ ≤ z) (c2 : z ≤ z₂)
    (hz : z₂ ≤ pc.xp) : out P pc.a pc.b l (bump ω y₁ y₂ τ) z ≠ out P pc.a pc.b l ω z := by
  obtain ⟨ωl, ωh, -, e2, hb⟩ := bump_up (ω := ω) (y₁ := y₁) (y₂ := y₂) hτ
  have key := gain_between (Icc l pc.xp) (fun z s => ωl s + tr P pc.a pc.b s z)
    (fun z s => ωh s + tr P pc.a pc.b s z) c1 c2
    (fun z r _ => by
      by_cases hr : y₁ ≤ r ∧ r ≤ y₂
      · right; have := (hb r).1 hr; simp only; omega
      · left; have := (hb r).2 hr; simp only; omega)
    (fun s _ s' _ c c' hs hc hc' => by
      have := tr_cross (a := pc.a) (b := pc.b) hP.slotInj h.slab hs.le hc hc'
      omega)
    (fun s _ s' _ c c' _ _ g1 g2 hs hc t _ y t1 t2 _ y1 y2 => by
      have k1 : y₁ ≤ s ∧ s ≤ y₂ := by
        by_contra hn; have := (hb s).2 hn; omega
      have k2 : y₁ ≤ s' ∧ s' ≤ y₂ := by
        by_contra hn; have := (hb s').2 hn; omega
      have := (hb t).1 ⟨k1.1.trans t1, t2.trans k2.2⟩
      omega)
  rw [Icc_filter hz, Icc_filter (c2.trans hz), Icc_filter (c1.trans (c2.trans hz))] at key
  rcases e2 with ⟨-, a, b⟩ | ⟨-, a, b⟩
  · rw [a, b] at key; exact key h1 h2
  · rw [a, b] at key; exact (key h1.symm h2.symm).symm

end Piece

open Piece

/-- **Lemma "Small piece" (e).**  "A value `g_i(z)` and its least and greatest best row are found", in any state in which
all high rectangles of the piece are good.  `read`, `readLeast` and `readGreatest` are the rules of the paragraph
"Reading".  Difference: none; for the time see `lem_piece_time`. -/
theorem lem_piece_e (h : pc.Valid) (hP : OneEach P) (hg : pc.Good χ P) (hl : pc.xm ≤ l) (hz : l ≤ z)
    (hz' : z ≤ pc.xp) : pc.read χ P l ω z = out P pc.a pc.b l ω z ∧
      (∃ s, IsLeast {s | Best P pc.a pc.b l ω z s} s ∧ pc.readLeast χ P l ω z = s) ∧
      ∃ s, IsGreatest {s | Best P pc.a pc.b l ω z s} s ∧ pc.readGreatest χ P l ω z = s := by
  obtain ⟨s, hs⟩ := exists_least (P := P) (pc := pc) (ω := ω) hz
  obtain ⟨t, ht⟩ := exists_greatest (P := P) (pc := pc) (ω := ω) hz
  exact ⟨read_eq h hP hg hl hz', ⟨s, hs, readLeast_eq h hP hg hl hz' hs⟩, t, ht, readGreatest_eq h hP hg hl hz' ht⟩

/-- **Lemma "Small piece" (d).**  "An input `ω_i` is changed by `±1` on an interval of heights … The operations … return
the interval on which `g_i` changes": the set `inputJ` that is found from the least and greatest best rows of the
higher version is right, it is an interval, and the change on it is `τ`.  Difference: none; for the time see `lem_piece_time`. -/
theorem lem_piece_d (h : pc.Valid) (hP : OneEach P) (hg : pc.Good χ P) (hl : pc.xm ≤ l) (ω : ℤ → ℤ) (y₁ y₂ : ℤ)
    {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) :
    (∀ z, l ≤ z → z ≤ pc.xp → out P pc.a pc.b l (bump ω y₁ y₂ τ) z =
      if z ∈ pc.inputJ χ P l ω y₁ y₂ τ then out P pc.a pc.b l ω z + ((τ : ℤ) : WithBot ℤ)
      else out P pc.a pc.b l ω z) ∧
    (∀ z ∈ pc.inputJ χ P l ω y₁ y₂ τ, l ≤ z ∧ z ≤ pc.xp) ∧
    ∀ z₁ ∈ pc.inputJ χ P l ω y₁ y₂ τ, ∀ z₂ ∈ pc.inputJ χ P l ω y₁ y₂ τ, ∀ z, z₁ ≤ z → z ≤ z₂ →
      z ∈ pc.inputJ χ P l ω y₁ y₂ τ := by
  have key := fun z => inputJ_eq (z := z) (ω := ω) (y₁ := y₁) (y₂ := y₂) h hP hg hl hτ
  refine ⟨fun z z1 z2 => ?_, fun z hz => ⟨((key z).1 hz).1, ((key z).1 hz).2.1⟩, fun z₁ h1 z₂ h2 z c1 c2 => ?_⟩
  · split_ifs with hz
    · have hne := ((key z).1 hz).2.2
      obtain ⟨ωl, ωh, -, e2, hb⟩ := bump_up (ω := ω) (y₁ := y₁) (y₂ := y₂) hτ
      have up : Up (Icc l z) (fun s => ωl s + tr P pc.a pc.b s z) (fun s => ωh s + tr P pc.a pc.b s z) := by
        intro r _
        by_cases hr : y₁ ≤ r ∧ r ≤ y₂
        · right; have := (hb r).1 hr; simp only; omega
        · left; have := (hb r).2 hr; simp only; omega
      rcases e2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact out_up up hne
      · exact add_neg_one (out_up up hne.symm)
    · by_contra hne; exact hz ((key z).2 ⟨z1, z2, hne⟩)
  · have k1 := (key z₁).1 h1
    have k2 := (key z₂).1 h2
    exact (key z).2 ⟨k1.1.trans c1, c2.trans k2.2.1, input_interval h hP hτ k1.2.2 k2.2.2 c1 c2 k2.2.1⟩

/-- **Lemma "Small piece" (c).**  "A ticket is applied to one input … The operations … return the interval on which `g_i`
changes": for a possible event `e` at the state `P`, the set `applyJ` (the union of `J_η ∩ E_η` over the changed terms,
`J_η` from the vote of the layers, `E_η` from the procedure `Ties`) is right, it is an interval, and the change on it is
`+1` if the point appears and `-1` if it disappears.  "all high rectangles are good" is used before and after the event.
Difference: none; for the time see `lem_piece_time`. -/
theorem lem_piece_c (h : pc.Valid) (hP : OneEach P) {e : Ev} (he : e.Ok P) (hg : pc.Good χ P)
    (hg' : pc.Good χ (e.app P)) (hl : pc.xm ≤ l) (ω : ℤ → ℤ) :
    (∀ z, l ≤ z → z ≤ pc.xp → out (e.app P) pc.a pc.b l ω z =
      if z ∈ pc.applyJ χ (e.lo P) (e.hi P) e.c l ω then out P pc.a pc.b l ω z + ((e.sgn : ℤ) : WithBot ℤ)
      else out P pc.a pc.b l ω z) ∧
    (∀ z ∈ pc.applyJ χ (e.lo P) (e.hi P) e.c l ω, l ≤ z ∧ z ≤ pc.xp) ∧
    ∀ z₁ ∈ pc.applyJ χ (e.lo P) (e.hi P) e.c l ω, ∀ z₂ ∈ pc.applyJ χ (e.lo P) (e.hi P) e.c l ω,
      ∀ z, z₁ ≤ z → z ≤ z₂ → z ∈ pc.applyJ χ (e.lo P) (e.hi P) e.c l ω := by
  have hH := Ev.one_hi hP he
  have hL := Ev.one_lo (e := e) hP
  have gs : pc.Good χ (e.lo P) ∧ pc.Good χ (e.hi P) := by
    rcases Ev.states he with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · rw [← h1, ← h2]; exact ⟨hg, hg'⟩
    · rw [← h1, ← h2]; exact ⟨hg', hg⟩
  have key := fun z => applyJ_eq (z := z) (l := l) (ω := ω) h e P hL hH gs.1 gs.2 hl
  refine ⟨fun z z1 z2 => ?_, fun z hz => ⟨((key z).1 hz).1, ((key z).1 hz).2.1⟩, fun z₁ h1 z₂ h2 z c1 c2 => ?_⟩
  · have up := up_event e P pc.a pc.b z (Icc l z) ω
    split_ifs with hz
    · have hne := ((key z).1 hz).2.2
      have k := out_up up hne
      rcases Ev.states he with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
      · rw [show e.sgn = 1 by simp [Ev.sgn, i], h2,
          show out P pc.a pc.b l ω z = out (e.lo P) pc.a pc.b l ω z by rw [← h1]]; exact k
      · rw [show e.sgn = -1 by simp [Ev.sgn, i], h2,
          show out P pc.a pc.b l ω z = out (e.hi P) pc.a pc.b l ω z by rw [← h1]]; exact add_neg_one k
    · have k : out (e.hi P) pc.a pc.b l ω z = out (e.lo P) pc.a pc.b l ω z := by
        by_contra hne; exact hz ((key z).2 ⟨z1, z2, hne⟩)
      rcases Ev.states he with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
      · rw [h2, k, ← h1]
      · rw [h2, ← k, ← h1]
  · have k1 := (key z₁).1 h1
    have k2 := (key z₂).1 h2
    exact (key z).2 ⟨k1.1.trans c1, c2.trans k2.2.1, event_interval h e P hH k1.2.2 k2.2.2 c1 c2 k2.2.1⟩

/-- **Lemma "Small piece" (f).**  "A value `T(x,z)` is found": "we look for the term of the pair and read the short
transfer, or the best offer of all pivots of all layers".  Difference: none; for the time see `lem_piece_time`. -/
theorem lem_piece_f (h : pc.Valid) (hP : OneEach P) (hg : pc.Good χ P) {x : ℤ} (hx : pc.xm ≤ x) (hxz : x ≤ z)
    (hz : z ≤ pc.xp) : ∃! η, (η ∈ pc.terms ∧ η.Mem pc.P₀ pc.a pc.b pc.S x z) ∧ (η.isHigh →
      IsGreatest {o : ℕ | ∃ q, ∃ p ∈ pc.lay χ η q, x ≤ p.2 ∧ p.2 ≤ z ∧ o = ch P (pc.a, x) p + ch P p (pc.b, z)}
        (tr P pc.a pc.b x z)) := by
  obtain ⟨η, h1, h2⟩ := terms_unique (P₀ := pc.P₀) (a := pc.a) (b := pc.b) (Pm := pc.S) h.size hx hxz hz
  exact ⟨η, ⟨h1, fun hh => raw_eq hP hg h1.1 h1.2 hh⟩, fun η' h' => h2 η' h'.1⟩

/-! ### Which terms an input change concerns ("A change of the input") -/

/-- "For a term whose used starts are all in `[y₁,y₂]` or all outside, no difference `ω_i(s) - ω_i(s_∘)` changes". -/
theorem diff_same {A : Finset ℤ} {y₁ y₂ τ : ℤ} (h : (∀ s ∈ A, y₁ ≤ s ∧ s ≤ y₂) ∨ ∀ s ∈ A, ¬ (y₁ ≤ s ∧ s ≤ y₂))
    {s t : ℤ} (hs : s ∈ A) (ht : t ∈ A) : bump ω y₁ y₂ τ s - bump ω y₁ y₂ τ t = ω s - ω t := by
  unfold bump
  rcases h with h | h
  · rw [ite_eq_left (h s hs), ite_eq_left (h t ht)]; ring
  · rw [ite_eq_right (h s hs), ite_eq_right (h t ht)]

/-- "All other terms have `y₁` or `y₂+1` among their starts" (`A` is an interval). -/
theorem touched {A : Finset ℤ} (conv : ∀ x ∈ A, ∀ z ∈ A, ∀ y, x ≤ y → y ≤ z → y ∈ A) {y₁ y₂ : ℤ}
    (h : ¬ ((∀ s ∈ A, y₁ ≤ s ∧ s ≤ y₂) ∨ ∀ s ∈ A, ¬ (y₁ ≤ s ∧ s ≤ y₂))) : y₁ ∈ A ∨ y₂ + 1 ∈ A := by
  rw [not_or] at h
  push Not at h
  obtain ⟨⟨s, hs, h1⟩, t, ht, h2, h3⟩ := h
  by_cases c : y₁ ≤ s
  · exact .inr (conv t ht s hs _ (by omega) (by have := h1 c; omega))
  · exact .inl (conv s hs t ht _ (by omega) h2)

/-- "In such a term the weights change by `τ` on a part of the rows, if `s_∘ ∉ [y₁,y₂]`.  If `s_∘ ∈ [y₁,y₂]`, they
change by `-τ` on the rows outside `[y₁,y₂]`, which are the rows above `y₂`."  Here `s₀` is the first used start. -/
theorem relative_change {s₀ s y₁ y₂ τ : ℤ} (hs : s₀ ≤ s) :
    bump ω y₁ y₂ τ s - bump ω y₁ y₂ τ s₀ = (ω s - ω s₀) +
      if y₁ ≤ s₀ ∧ s₀ ≤ y₂ then (if y₂ < s then -τ else 0) else (if y₁ ≤ s ∧ s ≤ y₂ then τ else 0) := by
  unfold bump
  split_ifs <;> omega

/-- **Equation (layercost)** and the sentence before it, with explicit constants: `k` is the least number with
`Λ ≤ 800·2^k S`, `r` the number of the pivots of the layer, `m` the points of the span.
"`(r+1)(1+2^k) ≤ (257 m_*/Λ)·(Λ/(128S)) = O(m_*/S) = O(S)`". -/
theorem eq_layercost {S Λ m r k : ℕ} (hS : 1 ≤ S) (hΛ : 256 * S ≤ Λ) (hm : Λ ≤ m) (hm2 : m ≤ 2 * S ^ 2)
    (hr : r * Λ ≤ 256 * m) (hmin : ∀ k' < k, 800 * 2 ^ k' * S < Λ) :
    (1 + 2 ^ k) * (128 * S) ≤ Λ ∧ (r + 1) * Λ ≤ 257 * m ∧ (r + 1) * (1 + 2 ^ k) * (128 * S) ≤ 257 * m ∧
    (r + 1) * (1 + 2 ^ k) ≤ 5 * S := by
  have h1 : (1 + 2 ^ k) * (128 * S) ≤ Λ := by
    cases k with
    | zero => omega
    | succ j =>
      have h := hmin j (by omega)
      have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have h3 : S ≤ 2 ^ j * S := Nat.le_mul_of_pos_left _ h2
      calc (1 + 2 ^ (j + 1)) * (128 * S) = 128 * S + 256 * (2 ^ j * S) := by ring
        _ ≤ 800 * 2 ^ j * S := by nlinarith
        _ ≤ Λ := h.le
  have h2 : (r + 1) * Λ ≤ 257 * m := by nlinarith
  have h3 : (r + 1) * (1 + 2 ^ k) * (128 * S) ≤ 257 * m := by
    calc (r + 1) * (1 + 2 ^ k) * (128 * S) = (r + 1) * ((1 + 2 ^ k) * (128 * S)) := by ring
      _ ≤ (r + 1) * Λ := Nat.mul_le_mul_left _ h1
      _ ≤ 257 * m := h2
  refine ⟨h1, h2, h3, ?_⟩
  by_contra hn
  have h4 : 5 * S + 1 ≤ (r + 1) * (1 + 2 ^ k) := by omega
  have h5 := Nat.mul_le_mul_right (128 * S) h4
  nlinarith

end RangeLIS.PaperText.Below
