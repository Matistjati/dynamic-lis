import RangeLIS.PaperText.ETermsD
import RangeLIS.BelowHalf.PartBuild

/-!
# `E*.lean`, part 25: `lem:terms` (d) (a section of an earlier version of the text), first half: the rectangles of a node in the counted program are those of the text

The program is `RangeLIS.BelowHalf.partS` with `B = 256` and `S = V`. Its bins are the runs of equal `binNo`. The coordinates are the same.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

open RangeLIS.BelowHalf

variable {P : Finset Pt} {X : List Pt} {a b α β : ℤ} {p V : ℕ}

/-- the interval of a value, given by the number of the bin of the library -/
theorem cls_binNo (hV : 1 ≤ V) {f k v : ℕ} (h : Cls V f k v) : ∃ e j, (f = j * (2 ^ e * V) ∧ k = 2 ^ e * V ∧ j < 512 ∧ (e = 0 ∨ 256 ≤ j)) ∧ binNo 256 V v = 256 * e + j := by
  cases h with
  | low j _ a1 a2 a3 =>
    refine ⟨0, j, ⟨by simp, by simp, by omega, Or.inl rfl⟩, ?_⟩
    have wd : Wd 256 V v 0 V := ⟨by simp, by have := Nat.mul_le_mul_right V (show j + 1 ≤ 2 * 256 by omega); omega, Or.inl rfl⟩
    rw [wd.eq (by norm_num) hV, Nat.div_eq_of_lt_le a2 a3]
  | high e j _ a1 a2 a3 =>
    refine ⟨e, 256 + j, ⟨rfl, rfl, by omega, Or.inr (by omega)⟩, ?_⟩
    have wd : Wd 256 V v e (2 ^ e * V) := ⟨Nat.mul_comm _ _, by have := Nat.mul_le_mul_right (2 ^ e * V) (show 256 + j + 1 ≤ 2 * 256 by omega); omega,
      Or.inr ((Nat.mul_le_mul_right _ (by omega)).trans a2)⟩
    rw [wd.eq (by norm_num) hV, Nat.div_eq_of_lt_le a2 a3]

/-- equal numbers: the same interval of values -/
theorem binNo_iff (hV : 1 ≤ V) {f k v w : ℕ} (h : Cls V f k v) : binNo 256 V w = binNo 256 V v ↔ Cls V f k w := by
  obtain ⟨f', k', h'⟩ := Cls.exists_of hV w
  obtain ⟨e, j, ⟨e1, e2, e3, e4⟩, e5⟩ := cls_binNo hV h
  obtain ⟨e', j', ⟨d1, d2, d3, d4⟩, d5⟩ := cls_binNo hV h'
  constructor
  · intro q
    have : e = e' ∧ j = j' := by omega
    rw [this.1, this.2] at e1
    rw [this.1] at e2
    rw [e1, e2, ← d1, ← d2]; exact h'
  · intro q
    obtain ⟨g1, g2⟩ := h'.unique q
    have pos : 0 < 2 ^ e * V := Nat.mul_pos (by positivity) hV
    have k2 : 2 ^ e' * V = 2 ^ e * V := by rw [← d2, ← e2, g2]
    have : e' = e := Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right hV k2)
    subst this
    have : j' = j := Nat.eq_of_mul_eq_mul_right pos (by rw [← d1, ← e1, g1])
    subst this
    omega

/-- a run has all places with its number -/
theorem runs_max {key : ℤ → ℕ} {B : ℕ} {hi st : ℤ} {bs : List Bin} (h : Runs key B hi st bs) : ∀ x ∈ bs, ∀ j, st ≤ j → j ≤ hi → (key j = key x.lo ↔ x.lo ≤ j ∧ j ≤ x.hi) := by
  induction h with
  | last h k =>
    intro x hx j h1 h2
    rw [List.mem_singleton.1 hx]
    exact ⟨fun _ => ⟨h1, h2⟩, fun _ => k j h1 h2⟩
  | @cons st e bs h k lt r ih =>
    intro x hx j h1 h2
    have later : ∀ j, e + 1 ≤ j → j ≤ hi → key st < key j := fun j j1 j2 => by
      obtain ⟨y, hy, y1, y2⟩ := r.cover j j1 j2
      obtain ⟨-, m2, -, m4⟩ := r.mem y hy
      rw [m2 j y1 y2]; omega
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨fun q => ⟨h1, ?_⟩, fun q => k j h1 q.2⟩
      by_contra n
      have := later j (by dsimp only at n; omega) h2
      dsimp only at q; omega
    · rcases lt_or_ge e j with c | c
      · exact ih x hx j (by omega) h2
      · have m := (r.mem x hx).1
        have := later x.lo m.1 (m.2.1.trans m.2.2)
        have := k j h1 c
        exact ⟨fun q => by omega, fun q => by omega⟩

/-- the pairs of a term of the library -/
def hasSet (t : BelowHalf.Term) : Set (ℤ × ℤ) := {q | t.Has q.1 q.2}

theorem strip_tr (hX : WaveLIS.Sorted X) (hm : ∀ c, c ∈ X ↔ c ∈ P) (hP : OnePer P) (a b x z : ℤ) : (strip X a b x z).toNat = tr P a b x z := by
  rw [strip, ← ch_eq_score hX hm hP]; exact Int.toNat_natCast _

/-- the kinds -/
def kindOf : Kind → TKind
  | .leaf => .leaf
  | .low => .low
  | .high => .high

/-- **The rectangles of the program at a node are rectangles of the text.** -/
theorem cross_terms (hX : WaveLIS.Sorted X) (hm : ∀ c, c ∈ X ↔ c ∈ P) (hP : OnePer P) (inside : ∀ z ∈ X, a < z.1 ∧ z.1 ≤ b) (hV : 1 ≤ V) (hα : α < β) (big : p < (pts P a b α β).card) :
    ∀ t ∈ (crossS 256 V α (mid α β) β (band X α (mid α β)) (band X (mid α β) β)).val, Term P a b p V α β (kindOf t.kind) (hasSet t) := by
  have mb := mid_bounds hα
  obtain ⟨rA, rJ⟩ := sides (B := 256) (S := V) (by norm_num) hV hX inside mb.1 mb.2
  rw [crossS_val]
  set μ := mid α β
  set A := (binsS 256 V (1 - μ) (-α) ((band X α μ).map (turnP 0 0))).val
  set J := (binsS 256 V μ β (band X μ β)).val
  have kd : ∀ i, keyDown 256 V X a b μ i = binNo 256 V (tr P a b i μ) := fun i => by rw [keyDown, strip_tr hX hm hP]
  have ku : ∀ j, keyUp 256 V X a b μ j = binNo 256 V (tr P a b μ j) := fun j => by rw [keyUp, strip_tr hX hm hP]
  have lowk : ∀ v, binNo 256 V v < 256 ↔ v < 256 * V := binNo_low (by norm_num) hV
  have self : tr P a b μ μ = 0 := by
    have := tr_le_card P a b μ μ
    rw [pts_empty le_rfl] at this; omega
  have ones : tr P a b (μ - 1) μ < 256 * V := by
    refine (tr_le_card P a b _ _).trans_lt (lt_of_le_of_lt (b := 1) (Finset.card_le_one.2 fun c hc d hd => ?_) (by omega))
    obtain ⟨c1, -, c2⟩ := Finset.mem_filter.1 hc
    obtain ⟨d1, -, d2⟩ := Finset.mem_filter.1 hd
    exact hP c c1 d d1 (Or.inr (by omega))
  have low1 : keyDown 256 V X a b μ (-(1 - μ)) < 256 := by rw [kd, lowk, show -(1 - μ) = μ - 1 by ring]; exact ones
  have low2 : keyUp 256 V X a b μ μ < 256 := by rw [ku, lowk, self]; omega
  obtain ⟨u1, u2, u3, u4⟩ := rA.lastLow (1 - μ) low1
  obtain ⟨w1, w2, w3, w4⟩ := rJ.lastLow μ low2
  set u := (lastLow (1 - μ) A).val
  set w := (lastLow μ J).val
  intro t ht
  rcases mem_gridS.1 ht with ⟨s', hs', e, he, hl, rfl⟩ | ht
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
    obtain ⟨m1, -, m3, -⟩ := rA.mem s hs
    obtain ⟨n1, -, n3, -⟩ := rJ.mem e he
    obtain ⟨f₁, k₁, c1⟩ := Cls.exists_of hV (tr P a b (-s.lo) μ)
    obtain ⟨f₂, k₂, c2⟩ := Cls.exists_of hV (tr P a b μ e.lo)
    have eq : hasSet (BelowHalf.rect ⟨-s.hi, -s.lo, s.low⟩ e) = rect P a b V α β ((f₁, k₁), (f₂, k₂)) := by
      ext ⟨x, z⟩
      have mx := fun h1 h2 => runs_max rA s hs (-x) h1 h2
      have mz := fun h1 h2 => runs_max rJ e he z h1 h2
      simp only [neg_neg, kd, ku] at mx mz
      constructor
      · rintro ⟨x1, x2, z1, z2, -⟩
        simp only [BelowHalf.rect] at x1 x2 z1 z2
        exact ⟨⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega, by dsimp only; omega⟩, (binNo_iff hV c1).1 ((mx (by omega) (by omega)).2 ⟨by omega, by omega⟩),
          (binNo_iff hV c2).1 ((mz (by omega) (by omega)).2 ⟨z1, z2⟩)⟩
      · rintro ⟨⟨⟨x1, x2⟩, z1, z2⟩, d1, d2⟩
        dsimp only at x1 x2 z1 z2 d1 d2
        have g1 := (mx (by omega) (by omega)).1 ((binNo_iff hV c1).2 d1)
        have g2 := (mz (by omega) (by omega)).1 ((binNo_iff hV c2).2 d2)
        exact ⟨by simp only [BelowHalf.rect]; omega, by simp only [BelowHalf.rect]; omega, g2.1, g2.2, by dsimp only; omega⟩
    rw [eq]
    refine .high α β _ (-s.lo, e.lo) big ⟨⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega, by dsimp only; omega⟩, c1, c2⟩ fun q => hl ?_
    dsimp only
    rw [m3, n3, decide_eq_true_eq, decide_eq_true_eq, kd, ku, lowk, lowk]
    exact q.2
  · rw [List.mem_singleton.1 ht]
    have eq : hasSet ⟨.low, -u, μ - 1, μ, w⟩ = lowRect P a b V α β := by
      ext ⟨x, z⟩
      constructor
      · rintro ⟨x1, x2, z1, z2, -⟩
        dsimp only at x1 x2 z1 z2
        have g1 := u3 (-x) (by omega) (by omega)
        have g2 := w3 z z1 z2
        rw [neg_neg, kd, lowk] at g1
        rw [ku, lowk] at g2
        exact ⟨⟨⟨by dsimp only; omega, by dsimp only; omega⟩, z1, by dsimp only; omega⟩, g1, g2⟩
      · rintro ⟨⟨⟨x1, x2⟩, z1, z2⟩, d1, d2⟩
        dsimp only at x1 x2 z1 z2 d1 d2
        obtain ⟨s, hs, s1, s2⟩ := rA.cover (-x) (by omega) (by omega)
        obtain ⟨e, he, e1, e2⟩ := rJ.cover z z1 z2
        have g1 := u4 s hs (by
          obtain ⟨-, m2, m3, -⟩ := rA.mem s hs
          rw [m3, ← m2 (-x) s1 s2, neg_neg, kd, decide_eq_true_eq, lowk]; exact d1)
        have g2 := w4 e he (by
          obtain ⟨-, m2, m3, -⟩ := rJ.mem e he
          rw [m3, ← m2 z e1 e2, ku, decide_eq_true_eq, lowk]; exact d2)
        exact ⟨by dsimp only; omega, by dsimp only; omega, z1, by dsimp only; omega, by dsimp only; omega⟩
    rw [eq]
    exact .low α β big ⟨(μ - 1, μ), ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, le_rfl, mb.2⟩, ones, by dsimp only; rw [self]; omega⟩

end E
end RangeLIS.PaperText
