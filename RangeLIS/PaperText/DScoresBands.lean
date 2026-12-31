import RangeLIS.PaperText.DScoresTag

/-!
# (F1) for the program, 3: from the list of the changed starts to the bands

"The change … also returns, for all `z ∈ [k*,β]`, the interval of all `x ∈ [α,k*)` with `T↑(x,z) > T↓(x,z)`, as a function of `z` with `O(S)`
pieces."  The program of the library sorts the changed starts of Lemma "Strip" by their new and by their old column and sweeps over the columns
(`shortEventS`); between two changed columns it returns one piece `Band`.  `mergeS` cuts the pieces down to the starts `[α,k*)` and to the
columns `[k*,β]`, drops the empty ones, and joins neighbours with the same starts.  So the result has exactly the bands of the text: maximal
intervals of columns with the same starts (`merged_band`).  One step for each piece.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps DynLIS DynLIS.CubeOuter DynLIS.CubeBlock

/-- A piece `(s₀,s₁,a,b)`: in the columns `s₀ … s₁` the starts `a … b` gain. -/
abbrev Piece : Type := ℕ × ℕ × ℕ × ℕ

def Piece.In (e : Piece) (z x : ℕ) : Prop := (e.1 ≤ z ∧ z ≤ e.2.1) ∧ e.2.2.1 ≤ x ∧ x ≤ e.2.2.2

/-- A piece of the library, cut down to the starts `[α,k)` and the columns `[k,β]`. -/
def clipB (W : ℕ × ℕ) (k : ℕ) (b : Band) : Option Piece :=
  let s0 := max b.c0 k
  let s1 := match b.c1 with | none => (W.2 : ℤ) | some c => min c W.2
  let a := match b.r0 with | none => (W.1 : ℤ) | some c => max c W.1
  let r := min b.r1 (k - 1)
  if s0 ≤ s1 ∧ a ≤ r then some (s0.toNat, s1.toNat, a.toNat, r.toNat) else none

/-- One more piece before the others: joined with the next one if the columns are neighbours and the starts are the same. -/
def joinB : Option Piece → List Piece → List Piece
  | none, l => l
  | some e, [] => [e]
  | some e, f :: l => if e.2.1 + 1 = f.1 ∧ e.2.2.1 = f.2.2.1 ∧ e.2.2.2 = f.2.2.2 then (e.1, f.2.1, e.2.2.1, e.2.2.2) :: l else e :: f :: l

/-- The bands from the pieces. -/
def mergeS (W : ℕ × ℕ) (k : ℕ) : List Band → Steps (List Piece)
  | [] => do tick; return []
  | b :: bs => do
    tick
    let r ← mergeS W k bs
    return joinB (clipB W k b) r

variable {W : ℕ × ℕ} {k : ℕ}

theorem clipB_some {b : Band} {e : Piece} (h : clipB W k b = some e) : (k ≤ e.1 ∧ e.1 ≤ e.2.1 ∧ e.2.1 ≤ W.2) ∧ (W.1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ e.2.2.2 ∧ e.2.2.2 < k) ∧
    b.c0 ≤ e.1 ∧ ∀ c ∈ b.c1, (e.2.1 : ℤ) ≤ c := by
  obtain ⟨c0, c1, r0, r1⟩ := b
  simp only [clipB] at h
  split_ifs at h with h1
  simp only [Option.some.injEq] at h
  subst h
  rcases c1 with _ | c1 <;> rcases r0 with _ | r0 <;> simp <;> dsimp only at h1 <;> omega

theorem clipB_in (b : Band) {z x : ℕ} (h1 : k ≤ z) (h2 : z ≤ W.2) (h3 : W.1 ≤ x) (h4 : x < k) :
    (∃ e, clipB W k b = some e ∧ e.In z x) ↔ b.Col z ∧ b.Row x := by
  obtain ⟨c0, c1, r0, r1⟩ := b
  simp only [clipB, Piece.In, Band.Col, Band.Row]
  split_ifs with h
  · simp only [Option.some.injEq, exists_eq_left']
    rcases c1 with _ | c1 <;> rcases r0 with _ | r0 <;> simp <;> dsimp only at h <;> omega
  · simp only [reduceCtorEq, false_and, exists_false, false_iff]
    rcases c1 with _ | c1 <;> rcases r0 with _ | r0 <;> simp <;> dsimp only at h <;> omega

/-- What the merged list is: pieces in order, no two neighbours with the same starts, together the relation `R`. -/
structure Merged (W : ℕ × ℕ) (k : ℕ) (R : ℕ → ℕ → Prop) (L : List Piece) : Prop where
  cov : ∀ z x, k ≤ z → z ≤ W.2 → W.1 ≤ x → x < k → (R z x ↔ ∃ e ∈ L, e.In z x)
  box : ∀ e ∈ L, (k ≤ e.1 ∧ e.1 ≤ e.2.1 ∧ e.2.1 ≤ W.2) ∧ W.1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ e.2.2.2 ∧ e.2.2.2 < k
  sep : L.Pairwise fun e f => e.2.1 < f.1 ∧ (e.2.1 + 1 = f.1 → ¬ (e.2.2.1 = f.2.2.1 ∧ e.2.2.2 = f.2.2.2))

theorem mergeS_spec : ∀ bs : List Band, bs.Pairwise (fun b b' => ∃ c ∈ b.c1, c < b'.c0) →
    Merged W k (fun z x => ∃ b ∈ bs, b.Col z ∧ b.Row x) (mergeS W k bs).val ∧ (∀ e ∈ (mergeS W k bs).val, ∃ b ∈ bs, b.c0 ≤ e.1) ∧
      (mergeS W k bs).val.length ≤ bs.length ∧ (mergeS W k bs).cost = bs.length + 1 := by
  intro bs
  induction bs with
  | nil => intro _; exact ⟨⟨by simp [mergeS], by simp [mergeS], by simp [mergeS]⟩, by simp [mergeS], by simp [mergeS], rfl⟩
  | cons b bs ih =>
    intro hp
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 hp
    obtain ⟨⟨cov, box, sep⟩, low, len, cost⟩ := ih p2
    simp only [mergeS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, cost, List.length_cons]
    generalize (mergeS W k bs).val = L at *
    have cov' : ∀ z x, k ≤ z → z ≤ W.2 → W.1 ≤ x → x < k →
        ((∃ b' ∈ b :: bs, b'.Col z ∧ b'.Row x) ↔ (∃ e, clipB W k b = some e ∧ e.In z x) ∨ ∃ e ∈ L, e.In z x) := fun z x h1 h2 h3 h4 => by
      rw [clipB_in b h1 h2 h3 h4, ← cov z x h1 h2 h3 h4]; simp
    have low' : ∀ e ∈ L, ∃ b' ∈ b :: bs, b'.c0 ≤ e.1 := fun e he => by obtain ⟨b', h1, h2⟩ := low e he; exact ⟨b', List.mem_cons_of_mem _ h1, h2⟩
    rcases hc : clipB W k b with _ | e
    · rw [hc] at cov'
      exact ⟨⟨fun z x h1 h2 h3 h4 => by rw [cov' z x h1 h2 h3 h4]; simp [joinB], box, sep⟩, low', by simp only [joinB]; omega, by omega⟩
    rw [hc] at cov'
    obtain ⟨c1, c2, c3, c4⟩ := clipB_some hc
    have before : ∀ f ∈ L, e.2.1 < f.1 := fun f hf => by
      obtain ⟨b', h1, h2⟩ := low f hf
      obtain ⟨c, h3, h4⟩ := p1 b' h1
      have := c4 c h3; omega
    rcases L with _ | ⟨f, L⟩
    · exact ⟨⟨fun z x h1 h2 h3 h4 => by rw [cov' z x h1 h2 h3 h4]; simp [joinB], by simpa [joinB] using ⟨c1, c2⟩, by simp [joinB]⟩,
        by simpa [joinB] using Or.inl c3, by simp [joinB], by omega⟩
    have bf := box f List.mem_cons_self
    have ef := before f List.mem_cons_self
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 sep
    simp only [joinB]
    split_ifs with h
    · obtain ⟨j1, j2, j3⟩ := h
      refine ⟨⟨fun z x h1 h2 h3 h4 => ?_, ?_, ?_⟩, ?_, by simp only [List.length_cons] at len ⊢; omega, by omega⟩
      · rw [cov' z x h1 h2 h3 h4]
        simp only [Option.some.injEq, exists_eq_left', List.mem_cons, exists_eq_or_imp, ← or_assoc]
        refine or_congr_left ?_
        unfold Piece.In; dsimp only; omega
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · dsimp only; omega
        · exact box g (List.mem_cons_of_mem _ hg)
      · refine List.pairwise_cons.2 ⟨fun g hg => ?_, s2⟩
        have := s1 g hg; dsimp only
        exact ⟨this.1, fun q => by rw [j2, j3]; exact this.2 q⟩
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨b, List.mem_cons_self, c3⟩
        · exact low' g (List.mem_cons_of_mem _ hg)
    · refine ⟨⟨fun z x h1 h2 h3 h4 => ?_, ?_, ?_⟩, ?_, by simp only [List.length_cons] at len ⊢; omega, by omega⟩
      · rw [cov' z x h1 h2 h3 h4]; simp
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨c1, c2⟩
        · exact box g hg
      · refine List.pairwise_cons.2 ⟨fun g hg => ⟨before g hg, fun q => ?_⟩, sep⟩
        rcases List.mem_cons.1 hg with rfl | hg
        · exact fun h' => h ⟨q, h'⟩
        · have := (s1 g hg).1; omega
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨b, List.mem_cons_self, c3⟩
        · exact low' g hg

theorem before_or_after {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) : R a b ∨ R b a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
  have h := List.pairwise_iff_getElem.1 h
  rcases lt_trichotomy i j with q | q | q
  · exact Or.inl (h i j hi hj q)
  · subst q; exact absurd rfl ne
  · exact Or.inr (h j i hj hi q)

/-- **Every band of the text is a piece of the merged list.** `G z` is the set of the starts that gain in the column `z`. -/
theorem merged_band {G : ℕ → Finset ℕ} {R : ℕ → ℕ → Prop} {L : List Piece} (h : Merged W k R L)
    (hG : ∀ z, k ≤ z → z ≤ W.2 → ∀ x, x ∈ G z ↔ (W.1 ≤ x ∧ x < k) ∧ R z x) {s0 s1 : ℕ} (le : s0 ≤ s1) (lo : k ≤ s0) (hi : s1 ≤ W.2) (ne : (G s0).Nonempty)
    (same : ∀ s, s0 ≤ s → s ≤ s1 → G s = G s0) (left : s0 = k ∨ G (s0 - 1) ≠ G s0) (right : s1 = W.2 ∨ G (s1 + 1) ≠ G s0) :
    ∃ e ∈ L, e.1 = s0 ∧ e.2.1 = s1 ∧ e.2.2.1 = sInf (G s0 : Set ℕ) := by
  have uniq : ∀ e ∈ L, ∀ f ∈ L, ∀ z, e.1 ≤ z → z ≤ e.2.1 → f.1 ≤ z → z ≤ f.2.1 → e = f := fun e he f hf z a1 a2 a3 a4 => by
    by_contra q
    rcases before_or_after h.sep he hf q with w | w <;> have := w.1 <;> omega
  -- the starts of a column of a piece
  have at' : ∀ e ∈ L, ∀ z, e.1 ≤ z → z ≤ e.2.1 → G z = Icc e.2.2.1 e.2.2.2 := fun e he z a1 a2 => by
    have b := h.box e he
    ext x
    rw [hG z (by omega) (by omega) x, mem_Icc]
    constructor
    · rintro ⟨⟨b1, b2⟩, b3⟩
      obtain ⟨f, hf, i1, i2⟩ := (h.cov z x (by omega) (by omega) b1 b2).1 b3
      rwa [← uniq e he f hf z a1 a2 i1.1 i1.2] at i2
    · intro i2
      have b1 : W.1 ≤ x ∧ x < k := by omega
      exact ⟨b1, (h.cov z x (by omega) (by omega) b1.1 b1.2).2 ⟨e, he, ⟨a1, a2⟩, i2⟩⟩
  have get : ∀ z, k ≤ z → z ≤ W.2 → (G z).Nonempty → ∃ e ∈ L, e.1 ≤ z ∧ z ≤ e.2.1 := fun z a1 a2 ⟨x, hx⟩ => by
    obtain ⟨b1, b2⟩ := (hG z a1 a2 x).1 hx
    obtain ⟨e, he, i, _⟩ := (h.cov z x a1 a2 b1.1 b1.2).1 b2
    exact ⟨e, he, i⟩
  obtain ⟨e, he, i1, i2⟩ := get s0 lo (by omega) ne
  have b := h.box e he
  have g0 := at' e he s0 i1 i2
  have e0 : e.1 = s0 := by
    rcases left with l | l
    · omega
    · by_contra q
      exact l ((at' e he (s0-1) (by omega) (by omega)).trans g0.symm)
  have e1 : e.2.1 = s1 := by
    rcases lt_trichotomy e.2.1 s1 with q | q | q
    · exfalso
      have g1 := same (e.2.1+1) (by omega) (by omega)
      obtain ⟨f, hf, j1, j2⟩ := get (e.2.1+1) (by omega) (by omega) (by rw [g1]; exact ne)
      have g2 := at' f hf _ j1 j2
      have bf := h.box f hf
      rw [g1, g0] at g2
      have m1 : f.2.2.1 ∈ Icc e.2.2.1 e.2.2.2 := by rw [g2]; exact mem_Icc.2 ⟨le_rfl, bf.2.2.1⟩
      have m2 : f.2.2.2 ∈ Icc e.2.2.1 e.2.2.2 := by rw [g2]; exact mem_Icc.2 ⟨bf.2.2.1, le_rfl⟩
      have m3 : e.2.2.1 ∈ Icc f.2.2.1 f.2.2.2 := by rw [← g2]; exact mem_Icc.2 ⟨le_rfl, b.2.2.1⟩
      have m4 : e.2.2.2 ∈ Icc f.2.2.1 f.2.2.2 := by rw [← g2]; exact mem_Icc.2 ⟨b.2.2.1, le_rfl⟩
      rw [mem_Icc] at m1 m2 m3 m4
      have ne' : e ≠ f := fun q' => by rw [← q'] at j2; omega
      rcases before_or_after h.sep he hf ne' with w | w
      · exact w.2 (by omega) ⟨by omega, by omega⟩
      · have := w.1; omega
    · exact q
    · exfalso
      rcases right with r | r
      · omega
      · exact r ((at' e he (s1+1) (by omega) (by omega)).trans g0.symm)
  refine ⟨e, he, e0, e1, ?_⟩
  rw [g0, coe_Icc]
  exact (csInf_Icc b.2.2.1).symm

end RangeLIS.PaperText.Cube
