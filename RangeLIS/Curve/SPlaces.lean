import RangeLIS.Curve.SMain

/-!
# S4: counting boxes of an ordered list

**Paper:** `lem:flags`, `lem:term-tests`.

`places P`: the number of places of a list with the property `P`; union bounds for it.  `shade_ordered`: the projected boxes are ordered.  `straddle_four`: a listed term is met without containment by at most four boxes.  `nonflat_two`: `k` signed masks are not constant on at most `2k` boxes,
on feasible pairs only.  `lines_few`: at most `8k` boxes fail on the four lines of a cell with `k` events.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Boxed)

variable {f : ℕ → Factor} {n : ℕ} {D : Bool → Mat}

/-- An ordered family of `m` boxes (`Ordered` with places, since a box can occur twice). -/
def Strung {m : ℕ} (B : Fin m → Box) : Prop := ∀ i i', i < i' → (B i).r₂ ≤ (B i').r₁ ∧ (B i).c₂ ≤ (B i').c₁

/-- The number of places with the property `P`. -/
noncomputable def places {m : ℕ} (P : Fin m → Prop) : ℕ := Nat.card {i // P i}

theorem places_eq {m : ℕ} (P : Fin m → Prop) [DecidablePred P] : places P = (Finset.univ.filter P).card := by
  unfold places; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem places_mono {m : ℕ} {P Q : Fin m → Prop} (h : ∀ i, P i → Q i) : places P ≤ places Q := by
  classical
  rw [places_eq, places_eq]
  exact Finset.card_le_card fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact h i hi

theorem places_or {m : ℕ} (P Q : Fin m → Prop) : places (fun i => P i ∨ Q i) ≤ places P + places Q := by
  classical
  rw [places_eq, places_eq, places_eq, Finset.filter_or]
  exact Finset.card_union_le _ _

theorem places_false {m : ℕ} {P : Fin m → Prop} (h : ∀ i, ¬ P i) : places P = 0 := by
  classical
  rw [places_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ => h i

/-- "Each such boundary is straddled by at most one box." -/
theorem places_one {m : ℕ} {P : Fin m → Prop} (h : ∀ i i', i < i' → P i → ¬ P i') : places P ≤ 1 := by
  classical
  rw [places_eq, Finset.card_le_one]
  intro i hi i' hi'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
  rcases lt_trichotomy i i' with g | g | g
  · exact absurd hi' (h _ _ g hi)
  · exact g
  · exact absurd hi (h _ _ g hi')

theorem places_list {m : ℕ} {α : Type} (L : List α) (P : α → Fin m → Prop) {φ : α → ℕ} (h : ∀ z ∈ L, places (P z) ≤ φ z) : places (fun i => ∃ z ∈ L, P z i) ≤ (L.map φ).sum := by
  induction L with
  | nil => rw [places_false (by simp)]; exact Nat.zero_le _
  | cons a L ih =>
    have h1 : places (fun i => ∃ z ∈ a :: L, P z i) ≤ places (fun i => P a i ∨ ∃ z ∈ L, P z i) := places_mono fun i ⟨z, hz, hi⟩ => by
      rcases List.mem_cons.1 hz with rfl | hz
      · exact Or.inl hi
      · exact Or.inr ⟨z, hz, hi⟩
    have := places_or (P a) (fun i => ∃ z ∈ L, P z i)
    have := h a List.mem_cons_self; have := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [List.map_cons, List.sum_cons]
    omega

theorem places_fin {m Q : ℕ} (P : Fin Q → Fin m → Prop) {φ : ℕ} (h : ∀ γ, places (P γ) ≤ φ) : places (fun i => ∃ γ, P γ i) ≤ Q * φ := by
  have h1 := places_list (List.finRange Q) P (φ := fun _ => φ) fun γ _ => h γ
  rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul] at h1
  exact (places_mono fun i ⟨γ, hi⟩ => ⟨γ, List.mem_finRange γ, hi⟩).trans h1

theorem places_date {m : ℕ} (P : Bool → Fin m → Prop) {φ : ℕ} (h : ∀ d, places (P d) ≤ φ) : places (fun i => ∃ d, P d i) ≤ 2 * φ := by
  have h1 := places_or (P false) (P true)
  have := h false; have := h true
  refine (places_mono (Q := fun i => P false i ∨ P true i) fun i ⟨d, hi⟩ => ?_).trans (by omega)
  cases d
  · exact Or.inl hi
  · exact Or.inr hi

/-- `places` and `countP` on a list. -/
theorem places_count {m : ℕ} (P : Fin m → Prop) [DecidablePred P] : places P = (List.finRange m).countP fun i => decide (P i) := by
  rw [places_eq, List.countP_eq_length_filter]
  have : (Finset.univ.filter P) = ((List.finRange m).filter fun i => decide (P i)).toFinset := by ext i; simp
  rw [this, List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]

/-! ### Reasons for a flag -/

/-- "At each date the projected factor boxes are ordered by S1." -/
theorem shade_ordered (hf : ∀ k < n, (f k).Good) {m : ℕ} {b : Fin m → Box} (hb : Strung b) {p q : Fin m → Bool → ℕ → ℤ} (low : ∀ i d, Canon f n d (b i).r₁ (b i).c₁ (p i d)) (high : ∀ i d, Canon f n d (b i).r₂ (b i).c₂ (q i d))
    {k : ℕ} (hk : k < n) (d : Bool) : Strung fun i => shade (p i) (q i) k d := fun i i' hi => by
  have o := canon_ordered hf (hb i i' hi).1 (hb i i' hi).2 (high i d) (low i' d)
  exact ⟨o k hk.le, o (k + 1) hk⟩

/-- "**A fixed listed cell can meet without containment on at most four boxes of an ordered list at a date.**  Such a box straddles a boundary in a coordinate."  Also for a triangle `α ≤ x ≤ j ≤ β`, by its square `z`. -/
theorem straddle_four {F : ℤ → ℤ → Prop} {m : ℕ} {B : Fin m → Box} (hB : Strung B) (z : Box) : places (fun i => ¬ Inside F (B i) z ∧ ¬ Misses F (B i) z) ≤ 4 := by
  have s : ∀ i, (¬ Inside F (B i) z ∧ ¬ Misses F (B i) z) → (((B i).r₁ < z.r₁ ∧ z.r₁ ≤ (B i).r₂) ∨ ((B i).r₁ ≤ z.r₂ ∧ z.r₂ < (B i).r₂)) ∨ (((B i).c₁ < z.c₁ ∧ z.c₁ ≤ (B i).c₂) ∨ ((B i).c₁ ≤ z.c₂ ∧ z.c₂ < (B i).c₂)) := fun i ⟨h1, h2⟩ => by
    simp only [Inside, Misses, not_forall, not_not] at h1 h2
    obtain ⟨x, j, h3, -, h4⟩ := h1
    obtain ⟨x', j', h5, -, h6⟩ := h2
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h3; obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h5; obtain ⟨⟨c1, c2⟩, c3, c4⟩ := h6
    by_cases g1 : x < z.r₁
    · exact Or.inl (Or.inl ⟨by omega, by omega⟩)
    by_cases g2 : z.r₂ < x
    · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    by_cases g3 : j < z.c₁
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    by_cases g4 : z.c₂ < j
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    exact absurd ⟨⟨by omega, by omega⟩, by omega, by omega⟩ h4
  have p1 := places_one (P := fun i => (B i).r₁ < z.r₁ ∧ z.r₁ ≤ (B i).r₂) fun i i' hi h h' => by have := (hB i i' hi).1; omega
  have p2 := places_one (P := fun i => (B i).r₁ ≤ z.r₂ ∧ z.r₂ < (B i).r₂) fun i i' hi h h' => by have := (hB i i' hi).1; omega
  have p3 := places_one (P := fun i => (B i).c₁ < z.c₁ ∧ z.c₁ ≤ (B i).c₂) fun i i' hi h h' => by have := (hB i i' hi).2; omega
  have p4 := places_one (P := fun i => (B i).c₁ ≤ z.c₂ ∧ z.c₂ < (B i).c₂) fun i i' hi h h' => by have := (hB i i' hi).2; omega
  refine (places_mono s).trans ((places_or _ _).trans ((add_le_add (places_or _ _) (places_or _ _)).trans ?_))
  omega

/-- A step by a signed mask, for both signs at once. -/
theorem mask_cases {S : Shape} {M M' : Mat} (h : OneStep S M M') :
    ∃ A, Boxed A ∧ ∃ e : ℤ, ∀ p j, S.Feas p j → (A p j → M' p j = M p j + e) ∧ (¬ A p j → M' p j = M p j) := by
  obtain ⟨A, h | h⟩ := h
  · exact ⟨A, h.box, 1, fun p j f => ⟨h.gain p j, h.same p j f⟩⟩
  · exact ⟨A, h.box, -1, fun p j f => ⟨fun a => by have := h.gain p j a; omega, fun a => (h.same p j f a).symm⟩⟩

/-- **Boxes on which `k` signed masks are not constant**, for the feasible pairs of a partial domain: `Masks.nonflat` without the hypothesis that all entries of the boxes exist. -/
theorem nonflat_two {S : Shape} {k : ℕ} {D : Mat} (h : Masks S k D) {m : ℕ} {B : Fin m → Box} (hB : Strung B) : places (fun i => ¬ FlatOn S.Feas D (B i)) ≤ 2 * k := by
  classical
  induction h with
  | zero h => rw [places_false fun i hi => hi ⟨0, fun x j _ hF => h x j hF⟩]
  | @step k D D' _ hs ih =>
    obtain ⟨A, hA, e, hD⟩ := mask_cases hs
    -- the boxes on which the mask is partial
    have two : places (fun i => (∃ x j, (B i).Has x j ∧ S.Feas x j ∧ A x j) ∧ ∃ x j, (B i).Has x j ∧ S.Feas x j ∧ ¬ A x j) ≤ 2 := by
      rw [places_eq]
      by_contra hc
      obtain ⟨a, b, c, hab, hbc, ha, hb, hc⟩ : ∃ a b c : Fin m, a < b ∧ b < c ∧ (∃ x j, (B a).Has x j ∧ S.Feas x j ∧ A x j) ∧ (∃ x j, (B b).Has x j ∧ S.Feas x j ∧ ¬ A x j) ∧ ∃ x j, (B c).Has x j ∧ S.Feas x j ∧ A x j := by
        have hc := not_le.1 hc
        let o := Finset.orderEmbOfCardLe (Finset.univ.filter fun i => (∃ x j, (B i).Has x j ∧ S.Feas x j ∧ A x j) ∧ ∃ x j, (B i).Has x j ∧ S.Feas x j ∧ ¬ A x j) (Nat.succ_le_of_lt hc)
        have mem : ∀ t, (∃ x j, (B (o t)).Has x j ∧ S.Feas x j ∧ A x j) ∧ ∃ x j, (B (o t)).Has x j ∧ S.Feas x j ∧ ¬ A x j := fun t => by
          have := Finset.orderEmbOfCardLe_mem _ (Nat.succ_le_of_lt hc) t
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
        exact ⟨o 0, o 1, o 2, o.strictMono (by decide), o.strictMono (by decide), (mem 0).1, (mem 1).2, (mem 2).1⟩
      obtain ⟨x, j, h1, -, h2⟩ := ha
      obtain ⟨y, k, h3, -, h4⟩ := hb
      obtain ⟨w, l, h5, -, h6⟩ := hc
      have o1 := hB a b hab; have o2 := hB b c hbc
      exact h4 (hA x w j l y k h2 h6 ((h1.1.2.trans o1.1).trans h3.1.1) ((h3.1.2.trans o2.1).trans h5.1.1) ((h1.2.2.trans o1.2).trans h3.2.1) ((h3.2.2.trans o2.2).trans h5.2.1))
    refine (places_mono (Q := fun i => ¬ FlatOn S.Feas D (B i) ∨ ((∃ x j, (B i).Has x j ∧ S.Feas x j ∧ A x j) ∧ ∃ x j, (B i).Has x j ∧ S.Feas x j ∧ ¬ A x j)) fun i hi => ?_).trans ((places_or _ _).trans (by omega))
    by_contra hc
    push Not at hc
    obtain ⟨⟨c, h1⟩, h2⟩ := hc
    by_cases h3 : ∃ x j, (B i).Has x j ∧ S.Feas x j ∧ A x j
    · exact hi ⟨c + e, fun x j hx hF => by rw [(hD x j hF).1 (h2 h3 x j hx hF), h1 x j hx hF]⟩
    · push Not at h3
      exact hi ⟨c, fun x j hx hF => by rw [(hD x j hF).2 (h3 x j hx hF), h1 x j hx hF]⟩

/-- "At most `k_C` point events on the span of a high cell give at most `2k_C` internal jumps on each endpoint line …  Across an ordered list this accounts for at most `8k_C` failures per side." -/
theorem lines_few {f : Factor} {z : Box} {k : ℕ} (hk : Masks (full z.r₁ z.r₂ z.c₁ z.c₂) k f.gain) {m : ℕ} {B : Fin m → Box} (hB : Strung B) (full' : ∀ i, (B i).r₁ ≤ (B i).r₂ ∧ (B i).c₁ ≤ (B i).c₂)
    (corners : ∀ i, f.F (B i).r₁ (B i).c₁ ∧ f.F (B i).r₂ (B i).c₂) : places (fun i => Inside f.F (B i) z ∧ ¬ Lines f.gain (B i) z) ≤ 8 * k := by
  classical
  -- one line, as a list of flat boxes
  have line : ∀ g : Fin m → Box, Strung g → (∀ i, Inside f.F (B i) z → ∀ x j, (g i).Has x j → (full z.r₁ z.r₂ z.c₁ z.c₂).Feas x j) → places (fun i => Inside f.F (B i) z ∧ ¬ ∃ c, ∀ x j, (g i).Has x j → f.gain x j = c) ≤ 2 * k := fun g hg hin =>
    (places_mono fun i ⟨h1, h2⟩ => fun ⟨c, hc⟩ => h2 ⟨c, fun x j hx => hc x j hx (hin i h1 x j hx)⟩).trans (nonflat_two hk hg)
  have ax : ∀ i, Inside f.F (B i) z → (z.r₁ ≤ (B i).r₁ ∧ (B i).r₂ ≤ z.r₂) ∧ z.c₁ ≤ (B i).c₁ ∧ (B i).c₂ ≤ z.c₂ := fun i h => h.axes ⟨full' i, corners i⟩
  have col : ∀ j, (j = z.c₁ ∨ j = z.c₂) → places (fun i => Inside f.F (B i) z ∧ ¬ ∃ c, ∀ x j', (⟨(B i).r₁, (B i).r₂, j, j⟩ : Box).Has x j' → f.gain x j' = c) ≤ 2 * k := fun j hj =>
    line (fun i => ⟨(B i).r₁, (B i).r₂, j, j⟩) (fun i i' hi => ⟨(hB i i' hi).1, le_rfl⟩) fun i h x j' hx => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ax i h
      have := (full' i).2
      obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hx
      dsimp only at h5 h6 h7 h8
      exact ⟨⟨by change z.r₁ ≤ x; omega, by change x < z.r₂ + 1; omega⟩, by change z.c₁ ≤ j'; omega, by change j' < z.c₂ + 1; omega⟩
  have row : ∀ x, (x = z.r₁ ∨ x = z.r₂) → places (fun i => Inside f.F (B i) z ∧ ¬ ∃ c, ∀ x' j, (⟨x, x, (B i).c₁, (B i).c₂⟩ : Box).Has x' j → f.gain x' j = c) ≤ 2 * k := fun x hx =>
    line (fun i => ⟨x, x, (B i).c₁, (B i).c₂⟩) (fun i i' hi => ⟨le_rfl, (hB i i' hi).2⟩) fun i h x' j hx' => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ax i h
      have := (full' i).1
      obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hx'
      dsimp only at h5 h6 h7 h8
      exact ⟨⟨by change z.r₁ ≤ x'; omega, by change x' < z.r₂ + 1; omega⟩, by change z.c₁ ≤ j; omega, by change j < z.c₂ + 1; omega⟩
  have u1 := col _ (Or.inl rfl); have u2 := col _ (Or.inr rfl); have u3 := row _ (Or.inl rfl); have u4 := row _ (Or.inr rfl)
  refine (places_mono fun i hi => ?_).trans ((places_or _ _).trans ((add_le_add ((places_or _ _).trans (add_le_add u1 u2)) ((places_or _ _).trans (add_le_add u3 u4))).trans (by omega)))
  by_contra hc
  simp only [not_or, not_and, not_not] at hc
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
  refine hi.2 ⟨fun j hj => ?_, fun x hx => ?_⟩
  · rcases hj with rfl | rfl
    · exact (h1 hi.1).imp fun _ h x hx hx' => h x _ ⟨⟨hx, hx'⟩, le_rfl, le_rfl⟩
    · exact (h2 hi.1).imp fun _ h x hx hx' => h x _ ⟨⟨hx, hx'⟩, le_rfl, le_rfl⟩
  · rcases hx with rfl | rfl
    · exact (h3 hi.1).imp fun _ h j hj hj' => h _ j ⟨⟨le_rfl, le_rfl⟩, hj, hj'⟩
    · exact (h4 hi.1).imp fun _ h j hj hj' => h _ j ⟨⟨le_rfl, le_rfl⟩, hj, hj'⟩

end RangeLIS.Curve
