import RangeLIS.Short.ContactsCharge

/-!
# Short proof, §12.3: lem:charge, the second sentence

**Paper:** `lem:charge`.

"On `N × Ξ` the family changes by `k_t` patches, through ordered families, and by adding one constant to all weights. … A patch that contains all pairs of `N × Ξ` adds a constant there, and one that contains none adds nothing."  "The same count applies to `w_i(p)` for a layer and to the products."

`PatchSeq S m M A`: the family goes through the ordered states `M 0, …, M m`, and the patch `A j` leads from `M j` to `M (j+1)`.  Every `Path` of length `m` has such a sequence (`exists_seq`).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit)

/-- A sequence of `m` signed patches through ordered states. -/
structure PatchSeq (S : Shape) (m : ℕ) (M : ℕ → Mat) (A : ℕ → ℤ → ℤ → Prop) : Prop where
  step : ∀ j < m, Edit S (M j) (M (j + 1)) (A j) ∨ Edit S (M (j + 1)) (M j) (A j)
  rising : ∀ j ≤ m, Rising S (M j)

theorem PatchSeq.boxed {S : Shape} {m : ℕ} {M : ℕ → Mat} {A : ℕ → ℤ → ℤ → Prop} (h : PatchSeq S m M A) {j : ℕ} (hj : j < m) : Boxed (A j) := by
  rcases h.step j hj with e | e <;> exact e.box

theorem exists_seq {S : Shape} {m : ℕ} {F F' : Mat} (h : Path S m F F') : ∃ M A, PatchSeq S m M A ∧ M 0 = F ∧ M m = F' := by
  induction h with
  | @refl F h => exact ⟨fun _ => F, fun _ _ _ => False, ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ => h⟩, rfl, rfl⟩
  | @step k F M₁ M₂ p o r ih =>
    obtain ⟨M, A, s, h0, hk⟩ := ih
    obtain ⟨B, hB⟩ := o
    refine ⟨fun j => if j ≤ k then M j else M₂, fun j => if j < k then A j else B, ⟨fun j hj => ?_, fun j hj => ?_⟩, by simp [h0], by simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · have := s.step j c
        simpa [c, c.le, Nat.succ_le_of_lt c] using this
      · simpa [hk] using hB
    · by_cases c : j ≤ k
      · simpa [c] using s.rising j c
      · simpa [c] using r

/-- The box as a shape: all its pairs. -/
def boxShape (b : Box) : Shape := full b.r₁ b.r₂ b.c₁ b.c₂

theorem feas_box {b : Box} {p j : ℤ} : (boxShape b).Feas p j ↔ b.Has p j := by
  unfold boxShape full Shape.Feas Shape.Row Box.Has
  constructor <;> intro h <;> simp only at h ⊢ <;> omega

theorem Rising.onBox {S : Shape} {M : Mat} (h : Rising S M) {b : Box} (hb : ∀ p j, b.Has p j → S.Feas p j) : Ord b.r₁ b.r₂ b.c₁ b.c₂ M := fun s t j k h1 h2 h3 h4 h5 h6 => by
  have a := hb s j ⟨⟨h1, h2.trans h3⟩, h4, h5.trans h6⟩
  have c := hb t j ⟨⟨h1.trans h2, h3⟩, h4, h5.trans h6⟩
  have d := hb t k ⟨⟨h1.trans h2, h3⟩, h4.trans h5, h6⟩
  exact h s t j k a.1 h2 c h5 d.2.2

theorem Ord.sub_const {a b c d : ℤ} {M M' : Mat} (h : Ord a b c d M) (x : ℤ) (e : ∀ p j, (a ≤ p ∧ p ≤ b) → (c ≤ j ∧ j ≤ d) → M' p j = M p j - x) : Ord a b c d M' := fun s t j k h1 h2 h3 h4 h5 h6 => by
  have := h s t j k h1 h2 h3 h4 h5 h6
  rw [e s k ⟨h1, h2.trans h3⟩ ⟨h4.trans h5, h6⟩, e t j ⟨h1.trans h2, h3⟩ ⟨h4, h5.trans h6⟩, e s j ⟨h1, h2.trans h3⟩ ⟨h4, h5.trans h6⟩, e t k ⟨h1.trans h2, h3⟩ ⟨h4.trans h5, h6⟩]
  omega

open Classical in
/-- **lem:charge, the second sentence.**  `b` is the box `N × Ξ`, `n` the number of the patches that contain some but not all of its pairs.  On `b` the last state is `M'` plus one constant, and `M'` comes from the first state by `n` signed patches through ordered families. -/
theorem path_charge {S : Shape} {m : ℕ} {M : ℕ → Mat} {A : ℕ → ℤ → ℤ → Prop} (h : PatchSeq S m M A) {b : Box} (hb : ∀ p j, b.Has p j → S.Feas p j) :
    ∃ (M' : Mat) (ξ : ℤ), Path (boxShape b) ((Finset.range m).filter fun j => Part (A j) b).card (M 0) M' ∧ ∀ p j, b.Has p j → M m p j = M' p j + ξ := by
  induction m with
  | zero => exact ⟨M 0, 0, by rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty]; exact RangeLIS.Curve.Path.refl (ord_iff.1 (Rising.onBox (h.rising 0 le_rfl) hb)), fun p j _ => by simp⟩
  | succ m ih =>
    obtain ⟨M', ξ, p1, p2⟩ := ih ⟨fun j hj => h.step j (by omega), fun j hj => h.rising j (by omega)⟩
    -- the last patch with its sign
    obtain ⟨e, he, st⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ p j, b.Has p j → (A m p j → M (m + 1) p j = M m p j + e) ∧ (¬A m p j → M (m + 1) p j = M m p j) := by
      rcases h.step m (by omega) with k | k
      · exact ⟨1, Or.inl rfl, fun p j f => ⟨k.gain p j, k.same p j (hb p j f)⟩⟩
      · exact ⟨-1, Or.inr rfl, fun p j f => ⟨fun a => by have := k.gain p j a; omega, fun a => (k.same p j (hb p j f) a).symm⟩⟩
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases c : Part (A m) b
    · rw [if_pos c, Finset.card_insert_of_notMem (by simp)]
      have hM : ∀ p j, b.Has p j → M (m + 1) p j - ξ = M' p j + if A m p j then e else 0 := fun p j f => by
        have := p2 p j f
        split_ifs with a
        · have := (st p j f).1 a; omega
        · have := (st p j f).2 a; omega
      refine ⟨fun p j => M (m + 1) p j - ξ, ξ, p1.step (OneStep.of (A := fun p j => b.Has p j ∧ A m p j) ?_ (fun p j a => feas_box.2 a.1) (decide (e = 1)) fun p j f => ?_) (ord_iff.1 ((Rising.onBox (h.rising _ le_rfl) hb).sub_const ξ fun _ _ _ _ => rfl)), fun p j _ => by simp⟩
      · intro s t j k z x a a' h1 h2 h3 h4
        have u := a.1; have u' := a'.1
        unfold Box.Has at u u'
        exact ⟨⟨by omega, by omega⟩, h.boxed (by omega) s t j k z x a.2 a'.2 h1 h2 h3 h4⟩
      · have f := feas_box.1 f
        have q := hM p j f
        refine ⟨fun a => ?_, fun a => ?_⟩
        · rw [if_pos a.2] at q
          rcases he with rfl | rfl <;> simpa [BelowHalf.Dual.sign] using q
        · rw [if_neg fun u => a ⟨f, u⟩, add_zero] at q
          exact q
    · rw [if_neg c]
      rcases full_or_empty c with f | f
      · exact ⟨M', ξ + e, p1, fun p j k => by have := (st p j k).1 (f p j k); have := p2 p j k; omega⟩
      · exact ⟨M', ξ, p1, fun p j k => by have := (st p j k).2 (f p j k); have := p2 p j k; omega⟩

/-- **"The same count applies to `w_i(p)` for a layer and to the products: on the names `N` they change by at most `k_t` patches and one constant, by lem:product-patch."**  `σ`, `σ'` are the first legs, or `T_f` itself, on the term; they change by `q` patches. -/
theorem product_charge {a b x₀ x₁ c d : ℤ} (h1 : a ≤ b) (h2 : x₀ ≤ x₁) (h3 : c ≤ d) {n q : ℕ} {F F' M' σ σ' : Mat} {ξ : ℤ} (hF : Path (full a b x₀ x₁) n F M') (e : ∀ i x, (a ≤ i ∧ i ≤ b) → (x₀ ≤ x ∧ x ≤ x₁) → F' i x = M' i x + ξ)
    (hσ : Path (full x₀ x₁ c d) q σ σ') :
    ∃ G : Mat, Path (full a b c d) (n + q) (fun i p => mx x₀ x₁ fun x => F i x + σ x p) G ∧ ∀ i p, (a ≤ i ∧ i ≤ b) → (mx x₀ x₁ fun x => F' i x + σ' x p) = G i p + ξ := by
  refine ⟨_, joined_path (X := ⟨a, b, x₀, x₁, c, d⟩) ⟨h1, h2, h3⟩ hF hσ, fun i p hi => ?_⟩
  obtain ⟨s, hs⟩ := exists_lbest h2 fun x => M' i x + σ' x p
  have : LBest x₀ x₁ (fun x => F' i x + σ' x p) s := by
    have k : ∀ x, x₀ ≤ x → x ≤ x₁ → F' i x + σ' x p = M' i x + σ' x p + ξ := fun x u v => by rw [e i x hi ⟨u, v⟩]; ring
    refine ⟨hs.1, fun y y1 y2 => ?_, fun y y1 y2 => ?_⟩ <;> beta_reduce
    · rw [k y y1 (y2.le.trans hs.1.2), k s hs.1.1 hs.1.2]; have := hs.2.1 y y1 y2; beta_reduce at this; omega
    · rw [k y (hs.1.1.trans y1) y2, k s hs.1.1 hs.1.2]; have := hs.2.2 y y1 y2; beta_reduce at this; omega
  rw [this.mx]
  have u : joined ⟨a, b, x₀, x₁, c, d⟩ M' σ' i p = M' i s + σ' s p := hs.mx
  rw [u, e i s hi hs.1]; ring

end RangeLIS.Short.Pass
