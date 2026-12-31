import RangeLIS.Curve.WCItems
import RangeLIS.Curve.TClock

/-!
# The capture of one group: sums over the terms in use

**Paper:** `lem:opening`.

* `ends_few`, `cuts_few`: "An exit belongs to `≲ 1` terms", and so does a boundary between two sites.
* `terms_few`: different terms own different pairs, so there are at most `(n + 1)²` of them.
* `bulk_sum`: **(24)**, `(terms + pivots) · S ≲ S + m⁺`: for a large generation from `thin`, for a small one from B4.
* `grab_sum`: "Save or private direct work": only large generations pay.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

variable {G : History} {w : ℕ}

/-- A term of a generation in use lies in the triangle of its group. -/
theorem in_group (h : G.Good w) {s : ℕ} {g : Gen} (hg : g ∈ G.V s) {C : Term} (hC : C ∈ g.terms) :
    C.dom.Proper ∧ (g.dom.r₁ ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ g.dom.c₂) ∧ G.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ G.e := by
  have p := (h.cut s g hg).proper C hC
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := p
  have a := (h.cut s g hg).sub C hC C.dom.r₁ C.dom.c₁ ⟨⟨⟨le_rfl, p1⟩, le_rfl, p2⟩, p3⟩
  have b := (h.cut s g hg).sub C hC C.dom.r₂ C.dom.c₂ ⟨⟨⟨p1, le_rfl⟩, p2, le_rfl⟩, p4⟩
  obtain ⟨-, c⟩ := (h.parts s).mem (List.mem_map_of_mem hg)
  unfold Box.Within tri at c
  unfold Box.Owns Box.Has at a b
  dsimp only at c
  exact ⟨⟨⟨p1, p2⟩, p3, p4⟩, by omega, by omega⟩

theorem sum_le_count {α : Type} (p : α → Bool) (f : α → ℕ) (m : ℕ) : ∀ V : List α, (∀ a ∈ V, f a ≤ if p a then m else 0) → (V.map f).sum ≤ V.countP p * m
  | [], _ => by simp
  | a :: V, h => by
    have h1 := sum_le_count p f m V fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h2 := h a List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.countP_cons, Nat.add_mul]
    split_ifs at h2 ⊢ <;> omega

theorem count_le_add {α : Type} (p q r : α → Bool) (L : List α) (h : ∀ a ∈ L, p a = true → q a = true ∨ r a = true) : L.countP p ≤ L.countP q + L.countP r := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h1 := h a List.mem_cons_self
    simp only [List.countP_cons]
    split_ifs with a1 a2 a3 a4 <;> first | omega | (exfalso; rcases h1 a1 with b | b <;> contradiction)

/-- A pair has at most one owner among the generations in use, and one term of it. -/
theorem owner_one (h : G.Good w) (s : ℕ) (x j : ℤ) : (G.V s).countP (fun g => decide (g.dom.Owns x j)) ≤ 1 ∧ ((G.V s).map fun g => g.terms.countP fun C => decide (C.dom.Owns x j)).sum ≤ 1 := by
  have P := h.parts s
  have a : (G.V s).countP (fun g => decide (g.dom.Owns x j)) ≤ 1 := by
    have e : ((G.V s).map Gen.dom).countP (fun b => decide (b.Owns x j)) = (G.V s).countP fun g => decide (g.dom.Owns x j) := by rw [List.countP_map]; rfl
    rw [← e]
    by_cases c : (G.d ≤ x ∧ j ≤ G.e) ∧ x ≤ j
    · exact (P.one c.1.1 c.2 c.1.2).le
    · by_cases c' : G.d ≤ x ∧ j ≤ G.e
      · rw [List.countP_eq_zero.2 fun b _ hb => c ⟨c', (of_decide_eq_true hb).2⟩]; exact Nat.zero_le _
      · rw [P.countP_out c']; exact Nat.zero_le _
  refine ⟨a, (sum_le_count (fun g : Gen => decide (g.dom.Owns x j)) _ 1 _ fun g hg => ?_).trans (by omega)⟩
  split_ifs with c
  · exact ((h.cut s g hg).one x j (of_decide_eq_true c)).le
  · rw [List.countP_eq_zero.2 fun C hC hb => c (decide_eq_true ((h.cut s g hg).sub C hC x j (of_decide_eq_true hb)))]

/-- **An exit belongs to few terms.** -/
theorem ends_few (h : G.Good w) (s : ℕ) (j : ℤ) : ((G.V s).map fun g => g.terms.countP fun C => decide (C.dom.c₁ ≤ j ∧ j ≤ C.dom.c₂)).sum ≤ G.levels * (w + 1) := by
  have P := (h.parts s).path j
  have e : ((G.V s).map Gen.dom).countP (fun b => decide (b.Sees j)) = (G.V s).countP fun g => decide (g.dom.Sees j) := by rw [List.countP_map]; rfl
  rw [e] at P
  have lv : (G.V s).countP (fun g => decide (g.dom.Sees j ∨ g.dom.Owns j j)) ≤ G.levels := by
    have := count_le_add (fun g : Gen => decide (g.dom.Sees j ∨ g.dom.Owns j j)) (fun g => decide (g.dom.Sees j)) (fun g => decide (g.dom.Owns j j)) (G.V s) fun g _ hg => by simpa using hg
    have := (owner_one h s j j).1
    have : G.levels = Nat.clog 2 (G.e - G.d + 1).toNat + 1 := rfl
    omega
  have key : ∀ (g : Gen), g ∈ G.V s → ∀ C ∈ g.terms, C.dom.c₁ ≤ j → j ≤ C.dom.c₂ → (C.dom.Sees j ∨ C.dom.Owns j j) ∧ (g.dom.Sees j ∨ g.dom.Owns j j) := fun g hg C hC h1 h2 => by
    obtain ⟨⟨⟨p1, p2⟩, p3, p4⟩, i1, -⟩ := in_group h hg hC
    by_cases c : C.dom.r₁ < j
    · exact ⟨Or.inl ⟨c, h2⟩, Or.inl ⟨by omega, by omega⟩⟩
    · have o : C.dom.Owns j j := by unfold Box.Owns Box.Has; omega
      exact ⟨Or.inr o, Or.inr ((h.cut s g hg).sub C hC j j o)⟩
  refine (sum_le_count (fun g : Gen => decide (g.dom.Sees j ∨ g.dom.Owns j j)) _ (w + 1) _ fun g hg => ?_).trans (Nat.mul_le_mul_right _ lv)
  split_ifs with c
  · refine (count_le_add _ (fun C => decide (C.dom.Sees j)) (fun C => decide (C.dom.Owns j j)) _ fun C hC hb => ?_).trans (Nat.add_le_add ((h.cut s g hg).few j) ?_)
    · obtain ⟨b1, b2⟩ := of_decide_eq_true hb
      simpa using (key g hg C hC b1 b2).1
    · by_cases o : g.dom.Owns j j
      · exact ((h.cut s g hg).one j j o).le
      · rw [List.countP_eq_zero.2 fun C hC hb => o ((h.cut s g hg).sub C hC j j (of_decide_eq_true hb))]; exact Nat.zero_le _
  · rw [List.countP_eq_zero.2 fun C hC hb => ?_]
    obtain ⟨b1, b2⟩ := of_decide_eq_true hb
    exact c (decide_eq_true (key g hg C hC b1 b2).2)

/-- **A boundary between two sites is inside the rows of few terms.** -/
theorem cuts_few (h : G.Good w) (s : ℕ) (x : ℤ) : ((G.V s).map fun g => g.terms.countP fun C => decide (C.dom.r₁ + 1 ≤ x ∧ x ≤ C.dom.r₂)).sum ≤ G.levels * (w + 1) := by
  have P := (h.parts s).path x
  have e : ((G.V s).map Gen.dom).countP (fun b => decide (b.Sees x)) = (G.V s).countP fun g => decide (g.dom.Sees x) := by rw [List.countP_map]; rfl
  have lv : G.levels = Nat.clog 2 (G.e - G.d + 1).toNat + 1 := rfl
  rw [e] at P
  have key : ∀ (g : Gen), g ∈ G.V s → ∀ C ∈ g.terms, C.dom.r₁ + 1 ≤ x → x ≤ C.dom.r₂ → C.dom.Sees x ∧ g.dom.Sees x := fun g hg C hC h1 h2 => by
    obtain ⟨⟨⟨p1, p2⟩, p3, p4⟩, i1, -⟩ := in_group h hg hC
    unfold Box.Sees; omega
  refine (sum_le_count (fun g : Gen => decide (g.dom.Sees x)) _ (w + 1) _ fun g hg => ?_).trans (Nat.mul_le_mul_right _ (by omega))
  split_ifs with c
  · refine (List.countP_mono_left fun C hC hb => ?_).trans (((h.cut s g hg).few x).trans (Nat.le_succ _))
    obtain ⟨b1, b2⟩ := of_decide_eq_true hb
    exact decide_eq_true (key g hg C hC b1 b2).1
  · rw [List.countP_eq_zero.2 fun C hC hb => ?_]
    obtain ⟨b1, b2⟩ := of_decide_eq_true hb
    exact c (decide_eq_true (key g hg C hC b1 b2).2)

/-! ### The number of terms -/

/-- Things with a mark each, no mark for two of them. -/
theorem marks_le {α β : Type} (R : α → β → Prop) [∀ a b, Decidable (R a b)] (P : Finset β) (L : List α) (h1 : ∀ a ∈ L, ∃ b ∈ P, R a b) (h2 : ∀ b ∈ P, L.countP (fun a => decide (R a b)) ≤ 1) : L.length ≤ P.card := by
  have key : L.length ≤ ∑ b ∈ P, L.countP fun a => decide (R a b) := by
    clear h2
    induction L with
    | nil => simp
    | cons a L ih =>
      have ih := ih fun c hc => h1 c (List.mem_cons_of_mem _ hc)
      obtain ⟨b, hb, r⟩ := h1 a List.mem_cons_self
      have : 1 ≤ ∑ b ∈ P, if R a b then 1 else 0 := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun b => if R a b then 1 else 0) (fun _ _ => Nat.zero_le _) hb)
        simp [r]
      simp only [List.countP_cons, List.length_cons, decide_eq_true_eq, Finset.sum_add_distrib]
      omega
  exact key.trans ((Finset.sum_le_sum h2).trans (by simp))

theorem terms_few (h : G.Good w) (s : ℕ) {n : ℕ} (hd : 0 ≤ G.d ∧ G.e ≤ n) : numTerms (G.V s) ≤ (n + 1) ^ 2 := by
  have e : numTerms (G.V s) = ((G.V s).flatMap Gen.terms).length := by rw [List.length_flatMap]; rfl
  have c : (Finset.Icc (0 : ℤ) n ×ˢ Finset.Icc (0 : ℤ) n).card = (n + 1) ^ 2 := by
    rw [Finset.card_product, Int.card_Icc, sq]
    have : ((n : ℤ) + 1 - 0).toNat = n + 1 := by omega
    rw [this]
  rw [e, ← c]
  refine marks_le (fun (C : Term) (p : ℤ × ℤ) => C.dom.Owns p.1 p.2) _ _ (fun C hC => ?_) fun p _ => ?_
  · obtain ⟨g, hg, hC⟩ := List.mem_flatMap.1 hC
    obtain ⟨⟨⟨p1, p2⟩, p3, p4⟩, -, i2⟩ := in_group h hg hC
    refine ⟨(C.dom.r₁, C.dom.c₁), Finset.mem_product.2 ⟨Finset.mem_Icc.2 ?_, Finset.mem_Icc.2 ?_⟩, ⟨⟨⟨le_rfl, p1⟩, le_rfl, p2⟩, p3⟩⟩ <;> dsimp only <;> omega
  · rw [count_flat]; exact (owner_one h s p.1 p.2).2

/-! ### The sums of (24) and of the private work -/

/-- **What a capture uses of the group**, at the clock reading `s`, the date `t`. -/
structure Sums (S K : ℕ) (M : Meaning) (T : TermKit) (s t : ℕ) : Prop where
  good : M.G.Good K
  levels : M.G.levels ≤ K
  ruled : ∃ Qs, Ruled M.G S Qs M.recs
  few : ∀ g ∈ M.G.V s, ¬ g.dom.Small → g.terms.length ≤ K
  layers : ∀ g ∈ M.G.V s, ∀ C ∈ g.terms, T.high C = true → (T.stand C).length ≤ K
  thin : ∀ g ∈ M.G.V s, ¬ g.dom.Small → ∀ C ∈ g.terms, T.high C = true → ∀ l ∈ T.stand C, (l.p₁ + 1 - l.p₀).toNat * S ≤ K * (S + held (M.recs g.birth) g.dom)
  small : ∀ g ∈ M.G.V s, g.dom.Small → (g.terms.map (bulk T)).sum * S ≤ K * (S + held (M.recs g.birth) g.dom)
  free : ∀ g ∈ M.G.V s, g.dom.Small → ∀ C ∈ g.terms, M.AC C = 0
  grab : ∀ g ∈ M.G.V s, ∀ C ∈ g.terms, (T.grab C t).cost ≤ K * (M.AC C + 1)

theorem sum_le_const {α : Type} (f : α → ℕ) (m : ℕ) (L : List α) (h : ∀ a ∈ L, f a ≤ m) : (L.map f).sum ≤ L.length * m := by
  rw [← sum_map_const']; exact sum_map_le_sum_map h

theorem sum_mul_right {α : Type} (f : α → ℕ) (c : ℕ) (L : List α) : (L.map f).sum * c = (L.map fun a => f a * c).sum := by
  rw [mul_comm, ← sum_map_mul']; simp only [mul_comm]

variable {S K : ℕ} {M : Meaning} {T : TermKit} {s t : ℕ}

theorem Sums.births (h : Sums S K M T s t) (hK : 1 ≤ K) : ((M.G.V s).map fun g => S + held (M.recs g.birth) g.dom).sum ≤ 3 * K * (S + (M.recs s).card) := by
  obtain ⟨Qs, hr⟩ := h.ruled
  refine (births_sum h.good hr s).trans ?_
  have a : M.G.levels * (M.recs s).card ≤ K * (M.recs s).card := Nat.mul_le_mul_right _ h.levels
  have b : S ≤ K * S := Nat.le_mul_of_pos_left _ hK
  have e : 3 * K * (S + (M.recs s).card) = 3 * (K * S) + 3 * (K * (M.recs s).card) := by ring
  omega

/-- **(24)**: all terms, and all pivots across the layers. -/
theorem Sums.bulk (h : Sums S K M T s t) (hK : 1 ≤ K) : ((M.G.V s).map fun g => (g.terms.map (bulk T)).sum).sum * S ≤ 6 * K ^ 4 * (S + (M.recs s).card) := by
  rw [sum_mul_right]
  have k2 : K ≤ K * K := Nat.le_mul_of_pos_left _ hK
  have k3 : K * K ≤ K * K * K := Nat.le_mul_of_pos_right _ hK
  have one : ∀ g ∈ M.G.V s, (g.terms.map (Ind.bulk T)).sum * S ≤ 2 * (K * K * K) * (S + held (M.recs g.birth) g.dom) := fun g hg => by
    by_cases c : g.dom.Small
    · exact (h.small g hg c).trans (Nat.mul_le_mul_right _ (by omega))
    · rw [sum_mul_right]
      set X := S + held (M.recs g.birth) g.dom with hX
      have each : ∀ C ∈ g.terms, Ind.bulk T C * S ≤ 2 * (K * K) * X := fun C hC => by
        have e : 2 * (K * K) * X = K * K * X + K * K * X := by ring
        have i0 : S ≤ K * K * X := (by omega : S ≤ X).trans (Nat.le_mul_of_pos_left _ (by omega))
        unfold Ind.bulk
        split_ifs with hh
        · rw [Nat.add_mul, one_mul, sum_mul_right]
          have i1 : ((T.stand C).map fun a => (a.p₁ + 1 - a.p₀).toNat * S).sum ≤ K * (K * X) := (sum_le_const _ _ (T.stand C) (h.thin g hg c C hC hh)).trans (Nat.mul_le_mul_right _ (h.layers g hg C hC hh))
          have e1 : K * (K * X) = K * K * X := by ring
          omega
        · omega
      refine (sum_le_const _ _ _ each).trans ((Nat.mul_le_mul_right _ (h.few g hg c)).trans (le_of_eq ?_))
      ring
  refine (sum_map_le_sum_map one).trans ?_
  rw [sum_map_mul']
  exact (Nat.mul_le_mul_left _ (h.births hK)).trans (le_of_eq (by ring))

theorem Sums.terms (h : Sums S K M T s t) (hK : 1 ≤ K) : numTerms (M.G.V s) * S ≤ 6 * K ^ 4 * (S + (M.recs s).card) := by
  refine le_trans (Nat.mul_le_mul_right _ ?_) (h.bulk hK)
  refine sum_map_le_sum_map fun g _ => ?_
  have := sum_map_le_sum_map (f := fun _ => 1) (g := Ind.bulk T) (L := g.terms) fun C _ => by unfold Ind.bulk; omega
  rwa [sum_map_const', mul_one] at this

theorem Sums.gens (h : Sums S K M T s t) (hK : 1 ≤ K) : (M.G.V s).length * S ≤ 3 * K * (S + (M.recs s).card) := by
  refine le_trans ?_ (h.births hK)
  rw [← sum_map_const']; exact sum_map_le_sum_map fun g _ => Nat.le_add_right _ _

/-- **The private work**: `Σ A_C` over the large generations, and `≲ 1` for each term. -/
theorem Sums.grabs (h : Sums S K M T s t) : grabs T t (M.G.V s) ≤ K * High4.load M.G M.AC s + K * numTerms (M.G.V s) := by
  have one : ∀ g ∈ M.G.V s, (g.terms.map fun C => (T.grab C t).cost).sum ≤ K * (g.terms.map M.AC).sum + K * g.terms.length := fun g hg => by
    rw [← sum_map_mul', mul_comm K, ← sum_map_const', ← sum_map_add']; exact sum_map_le_sum_map fun C hC => (h.grab g hg C hC).trans (le_of_eq (Nat.mul_succ _ _))
  refine (sum_map_le_sum_map one).trans ?_
  rw [sum_map_add', sum_map_mul', sum_map_mul']
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _
  have fr := h.free
  unfold High4.load
  generalize M.G.V s = V at fr
  induction V with
  | nil => simp
  | cons g V ih =>
    have ih := ih fun a ha => fr a (List.mem_cons_of_mem _ ha)
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases c : g.dom.Small
    · have z : (g.terms.map M.AC).sum = 0 := List.sum_eq_zero fun a ha => by obtain ⟨C, hC, rfl⟩ := List.mem_map.1 ha; exact fr g List.mem_cons_self c C hC
      simp only [c, not_true, decide_false, Bool.false_eq_true, if_false]; omega
    · simp only [c, not_false_eq_true, decide_true, if_true, List.map_cons, List.sum_cons]; omega

end RangeLIS.Curve.Ind
