module

public import RangeLIS.BelowHalf.PartCross

/-!
# Range LIS with both operations below `√n`, part 6: what holds for a right partition

About any `p` with `IsPart Z x₀ x₁ B S P Q a b p`; the counted construction is in `PartBuild.lean`. `k` is any number with `b - a < 2 ^ k`; `m` is the number of
points with heights in `(a, b]`.

* `IsPart.entry`: shape, points and scores of every term. A leaf has at most `P` points, a low term a score below `2 B S`, a high one at least `B S`,
  and all its pairs have lost at most two parts in `B` (`IsPart.old`).
* **`IsPart.locate`**: every pair `a ≤ i ≤ j ≤ b` is in exactly one term.
* `IsPart.splits_le`, `IsPart.entries_le`, `IsPart.mass_le`: `P · splits ≤ k m`, at most `(Q + 1) splits + 1` terms, and all terms together have at most
  `Q (k + 1) m` points. The reason is that points of different nodes of one depth are different (`band_add`).
* **`IsPart.near`**: `nearS` finds all terms that a height can belong to, with span, starts or ends: at most `Q k + 1`, in `(Q + 2) k + 1` steps.
  `incidentS_spec`, `findS_spec`: the terms that see a point, and the term of a pair.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps WaveLIS

variable {B S P Q : ℕ} {Z : List Point} {x₀ x₁ a b : ℤ} {p : Part}

theorem band_add (Z : List Point) {a u v b : ℤ} (h1 : a ≤ v) (h2 : u ≤ v) (h3 : u ≤ b) :
    (band Z a u).length + (band Z v b).length ≤ (band Z a b).length := by
  unfold band
  induction Z with
  | nil => simp
  | cons z Z ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem band_empty (Z : List Point) (a : ℤ) : (band Z a a).length = 0 := by
  rw [band, List.filter_eq_nil_iff.2 fun z _ => by simp only [decide_eq_true_eq]; omega]; rfl

theorem band_mono (Z : List Point) {a b a' b' : ℤ} (h1 : a ≤ a') (h2 : b' ≤ b) : (band Z a' b').length ≤ (band Z a b).length := by
  unfold band
  exact (List.monotone_filter_right Z fun z h => by simp only [decide_eq_true_eq] at h ⊢; omega).length_le

/-! ### The terms -/

/-- What is known of a term: where it lies, and what was true of its scores at birth. -/
structure TermOk (H : ℤ → ℤ → ℤ) (B S P : ℕ) (a b : ℤ) (Z : List Point) (e : Entry) : Prop where
  bounds : a ≤ e.term.l ∧ e.term.l ≤ e.term.h ∧ e.term.v ≤ e.term.w ∧ e.term.w ≤ b ∧ e.term.l ≤ e.term.v ∧ e.term.h ≤ e.term.w
  pts : e.pts = band Z e.term.l e.term.w
  leaf : e.term.kind = .leaf → e.pts.length ≤ P ∧ e.term.v = e.term.l ∧ e.term.h = e.term.w
  cross : e.term.kind ≠ .leaf → e.term.h < e.term.v
  low : e.term.kind = .low → H e.term.l e.term.w < 2 * (B * S)
  high : e.term.kind = .high → B * S ≤ H e.term.l e.term.w ∧ B * (H e.term.l e.term.w - H e.term.h e.term.v) ≤ 2 * H e.term.l e.term.w

theorem TermOk.widen {H : ℤ → ℤ → ℤ} {a' b' : ℤ} {e : Entry} (h : TermOk H B S P a' b' Z e) (h1 : a ≤ a') (h2 : b' ≤ b) : TermOk H B S P a b Z e :=
  { h with bounds := ⟨h1.trans h.bounds.1, h.bounds.2.1, h.bounds.2.2.1, h.bounds.2.2.2.1.trans h2, h.bounds.2.2.2.2⟩ }

theorem IsPart.entry (h : IsPart Z x₀ x₁ B S P Q a b p) : ∀ e ∈ p.entries, TermOk (strip Z x₀ x₁) B S P a b Z e := by
  induction h with
  | leaf h1 h2 h3 h4 =>
    intro e he
    rw [List.mem_singleton.1 he]
    refine ⟨?_, ?_, fun _ => ⟨h4, ?_, ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h2] at * <;> first | exact h3 | rfl | (exact absurd rfl h) | (cases h) | skip
    exact ⟨le_rfl, h1, h1, le_rfl, le_rfl, le_rfl⟩
  | @node a b es L R h1 h2 h3 h4 h5 _ _ ihL ihR =>
    intro e he
    rcases List.mem_append.1 he with he | he
    · have m := List.mem_map_of_mem (f := Entry.term) he
      obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := h3.shape _ m
      exact ⟨⟨s2, s3, s6, s7, by omega, by omega⟩, h5 e he, fun h => absurd h s1, fun _ => by omega, h3.low _ m, h3.high _ m⟩
    · rcases List.mem_append.1 he with he | he
      · exact (ihL e he).widen le_rfl (by omega)
      · exact (ihR e he).widen (by omega) le_rfl

/-- **Every pair of a high term** had, at birth, all but two parts in `B` of the score of the span. -/
theorem IsPart.old (h : IsPart Z x₀ x₁ B S P Q a b p) (hZ : Sorted Z) {e : Entry} (he : e ∈ p.entries) (hk : e.term.kind = .high) {i j : ℤ}
    (hij : e.term.Has i j) : B * (strip Z x₀ x₁ e.term.l e.term.w - strip Z x₀ x₁ i j) ≤ 2 * strip Z x₀ x₁ e.term.l e.term.w := by
  obtain ⟨-, o⟩ := (h.entry e he).high hk
  have m := strip_mono (x₀ := x₀) (x₁ := x₁) hZ hij.2.1 hij.2.2.1
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg B)) o
  omega

/-! ### One term for each pair -/

theorem filter_single {α : Type} {q : α → Bool} {l : List α} (h : ∃ x ∈ l, q x = true) (h' : l.Pairwise fun x y => ¬ (q x = true ∧ q y = true)) :
    ∃ x ∈ l, l.filter q = [x] := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h'
    by_cases hy : q y = true
    · refine ⟨y, by simp, ?_⟩
      rw [List.filter_cons_of_pos hy, List.filter_eq_nil_iff.2 fun z hz hq => h1 z hz ⟨hy, hq⟩]
    · obtain ⟨x, hx, hq⟩ := h
      obtain ⟨z, hz, e⟩ := ih ⟨x, (List.mem_cons.1 hx).resolve_left fun e => hy (e ▸ hq), hq⟩ h2
      exact ⟨z, by simp [hz], by rw [List.filter_cons_of_neg hy, e]⟩

theorem IsPart.none (h : IsPart Z x₀ x₁ B S P Q a b p) {i j : ℤ} (out : i < a ∨ b < j) : p.entries.filter (fun e => decide (e.term.Has i j)) = [] := by
  refine List.filter_eq_nil_iff.2 fun e he hh => ?_
  have := (h.entry e he).bounds
  obtain ⟨h1, h2, h3, h4, h5⟩ := of_decide_eq_true hh
  omega

/-- **Every pair belongs to exactly one term.** -/
theorem IsPart.locate (h : IsPart Z x₀ x₁ B S P Q a b p) : ∀ i j, a ≤ i → i ≤ j → j ≤ b →
    ∃ e ∈ p.entries, p.entries.filter (fun e => decide (e.term.Has i j)) = [e] := by
  induction h with
  | leaf h1 h2 h3 h4 =>
    intro i j hi hij hj
    refine ⟨_, List.mem_singleton_self _, List.filter_cons_of_pos ?_⟩
    rw [h2]
    exact decide_eq_true ⟨hi, hij.trans hj, hi.trans hij, hj, hij⟩
  | @node a b es L R h1 h2 h3 h4 h5 hL hR ihL ihR =>
    intro i j hi hij hj
    simp only [Part.entries, List.filter_append]
    have off : ¬ (i < (a + b + 1) / 2 ∧ (a + b + 1) / 2 ≤ j) → es.filter (fun e => decide (e.term.Has i j)) = [] := fun ho =>
      List.filter_eq_nil_iff.2 fun e he hh => by
        have := h3.shape _ (List.mem_map_of_mem (f := Entry.term) he)
        obtain ⟨g1, g2, g3, g4, g5⟩ := of_decide_eq_true hh
        omega
    by_cases hc : i < (a + b + 1) / 2 ∧ (a + b + 1) / 2 ≤ j
    · rw [hL.none (Or.inr (by omega)), hR.none (Or.inl hc.1), List.append_nil, List.append_nil]
      obtain ⟨t, ht, hh⟩ := h3.cover i j hi hc.1 hc.2 hj
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
      obtain ⟨x, hx, ex⟩ := filter_single (q := fun e : Entry => decide (e.term.Has i j)) ⟨e, he, decide_eq_true hh⟩
        ((List.pairwise_map.1 h3.once).imp fun {x y} n h => n i j ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩)
      exact ⟨x, List.mem_append_left _ hx, ex⟩
    · rw [off hc, List.nil_append]
      by_cases hl : j < (a + b + 1) / 2
      · obtain ⟨x, hx, ex⟩ := ihL i j hi hij (by omega)
        rw [ex, hR.none (Or.inl (by omega)), List.append_nil]
        exact ⟨x, List.mem_append_right _ (List.mem_append_left _ hx), rfl⟩
      · obtain ⟨x, hx, ex⟩ := ihR i j (by omega) hij hj
        rw [ex, hL.none (Or.inr (by omega)), List.nil_append]
        exact ⟨x, List.mem_append_right _ (List.mem_append_right _ hx), rfl⟩

/-! ### Accounting -/

theorem halves {a b : ℤ} {k : ℕ} (h : a < b) (hk : b - a < 2 ^ k) :
    ∃ k', k = k' + 1 ∧ (a + b + 1) / 2 - 1 - a < 2 ^ k' ∧ b - (a + b + 1) / 2 < 2 ^ k' := by
  cases k with
  | zero => rw [pow_zero] at hk; omega
  | succ k' => rw [pow_succ] at hk; exact ⟨k', rfl, by omega, by omega⟩

/-- **The splits.** Each has more than `P` points, and those of one depth have different ones. -/
theorem IsPart.splits_le (h : IsPart Z x₀ x₁ B S P Q a b p) : ∀ k : ℕ, b - a < 2 ^ k → P * p.splits ≤ k * (band Z a b).length := by
  induction h with
  | leaf => intro k _; simp [Part.splits]
  | @node a b es L R h1 h2 h3 h4 h5 hL hR ihL ihR =>
    intro k hk
    obtain ⟨k', rfl, k1, k2⟩ := halves h1 hk
    have a1 := ihL k' k1
    have a2 := ihR k' k2
    have add := Nat.mul_le_mul_left k' (band_add Z (a := a) (u := (a + b + 1) / 2 - 1) (v := (a + b + 1) / 2) (b := b) (by omega) (by omega) (by omega))
    rw [Nat.mul_add] at add
    simp only [Part.splits, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega

theorem IsPart.entries_le (h : IsPart Z x₀ x₁ B S P Q a b p) : p.entries.length ≤ (Q + 1) * p.splits + 1 := by
  induction h with
  | leaf => simp [Part.entries]
  | node h1 h2 h3 h4 h5 hL hR ihL ihR =>
    simp only [Part.splits, Part.entries, List.length_append, Nat.mul_add, Nat.mul_one]
    omega

theorem IsPart.mass_le (hQ : 1 ≤ Q) (h : IsPart Z x₀ x₁ B S P Q a b p) : ∀ k : ℕ, b - a < 2 ^ k →
    (p.entries.map fun e => e.pts.length).sum ≤ Q * (k + 1) * (band Z a b).length := by
  induction h with
  | @leaf a b e h1 h2 h3 h4 =>
    intro k _
    simp only [Part.entries, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, h3]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hQ (Nat.succ_pos k))
  | @node a b es L R h1 h2 h3 h4 h5 hL hR ihL ihR =>
    intro k hk
    obtain ⟨k', rfl, k1, k2⟩ := halves h1 hk
    have a1 := ihL k' k1
    have a2 := ihR k' k2
    have own : (es.map fun e => e.pts.length).sum ≤ es.length * (band Z a b).length := by
      refine (List.sum_le_card_nsmul _ (band Z a b).length fun x hx => ?_).trans (by rw [List.length_map, nsmul_eq_mul, Nat.cast_id])
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      have := h3.shape _ (List.mem_map_of_mem (f := Entry.term) he)
      rw [h5 e he]
      exact band_mono Z (by omega) (by omega)
    have own' := own.trans (Nat.mul_le_mul_right _ h4)
    have add := Nat.mul_le_mul_left (Q * (k' + 1)) (band_add Z (a := a) (u := (a + b + 1) / 2 - 1) (v := (a + b + 1) / 2) (b := b) (by omega) (by omega) (by omega))
    rw [Nat.mul_add] at add
    simp only [Part.entries, List.map_append, List.sum_append]
    have e : Q * (k' + 1 + 1) * (band Z a b).length = Q * (k' + 1) * (band Z a b).length + Q * (band Z a b).length := by ring
    omega

/-! ### Walking down -/

theorem nearS_node (y c : ℤ) (es : List Entry) (L R : Part) :
    (nearS y (.node c es L R)).val = es ++ (if y < c then (nearS y L).val else (nearS y R).val) ∧
      (nearS y (.node c es L R)).cost = (if y < c then (nearS y L).cost else (nearS y R).cost) + es.length + 2 := by
  simp only [nearS]
  split_ifs <;> simp only [val_bind, val_appendL, cost_bind, cost_tick, cost_appendL] <;> exact ⟨trivial, by omega⟩

/-- **One path is enough**: for any test that only terms around the height `y` pass. -/
theorem IsPart.near (h : IsPart Z x₀ x₁ B S P Q a b p) (y : ℤ) (q : Entry → Bool) (hq : ∀ e, q e = true → e.term.l ≤ y ∧ y ≤ e.term.w) :
    (nearS y p).val.filter q = p.entries.filter q := by
  have off : ∀ {a b : ℤ} {p : Part}, IsPart Z x₀ x₁ B S P Q a b p → (y < a ∨ b < y) → p.entries.filter q = [] := fun hp ho =>
    List.filter_eq_nil_iff.2 fun e he hqe => by have := (hp.entry e he).bounds; have := hq e hqe; omega
  induction h with
  | leaf => rfl
  | @node a b es L R h1 h2 h3 h4 h5 hL hR ihL ihR =>
    rw [(nearS_node ..).1]
    simp only [Part.entries, List.filter_append]
    congr 1
    split_ifs with hy
    · rw [ihL, off hR (Or.inl hy), List.append_nil]
    · rw [ihR, off hL (Or.inr (by omega)), List.nil_append]

theorem IsPart.near_cost (h : IsPart Z x₀ x₁ B S P Q a b p) (y : ℤ) : ∀ k : ℕ, b - a < 2 ^ k →
    (nearS y p).val.length ≤ Q * k + 1 ∧ (nearS y p).cost ≤ (Q + 2) * k + 1 := by
  induction h with
  | leaf => intro k _; exact ⟨by simp [nearS], by simp [nearS]⟩
  | @node a b es L R h1 h2 h3 h4 h5 hL hR ihL ihR =>
    intro k hk
    obtain ⟨k', rfl, k1, k2⟩ := halves h1 hk
    have a1 := ihL k' k1
    have a2 := ihR k' k2
    rw [(nearS_node ..).1, (nearS_node ..).2]
    simp only [List.length_append, Nat.mul_add, Nat.mul_one]
    split_ifs <;> constructor <;> omega

/-- **The terms that see a point.** -/
theorem incidentS_spec (h : IsPart Z x₀ x₁ B S P Q a b p) (y : ℤ) {k : ℕ} (hk : b - a < 2 ^ k) :
    (incidentS y p).val = p.entries.filter (fun e => decide (e.term.Sees y)) ∧ (incidentS y p).val.length ≤ Q * k + 1 ∧
      (incidentS y p).cost ≤ 2 * (Q + 1) * k + 3 := by
  obtain ⟨n1, n2⟩ := h.near_cost y k hk
  have e := h.near y (fun e => decide (e.term.Sees y)) fun e he => ⟨(of_decide_eq_true he).1.le, (of_decide_eq_true he).2⟩
  simp only [incidentS, val_bind, cost_bind, val_filterL, cost_filterL]
  refine ⟨e, (List.length_filter_le _ _).trans n1, ?_⟩
  have : 2 * (Q + 1) * k = Q * k + (Q + 2) * k := by ring
  omega

/-- **The term of a pair.** -/
theorem findS_spec (h : IsPart Z x₀ x₁ B S P Q a b p) {i j : ℤ} (h1 : a ≤ i) (h2 : i ≤ j) (h3 : j ≤ b) {k : ℕ} (hk : b - a < 2 ^ k) :
    ∃ e ∈ p.entries, e.term.Has i j ∧ (findS i j p).val = some e ∧ (findS i j p).cost ≤ 2 * (Q + 1) * k + 3 := by
  obtain ⟨n1, n2⟩ := h.near_cost i k hk
  obtain ⟨e, he, l⟩ := h.locate i j h1 h2 h3
  have v : (nearS i p).val.filter (fun e => decide (e.term.Has i j)) = [e] := by
    have cut : ∀ l : List Entry, (∀ e ∈ l, e.term.h ≤ e.term.w) → l.filter (fun e => decide (e.term.Has i j)) =
        l.filter fun e => decide (e.term.Has i j ∧ e.term.h ≤ e.term.w) := fun l hl =>
      List.filter_congr fun e he => decide_eq_decide.2 ⟨fun h => ⟨h, hl e he⟩, fun h => h.1⟩
    have sub : ∀ e ∈ (nearS i p).val, e.term.h ≤ e.term.w := by
      have all := fun e he => (h.entry e he).bounds.2.2.2.2.2
      clear l cut he n1 n2 hk h1 h3
      induction h with
      | leaf => exact all
      | node _ _ _ _ _ _ _ ihL ihR =>
        intro e he
        rw [(nearS_node ..).1] at he
        rcases List.mem_append.1 he with he | he
        · exact all e (List.mem_append_left _ he)
        · split_ifs at he
          · exact ihL (fun e he => all e (List.mem_append_right _ (List.mem_append_left _ he))) e he
          · exact ihR (fun e he => all e (List.mem_append_right _ (List.mem_append_right _ he))) e he
    rw [cut _ sub, h.near i _ fun e he => ?_, ← cut _ fun e he => (h.entry e he).bounds.2.2.2.2.2, l]
    have := of_decide_eq_true he
    exact ⟨this.1.1, this.1.2.1.trans this.2⟩
  have m : e ∈ p.entries.filter (fun e => decide (e.term.Has i j)) := by rw [l]; simp
  refine ⟨e, he, of_decide_eq_true (List.mem_filter.1 m).2, ?_, ?_⟩
  · simp only [findS, val_bind, val_filterL, val_pure, v, List.head?_cons]
  · simp only [findS, cost_bind, cost_filterL, cost_pure]
    have : 2 * (Q + 1) * k = Q * k + (Q + 2) * k := by ring
    omega

end RangeLIS.BelowHalf
