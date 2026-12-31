import RangeLIS.Curve.WCDefs
import RangeLIS.Curve.WTouch

/-!
# The capture of one group: what is in the list, and what it costs

**Paper:** `lem:opening`.

* `take_mem`: the items of one term: the flat term, or one for each nonempty layer.
* `take_cost`, `take_length`, `take_weight`: the direct data, and `≲ 1` more for each layer; `bulk T C`: one for the term and one for each pivot in each layer.
* `grow_spec`: `2 ^ h` is more than `n` and `h ≤ lg n`.
* `capture_list`, `capture_cost`: all terms of all generations in use.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

open Steps
open DynLIS.CubeOuter (lg)

/-- **The terms and pivots of one term**, "all terms and all pivot occurrences across layers". -/
def bulk (T : TermKit) (C : Term) : ℕ := 1 + if T.high C then ((T.stand C).map fun l => (l.p₁ + 1 - l.p₀).toNat).sum else 0

/-- The pivots of an item. -/
def sizeOf' : Slot → ℕ
  | .inl _ => 0
  | .inr Q => Q.marks

/-- The item of a layer, of a flat term. -/
def layerItem (T : TermKit) (t : ℕ) (C : Term) (γ : ℕ) (l : StandLayer) : Item := (C, γ, .inr (layerOf T C γ l (T.leg (T.grab C t).val γ)))
def flatItem (n h : ℕ) (T : TermKit) (t : ℕ) (C : Term) : Item := (C, 0, .inl (flatOf n h C (T.mat (T.grab C t).val)))

variable {n h : ℕ} {T : TermKit} {t : ℕ} {C : Term}

/-! ### One term -/

theorem items_spec (G : T.Grab) : ∀ (E : List StandLayer) (γ : ℕ), (itemsT T C G γ E).cost = E.length + 1 ∧ (itemsT T C G γ E).val.length ≤ E.length ∧
    ((itemsT T C G γ E).val.map fun x => sizeOf' x.2.2 + 1).sum ≤ (E.map fun l => (l.p₁ + 1 - l.p₀).toNat).sum + E.length ∧
    ∀ x, x ∈ (itemsT T C G γ E).val ↔ ∃ i l, E[i]? = some l ∧ l.p₀ ≤ l.p₁ ∧ x = (C, γ + i, .inr (layerOf T C (γ + i) l (T.leg G (γ + i))))
  | [], γ => ⟨rfl, le_rfl, le_rfl, fun x => by simp [itemsT]⟩
  | l :: E, γ => by
    obtain ⟨a1, a2, a3, a4⟩ := items_spec G E (γ + 1)
    have e : (itemsT T C G γ (l :: E)).val = if l.p₀ ≤ l.p₁ then (C, γ, .inr (layerOf T C γ l (T.leg G γ))) :: (itemsT T C G (γ + 1) E).val else (itemsT T C G (γ + 1) E).val := by
      simp only [itemsT, val_bind, val_ite, val_pure]
    have m : (sizeOf' (.inr (layerOf T C γ l (T.leg G γ)) : Slot)) = (l.p₁ + 1 - l.p₀).toNat := rfl
    refine ⟨?_, ?_, ?_, fun x => ?_⟩
    · simp only [itemsT, cost_bind, cost_tick, cost_ite, cost_pure, ite_self, a1, List.length_cons]; omega
    · rw [e]; split_ifs <;> simp only [List.length_cons] <;> omega
    · rw [e]; split_ifs <;> simp only [List.map_cons, List.sum_cons, List.length_cons, m] <;> omega
    · have shift : (∃ i l', E[i]? = some l' ∧ l'.p₀ ≤ l'.p₁ ∧ x = (C, γ + 1 + i, .inr (layerOf T C (γ + 1 + i) l' (T.leg G (γ + 1 + i))))) ↔
          ∃ i l', (l :: E)[i + 1]? = some l' ∧ l'.p₀ ≤ l'.p₁ ∧ x = (C, γ + (i + 1), .inr (layerOf T C (γ + (i + 1)) l' (T.leg G (γ + (i + 1))))) := by
        simp only [List.getElem?_cons_succ, show ∀ i, γ + 1 + i = γ + (i + 1) from fun i => by ring]
      rw [e]
      constructor
      · intro hx
        split_ifs at hx with c
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨0, l, rfl, c, rfl⟩
          · obtain ⟨i, l', b⟩ := shift.1 ((a4 x).1 hx); exact ⟨i + 1, l', b⟩
        · obtain ⟨i, l', b⟩ := shift.1 ((a4 x).1 hx); exact ⟨i + 1, l', b⟩
      · rintro ⟨i, l', b1, b2, b3⟩
        cases i with
        | zero =>
          obtain rfl : l = l' := by simpa using b1
          rw [ite_eq_left b2]
          exact List.mem_cons.2 (Or.inl b3)
        | succ i =>
          have := (a4 x).2 (shift.2 ⟨i, l', b1, b2, b3⟩)
          split_ifs
          · exact List.mem_cons_of_mem _ this
          · exact this

theorem take_mem (x : Item) : x ∈ (takeT n h T t C).val ↔ (T.high C = false ∧ x = flatItem n h T t C) ∨ (T.high C = true ∧ ∃ γ l, (T.stand C)[γ]? = some l ∧ l.p₀ ≤ l.p₁ ∧ x = layerItem T t C γ l) := by
  simp only [takeT, val_bind, val_ite, val_pure]
  cases T.high C with
  | false => simp [flatItem]
  | true =>
    simp only [if_true, true_and, Bool.true_eq_false, false_and, false_or]
    rw [(items_spec _ _ _).2.2.2 x]
    simp only [zero_add]; rfl

/-- `q`: a bound for the number of layers. -/
theorem take_cost {q : ℕ} (hq : T.high C = true → (T.stand C).length ≤ q) : (takeT n h T t C).cost ≤ (T.grab C t).cost + q + 2 := by
  simp only [takeT, cost_bind, cost_tick, cost_ite, cost_pure]
  split_ifs with c
  · rw [(items_spec _ _ _).1]; have := hq c; omega
  · omega

theorem take_length {q : ℕ} (h1 : 1 ≤ q) (hq : T.high C = true → (T.stand C).length ≤ q) : (takeT n h T t C).val.length ≤ q := by
  simp only [takeT, val_bind, val_ite, val_pure]
  split_ifs with c
  · exact (items_spec _ _ _).2.1.trans (hq c)
  · exact h1

theorem take_weight {q : ℕ} (hq : T.high C = true → (T.stand C).length ≤ q) : ((takeT n h T t C).val.map fun x => sizeOf' x.2.2 + 1).sum ≤ (q + 1) * bulk T C := by
  simp only [takeT, val_bind, val_ite, val_pure, bulk]
  split_ifs with c
  · refine (items_spec _ _ _).2.2.1.trans ?_
    have := hq c
    generalize ((T.stand C).map fun l => (l.p₁ + 1 - l.p₀).toNat).sum = s
    nlinarith
  · simp [sizeOf']

/-! ### The logarithm -/

theorem grow_spec (n : ℕ) : ∀ (m h : ℕ), n < 2 ^ (h + m) → n < 2 ^ (growT n m h (2 ^ h)).val ∧ ((growT n m h (2 ^ h)).val ≤ h ∨ 2 ^ ((growT n m h (2 ^ h)).val - 1) ≤ n) ∧ h + (growT n m h (2 ^ h)).cost ≤ (growT n m h (2 ^ h)).val + 1
  | 0, h, hn => ⟨hn, Or.inl le_rfl, le_rfl⟩
  | m + 1, h, hn => by
    simp only [growT, val_bind, cost_bind, val_ite, cost_ite, cost_tick, val_pure, cost_pure]
    split_ifs with c
    · exact ⟨c, Or.inl le_rfl, by omega⟩
    · have e : 2 * 2 ^ h = 2 ^ (h + 1) := by ring
      obtain ⟨a1, a2, a3⟩ := grow_spec n m (h + 1) (by rwa [show h + 1 + m = h + (m + 1) by ring])
      rw [e]
      refine ⟨a1, Or.inr ?_, by omega⟩
      rcases a2 with a2 | a2
      · exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (not_lt.1 c)
      · exact a2

/-- The depth of the capture. -/
def depthOf (n : ℕ) : ℕ := (growT n (n + 1) 0 1).val

theorem depth_spec (n : ℕ) : n < 2 ^ depthOf n ∧ depthOf n ≤ lg n ∧ (growT n (n + 1) 0 1).cost ≤ depthOf n + 1 := by
  have a := grow_spec n (n + 1) 0 (by rw [zero_add]; exact (Nat.lt_succ_self n).trans (Nat.lt_two_pow_self))
  rw [pow_zero] at a
  obtain ⟨a1, a2, a3⟩ := a
  refine ⟨a1, ?_, by unfold depthOf; omega⟩
  have : (growT n (n + 1) 0 1).val = depthOf n := rfl
  rw [this] at a2
  rcases a2 with a2 | a2
  · exact a2.trans (Nat.zero_le _)
  · have := (Nat.le_log2 (by have : 0 < 2 ^ (depthOf n - 1) := by positivity
                             omega)).2 a2
    rw [Nat.log2_eq_log_two] at this
    have := Nat.log_mono_right (b := 2) (show n ≤ n + 2 by omega)
    unfold lg; omega

/-! ### All terms -/

/-- All items of the generations `V`. -/
def takeAll (n : ℕ) (T : TermKit) (t : ℕ) (V : List Gen) : List Item := V.flatMap fun g => g.terms.flatMap fun C => (takeT n (depthOf n) T t C).val

variable {L : LogKit}

theorem take_all : (bindT (fun g => bindT (takeT n (depthOf n) T t) g.terms) (L.all t).val).val = takeAll n T t (L.all t).val := by
  rw [bindT_val]; unfold takeAll; congr 1; funext g; exact bindT_val _ _

/-- **The value of a capture.** -/
theorem capture_val : (captureT n L T t).val.list.toList = takeAll n T t (L.all t).val ∧ (captureT n L T t).val.h = depthOf n ∧
    (captureT n L T t).val.exits = (Stab.fillT (depthOf n) exitsOf (takeAll n T t (L.all t).val) 0 .nil).val ∧ (captureT n L T t).val.cuts = (Stab.fillT (depthOf n) cutsOf (takeAll n T t (L.all t).val) 0 .nil).val :=
  ⟨(List.toList_toArray).trans take_all, rfl, congrArg (fun X => (Stab.fillT (depthOf n) exitsOf X 0 .nil).val) take_all, congrArg (fun X => (Stab.fillT (depthOf n) cutsOf X 0 .nil).val) take_all⟩

/-- The number of terms of the generations `V`, and the price of their direct data. -/
def numTerms (V : List Gen) : ℕ := (V.map fun g => g.terms.length).sum
def grabs (T : TermKit) (t : ℕ) (V : List Gen) : ℕ := (V.map fun g => (g.terms.map fun C => (T.grab C t).cost).sum).sum

theorem flat_length {α β : Type} (f : α → List β) (q : ℕ) (c : α → ℕ) : ∀ V : List α, (∀ a ∈ V, (f a).length ≤ c a * q) → (V.flatMap f).length ≤ (V.map c).sum * q
  | [], _ => by simp
  | a :: V, h => by
    have := flat_length f q c V fun b hb => h b (List.mem_cons_of_mem _ hb)
    have := h a List.mem_cons_self
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, Nat.add_mul]; omega

theorem terms_length {q : ℕ} (h1 : 1 ≤ q) (E : List Term) (hq : ∀ C ∈ E, T.high C = true → (T.stand C).length ≤ q) : (E.flatMap fun C => (takeT n h T t C).val).length ≤ E.length * q := by
  have := flat_length (fun C => (takeT n h T t C).val) q (fun _ => 1) E fun C hC => by rw [one_mul]; exact take_length h1 (hq C hC)
  rwa [sum_map_const', mul_one] at this

theorem all_length {q : ℕ} (h1 : 1 ≤ q) (V : List Gen) (hq : ∀ g ∈ V, ∀ C ∈ g.terms, T.high C = true → (T.stand C).length ≤ q) : (takeAll n T t V).length ≤ numTerms V * q :=
  flat_length (fun g : Gen => g.terms.flatMap fun C => (takeT n (depthOf n) T t C).val) q (fun g => g.terms.length) V fun g hg => terms_length h1 g.terms (hq g hg)

/-- **The price of a capture**: the direct data of all terms, and `≲ 1` for each term and each generation. -/
theorem capture_cost {q : ℕ} (h1 : 1 ≤ q) (hq : ∀ g ∈ (L.all t).val, ∀ C ∈ g.terms, T.high C = true → (T.stand C).length ≤ q) :
    (captureT n L T t).cost ≤ (L.all t).cost + grabs T t (L.all t).val + (8 * q * (lg n + 1) + 4) * numTerms (L.all t).val + 3 * (L.all t).val.length + lg n + 6 := by
  obtain ⟨-, d2, d3⟩ := depth_spec n
  have e : (captureT n L T t).cost = (growT n (n + 1) 0 1).cost + ((L.all t).cost + ((bindT (fun g => bindT (takeT n (depthOf n) T t) g.terms) (L.all t).val).cost + (((bindT (fun g => bindT (takeT n (depthOf n) T t) g.terms) (L.all t).val).val.length + 1) +
      ((Stab.fillT (depthOf n) exitsOf (bindT (fun g => bindT (takeT n (depthOf n) T t) g.terms) (L.all t).val).val 0 .nil).cost + ((Stab.fillT (depthOf n) cutsOf (bindT (fun g => bindT (takeT n (depthOf n) T t) g.terms) (L.all t).val).val 0 .nil).cost + 0))))) := rfl
  rw [e, take_all, bindT_cost]
  generalize hV : (L.all t).val = V at *
  have f1 := Stab.fill_cost exitsOf (depthOf n) (takeAll n T t V) 0 .nil
  have f2 := Stab.fill_cost cutsOf (depthOf n) (takeAll n T t V) 0 .nil
  have l1 := all_length (n := n) (t := t) h1 V hq
  have b : (V.map fun g => (bindT (takeT n (depthOf n) T t) g.terms).cost + (bindT (takeT n (depthOf n) T t) g.terms).val.length + 2).sum ≤ grabs T t V + ((3 * q + 4) * numTerms V + 3 * V.length) := by
    have e2 : grabs T t V + ((3 * q + 4) * numTerms V + 3 * V.length) = (V.map fun g => (g.terms.map fun C => (T.grab C t).cost).sum + ((3 * q + 4) * g.terms.length + 3)).sum := by
      rw [sum_map_add' (fun g : Gen => (g.terms.map fun C => (T.grab C t).cost).sum), sum_map_add' (fun g : Gen => (3 * q + 4) * g.terms.length), sum_map_mul', sum_map_const', mul_comm V.length]; rfl
    rw [e2]
    refine sum_map_le_sum_map fun g hg => ?_
    have i1 := terms_length (n := n) (h := depthOf n) (t := t) h1 g.terms (hq g hg)
    rw [bindT_cost, bindT_val]
    have i2 : (g.terms.map fun C => (takeT n (depthOf n) T t C).cost + (takeT n (depthOf n) T t C).val.length + 2).sum ≤ (g.terms.map fun C => (T.grab C t).cost).sum + g.terms.length * (2 * q + 4) := by
      rw [← sum_map_const', ← sum_map_add']
      refine sum_map_le_sum_map fun C hC => ?_
      have := take_cost (n := n) (h := depthOf n) (t := t) (hq g hg C hC)
      have := take_length (n := n) (h := depthOf n) (t := t) h1 (hq g hg C hC)
      omega
    have e2 : (3 * q + 4) * g.terms.length = g.terms.length * (2 * q + 4) + g.terms.length * q := by ring
    omega
  have f3 : (4 * depthOf n + 2) * (takeAll n T t V).length ≤ (4 * lg n + 2) * (numTerms V * q) := Nat.mul_le_mul (by omega) l1
  have e3 : (8 * q * (lg n + 1) + 4) * numTerms V = 2 * ((4 * lg n + 2) * (numTerms V * q)) + (4 * q + 4) * numTerms V := by ring
  have e4 : (4 * q + 4) * numTerms V = (3 * q + 4) * numTerms V + numTerms V * q := by ring
  omega

/-- **Which items there are.** -/
theorem mem_all {V : List Gen} {x : Item} : x ∈ takeAll n T t V ↔ ∃ g ∈ V, ∃ C ∈ g.terms, (T.high C = false ∧ x = flatItem n (depthOf n) T t C) ∨ (T.high C = true ∧ ∃ γ l, (T.stand C)[γ]? = some l ∧ l.p₀ ≤ l.p₁ ∧ x = layerItem T t C γ l) := by
  simp only [takeAll, List.mem_flatMap, take_mem]

theorem mem_term {V : List Gen} {x : Item} (h : x ∈ takeAll n T t V) : ∃ g ∈ V, x.1 ∈ g.terms := by
  obtain ⟨g, hg, C, hC, ⟨-, rfl⟩ | ⟨-, γ, l, -, -, rfl⟩⟩ := mem_all.1 h <;> exact ⟨g, hg, hC⟩

theorem sum_flat {α β : Type} (f : α → List β) (w : β → ℕ) : ∀ V : List α, ((V.flatMap f).map w).sum = (V.map fun a => ((f a).map w).sum).sum
  | [] => rfl
  | a :: V => by rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flat f w V, List.map_cons, List.sum_cons]

theorem count_flat {α β : Type} (f : α → List β) (p : β → Bool) : ∀ V : List α, (V.flatMap f).countP p = (V.map fun a => (f a).countP p).sum
  | [] => rfl
  | a :: V => by rw [List.flatMap_cons, List.countP_append, count_flat f p V, List.map_cons, List.sum_cons]

/-- **The weight of all items**, by terms. -/
theorem all_weight {q : ℕ} (V : List Gen) (hq : ∀ g ∈ V, ∀ C ∈ g.terms, T.high C = true → (T.stand C).length ≤ q) :
    ((takeAll n T t V).map fun x => sizeOf' x.2.2 + 1).sum ≤ (q + 1) * (V.map fun g => (g.terms.map (bulk T)).sum).sum := by
  unfold takeAll
  rw [sum_flat, ← sum_map_mul']
  refine sum_map_le_sum_map fun g hg => ?_
  rw [sum_flat, ← sum_map_mul']
  exact sum_map_le_sum_map fun C hC => take_weight (hq g hg C hC)

/-- **How many items have a property of their term.** -/
theorem all_count {q : ℕ} (h1 : 1 ≤ q) (V : List Gen) (hq : ∀ g ∈ V, ∀ C ∈ g.terms, T.high C = true → (T.stand C).length ≤ q) (p : Term → Bool) :
    (takeAll n T t V).countP (fun x => p x.1) ≤ q * (V.map fun g => g.terms.countP p).sum := by
  unfold takeAll
  rw [count_flat, ← sum_map_mul']
  refine sum_map_le_sum_map fun g hg => ?_
  rw [count_flat]
  have : g.terms.countP p = (g.terms.map fun C => if p C = true then 1 else 0).sum := by
    generalize g.terms = E
    induction E with
    | nil => rfl
    | cons C E ih => rw [List.countP_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [this, ← sum_map_mul']
  refine sum_map_le_sum_map fun C hC => ?_
  have name : ∀ x ∈ (takeT n (depthOf n) T t C).val, x.1 = C := fun x hx => by
    obtain ⟨-, rfl⟩ | ⟨-, γ, l, -, -, rfl⟩ := (take_mem x).1 hx <;> rfl
  split_ifs with c
  · rw [mul_one]; exact List.countP_le_length.trans (take_length h1 (hq g hg C hC))
  · rw [List.countP_eq_zero.2 fun x hx => by rw [name x hx]; exact c]; exact Nat.zero_le _

end RangeLIS.Curve.Ind
