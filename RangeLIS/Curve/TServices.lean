import RangeLIS.Curve.TPut

/-!
# T5: what the services must do, and the list of the touched lives and terms

**Paper:** `lem:dates`.

`Services.Good`: the answers of T1–T3 with their prices.  `logT` lists the events of `(u, t]` with the generations that saw them.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat)
open DynLIS.CubeOuter (lg)

/-- A screen of the change `D` for at most `n` ordered boxes inside `R`, with `k` events: at most `φ k` flags, price `κ (m + 1 + p + k)`. -/
def Tests (n : ℕ) (f : List Box → Steps (List (Option ℤ))) (R : Box) (D : Mat) (κ φ p k : ℕ) : Prop :=
  ∀ L : List Box, L.length ≤ n → Ordered L → (∀ b ∈ L, b.Proper ∧ b.Within R) →
    List.Forall₂ (Sure D) L (f L).val ∧ (f L).val.countP Option.isNone ≤ φ * k ∧ (f L).cost ≤ κ * (L.length + 1 + p + k)

/-- `κ` is one reading, `φ` the flags of a screen for each event, `P` the allowance `P_C` of a term. -/
structure Services.Good (Q : Services) (G : History) (n κ φ : ℕ) (P : Term → ℕ) : Prop where
  path : ∀ s, (Q.path (s + 1)).val = (G.V s).filter (fun g => decide (g.dom.Sees (G.y (s + 1)))) ∧ (Q.path (s + 1)).cost ≤ κ * ((Q.path (s + 1)).val.length + 1)
  stop : ∀ s t g, s ≤ t → g ∈ G.V s → (∀ v, (Q.stop g t).val = some v → v ≤ t ∧ G.Ends g v) ∧ ((Q.stop g t).val = none → g ∈ G.V t) ∧ (Q.stop g t).cost ≤ κ
  hit : ∀ s g y, g ∈ G.V s → (Q.hit g y).val = g.terms.filter (fun C => decide (C.dom.Sees y)) ∧ (Q.hit g y).cost ≤ κ * ((Q.hit g y).val.length + 1)
  /-- the stored index of a completed life is an exact test on every proper box inside the region, all integer pairs of the box included -/
  index : ∀ g v, G.Ends g v → ExactOn (Q.index g) g.dom (fun x j => G.T v x j - G.T g.birth x j) κ
  /-- from the retirement `v` back to a date `s` of the life -/
  back : ∀ g v s C, G.Ends g v → g.birth ≤ s → s ≤ v → C ∈ g.terms →
    Tests n (Q.back g C s) C.dom (fun x j => G.T s x j - G.T v x j) κ φ (P C) (G.count C.dom s v)
  /-- from the birth to a date `s` of the life -/
  fwd : ∀ g s C, g ∈ G.V s → C ∈ g.terms → Tests n (Q.fwd g C s) C.dom (fun x j => G.T s x j - G.T g.birth x j) κ φ (P C) (G.count C.dom g.birth s)

variable {G : History} {w n κ φ : ℕ} {P : Term → ℕ} {Q : Services} {u t : ℕ}

theorem one_le_levels (G : History) : 1 ≤ G.levels := Nat.succ_le_succ (Nat.zero_le _)

theorem range_shift (u k : ℕ) : List.range' (u + 1) k = (List.range' u k).map (· + 1) := by
  rw [show (fun x => x + 1) = (fun x => 1 + x) from funext fun x => Nat.add_comm _ _, List.map_add_range', Nat.add_comm]

theorem mem_range_iff {u t s : ℕ} : s ∈ List.range' u (t - u) ↔ s ∈ Finset.Ico u t := by rw [List.mem_range'_1, Finset.mem_Ico]; omega

theorem logT_val (hQ : Q.Good G n κ φ P) (u t : ℕ) : (logT Q u t).val =
    (List.range' u (t - u)).flatMap fun s => ((G.V s).filter fun g => decide (g.dom.Sees (G.y (s + 1)))).map fun g => (g, (Q.stop g t).val, s + 1) := by
  unfold logT
  rw [bindT_val, range_shift, List.flatMap_map]
  congr 1; funext s
  simp only [val_bind, val_traverseL, val_pure, (hQ.path s).1]

/-- "Enumerate touched generations … by the event records." -/
theorem mem_logT (hQ : Q.Good G n κ φ P) {a : Record} : a ∈ (logT Q u t).val ↔
    ∃ s ∈ Finset.Ico u t, a.1 ∈ G.V s ∧ a.1.dom.Sees (G.y (s + 1)) ∧ a.2.1 = (Q.stop a.1 t).val ∧ a.2.2 = s + 1 := by
  rw [logT_val hQ]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_range_iff]
  constructor
  · rintro ⟨s, hs, g, ⟨h1, h2⟩, rfl⟩; exact ⟨s, hs, h1, h2, rfl, rfl⟩
  · rintro ⟨s, hs, h1, h2, h3, h4⟩; exact ⟨s, hs, a.1, ⟨h1, h2⟩, by rw [← h3, ← h4]⟩

theorem sum_map_le {α : Type} {f g : α → ℕ} {L : List α} (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

theorem sum_map_const_le {α : Type} {f : α → ℕ} {L : List α} {B : ℕ} (h : ∀ a ∈ L, f a ≤ B) : (L.map f).sum ≤ L.length * B := by
  refine (sum_map_le (g := fun _ => B) h).trans ?_
  simp

theorem logT_length (h : G.Good w) (hQ : Q.Good G n κ φ P) (u t : ℕ) : (logT Q u t).val.length ≤ (t - u) * G.levels := by
  rw [logT_val hQ, List.length_flatMap]
  refine (sum_map_const_le (B := G.levels) fun s _ => ?_).trans (by simp)
  rw [List.length_map, ← List.countP_eq_length_filter]
  exact h.path_length s _

theorem logT_cost (h : G.Good w) (hQ : Q.Good G n κ φ P) (u t : ℕ) : (logT Q u t).cost ≤ 5 * (κ + 1) * ((t - u) * G.levels + 1) := by
  unfold logT
  rw [bindT_cost, range_shift, List.map_map]
  have hl := one_le_levels G
  have key : ∀ s ∈ List.range' u (t - u), (((fun a => ((do let gs ← Q.path a; traverseL (fun g => do let v ← Q.stop g t; return (g, v, a)) gs : Steps (List Record))).cost +
      ((do let gs ← Q.path a; traverseL (fun g => do let v ← Q.stop g t; return (g, v, a)) gs : Steps (List Record))).val.length + 2) ∘ fun x => x + 1) s) ≤ 5 * (κ + 1) * G.levels := by
    intro s hs
    rw [mem_range_iff, Finset.mem_Ico] at hs
    obtain ⟨p1, p2⟩ := hQ.path s
    have p3 := h.path_length s (G.y (s + 1))
    rw [List.countP_eq_length_filter, ← p1] at p3
    have p4 := cost_traverseL_le (fun g => (do let v ← Q.stop g t; return (g, v, s + 1) : Steps Record)) (Q.path (s + 1)).val κ fun g hg => by
      rw [p1, List.mem_filter] at hg
      have := (hQ.stop s t g hs.2.le hg.1).2.2
      simpa using this
    simp only [Function.comp, cost_bind, val_bind, val_traverseL, List.length_map] at p4 ⊢
    generalize (Q.path (s + 1)).val.length = p at *
    have e1 : κ * (p + 1) ≤ κ * (G.levels + 1) := Nat.mul_le_mul_left _ (by omega)
    have e2 : (κ + 1) * p ≤ (κ + 1) * G.levels := Nat.mul_le_mul_left _ p3
    nlinarith
  have := sum_map_const_le key
  rw [List.length_range'] at this
  have e : (t - u) * (5 * (κ + 1) * G.levels) + 1 ≤ 5 * (κ + 1) * ((t - u) * G.levels + 1) := by nlinarith
  omega

/-! ### Kinds of a record -/

/-- What the closing date says. -/
theorem stop_spec (h : G.Good w) (hQ : Q.Good G n κ φ P) {s : ℕ} {g : Gen} (hs : s ∈ Finset.Ico u t) (hg : g ∈ G.V s) :
    ((Q.stop g t).val.isSome = true ↔ g ∉ G.V t) ∧ (g ∉ G.V t → ∃ v, G.Ends g v ∧ v ≤ t ∧ G.last g t = v) := by
  rw [Finset.mem_Ico] at hs
  obtain ⟨h1, h2, _⟩ := hQ.stop s t g hs.2.le hg
  have key : ∀ v, (Q.stop g t).val = some v → g ∉ G.V t := fun v hv => h.ends_out (h1 v hv).2 (h1 v hv).1
  refine ⟨⟨fun hv => ?_, fun hn => ?_⟩, fun hn => ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hv; exact key v hv
  · by_contra hc
    rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hc
    exact hn (h2 hc)
  · obtain ⟨v, he, _, hv⟩ := h.ends_exists hs.2.le hg hn
    exact ⟨v, he, hv, h.last_ends he hv⟩

/-- The two kinds of partial lives and their piece. -/
structure PartOf (G : History) (u t : ℕ) (g : Gen) (back : Bool) : Prop where
  ex : ∃ s ∈ Finset.Ico u t, g ∈ G.V s
  kind : (back = true ∧ g ∉ G.V t ∧ g.birth < u) ∨ (back = false ∧ g ∈ G.V t ∧ u < g.birth)

theorem isPart_iff (h : G.Good w) (hQ : Q.Good G n κ φ P) {a : Record} (ha : a ∈ (logT Q u t).val) : isPart u a = true ↔ PartOf G u t a.1 a.2.1.isSome := by
  obtain ⟨s, hs, h1, _, h3, _⟩ := (mem_logT hQ).1 ha
  have hk := (stop_spec h hQ hs h1).1
  unfold isPart
  rw [h3]
  by_cases hv : (Q.stop a.1 t).val.isSome = true
  · rw [if_pos hv, decide_eq_true_eq]
    exact ⟨fun hb => ⟨⟨s, hs, h1⟩, Or.inl ⟨hv, hk.1 hv, hb⟩⟩, fun hp => by
      rcases hp.kind with h | h
      · exact h.2.2
      · rw [hv] at h; exact absurd h.1 (by simp)⟩
  · rw [if_neg hv, decide_eq_true_eq]
    exact ⟨fun hb => ⟨⟨s, hs, h1⟩, Or.inr ⟨by simpa using hv, by by_contra hc; exact hv (hk.2 hc), hb⟩⟩, fun hp => by
      rcases hp.kind with h | h
      · exact absurd h.1 hv
      · exact h.2.2⟩

theorem isFull_iff (h : G.Good w) (hQ : Q.Good G n κ φ P) {a : Record} (ha : a ∈ (logT Q u t).val) : isFull u a = true ↔ u ≤ a.1.birth ∧ a.1 ∉ G.V t := by
  obtain ⟨s, hs, h1, _, h3, _⟩ := (mem_logT hQ).1 ha
  rw [isFull, Bool.and_eq_true, decide_eq_true_eq, h3, (stop_spec h hQ hs h1).1]

end RangeLIS.Curve
