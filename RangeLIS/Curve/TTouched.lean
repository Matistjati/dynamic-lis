import RangeLIS.Curve.TServices

/-!
# T5: the list of the full lives and the list of the touched terms of the partial lives

**Paper:** `lem:dates`.

Everything is listed once, and nothing is missing.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open DynLIS.CubeOuter (lg)

variable {G : History} {w κ φ n : ℕ} {P : Term → ℕ} {Q : Services} {u t : ℕ}

/-- The full lives of the list `E`. -/
def fullsT (u : ℕ) (E : List Record) : Steps (List Record) := do
  let F ← filterL (isFull u) E
  uniqT (fun a : Record => a.1.name) F

theorem fullsT_spec (h : G.Good w) (hQ : Q.Good G n κ φ P) (hn : (t - u) * G.levels ≤ n) : let F := (fullsT u (logT Q u t).val).val
    (∀ a ∈ F, a.1 ∈ G.lives u t ∧ u ≤ a.1.birth ∧ a.1 ∉ G.V t) ∧ (∀ g ∈ G.lives u t, u ≤ g.birth → g ∉ G.V t → ∃ a ∈ F, a.1 = g) ∧ (F.map Prod.fst).Nodup ∧
      F.length ≤ (t - u) * G.levels ∧ (fullsT u (logT Q u t).val).cost ≤ 17 * lg n * ((t - u) * G.levels + 1) := by
  have hE := logT_length h hQ u t
  set E := (logT Q u t).val with hEdef
  have hlen : (E.filter (isFull u)).length ≤ E.length := List.length_filter_le _ _
  obtain ⟨i1, i2, i3, i4, i5⟩ := uniqT_spec (fun a : Record => a.1.name) (E.filter (isFull u)) (n := n) (by omega)
  have hv : (fullsT u E).val = (uniqT (fun a : Record => a.1.name) (E.filter (isFull u))).val := rfl
  have hc : (fullsT u E).cost = E.length + 1 + (uniqT (fun a : Record => a.1.name) (E.filter (isFull u))).cost := rfl
  have mem : ∀ a ∈ E.filter (isFull u), a.1 ∈ G.lives u t ∧ u ≤ a.1.birth ∧ a.1 ∉ G.V t := by
    intro a ha
    rw [List.mem_filter] at ha
    obtain ⟨s, hs, h1, h2, _⟩ := (mem_logT hQ).1 ha.1
    exact ⟨History.Good.mem_lives.2 ⟨s, hs, h1, h2⟩, (isFull_iff h hQ ha.1).1 ha.2⟩
  simp only
  rw [hv, hc]
  refine ⟨fun a ha => mem a (i1 a ha), fun g hg hb hnt => ?_, ?_, by omega, ?_⟩
  · obtain ⟨s, hs, h1, h2⟩ := History.Good.mem_lives.1 hg
    have ha : ((g, (Q.stop g t).val, s + 1) : Record) ∈ E := (mem_logT hQ).2 ⟨s, hs, h1, h2, rfl, rfl⟩
    have ha' : ((g, (Q.stop g t).val, s + 1) : Record) ∈ E.filter (isFull u) := List.mem_filter.2 ⟨ha, (isFull_iff h hQ ha).2 ⟨hb, hnt⟩⟩
    obtain ⟨a, h3, h4⟩ := i2 _ ha'
    refine ⟨a, h3, ?_⟩
    obtain ⟨s', _, h5, _⟩ := History.Good.mem_lives.1 (mem a (i1 a h3)).1
    exact h.names s' s _ h5 _ h1 h4
  · refine List.Nodup.of_map Gen.name ?_
    rw [List.map_map]; exact i3
  · have hl := lg_one_le n
    have e1 : 16 * lg n * ((E.filter (isFull u)).length + 1) ≤ 16 * lg n * ((t - u) * G.levels + 1) := Nat.mul_le_mul_left _ (by omega)
    have e2 : 1 * ((t - u) * G.levels + 1) ≤ lg n * ((t - u) * G.levels + 1) := Nat.mul_le_mul_right _ hl
    have e3 : 17 * lg n * ((t - u) * G.levels + 1) = 16 * lg n * ((t - u) * G.levels + 1) + lg n * ((t - u) * G.levels + 1) := by ring
    omega

/-- The term `C` of `g` has seen an event of the piece of `g`. -/
def Seen (G : History) (u t : ℕ) (g : Gen) (C : Term) : Prop := C ∈ g.terms ∧ ∃ s ∈ Finset.Ico u t, g ∈ G.V s ∧ C.dom.Sees (G.y (s + 1))

theorem Seen.sees (h : G.Good w) {s : ℕ} {g : Gen} (hg : g ∈ G.V s) {C : Term} (hC : C ∈ g.terms) {y : ℤ} (hy : C.dom.Sees y) : g.dom.Sees y := by
  have hc := h.cut s g hg
  have hp := hc.proper C hC
  have := hc.sub C hC C.dom.r₁ C.dom.c₂ ⟨⟨⟨le_rfl, hp.1.1⟩, hp.1.2, le_rfl⟩, hp.2.1.trans hp.1.2⟩
  exact this.1.sees hy.1 hy.2

/-- A list of touched terms: `K` says which lives count. -/
structure Listed (G : History) (u t : ℕ) (K : Gen → Bool → Prop) (J : List Touched) : Prop where
  mem : ∀ j ∈ J, K j.g j.back ∧ Seen G u t j.g j.C
  all : ∀ g b C, K g b → Seen G u t g C → ∃ j ∈ J, j.g = g ∧ j.C = C
  once : (J.map fun j => j.C.name).Nodup

/-- The common part of `touchesT` and `changedT`: the terms that saw the events of the chosen records, each once. -/
theorem listed_of (h : G.Good w) (hQ : Q.Good G n κ φ P) (hn : (t - u) * G.levels * w ≤ n) {p : Record → Bool} {b : Record → Bool} {K : Gen → Bool → Prop}
    (hp : ∀ a ∈ (logT Q u t).val, p a = true ↔ K a.1 (b a)) (hK : ∀ g c c', K g c → K g c' → c = c') (hb : ∀ s g, b (g, (Q.stop g t).val, s) = b (g, (Q.stop g t).val, 0))
    (hK' : ∀ g c, K g c → ∀ s ∈ Finset.Ico u t, g ∈ G.V s → K g (b (g, (Q.stop g t).val, 0))) :
    let J₀ := bindT (fun a : Record => do let Cs ← Q.hit a.1 (G.y a.2.2); mapL (fun C => (⟨a.1, C, b a⟩ : Touched)) Cs) ((logT Q u t).val.filter p)
    let J := uniqT (fun j : Touched => j.C.name) J₀.val
    Listed G u t K J.val ∧ J.val.length ≤ (t - u) * G.levels * w ∧ J₀.cost + J.cost ≤ (κ + 19) * lg n * ((t - u) * G.levels * (w + 1) + 1) := by
  intro J₀ J
  have hE := logT_length h hQ u t
  have hf : ((logT Q u t).val.filter p).length ≤ (logT Q u t).val.length := List.length_filter_le _ _
  have hhit : ∀ a ∈ (logT Q u t).val.filter p, (Q.hit a.1 (G.y a.2.2)).val = a.1.terms.filter (fun C => decide (C.dom.Sees (G.y a.2.2))) ∧ (Q.hit a.1 (G.y a.2.2)).cost ≤ κ * (w + 1) ∧
      (Q.hit a.1 (G.y a.2.2)).val.length ≤ w := by
    intro a ha
    obtain ⟨s, _, h1, _⟩ := (mem_logT hQ).1 (List.mem_filter.1 ha).1
    obtain ⟨q1, q2⟩ := hQ.hit s a.1 (G.y a.2.2) h1
    have q3 := (h.cut s a.1 h1).few (G.y a.2.2)
    rw [List.countP_eq_length_filter, ← q1] at q3
    exact ⟨q1, q2.trans (Nat.mul_le_mul_left _ (by omega)), q3⟩
  have hv : J₀.val = ((logT Q u t).val.filter p).flatMap fun a => (Q.hit a.1 (G.y a.2.2)).val.map fun C => (⟨a.1, C, b a⟩ : Touched) := bindT_val _ _
  have hlen : J₀.val.length ≤ (t - u) * G.levels * w := by
    rw [hv, List.length_flatMap]
    refine (sum_map_const_le (B := w) fun a ha => ?_).trans (Nat.mul_le_mul_right _ (by omega))
    rw [List.length_map]; exact (hhit a ha).2.2
  obtain ⟨i1, i2, i3, i4, i5⟩ := uniqT_spec (fun j : Touched => j.C.name) J₀.val (n := n) (by omega)
  have mem : ∀ j ∈ J₀.val, K j.g j.back ∧ Seen G u t j.g j.C := by
    intro j hj
    rw [hv, List.mem_flatMap] at hj
    obtain ⟨a, ha, hj⟩ := hj
    rw [(hhit a ha).1, List.mem_map] at hj
    obtain ⟨C, hC, rfl⟩ := hj
    rw [List.mem_filter, decide_eq_true_eq] at hC
    have ha' := List.mem_filter.1 ha
    obtain ⟨s, hs, h1, _, _, h4⟩ := (mem_logT hQ).1 ha'.1
    exact ⟨(hp a ha'.1).1 ha'.2, hC.1, s, hs, h1, by rw [← h4]; exact hC.2⟩
  refine ⟨⟨fun j hj => mem j (i1 j hj), fun g c C hg hS => ?_, i3⟩, i4.trans hlen, ?_⟩
  · obtain ⟨hC, s, hs, h1, h2⟩ := hS
    have ha : ((g, (Q.stop g t).val, s + 1) : Record) ∈ (logT Q u t).val := (mem_logT hQ).2 ⟨s, hs, h1, Seen.sees h h1 hC h2, rfl, rfl⟩
    have ha' : ((g, (Q.stop g t).val, s + 1) : Record) ∈ (logT Q u t).val.filter p := List.mem_filter.2 ⟨ha, (hp _ ha).2 (by rw [hb]; exact hK' g c hg s hs h1)⟩
    have hj : (⟨g, C, b (g, (Q.stop g t).val, s + 1)⟩ : Touched) ∈ J₀.val := by
      rw [hv, List.mem_flatMap]
      refine ⟨_, ha', ?_⟩
      rw [(hhit _ ha').1, List.mem_map]
      exact ⟨C, List.mem_filter.2 ⟨hC, by simpa using h2⟩, rfl⟩
    obtain ⟨j, h3, h4⟩ := i2 _ hj
    obtain ⟨_, hS', s', _, h5, _⟩ := mem j (i1 j h3)
    obtain ⟨h6, h7⟩ := h.terms s' s _ h5 _ h1 _ hS' _ hC h4
    exact ⟨j, h3, h6, h7⟩
  · have hl := lg_one_le n
    have c1 : J₀.cost ≤ (t - u) * G.levels * (κ * (w + 1) + 2 * w + 3) + 1 := by
      show (bindT _ _).cost ≤ _
      rw [bindT_cost]
      refine Nat.add_le_add_right ((sum_map_const_le (B := κ * (w + 1) + 2 * w + 3) fun a ha => ?_).trans (Nat.mul_le_mul_right _ (by omega))) 1
      have := hhit a ha
      simp only [cost_bind, cost_mapL, val_bind, val_mapL, List.length_map]
      omega
    set K₁ := (t - u) * G.levels with hK₁
    have c2 : 16 * lg n * (J₀.val.length + 1) ≤ 16 * lg n * (K₁ * (w + 1) + 1) := Nat.mul_le_mul_left _ (by nlinarith)
    have c3 : K₁ * (κ * (w + 1) + 2 * w + 3) + 1 ≤ (κ + 3) * (K₁ * (w + 1) + 1) := by nlinarith [Nat.zero_le (K₁ * w), Nat.zero_le (K₁ * (w + 1))]
    have c4 : 1 * ((κ + 3) * (K₁ * (w + 1) + 1)) ≤ lg n * ((κ + 3) * (K₁ * (w + 1) + 1)) := Nat.mul_le_mul_right _ hl
    have c5 : (κ + 19) * lg n * (K₁ * (w + 1) + 1) = lg n * ((κ + 3) * (K₁ * (w + 1) + 1)) + 16 * lg n * (K₁ * (w + 1) + 1) := by ring
    have : J.cost ≤ 16 * lg n * (J₀.val.length + 1) := i5
    omega

/-- **The touched terms of the partial lives.** -/
theorem touchesT_spec (h : G.Good w) (hQ : Q.Good G n κ φ P) (hn : (t - u) * G.levels * w ≤ n) : let r := touchesT Q G.y u (logT Q u t).val
    Listed G u t (PartOf G u t) r.val ∧ r.val.length ≤ (t - u) * G.levels * w ∧ r.cost ≤ (κ + 20) * lg n * ((t - u) * G.levels * (w + 1) + 1) := by
  have key := listed_of h hQ hn (p := isPart u) (b := fun a => a.2.1.isSome) (K := PartOf G u t) (fun a ha => isPart_iff h hQ ha)
    (fun g c c' h1 h2 => by
      rcases h1.kind with a | a <;> rcases h2.kind with b | b
      · rw [a.1, b.1]
      · exact absurd b.2.1 a.2.1
      · exact absurd a.2.1 b.2.1
      · rw [a.1, b.1]) (fun _ _ => rfl)
    (fun g c h1 s hs hg => by
      refine ⟨⟨s, hs, hg⟩, ?_⟩
      have := (stop_spec h hQ hs hg).1
      rcases h1.kind with a | a
      · exact Or.inl ⟨this.2 a.2.1, a.2⟩
      · exact Or.inr ⟨by have := mt this.1 (not_not.2 a.2.1); simpa using this, a.2⟩)
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨k1, k2, ?_⟩
  have hE := logT_length h hQ u t
  have hl := lg_one_le n
  have hc : (touchesT Q G.y u (logT Q u t).val).cost = (logT Q u t).val.length + 1 + _ := rfl
  rw [hc]
  have e1 : 1 * ((t - u) * G.levels * (w + 1) + 1) ≤ lg n * ((t - u) * G.levels * (w + 1) + 1) := Nat.mul_le_mul_right _ hl
  have e2 : (t - u) * G.levels ≤ (t - u) * G.levels * (w + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : (κ + 20) * lg n * ((t - u) * G.levels * (w + 1) + 1) = (κ + 19) * lg n * ((t - u) * G.levels * (w + 1) + 1) + lg n * ((t - u) * G.levels * (w + 1) + 1) := by ring
  simp only [cost_bind, val_filterL] at k3 ⊢
  omega

end RangeLIS.Curve
