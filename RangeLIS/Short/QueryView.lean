import RangeLIS.Short.QueryAsk

/-!
# lem:query: a question

**Paper:** `lem:query`: "We find the term in `≲ 1` time by going down the height tree."

* `ends_few'`: an end is in at most `ω²` terms.  `find_ok`: the term of the pair.  `gather_cost`.
* **`ask_ok`**: the answer is the score at the present date, for a right view and right records (`Recs`).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open Pass (Term Placed Tree)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

variable {b : ℕ} {W : Truth} {I : Place} {V : GView} {u D ω κ cφ cρ : ℕ} {fin : Prop} {Dom : ℤ → ℤ → Prop} {src : List PaperText.Below.Pt} {i₀ : ℤ}

theorem ends_few' (V' : V.Good W I u D ω κ cφ cρ fin Dom src i₀) {z : ℤ} (hz : I.d ≤ z ∧ z ≤ I.e) : (V.ends z).val.length ≤ ω * ω := by
  classical
  obtain ⟨P, T, hP⟩ := V'.tree
  obtain ⟨-, nd, he⟩ := V'.ends z hz.1 hz.2
  have mem : ∀ j ∈ (V.ends z).val, j ∈ V.all.val := fun j hj => by
    obtain ⟨t, h1, -⟩ := (he j).1 hj
    exact (V'.term j).2.1.2 (by rw [h1]; simp)
  have sub : (V.ends z).val.toFinset ⊆ (Finset.univ.filter fun t => (P t).End z).image Subtype.val := fun j hj => by
    have hj := List.mem_toFinset.1 hj
    obtain ⟨t, h1, h2⟩ := (he j).1 hj
    have := hP ⟨j, mem j hj⟩ t h1
    exact Finset.mem_image.2 ⟨⟨j, mem j hj⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [this]; exact h2, rfl⟩
  rw [← List.toFinset_card_of_nodup nd]
  refine ((Finset.card_le_card sub).trans Finset.card_image_le).trans ?_
  have sub2 : (Finset.univ.filter fun t => (P t).End z) ⊆ (Finset.range ω).biUnion fun e => Finset.univ.filter fun t => (P t).d = e ∧ (P t).End z := fun t ht => by
    exact Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 (T.depth t), by simpa using ht⟩
  refine (Finset.card_le_card sub2).trans ((Finset.card_biUnion_le_card_mul _ _ ω fun e _ => ?_).trans (by rw [Finset.card_range]))
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun t => (P t).d = e ∧ (P t).End z) with z' | ⟨s, hs⟩
  · rw [z']; simp
  · obtain ⟨s1, s2⟩ := (Finset.mem_filter.1 hs).2
    refine (Finset.card_le_card fun t ht => ?_).trans (T.few s)
    obtain ⟨t1, t2⟩ := (Finset.mem_filter.1 ht).2
    have i := T.inside s; have j := T.inside t
    have := T.disjoint t s (by rw [t1, s1])
    have := s2.1; have := s2.2; have := t2.1; have := t2.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rw [t1, s1], by omega⟩

theorem find_ok (hc : ∀ j, (V.term j).cost ≤ ω) (x : ℤ) : ∀ js : List ℕ, (∃ j ∈ js, ∃ τ, (V.term j).val = some τ ∧ τ.box.Site x) →
    (∃ j ∈ js, ∃ τ, (V.term j).val = some τ ∧ τ.box.Site x ∧ (findT V x js).val = some (j, τ)) ∧ (findT V x js).cost ≤ (ω + 1) * js.length + 1
  | [], h => by obtain ⟨j, hj, _⟩ := h; exact absurd hj List.not_mem_nil
  | i :: js, h => by
    have c := hc i
    have cost' : ∀ js : List ℕ, (findT V x js).cost ≤ (ω + 1) * js.length + 1 := fun js => by
      induction js with
      | nil => simp [findT]
      | cons j js ih =>
        have := hc j
        rw [List.length_cons, Nat.mul_succ]
        rcases e : (V.term j).val with _ | τ
        · simp only [findT, cost_bind, cost_tick, val_bind, e]; omega
        · simp only [findT, cost_bind, cost_tick, val_bind, e, cost_ite, cost_pure]; split_ifs <;> omega
    refine ⟨?_, cost' _⟩
    rcases e : (V.term i).val with _ | τ
    · obtain ⟨j, hj, τ, h1, h2⟩ := h
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [e] at h1; cases h1
      obtain ⟨⟨j', a, τ', b1, b2, b3⟩, -⟩ := find_ok hc x js ⟨j, hj, τ, h1, h2⟩
      exact ⟨j', List.mem_cons_of_mem _ a, τ', b1, b2, by simp only [findT, val_bind, e]; exact b3⟩
    · by_cases s : τ.box.X₀ ≤ x ∧ x ≤ τ.box.X₁
      · exact ⟨i, List.mem_cons_self, τ, e, s, by simp only [findT, val_bind, e, val_ite, if_pos s, val_pure]⟩
      · obtain ⟨j, hj, τ', h1, h2⟩ := h
        rcases List.mem_cons.1 hj with rfl | hj
        · rw [e] at h1; cases h1; exact absurd h2 s
        obtain ⟨⟨j', a, τ', b1, b2, b3⟩, -⟩ := find_ok hc x js ⟨j, hj, τ', h1, h2⟩
        exact ⟨j', List.mem_cons_of_mem _ a, τ', b1, b2, by simp only [findT, val_bind, e, val_ite, if_neg s]; exact b3⟩

theorem gather_cost {σ : Type} {view : σ → GView} {j : ℕ} : ∀ (k : ℕ) (hs : List σ), (∀ s ∈ hs, ((view s).term j).cost ≤ ω) → (gatherT view j k hs).cost ≤ (ω + 1) * (gatherT view j k hs).val.length + 1
  | 0, _, _ => by simp [gatherT]
  | k + 1, [], _ => by simp [gatherT]
  | k + 1, s :: hs, h => by
    have a := h s List.mem_cons_self
    have r := gather_cost (j := j) k hs fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
    simp only [gatherT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    rw [Nat.mul_succ]; omega

/-- **All records are right**: for each high term of the view. -/
def Recs {σ : Type} (view : σ → GView) (q : St σ) (W : Truth) (I : Place) (ω v u : ℕ) (V : GView) : Prop :=
  ∀ j τ ls, (V.term j).val = some τ → τ.body = .high ls → ∃ r, (q.tab.getT (2 * L W.n) (corner W.n τ.box)).val = some r ∧ r.born ≤ q.count ∧ RecOk W I τ.box ω q.ℓ v u ls r.lays (gatherT view j (q.count - r.born) q.hist).val

/-- The price of a question; `k` events in the present period, `c` in the finished periods. -/
def askC (n ω ℓ κ c φ ρ : ℕ) : ℕ := (ω + 1) * (ω * ω) + (ω + 1) * (c + 1) + 2 * ω + 2 * κ + ρ + 2 * L n + 8 + ω * oneC n ω ℓ κ c φ ρ

theorem oneC_mono {n ℓ c φ φ' ρ ρ' : ℕ} (h : φ ≤ φ') (h' : ρ ≤ ρ') : oneC n ω ℓ κ c φ ρ ≤ oneC n ω ℓ κ c φ' ρ' := by
  unfold oneC layerC Curve.linesC; gcongr

/-- **A question.** -/
theorem ask_ok {σ : Type} {view : σ → GView} {q : St σ} (hW : W.Ok b) (hI : I.Ok W) (hω : 1 ≤ ω) (V' : V.Good W I u D ω κ cφ cρ fin (Pairs I) src i₀) (hn : q.n = W.n) {v c : ℕ} (hc : u - v ≤ c)
    (R : Recs view q W I ω v u V) (cheap : ∀ s ∈ q.hist, ∀ j, ((view s).term j).cost ≤ ω) {k : ℕ} (hk : ∀ x y, seen W I u D x y ≤ k) {x z : ℤ} (h : Pairs I x z) :
    (askT view q V x z).val = transAt W I D x z ∧ (askT view q V x z).cost ≤ askC W.n ω q.ℓ κ c (cφ * k) (cρ * k) := by
  have xz : (I.d ≤ x ∧ x ≤ I.e) ∧ I.d ≤ z ∧ z ≤ I.e := ⟨⟨h.1, h.2.1.trans h.2.2⟩, h.1.trans h.2.1, h.2.2⟩
  obtain ⟨e1, e2, e3⟩ := V'.ends z xz.2.1 xz.2.2
  have few := ends_few' V' xz.2
  obtain ⟨j₀, ⟨τ₀, t1, t2, t3⟩, -⟩ := V'.part x z h
  obtain ⟨⟨j, hj, τ, a1, a2, a3⟩, f2⟩ := find_ok (fun j => (V'.term j).1) x (V.ends z).val ⟨j₀, (e3 j₀).2 ⟨τ₀, t1, t3⟩, τ₀, t1, t2⟩
  have f3 : (findT V x (V.ends z).val).cost ≤ (ω + 1) * (ω * ω) + 1 := f2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ few) 1)
  have hz : τ.box.End z := by obtain ⟨τ', b1, b2⟩ := (e3 j).1 hj; rw [a1] at b1; cases b1; exact b2
  have g := (V'.term j).2.2 τ a1
  have sk := hk τ.box.X₀ τ.box.C₁
  have p1 : cφ * seen W I u D τ.box.X₀ τ.box.C₁ ≤ cφ * k := Nat.mul_le_mul_left _ sk
  have p2 : cρ * seen W I u D τ.box.X₀ τ.box.C₁ ≤ cρ * k := Nat.mul_le_mul_left _ sk
  rcases hb : τ.body with sd | ls
  · have s := g.ord sd hb
    have feas : (Curve.full τ.box.X₀ τ.box.X₁ τ.box.C₀ τ.box.C₁).Feas x z := Curve.feas_full.2 ⟨a2, hz⟩
    obtain ⟨o1, o2⟩ := s.old x z feas
    obtain ⟨d1, d2⟩ := s.diff.points [(x, z)] (by intro y hy; rw [List.mem_singleton] at hy; subst hy; exact feas) (List.pairwise_singleton _ _)
    simp only [List.length_singleton] at d2
    constructor
    · simp only [askT, val_bind, a3, hb, val_pure, o1, d1, List.map_cons, List.headD_cons]; ring
    · simp only [askT, val_bind, cost_bind, cost_tick, a3, hb, cost_pure]
      unfold askC; omega
  · obtain ⟨r, r1, -, r2⟩ := R j τ ls a1 hb
    obtain ⟨h1, h2⟩ := high_ok hW hI hω g hb r2 hc a2 hz
    have h3 := h2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left ω (oneC_mono (κ := κ) (n := W.n) (ℓ := q.ℓ) (c := c) p1 p2)) 1)
    have len : (gatherT view j (q.count - r.born) q.hist).val.length ≤ c := by
      obtain ⟨u₀, k1, -, k2⟩ := r2
      have := k2.dates.2; omega
    have gc := (gather_cost (ω := ω) (view := view) (j := j) (q.count - r.born) q.hist fun s hs => cheap s hs j).trans (Nat.add_le_add_right (Nat.mul_le_mul_left (ω + 1) len) 1)
    have dc := Dic.getT_cost (2 * L W.n) (corner W.n τ.box) q.tab
    have e : (ω + 1) * (c + 1) = (ω + 1) * c + (ω + 1) := by ring
    constructor
    · simp only [askT, val_bind, a3, hb, hn, r1, val_pure, h1, Option.getD_some]
    · simp only [askT, val_bind, cost_bind, cost_tick, a3, hb, hn, r1, cost_pure]
      unfold askC; omega

end RangeLIS.Short.Query
