import RangeLIS.Short.GroupHigh

/-!
# Short proof: one high term, edges and one layer

**Paper:** `sec:contacts`, (eq:edge-contacts), and `lem:group-points`, "The layers whose value and site are these report their pivot."

* `HighSit`: a high term between the save and now; `Visit.Ok`: a right pair for it.
* `loU`, `upU`: the contacts that the layer needs exist (`loUse`, `upUse` of the contract).
* `col_spec`: a column in all layers, and which layers hit.
* `edgeLo_spec`, `edgeHi_spec`; `lay_facts`: what the answer of a layer says.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Short.Pass
open OldRow (Old Req)

/-- **A high term** with `Q` layers on the names `a … b`. -/
structure HighSit {τ : Type} {Q : ℕ} (K : Fin Q → LayDesk τ) (t : Term) (Go G : Group) (a b : ℤ) (nF nT : ℕ) (lo l : Fin Q → Layer) (κ φ ρ w M : ℕ) : Prop where
  ok : G.Ok
  inn : t.In G.h₀ G.h₁
  ends : t.C₀ ≤ t.C₁
  names : G.i₀ ≤ a ∧ a ≤ b ∧ b ≤ G.i₁
  lay : ∀ q, LaySit (K q) t a b nF nT Go.F G.F Go.T G.T (lo q) (l q) κ φ ρ
  num : ∀ q, (K q).q = q.1
  /-- some layer hits each pair (def:dense) -/
  hit : ∀ x z, t.Site x → t.End z → ∃ q, (l q).Hits G.T x z
  one : 1 ≤ κ
  dp : Deep w M (nF + nT + nT)
  size : t.X₁ - t.X₀ ≤ M ∧ ∀ q, (l q).W ≤ M

/-- Name, end, site of a solved pair. -/
def trip (r : Rep) : ℤ × ℤ × ℤ := (r.i, r.z, r.x)

/-- **A right pair** for a term; `First q x z p`: `p` is the first contact of `(x,z)` in the layer `q`. -/
structure Visit.Ok (t : Term) (Go G : Group) (a b : ℤ) (First : ℕ → ℤ → ℤ → ℤ → Prop) (v : Visit) : Prop where
  name : a ≤ v.i ∧ v.i ≤ b
  fin : t.End v.z
  lo : G.Below (v.lo.map trip) v.i v.z
  up : G.Above (v.up.map trip) v.i v.z
  cut : v.xl = cutLow t (v.lo.map trip) ∧ v.xh = cutHigh t (v.up.map trip)
  meets : ∃ s, t.Site s ∧ Pass.Within (v.lo.map trip) (v.up.map trip) s
  runs : Splits (fun x => G.F v.i x - Go.F v.i x) v.xh v.xl v.runs
  rl : ∀ r ∈ v.lo, t.Site r.x → t.C₀ ≤ r.z → ∀ q p, v.rl.getD q none = some p → First q r.x r.z p
  ru : ∀ r ∈ v.up, t.Site r.x → r.z ≤ t.C₁ → ∀ q p, v.ru.getD q none = some p → First q r.x r.z p

/-- The order of the pairs, with a solved pair between two of them, or two such in order. -/
def Visit.Before (v v' : Visit) : Prop := v.i ≤ v'.i ∧ v.z ≤ v'.z ∧ ∃ r ∈ v.up, ∃ r' ∈ v'.lo, r.i ≤ r'.i ∧ r.z ≤ r'.z

/-- The needed contact at the lower neighbour exists. -/
def loU (l : Layer) (T : Mat) (t : Term) (v : Visit) (q : ℕ) : Prop := ∀ r ∈ v.lo, t.Site r.x → if t.C₀ ≤ r.z then ∃ p, v.rl.getD q none = some p else l.Hits T r.x t.C₀
/-- The needed contact at the upper neighbour exists. -/
def upU (l : Layer) (T : Mat) (t : Term) (v : Visit) (q : ℕ) : Prop := ∀ r ∈ v.up, t.Site r.x → if r.z ≤ t.C₁ then ∃ p, v.ru.getD q none = some p else l.Hits T r.x t.C₁

section
variable {τ : Type} {Q : ℕ} {K : Fin Q → LayDesk τ} {t : Term} {Go G : Group} {a b : ℤ} {nF nT : ℕ} {lo l : Fin Q → Layer} {κ φ ρ w M : ℕ}

/-- The end of the column. -/
def cend (t : Term) (last : Bool) : ℤ := if last then t.C₁ else t.C₀

theorem cend_end (h : t.C₀ ≤ t.C₁) (last : Bool) : t.End (cend t last) := by unfold cend Term.End; split_ifs <;> omega

/-- **One column in one layer.** -/
theorem colT_spec (H : HighSit K t Go G a b nF nT lo l κ φ ρ w M) (last : Bool) {n : ℕ} {xs : Fin n → ℤ} (hx : ∀ i, t.Site (xs i)) (up' : ∀ i j, i < j → xs i ≤ xs j) (len : n ≤ M) (q : Fin Q) :
    ∃ c : Fin n → Option (ℤ × ℤ), (colT t w last (List.ofFn xs) (K q)).val = List.ofFn c ∧ (∀ i, (c i = none ↔ (l q).W < 1) ∧ ∀ u ∈ c i, Answer 1 (l q).W (cend t last) (l q).fl (l q).sl (xs i) u) ∧
      (colT t w last (List.ofFn xs) (K q)).cost ≤ big w * pay κ (2 + n + φ) ρ + 2 * n + 2 := by
  have L := H.lay q
  have eW := L.W.2
  unfold colT
  by_cases h : (K q).W < 1
  · rw [if_pos h]
    refine ⟨fun _ => none, by simp only [val_mapL, List.map_ofFn]; rfl, fun i => ⟨⟨fun _ => by omega, fun _ => rfl⟩, by simp⟩, by simp only [cost_mapL, List.length_ofFn]; omega⟩
  · rw [if_neg h]
    have W1 : 1 ≤ (l q).W := by omega
    have sz := H.dp.size
    have sz' : (2 * (M : ℤ) + 2) ≤ 2 ^ w := by exact_mod_cast sz
    have e := cend_end H.ends last
    have C : Column t.X₀ t.X₁ 1 (l q).W t.C₀ t.C₁ (cend t last) (lo q).fl (l q).fl (lo q).sl (l q).sl (K q).qa (K q).qc ((K q).edge last) w κ φ ρ κ := by
      refine ⟨W1, e, ord_iff.1 L.okN.fst, L.qa, L.qc, fun x x1 x2 => ?_, by have := H.size.2 q; omega⟩
      have := L.edge W1 x ⟨x1, x2⟩
      cases last
      · exact this.1
      · exact this.2
    obtain ⟨h1, h2⟩ := oneCol_spec C (xs := List.ofFn xs) (d := w) (fun x hx' => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx'; exact hx i) (pairwise_ofFn'.2 up') (by rw [List.length_ofFn]; omega)
    have ce : (if last = true then t.C₁ else t.C₀) = cend t last := rfl
    rw [ce, eW]
    simp only [val_bind, cost_bind, val_mapL, cost_mapL]
    obtain ⟨u, hu, h3⟩ := forall_ofFn h1
    rw [List.length_ofFn] at h2
    refine ⟨fun i => some (u i), by rw [hu, List.map_ofFn]; rfl, fun i => ⟨by simp; omega, fun v hv => by obtain rfl := Option.some.inj hv; exact h3 i⟩, ?_⟩
    have p := colN_pay H.one n φ ρ w
    unfold colN at p
    rw [hu, List.length_ofFn]
    omega

/-- **Which layers hit at a column.** -/
theorem col_hits (H : HighSit K t Go G a b nF nT lo l κ φ ρ w M) (last : Bool) {x : ℤ} (hx : t.Site x) {c : Fin Q → Option (ℤ × ℤ)} (hc : ∀ q, (c q = none ↔ (l q).W < 1) ∧ ∀ u ∈ c q, Answer 1 (l q).W (cend t last) (l q).fl (l q).sl x u) (q : Fin Q) (p : ℤ) :
    hitF (c q) ((List.finRange Q).foldr (fun x r => maxF (c x) r) none) = some p ↔ (l q).First G.T x (cend t last) p := by
  have e := cend_end H.ends last
  have le : ∀ q, ∀ u ∈ c q, u.1 ≤ G.T x (cend t last) ∧ 1 ≤ u.2 ∧ u.2 ≤ (l q).W := fun q u hu => by
    obtain ⟨h1, h2⟩ := (hc q).2 u hu
    exact ⟨by rw [h2]; exact (H.lay q).okN.offer x u.2 _ hx h1.1.1.1 h1.1.1.2 e, h1.1.1⟩
  rw [hit_iff (m := G.T x (cend t last)) (fun q _ u hu => (le q u hu).1)]
  · constructor
    · rintro ⟨u, h1, rfl, h2⟩
      obtain ⟨h3, h4⟩ := (hc q).2 u h1
      have := le q u h1
      refine ⟨⟨this.2, by omega⟩, fun r hr => h3.2 r ⟨hr.1, fun y y1 y2 => ?_⟩⟩
      have := (H.lay q).okN.offer x y _ hx y1 y2 e
      have := hr.2
      beta_reduce; omega
    · intro h
      cases hq : c q with
      | none => have := ((hc q).1.1 hq); have := h.1.1; omega
      | some u =>
        obtain ⟨h3, h4⟩ := (hc q).2 u hq
        have h5 := h3.1.2 p h.1.1.1 h.1.1.2
        have := h.1.2
        have := le q u hq
        beta_reduce at h5
        exact ⟨u, rfl, le_antisymm (h3.2 p ⟨h.1.1, fun y y1 y2 => by have := (H.lay q).okN.offer x y _ hx y1 y2 e; beta_reduce; omega⟩) (h.2 u.2 ⟨this.2, by omega⟩), by omega⟩
  · obtain ⟨q', p', h1, h2⟩ := H.hit x _ hx e
    cases hq : c q' with
    | none => have := ((hc q').1.1 hq); omega
    | some u =>
      obtain ⟨h3, h4⟩ := (hc q').2 u hq
      have h5 := h3.1.2 p' h1.1 h1.2
      have := le q' u hq
      beta_reduce at h5
      exact ⟨q', List.mem_finRange _, u, hq, by omega⟩

variable {v : Visit} {First : ℕ → ℤ → ℤ → ℤ → Prop}

theorem edgeLo_spec (H : HighSit K t Go G a b nF nT lo l κ φ ρ w M) (hF : ∀ (q : Fin Q) x z p, First q x z p → (l q).First G.T x z p) (g : v.Ok t Go G a b First) (q : Fin Q) {m : Option ℤ} {c : Option (ℤ × ℤ)}
    (hc : ∀ p, hitF c m = some p ↔ (l q).First G.T v.xl t.C₀ p) : (∀ p, edgeLo t v q m c = some p → EdgeLow (l q) t G.T (v.lo.map trip) p) ∧ ((∃ p, edgeLo t v q m c = some p) ↔ loU (l q) G.T t v q) := by
  unfold edgeLo loU EdgeLow
  cases h : v.lo with
  | none => simp
  | some r =>
    simp only [Option.map_some, Option.mem_def, Option.some.injEq, forall_eq', trip]
    by_cases s : t.X₀ ≤ r.x ∧ r.x ≤ t.X₁
    · have s' : t.Site r.x := s
      have hxl : v.xl = r.x := by rw [g.cut.1, h]; simp [cutLow, trip, s.1]
      rw [if_pos s]
      by_cases z : t.C₀ ≤ r.z
      · simp only [if_pos z, max_eq_left z, s', not_true_eq_false, forall_true_left, false_implies, and_true]
        exact fun p hp => hF q _ _ _ (g.rl r (by rw [h]; rfl) s' z q p hp)
      · simp only [if_neg z, max_eq_right (not_le.1 z).le, s', not_true_eq_false, forall_true_left, false_implies, and_true]
        simp only [hc, hxl]
        exact ⟨fun p hp => hp, fun ⟨p, hp⟩ => ⟨p, hp.1⟩, fun hh => hh.first⟩
    · have s' : ¬ t.Site r.x := s
      simp only [if_neg s, s', Option.some.injEq, false_implies, true_and, not_false_eq_true, forall_true_left, iff_true, exists_eq', and_true]
      exact fun p hp => hp.symm

theorem edgeHi_spec (H : HighSit K t Go G a b nF nT lo l κ φ ρ w M) (hF : ∀ (q : Fin Q) x z p, First q x z p → (l q).First G.T x z p) (g : v.Ok t Go G a b First) (q : Fin Q) {m : Option ℤ} {c : Option (ℤ × ℤ)}
    (hc : ∀ p, hitF c m = some p ↔ (l q).First G.T v.xh t.C₁ p) : (∀ p, edgeHi t (l q).W v q m c = some p → EdgeHigh (l q) t G.T (v.up.map trip) p) ∧ ((∃ p, edgeHi t (l q).W v q m c = some p) ↔ upU (l q) G.T t v q) := by
  unfold edgeHi upU EdgeHigh
  cases h : v.up with
  | none => simp
  | some r =>
    simp only [Option.map_some, Option.mem_def, Option.some.injEq, forall_eq', trip]
    by_cases s : t.X₀ ≤ r.x ∧ r.x ≤ t.X₁
    · have s' : t.Site r.x := s
      have hxl : v.xh = r.x := by rw [g.cut.2, h]; simp [cutHigh, trip, s.2]
      rw [if_pos s]
      by_cases z : r.z ≤ t.C₁
      · simp only [if_pos z, min_eq_left z, s', not_true_eq_false, forall_true_left, false_implies, and_true]
        exact fun p hp => hF q _ _ _ (g.ru r (by rw [h]; rfl) s' z q p hp)
      · simp only [if_neg z, min_eq_right (not_le.1 z).le, s', not_true_eq_false, forall_true_left, false_implies, and_true]
        simp only [hc, hxl]
        exact ⟨fun p hp => hp, fun ⟨p, hp⟩ => ⟨p, hp.1⟩, fun hh => hh.first⟩
    · have s' : ¬ t.Site r.x := s
      simp only [if_neg s, s', Option.some.injEq, false_implies, true_and, not_false_eq_true, forall_true_left, iff_true, exists_eq', and_true]
      exact fun p hp => hp.symm

/-- **What the answer of a used layer says** (`lem_group_points`). -/
theorem lay_facts {l : Layer} (hG : G.Ok) (ht : t.In G.h₀ G.h₁) (ok : l.Ok t G.T) (hW : 1 ≤ l.W) (hn : G.i₀ ≤ a ∧ b ≤ G.i₁) (g : v.Ok t Go G a b First) {pm pp : ℤ} (hm : EdgeLow l t G.T (v.lo.map trip) pm) (hp : EdgeHigh l t G.T (v.up.map trip) pp)
    {u : ℤ × ℤ × ℤ} (r : LayRight t G.F l v.i v.z u) {x : ℤ} (hx : G.SiteOf v.i v.z x) :
    u.1 ≤ G.val v.i v.z ∧ (u.1 = G.val v.i v.z → x ≤ u.2.1) ∧ (u.1 = G.val v.i v.z ∧ u.2.1 = x ↔ t.Site x ∧ l.Hits G.T x v.z) ∧ (u.1 = G.val v.i v.z ∧ u.2.1 = x → l.First G.T x v.z u.2.2) := by
  have hi : G.i₀ ≤ v.i ∧ v.i ≤ G.i₁ := ⟨hn.1.trans g.name.1, g.name.2.trans hn.2⟩
  obtain ⟨-, -, h⟩ := lem_group_points hG ht hi g.fin g.lo g.up hx
  obtain ⟨⟨v0, y0, p0, h0⟩, h1⟩ := h g.meets l ok hW pm pp hm hp
  obtain ⟨f1, f2, f3⟩ := layerAns_full hG ht ok hW hi g.fin g.lo g.up g.meets hm hp h0
  obtain ⟨r1, r2, r3⟩ := r
  obtain ⟨u1, u2, u3⟩ := u
  simp only at r1 r2 r3
  obtain rfl := r1.unique f1
  obtain rfl := r2.unique f2
  obtain rfl := r3.trans f3.symm
  exact h1 _ _ _ h0

end

end RangeLIS.Short.Grp
