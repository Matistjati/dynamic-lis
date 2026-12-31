import RangeLIS.Short.GroupItems

/-!
# Short proof: lem:group-points, the answers of the terms

* `visit_ok`: a pair in one term is a right pair (`Visit.Ok`) for the programs of one term.
* `Says`: what the answer of a term says of a pair; `ord_says`, `high_says`: the programs for one term give it.
* `rep_right`: the largest value and then the least site of all answers is right, with the reports.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Short.Pass
open OldRow (Old Req)

theorem countP_or {α : Type} (p q : α → Bool) (Z : List α) : Z.countP (fun x => p x || q x) ≤ Z.countP p + Z.countP q := by
  induction Z with
  | nil => simp
  | cons x Z ih => simp only [List.countP_cons]; cases p x <;> cases q x <;> simp <;> omega

/-- The layer `k` is used, and it hits. -/
def UsedHit (C : Calc) (W : Truth) (D f : ℕ) (q : Quest) (j k : ℕ) (t : Term) (l : LayerView) (x z : ℤ) : Prop :=
  (loUse C W D f q.lo j k t l ∧ upUse C W D f q.up j k t l) ∧ (l.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) x z

/-- **What a term says of a pair.** -/
structure Says (C : Calc) (W : Truth) (D f : ℕ) (q : Quest) (x : Item) (r : TAns) : Prop where
  le : ∀ s, r.1 = some s → x.t.box.Site s.2 ∧ ∀ y, (gAt C W f D).SiteOf q.i q.z₁ y → s.1 ≤ (gAt C W f D).val q.i q.z₁ ∧ (s.1 = (gAt C W f D).val q.i q.z₁ → y ≤ s.2)
  hit : ∀ y, (gAt C W f D).SiteOf q.i q.z₁ y → x.t.box.Site y → (∀ ls, x.t.body = .high ls → ∃ (k : ℕ) (l : LayerView), ls[k]? = some l ∧ UsedHit C W D f q x.j k x.t.box l y q.z₁) → r.1 = some ((gAt C W f D).val q.i q.z₁, y) ∧
    ∀ ls, x.t.body = .high ls → r.2.length = ls.length ∧ ∀ (k : ℕ) (l : LayerView), ls[k]? = some l →
      ((∃ p, r.2[k]? = some (some p)) ↔ UsedHit C W D f q x.j k x.t.box l y q.z₁) ∧ ∀ p, r.2[k]? = some (some p) → (l.at_ W (C.slab C.I f) D).First (transAt W (C.slab C.I f) D) y q.z₁ p

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

theorem rep_solved (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {r : Rep} (h : RepOk C W (X.group f) D f r) : (gAt C W f D).Solved (trip r) :=
  ⟨h.name, h.fin, (site_iff A hf (A.dates.1.trans A.dates.2) le_rfl h.name h.fin).1 h.site⟩

theorem visit_ok (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {q : Quest} (hq : Quest.Half C W (X.group f) D f u q) {x : Item} (hx : ItOk (X.group f) C W u D f q x) {a₀ b₀ : ℤ} (ha : a₀ ≤ q.i ∧ q.i ≤ b₀)
    {First : ℕ → ℤ → ℤ → ℤ → Prop} (hF : ∀ r, RepOk C W (X.group f) D f r → ∀ ps (k : ℕ) p, r.high = some (x.j, ps) → ps[k]? = some (some p) → First k r.x r.z p) : x.v.Ok x.t.box (gAt C W f u) (gAt C W f D) a₀ b₀ First := by
  obtain ⟨s1, s2, s3, s4⟩ := hx.same
  have le := hq.range.2.2.1
  refine ⟨by rw [s1]; exact ha, by rw [s2]; exact hx.fin, ?_, ?_, by rw [s3, s4]; exact ⟨hx.cut.1, hx.cut.2.1⟩, ?_, by rw [s1]; exact hx.runs.1, fun r hr _ _ k p h => ?_, fun r hr _ _ k p h => ?_⟩
  · rw [s3, s1, s2]
    intro s hs
    obtain ⟨r, hr, rfl⟩ := Option.mem_map.1 hs
    obtain ⟨r1, r2, r3⟩ := hq.lo r hr
    exact ⟨rep_solved A hf r1, r2, r3⟩
  · rw [s4, s1, s2]
    intro s hs
    obtain ⟨r, hr, rfl⟩ := Option.mem_map.1 hs
    obtain ⟨r1, r2, r3⟩ := hq.up r hr
    exact ⟨rep_solved A hf r1, r2, le.trans r3⟩
  · have := cut_iff.1 (⟨by rw [hx.cut.1], hx.cut.2.1 ▸ hx.cut.2.2⟩ : cutLow x.t.box (q.lo.map trip) ≤ x.v.xl ∧ x.v.xl ≤ cutHigh x.t.box (q.up.map trip))
    rw [s3, s4]; exact ⟨_, this⟩
  · obtain ⟨r', hr', ps, e1, e2⟩ := (hx.rl k p).1 h
    rw [s3] at hr
    cases Option.mem_unique hr hr'
    exact hF r (hq.lo r hr).1 ps k p e1 e2
  · obtain ⟨r', hr', ps, e1, e2⟩ := (hx.ru k p).1 h
    rw [s4] at hr
    cases Option.mem_unique hr hr'
    exact hF r (hq.up r hr).1 ps k p e1 e2

/-- The order of the questions is an order of the pairs in each term. -/
theorem visit_before {G : GView} {q q' : Quest} {x x' : Item} (hx : ItOk G C W u D f q x) (hx' : ItOk G C W u D f q' x') (one : q.z₁ = q.z₂) (h : q.Before q') : x.v.Before x'.v := by
  obtain ⟨s1, s2, s3, s4⟩ := hx.same
  obtain ⟨s1', s2', s3', s4'⟩ := hx'.same
  obtain ⟨h1, h2, r, hr, r', hr', h3, h4, -⟩ := h
  exact ⟨by rw [s1, s1']; exact h1, by rw [s2, s2', one]; exact h2, r, by rw [s4]; exact hr, r', by rw [s3']; exact hr', h3, h4⟩

theorem ord_says {q : Quest} {x : Item} {s : Side} (hb : x.t.body = .ord s) (hs : x.v.i = q.i ∧ x.v.z = q.z₁) {r : TAns} (h : AnsOrd (gAt C W f D) x.t.box x.v.i x.v.z r) : Says C W D f q x r := by
  rw [hs.1, hs.2] at h
  exact ⟨h.le, fun y hy sy _ => ⟨h.hit y hy sy, fun ls hl => by rw [hb] at hl; cases hl⟩⟩

theorem said_iff {o : Option Rep} {j k : ℕ} {a : Array (Option ℤ)} (h : ∀ k p, a.getD k none = some p ↔ ∃ s ∈ o, ∃ ps, s.high = some (j, ps) ∧ ps[k]? = some (some p)) {r : Rep} (hr : r ∈ o) : (∃ p, a.getD k none = some p) ↔ r.Said j k := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨s, hs, ps, e1, e2⟩ := (h k p).1 hp
    cases Option.mem_unique hr hs
    exact ⟨ps, p, e1, e2⟩
  · rintro ⟨ps, p, e1, e2⟩
    exact ⟨p, (h k p).2 ⟨r, hr, ps, e1, e2⟩⟩

theorem use_iff {G : GView} {q : Quest} {x : Item} (hx : ItOk G C W u D f q x) (k : ℕ) (l : LayerView) :
    (loU (l.at_ W (C.slab C.I f) D) (gAt C W f D).T x.t.box x.v k ∧ upU (l.at_ W (C.slab C.I f) D) (gAt C W f D).T x.t.box x.v k) ↔ loUse C W D f q.lo x.j k x.t.box l ∧ upUse C W D f q.up x.j k x.t.box l := by
  obtain ⟨-, -, s3, s4⟩ := hx.same
  unfold loU upU loUse upUse
  rw [s3, s4]
  refine and_congr (forall_congr' fun r => forall_congr' fun hr => forall_congr' fun _ => ?_) (forall_congr' fun r => forall_congr' fun hr => forall_congr' fun _ => ?_)
  · split_ifs
    · exact said_iff hx.rl hr
    · rfl
  · split_ifs
    · exact said_iff hx.ru hr
    · rfl

theorem high_says {G : GView} {q : Quest} {x : Item} (hx : ItOk G C W u D f q x) {ls : List LayerView} (hb : x.t.body = .high ls) {r : TAns}
    (h : AnsOk (gAt C W f D) x.t.box (fun k : Fin ls.length => ls[k].at_ W (C.slab C.I f) D) x.v.i x.v.z (fun k => loU (ls[k].at_ W (C.slab C.I f) D) (gAt C W f D).T x.t.box x.v k ∧ upU (ls[k].at_ W (C.slab C.I f) D) (gAt C W f D).T x.t.box x.v k) r) :
    Says C W D f q x r := by
  obtain ⟨s1, s2, -, -⟩ := hx.same
  rw [s1, s2] at h
  refine ⟨h.le, fun y hy sy ho => ?_⟩
  obtain ⟨k, l, hk, ⟨u1, u2⟩⟩ := ho ls hb
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  obtain ⟨h1, h2⟩ := h.hit y hy sy ⟨⟨k, lt⟩, (use_iff hx k _).2 u1, u2⟩
  refine ⟨h1, fun ls' hl => ?_⟩
  rw [hb] at hl; cases hl
  refine ⟨h.len, fun k l hk => ?_⟩
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  obtain ⟨h3, h4⟩ := h2 ⟨k, lt⟩
  exact ⟨h3.trans (and_congr (use_iff hx k _) Iff.rfl), h4⟩

/-- **A used layer hits**: fewer than half of the layers are lost, and the terms are dense. -/
theorem used_hit (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {q : Quest} (hq : Quest.Half C W (X.group f) D f u q) {j : ℕ} {t : TermView} (h : ((X.group f).term j).val = some t) {ls : List LayerView} (hb : t.body = .high ls)
    {y z : ℤ} (hz : q.z₁ ≤ z ∧ z ≤ q.z₂) (hy : t.box.Site y) (he : t.box.End z) : ∃ (k : ℕ) (l : LayerView), ls[k]? = some l ∧ UsedHit C W D f q j k t.box l y z := by
  classical
  obtain ⟨-, g2, -, -, -, g6⟩ := (term_good A hf h).high ls hb
  have m := hq.most j t ls h hb ⟨z, hz.1, hz.2, he⟩
  have d := g6 y z hy he
  by_contra no
  push_neg at no
  have L8 : 2 ^ 3 ≤ L W.n ^ 3 := Nat.pow_le_pow_left (by have := Curve.Text.six_le W.n; omega) 3
  have e : ls.countP (fun l => decide (¬ (l.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) y z)) = ls.zipIdx.countP fun x => decide (¬ (x.1.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) y z) := by
    conv_lhs => rw [← List.zipIdx_map_fst 0 ls, List.countP_map]
    rfl
  have cover : ls.length ≤ ls.zipIdx.countP (fun x => decide ¬ (loUse C W D f q.lo j x.2 t.box x.1 ∧ upUse C W D f q.up j x.2 t.box x.1)) + ls.zipIdx.countP fun x => decide (¬ (x.1.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) y z) := by
    have e0 : ls.length = ls.zipIdx.countP fun _ => true := by simp
    rw [e0]
    refine le_trans (List.countP_mono_left (q := fun x => (decide ¬ (loUse C W D f q.lo j x.2 t.box x.1 ∧ upUse C W D f q.up j x.2 t.box x.1)) || decide (¬ (x.1.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) y z)) fun x hx _ => ?_) ?_
    · have := no x.2 x.1 (List.mem_zipIdx_iff_getElem?.1 hx)
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      by_contra k; push_neg at k
      exact this ⟨k.1, k.2⟩
    · exact countP_or _ _ _
  rw [e] at d
  nlinarith

end

end RangeLIS.Short.Grp
