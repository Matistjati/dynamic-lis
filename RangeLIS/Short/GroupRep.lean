import RangeLIS.Short.GroupAsk

/-!
# Short proof: lem:group-points, the answer of a pair is right

`rep_right`: "The term with `x ∈ Ξ`, `z ∈ Z` gives the value `F^f_i(z)` and the site `x`; no term gives a larger value, and none this value with a smaller site."  So the largest value and then the least site are right, and only the term of the pair can give them: its reports are taken.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

theorem mem_zip_left {α β : Type} {R : α → β → Prop} {I : List α} {B : List β} (h : List.Forall₂ R I B) : (∀ x ∈ I, ∃ r, (x, r) ∈ List.zip I B) ∧ (∀ p ∈ List.zip I B, p.1 ∈ I ∧ R p.1 p.2) := by
  induction h with
  | nil => simp
  | @cons a c I B r _ ih =>
    refine ⟨fun x hx => ?_, fun p hp => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨c, by simp⟩
      · obtain ⟨r, hr⟩ := ih.1 x hx; exact ⟨r, by simp [hr]⟩
    · rw [List.zip_cons_cons] at hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨List.mem_cons_self, r⟩
      · exact ⟨List.mem_cons_of_mem _ (ih.2 p hp).1, (ih.2 p hp).2⟩

/-- **The answer of a pair is right.** -/
theorem rep_right (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {q : Quest} (hq : Quest.Half C W (X.group f) D f u q) (one : q.z₁ = q.z₂) {I : List Item} {B : List TAns}
    (h1 : ∀ x ∈ I, ItOk (X.group f) C W u D f q x) (h2 : I.Pairwise fun x y => x.j ≠ y.j)
    (h3 : ∀ j t, ((X.group f).term j).val = some t → t.box.End q.z₁ → (∃ y, t.box.Site y ∧ Pass.Within (q.lo.map trip) (q.up.map trip) y) → ∃ x ∈ I, x.j = j ∧ x.t = t) (h4 : List.Forall₂ (fun x r => Says C W D f q x r) I B) :
    let r := repOf q (pickT (List.zip I B)).val
    (r.i = q.i ∧ r.z = q.z₁) ∧ RepOk C W (X.group f) D f r ∧ Told C W (X.group f) D f q r := by
  have V := A.parts.group f hf.1 hf.2
  have dt := A.dates.1.trans A.dates.2
  have hz : C.I.d ≤ q.z₁ ∧ q.z₁ ≤ C.I.e := ⟨hq.range.2.1, hq.range.2.2.1.trans hq.range.2.2.2⟩
  have gok := gAt_ok A hf dt le_rfl
  obtain ⟨y, hy⟩ : ∃ y, (gAt C W f D).SiteOf q.i q.z₁ y := exists_lbest (hz.1.trans hz.2) _
  have yz := site_le A hf dt le_rfl hq.range.1 hz hy
  obtain ⟨j, ⟨t, ht, sy, ez⟩, uni⟩ := V.part y q.z₁ ⟨hy.1.1, yz, hz.2⟩
  have lo : (gAt C W f D).Below (q.lo.map trip) q.i q.z₁ := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := Option.mem_map.1 hs
    obtain ⟨r1, r2, r3⟩ := hq.lo r hr
    exact ⟨rep_solved A hf r1, r2, r3⟩
  have up : (gAt C W f D).Above (q.up.map trip) q.i q.z₁ := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := Option.mem_map.1 hs
    obtain ⟨r1, r2, r3⟩ := hq.up r hr
    exact ⟨rep_solved A hf r1, r2, hq.range.2.2.1.trans r3⟩
  obtain ⟨x, hx, rfl, rfl⟩ := h3 j t ht ez ⟨y, sy, site_within gok hq.range.1.1 hq.range.1.2 hz lo up hy⟩
  obtain ⟨z1, z2⟩ := mem_zip_left h4
  obtain ⟨r, hr⟩ := z1 x hx
  obtain ⟨-, sr⟩ := z2 _ hr
  obtain ⟨e1, e2⟩ := sr.hit y hy sy fun ls hl => used_hit A hf hq ht hl ⟨le_rfl, one.le⟩ sy ez
  obtain ⟨-, p2, p3⟩ := pick_spec (List.zip I B)
  have ox : offerF (x, r) = some ((gAt C W f D).val q.i q.z₁, y, match x.t.body with | .ord _ => none | .high _ => some (x.j, r.2)) := by
    unfold offerF; rw [e1]; rfl
  -- the pick is the answer of the term of the pair
  have key : (pickT (List.zip I B)).val = offerF (x, r) := by
    cases ep : (pickT (List.zip I B)).val with
    | none => rw [p2 ep _ hr]
    | some s =>
      obtain ⟨⟨x', hx', es⟩, dom⟩ := p3 s ep
      obtain ⟨m1, m2⟩ := z2 _ hx'
      have d := dom _ hr _ ox
      obtain ⟨s', e3, e4⟩ := Option.map_eq_some_iff.1 (show (x'.2.1.map _) = some s from es)
      obtain ⟨l1, l2⟩ := m2.le s' e3
      obtain ⟨l3, l4⟩ := l2 y hy
      have a1 : s.1 = s'.1 := by rw [← e4]
      have a2 : s.2.1 = s'.2 := by rw [← e4]
      have b1 : s'.1 = (gAt C W f D).val q.i q.z₁ := by rcases d with d | d <;> dsimp only at d <;> omega
      have b2 : s'.2 = y := by have := l4 b1; rcases d with d | d <;> dsimp only at d <;> omega
      have same : x'.1.j = x.j := (uni _ ⟨x'.1.t, (h1 _ m1).term, b2 ▸ l1, (h1 _ m1).fin⟩)
      have nd : ((List.zip I B).map fun p => p.1.j).Nodup := by
        have : (List.zip I B).map (fun p => p.1.j) = I.map Item.j := by
          conv_rhs => rw [← List.map_fst_zip (l₁ := I) (l₂ := B) h4.length_eq.le, List.map_map]
          rfl
        rw [this]; exact List.pairwise_map.2 h2
      have : x' = (x, r) := List.inj_on_of_nodup_map nd hx' hr same
      rw [← es, this]
  intro rr
  have hrr : rr = ⟨q.i, q.z₁, y, (gAt C W f D).val q.i q.z₁, match x.t.body with | .ord _ => none | .high _ => some (x.j, r.2)⟩ := by
    show repOf q _ = _
    rw [key, ox]; rfl
  rw [hrr]
  refine ⟨⟨rfl, rfl⟩, ⟨hq.range.1, hz, (site_iff A hf dt le_rfl hq.range.1 hz).2 hy, (val_eq A hf dt le_rfl hq.range.1 hz).symm, fun hn j' t' ls h5 h6 h7 => ?_, fun j' ps h5 => ?_⟩, fun j' ps h5 t' ls h6 h7 k l hk => ?_⟩
  · have := uni j' ⟨t', h5, h7⟩
    subst this
    cases Option.some.inj (ht.symm.trans h5)
    rw [h6] at hn; cases hn
  · cases hb : x.t.body with
    | ord s => rw [hb] at h5; cases h5
    | high ls =>
      rw [hb] at h5; cases h5
      obtain ⟨l5, l6⟩ := e2 ls hb
      exact ⟨x.t, ls, ht, hb, ⟨sy, ez⟩, l5, fun k l p k1 k2 => (l6 k l k1).2 p k2⟩
  · dsimp only at h5
    cases hb : x.t.body with
    | ord s => rw [hb] at h5; cases h5
    | high ls' =>
      rw [hb] at h5; cases h5
      cases Option.some.inj (ht.symm.trans h6)
      rw [hb] at h7; cases h7
      refine Iff.trans ?_ ((e2 ls hb).2 k l hk).1
      unfold Rep.Said
      dsimp only
      constructor
      · rintro ⟨ps, p, k1, k2⟩; cases k1; exact ⟨p, k2⟩
      · rintro ⟨p, k2⟩; exact ⟨_, p, rfl, k2⟩

end

end RangeLIS.Short.Grp
