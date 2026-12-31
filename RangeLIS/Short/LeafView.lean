import RangeLIS.Short.LeafTermGood
import RangeLIS.Short.LegView

/-!
# Leaf units, part 19: the view is right

**Paper (short proof):** `lem:small`: "every pair is in one term", `lem:prices`.

`term_of`: every term of the view comes from an entry of the partition; `term_has`: every entry gives a term; `pick_spec`: the terms of a height; **`view_good`**: `GView.Good` for all numbers `ω`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps WaveLIS
open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Little hiding Dense
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Shape)
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band strip nearS)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.BelowHalf.Store (Table tableGood)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Little.Parts} {b : ℕ} {W : Truth} {I : Place} {q : Site} {s₀ now : ℕ}

theorem near_void {S : Shape} {k : ℕ} {A B : Mat} (e : ∀ i z, ¬ S.Feas i z) : Low.Near S k A B :=
  (Curve.Path.near (Low.Path.more (Curve.Path.refl (M := A) fun _ _ _ _ _ _ c _ _ => (e _ _ c).elim) (Nat.zero_le _))).imp fun _ q => ⟨q.1, fun p j f => (e p j f).elim⟩

section
variable {u D κ N ω : ℕ} {fin : Prop} {s : St σs σl}

/-- Every term comes from an entry. -/
theorem term_of (S : Sit b W I q s₀ now) (hP : P.Good K V) (h0 : s₀ ≤ u) (h1 : u ≤ D) (h : D ≤ now) (hs : Full K q W I s₀ u D κ N fin s) (hω : Wide P q κ ω) {j : ℕ} {τ : TermView} (hτ : (s.term K j).val = some τ) :
    ∃ e ∈ ents q W I s₀, e.id = j ∧ ∃ x g, CellIs P K V q (listOf W I) (actOn W I) s₀ D e x ∧ GapOk W I e.term u D κ N fin x g ∧ τ = termOf K q u D e x g ∧ (j ∈ s.marks ↔ g ≠ none) := by
  by_contra c
  have : ∀ e ∈ ents q W I s₀, e.id ≠ j := fun e he i => by
    subst i
    obtain ⟨x, g, a1, a2, a3, -, a5⟩ := term_val S hP h0 h1 h hs hω he
    rw [a3] at hτ; cases hτ
    exact c ⟨e, he, rfl, x, g, a1, a2, rfl, a5⟩
  rw [(term_only S hs this).1] at hτ; cases hτ

/-- Every entry gives a term. -/
theorem term_has (S : Sit b W I q s₀ now) (hP : P.Good K V) (h0 : s₀ ≤ u) (h1 : u ≤ D) (h : D ≤ now) (hs : Full K q W I s₀ u D κ N fin s) (hω : Wide P q κ ω) {e : Little.Item} (he : e ∈ ents q W I s₀) :
    ∃ τ, (s.term K e.id).val = some τ ∧ τ.box = boxT e.term := by
  obtain ⟨x, g, -, -, a3, -⟩ := term_val S hP h0 h1 h hs hω he
  exact ⟨_, a3, rfl⟩

theorem box_has (S : Sit b W I q s₀ now) (hP : P.Good K V) (h0 : s₀ ≤ u) (h1 : u ≤ D) (h : D ≤ now) (hs : Full K q W I s₀ u D κ N fin s) (hω : Wide P q κ ω) (f : Pass.Term → Prop) (j : ℕ) :
    (∃ τ, (s.term K j).val = some τ ∧ f τ.box) ↔ ∃ e ∈ ents q W I s₀, e.id = j ∧ f (boxT e.term) := by
  constructor
  · rintro ⟨τ, h2, h3⟩
    obtain ⟨e, he, i, x, g, -, -, rfl, -⟩ := term_of S hP h0 h1 h hs hω h2
    exact ⟨e, he, i, h3⟩
  · rintro ⟨e, he, rfl, h3⟩
    obtain ⟨τ, a, b⟩ := term_has S hP h0 h1 h hs hω he
    exact ⟨τ, a, b ▸ h3⟩

theorem part_at (S : Sit b W I q s₀ now) (hP : P.Good K V) (h0 : s₀ ≤ D) (h : D ≤ now) (hs : Full K q W I s₀ u D κ N fin s) : s.tri.part = partOf q (listOf W I s₀) := by rw [hs.st.tri]; exact (cells_at S hP h0 h).part

theorem ids_nodup (S : Sit b W I q s₀ now) : ((ents q W I s₀).map BelowHalf.Entry.id).Nodup := List.pairwise_map.2 (tree_facts S.given).listed.apart

theorem near_mem (y : ℤ) : ∀ p : BelowHalf.Part, ∀ e ∈ (nearS y p).val, e ∈ p.entries
  | .leaf e' => fun e he => he
  | .node c es L R => fun e he => by
    rw [(BelowHalf.nearS_node ..).1] at he
    rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ h
    · split_ifs at h
      · exact List.mem_append_right _ (List.mem_append_left _ (near_mem y L e h))
      · exact List.mem_append_right _ (List.mem_append_right _ (near_mem y R e h))

/-- **The terms of one height**, on the path to it. -/
theorem pick_spec (S : Sit b W I q s₀ now) (hP : P.Good K V) (h0 : s₀ ≤ D) (h : D ≤ now) (hs : Full K q W I s₀ u D κ N fin s) (hω : Wide P q κ ω) (y : ℤ) (f : Little.Item → Bool) (hf : ∀ e ∈ ents q W I s₀, f e = true → e.term.l ≤ y ∧ y ≤ e.term.w) :
    (s.pick y f).cost ≤ ω ∧ (s.pick y f).val.Nodup ∧ ∀ j, j ∈ (s.pick y f).val ↔ ∃ e ∈ ents q W I s₀, e.id = j ∧ f e = true := by
  have hp := partOf_spec S.given
  have n0 := hp.near y (fun e => f e && decide (e.term.l ≤ y ∧ y ≤ e.term.w)) fun e he => of_decide_eq_true (Bool.and_eq_true_iff.1 he).2
  have n1 : (nearS y (partOf q (listOf W I s₀))).val.filter f = (partOf q (listOf W I s₀)).entries.filter f := by
    have same : ∀ e ∈ (partOf q (listOf W I s₀)).entries, (f e && decide (e.term.l ≤ y ∧ y ≤ e.term.w)) = f e := fun e he => by
      cases c : f e
      · rfl
      · rw [Bool.true_and]; exact decide_eq_true (hf e he c)
    rw [← List.filter_congr fun e he => same e (near_mem y _ e he), n0, List.filter_congr same]
  obtain ⟨n2, n3⟩ := hp.near_cost y (lg q.n) (tree_facts S.given).deep
  have v : (s.pick y f).val = ((ents q W I s₀).filter f).map BelowHalf.Entry.id := by
    unfold St.pick
    simp only [val_bind, val_filterL, val_mapL, part_at S hP h0 h hs]
    rw [n1]; rfl
  have l := List.length_filter_le f (nearS y (partOf q (listOf W I s₀))).val
  refine ⟨?_, ?_, fun j => ?_⟩
  · unfold St.pick
    simp only [cost_bind, val_bind, val_filterL, cost_filterL, cost_mapL, part_at S hP h0 h hs]
    have := hω.walk
    omega
  · rw [v]; exact (ids_nodup S).sublist (List.filter_sublist.map _)
  · rw [v, List.mem_map]
    exact ⟨fun ⟨e, h1, h2⟩ => ⟨e, (List.mem_filter.1 h1).1, h2, (List.mem_filter.1 h1).2⟩, fun ⟨e, h1, h2, h3⟩ => ⟨e, List.mem_filter.2 ⟨h1, h3⟩, h2⟩⟩

theorem gap_seen {t : Term} {x : Cell σs σl} {g : Option Gap} (h : GapOk W I t u D κ N fin x g) : g ≠ none ↔ 0 < seen W I u D t.l t.w := by
  match x, g, h with
  | _, none, h => have : seen W I u D t.l t.w = 0 := h; simp [this]
  | .ord _, some (.ord a), h => exact ⟨fun _ => h.1, fun _ => by simp⟩
  | .high _, some (.high a), h => exact ⟨fun _ => h.1, fun _ => by simp⟩

/-- **The view is right.** -/
theorem view_good (S : Sit b W I q s₀ now) (hP : P.Good K V) (hI : I.Ok W) (h0 : s₀ ≤ u) (h1 : u ≤ D) (h : D ≤ now) (hω : Wide P q κ ω) (hN : 8 * (q.M + 1) * q.S ≤ N) (hη : q.η = PaperText.Below.bits W.n ^ 3) (hs : Full K q W I s₀ u D κ N fin s) (i₀ : ℤ) :
    (s.view K).Good W I u D ω ω ω ω fin (Pairs I) [] i₀ := by
  have hp := partOf_spec S.given
  have tf := tree_facts S.given
  have la := S.site.labels
  have box := box_has S hP h0 h1 h hs hω
  have one : ∀ {e e' : Little.Item}, e ∈ ents q W I s₀ → e' ∈ ents q W I s₀ → e.id = e'.id → e = e' := fun he he' i => by
    have a := ent_at S he; have a' := ent_at S he'
    rw [i, a'] at a; exact (Option.some_inj.1 a).symm
  refine ⟨⟨?_, Nat.zero_le _⟩, fun j => ⟨?_, ?_, fun τ hτ => ?_⟩, fun x z d => ?_, fun j τ hτ x z hx hz xz => ?_, ?_, fun z z1 z2 => ?_, fun x x1 x2 => ?_, ⟨Nat.zero_le _, ?_, fun j => ?_⟩, ?_⟩
  · change s.ids.Nodup; rw [hs.ids]; exact ids_nodup S
  · change (s.term K j).cost ≤ ω
    by_cases c : ∃ e ∈ ents q W I s₀, e.id = j
    · obtain ⟨e, he, rfl⟩ := c
      obtain ⟨x, g, -, -, -, a, -⟩ := term_val S hP h0 h1 h hs hω he; exact a
    · rw [(term_only S hs fun e he i => c ⟨e, he, i⟩).2]; have := hω.two; omega
  · change j ∈ s.ids ↔ (s.term K j).val ≠ none
    rw [hs.ids, List.mem_map, Option.ne_none_iff_exists']
    have := box (fun _ => True) j
    simp only [and_true] at this
    exact this.symm
  · obtain ⟨e, he, -, x, g, a1, a2, rfl, -⟩ := term_of S hP h0 h1 h hs hω hτ
    exact term_good S hP hI h0 h1 h hω hN hη he a1 a2
  · obtain ⟨d1, d2, d3⟩ := d
    obtain ⟨e, he, l⟩ := hp.locate x z (by rw [la.1]; exact d1) d2 (by rw [la.2]; exact d3)
    have hh : e.term.Has x z := by
      have : e ∈ (partOf q (listOf W I s₀)).entries.filter (fun e => decide (e.term.Has x z)) := by rw [l]; exact List.mem_singleton_self e
      exact of_decide_eq_true (List.mem_filter.1 this).2
    refine ⟨e.id, (box (fun t => t.Site x ∧ t.End z) _).2 ⟨e, he, rfl, ⟨hh.1, hh.2.1⟩, hh.2.2.1, hh.2.2.2.1⟩, fun j hj => ?_⟩
    obtain ⟨e', he', i, a, b⟩ := (box (fun t => t.Site x ∧ t.End z) _).1 hj
    have : e' ∈ (partOf q (listOf W I s₀)).entries.filter (fun e => decide (e.term.Has x z)) := List.mem_filter.2 ⟨he', decide_eq_true ⟨a.1, a.2, b.1, b.2, d2⟩⟩
    rw [l] at this
    rw [← i, List.mem_singleton.1 this]
  · obtain ⟨e, he, -, x', g, -, -, rfl, -⟩ := term_of S hP h0 h1 h hs hω hτ
    have T := (term_in S.given he).labels
    rw [la.1, la.2] at T
    exact ⟨T.1.trans hx.1, xz, hz.2.trans T.2⟩
  · have w := hω.tree
    obtain ⟨Q, T, e⟩ := tree_of (Nat.le_add_left 1 _ : 1 ≤ q.many) hp tf.deep w.1 w.2 (ids := s.ids) (hs.ids.trans tf.ids)
    refine ⟨Q, T, fun j τ hτ => ?_⟩
    obtain ⟨y, hy, i, x', g, -, -, rfl, -⟩ := term_of S hP h0 h1 h hs hω hτ
    exact e j y (i ▸ ent_at S hy)
  · obtain ⟨p1, p2, p3⟩ := pick_spec S hP (h0.trans h1) h hs hω z (fun e => decide (e.term.v ≤ z ∧ z ≤ e.term.w)) fun e he c => by
      have T := (term_in S.given he).site; have c := of_decide_eq_true c; omega
    refine ⟨p1, p2, fun j => (p3 j).trans (Iff.trans ?_ (box (fun t => t.End z) j).symm)⟩
    simp only [decide_eq_true_eq]; rfl
  · obtain ⟨p1, p2, p3⟩ := pick_spec S hP (h0.trans h1) h hs hω x (fun e => decide (e.term.l ≤ x ∧ x ≤ e.term.h)) fun e he c => by
      have T := (term_in S.given he).site; have c := of_decide_eq_true c; omega
    refine ⟨p1, p2, fun j => (p3 j).trans (Iff.trans ?_ (box (fun t => t.Site x) j).symm)⟩
    simp only [decide_eq_true_eq]; rfl
  · obtain ⟨F, -, f2, -⟩ := hs.st.gaps; exact f2.1
  · change j ∈ s.marks ↔ _
    constructor
    · intro hj
      obtain ⟨F, -, f2, f3, -⟩ := hs.st.gaps
      obtain ⟨e, he, i⟩ := f3 j ((f2.2 j).1 hj)
      have i : e.id = j := by exact_mod_cast i
      subst i
      obtain ⟨x, g, a1, a2, a3, -, a5⟩ := term_val S hP h0 h1 h hs hω he
      exact ⟨_, a3, (gap_seen a2).1 (a5.1 hj)⟩
    · rintro ⟨τ, hτ, c⟩
      obtain ⟨e, he, -, x, g, a1, a2, rfl, a5⟩ := term_of S hP h0 h1 h hs hω hτ
      exact a5.2 ((gap_seen a2).2 c)
  · have void : ∀ i z, ¬ (legShape I [] i₀).Feas i z := fun i z f => by have := (feas_full.1 f).1; simp only [List.length_nil] at this; push_cast at this; omega
    exact idle_good void (near_void void) (by have := hω.two; omega)

end

end RangeLIS.Short.Leaf
