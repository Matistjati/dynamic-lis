import RangeLIS.Short.LeafState

/-!
# Leaf units, part 12: `finish`, `renew`, the birth of the tables

**Paper (short proof):** `lem:prices` ("`finish` costs `≲ S` for each event since the last save", by `Σ k_f ≲ k`), *Save*.

`seen_sum`: `k` events are seen by all terms together `≤ fan · k` times.  **`act_finish`**, **`act_renew`**; `act_now`: the field `now` of the state before a command does not matter.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps WaveLIS
open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Little
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.BelowHalf (Term band)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.BelowHalf.Store (Table tableGood)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Little.Parts} {b : ℕ} {W : Truth} {I : Place} {q : Site} {s₀ now : ℕ}

theorem ent_at (S : Sit b W I q s₀ now) {e : Little.Item} (he : e ∈ ents q W I s₀) : (ents q W I s₀)[e.id]? = some e := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have h := (tree_facts S.given).ids
  have : ((ents q W I s₀).map BelowHalf.Entry.id)[i]? = (List.range' 0 (ents q W I s₀).length)[i]? := congrArg (·[i]?) h
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range' hi] at this
  have e : ((ents q W I s₀)[i]).id = i := by simpa using this
  rw [e]; exact List.getElem?_eq_getElem hi

/-- The number of events that the term number `j` has seen. -/
noncomputable def seenOf (q : Site) (W : Truth) (I : Place) (s₀ u D j : ℕ) : ℕ := (((ents q W I s₀)[j]?).map fun e => seen W I u D e.term.l e.term.w).getD 0

theorem seenOf_at (S : Sit b W I q s₀ now) {e : Little.Item} (he : e ∈ ents q W I s₀) (u D : ℕ) : seenOf q W I s₀ u D e.id = seen W I u D e.term.l e.term.w := by unfold seenOf; rw [ent_at S he]; rfl

/-- **All terms together.** -/
theorem seen_sum (S : Sit b W I q s₀ now) (u D : ℕ) {M : List ℕ} (h1 : M.Nodup) (h2 : ∀ j ∈ M, ∃ e ∈ ents q W I s₀, e.id = j) : (M.map (seenOf q W I s₀ u D)).sum ≤ q.fan * (I.own W u D).length := by
  have tf := tree_facts S.given
  have sp : List.Subperm M ((ents q W I s₀).map BelowHalf.Entry.id) := h1.subperm fun j hj => by obtain ⟨e, he, rfl⟩ := h2 j hj; exact List.mem_map_of_mem he
  obtain ⟨M', p, sb⟩ := sp
  calc _ = (M'.map (seenOf q W I s₀ u D)).sum := ((p.map _).sum_eq).symm
    _ ≤ (((ents q W I s₀).map BelowHalf.Entry.id).map (seenOf q W I s₀ u D)).sum := (sb.map _).sum_le_sum fun _ _ => Nat.zero_le _
    _ = ((ents q W I s₀).map fun e => (band ((I.own W u D).map Ev.c) e.term.l e.term.w).length).sum := by
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun e he => ?_
      rw [Function.comp, seenOf_at S he]
      unfold seen band
      rw [List.filter_map, List.length_map]
      rfl
    _ ≤ _ := (tf.mass _).trans (by rw [List.length_map])

/-! ### The commands without events -/

theorem act_now (K : Kit σs σl) (s : St σs σl) (d D : ℕ) (c : Cmd) : ({ s with now := d } : St σs σl).act K D c = s.act K D c := by cases c <;> rfl

/-- The price of `finish` for each event of the period. -/
def finishUnit (q : Site) (κ N : ℕ) : ℕ := (q.look + (q.ws.length + 1) * (2 * (κ * (N + 1)) + 1) + 2 + 2 * q.look) * q.fan + 1

/-- **`finish`.** -/
theorem act_finish (S : Sit b W I q s₀ now) (hP : P.Good K V) {u D κ N : ℕ} {fin : Prop} (hN : Nice4 P q κ N) (h0 : s₀ ≤ u) (h1 : u ≤ D) (h2 : D ≤ now) {s : St σs σl} (h : StIs K q W I s₀ u D κ N fin s) (hk : 0 < (I.own W u D).length) :
    let r := s.act K D .finish
    StIs K q W I s₀ u D κ N True r.val ∧ r.cost ≤ finishUnit q κ N * (I.own W u D).length ∧ r.val.ids = s.ids ∧ r.val.info = s.info := by
  have tf := tree_facts S.given
  obtain ⟨F, f1, f2, f3, f4⟩ := h.gaps
  have me : ∀ j ∈ s.marks, ∃ e ∈ ents q W I s₀, e.id = j := fun j hj => by
    obtain ⟨e, he, i⟩ := f3 j ((f2.2 j).1 hj); exact ⟨e, he, by exact_mod_cast i⟩
  have qS : q.quota ≤ q.S + 1 := by have := S.given.site.quota_le.1; omega
  obtain ⟨F', g1, g2, g3, g4⟩ := closes_loop (cells := s.tri.cells) (C := fun j => q.look + (q.ws.length + 1) * (2 * (κ * (seenOf q W I s₀ u D j * N + 1)) + 1) + 1)
    (Q := fun j g => ∃ e ∈ ents q W I s₀, e.id = j ∧ ∃ x, (triOf K q W I s₀ D).cell e = some x ∧ GapOk W I e.term u D κ N True x (some g)) s.marks s.gaps F f1 f2.1
    (fun j hj => by obtain ⟨e, he, rfl⟩ := me j hj; exact tf.listed.small e he) fun j hj => by
    obtain ⟨e, he, rfl⟩ := me j hj
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 ((f2.2 _).1 hj)
    obtain ⟨x, x1, x2⟩ := f4 e he
    obtain ⟨x', x1', y1, y2, y3⟩ := cell_get S hP (h0.trans h1) h2 he
    rw [x1] at x1'; cases x1'
    rw [hg] at x2
    have cx := cell_ok S he y3 ((Nat.le_add_left _ _).trans hN.rects)
    obtain ⟨p1, p2⟩ := gap_close S hP cx x2 (hN.at_ ((seen_quota S h0 h1 h2 _ _).trans qS)) (fun o ho => by subst ho; exact y3.2.1) (cells := s.tri.cells) (j := e.id) (lk := q.look) (by rw [h.tri]; exact ⟨y1, y2⟩)
    exact ⟨g, hg, ⟨e, he, rfl, x, x1, p1⟩, by rw [seenOf_at S he]; exact p2⟩
  have ev : (s.act K D .finish).val = { s with now := D, gaps := (closesT s.tri.cells s.marks s.gaps).val } := by simp only [St.act, val_bind, val_pure]
  have ec : (s.act K D .finish).cost = (closesT s.tri.cells s.marks s.gaps).cost := by simp only [St.act, cost_bind, cost_pure, Nat.add_zero]
  have old : ∀ j : ℕ, j ∉ s.marks → F' j = F j := fun j hj => g3 j fun y hy c => hj ((by exact_mod_cast c : y = j) ▸ hy)
  refine ⟨?_, ?_, by rw [ev], by rw [ev]⟩
  · rw [ev]
    refine ⟨⟨h.same.1, h.same.2.1, rfl⟩, h.tri, h.empty, F', g1, ⟨f2.1, fun j => ?_⟩, fun i hi => ?_, fun e he => ?_⟩
    · by_cases c : j ∈ s.marks
      · obtain ⟨g, w, -⟩ := g2 j c; exact ⟨fun _ => by rw [w]; simp, fun _ => c⟩
      · rw [old j c]; exact f2.2 j
    · by_cases c : ∀ j ∈ s.marks, (j : ℤ) ≠ i
      · rw [g3 i c] at hi; exact f3 i hi
      · push_neg at c; obtain ⟨j, hj, rfl⟩ := c; obtain ⟨e, he, r⟩ := me j hj; exact ⟨e, he, by rw [r]⟩
    · by_cases c : e.id ∈ s.marks
      · obtain ⟨g, w, e', he', i, x, x1, x2⟩ := g2 _ c
        have : e' = e := by have := ent_at S he'; rw [i, ent_at S he] at this; exact (Option.some_inj.1 this).symm
        subst this
        exact ⟨x, x1, by rw [w]; exact x2⟩
      · obtain ⟨x, x1, x2⟩ := f4 e he
        refine ⟨x, x1, ?_⟩
        rw [old _ c]
        have n : F e.id = none := by by_contra n; exact c ((f2.2 _).2 n)
        rw [n] at x2 ⊢
        exact x2
  · rw [ec]
    refine g4.trans ?_
    have sm := seen_sum S u D f2.1 me
    have lk := look_le S
    have pos : ∀ j ∈ s.marks, 1 ≤ seenOf q W I s₀ u D j := fun j hj => by
      obtain ⟨e, he, rfl⟩ := me j hj
      rw [seenOf_at S he]
      obtain ⟨x, -, x2⟩ := f4 e he
      obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 ((f2.2 _).1 hj)
      rw [hg] at x2
      cases x <;> cases g <;> first | exact x2.1 | exact x2.elim
    have each : ∀ j ∈ s.marks, q.look + (q.ws.length + 1) * (2 * (κ * (seenOf q W I s₀ u D j * N + 1)) + 1) + 1 + 2 * tableGood.1.unit (ents q W I s₀).length 0 + 1 ≤ (q.look + (q.ws.length + 1) * (2 * (κ * (N + 1)) + 1) + 2 + 2 * q.look) * seenOf q W I s₀ u D j := fun j hj => by
      have p := pos j hj
      generalize seenOf q W I s₀ u D j = m at p ⊢
      have a1 : κ * (m * N + 1) ≤ κ * (N + 1) * m := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by nlinarith)
      have a2 : (q.ws.length + 1) * (2 * (κ * (m * N + 1)) + 1) ≤ (q.ws.length + 1) * ((2 * (κ * (N + 1)) + 1) * m) := Nat.mul_le_mul_left _ (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2]; omega)
      have a3 : q.look ≤ q.look * m := Nat.le_mul_of_pos_right _ p
      have a4 : (q.look + (q.ws.length + 1) * (2 * (κ * (N + 1)) + 1) + 2 + 2 * q.look) * m = q.look * m + (q.ws.length + 1) * ((2 * (κ * (N + 1)) + 1) * m) + 2 * m + 2 * (q.look * m) := by ring
      rw [a4]; omega
    have tot := List.sum_le_sum each
    rw [List.sum_map_mul_left] at tot
    unfold finishUnit
    generalize q.look + (q.ws.length + 1) * (2 * (κ * (N + 1)) + 1) + 2 + 2 * q.look = B at tot ⊢
    have a5 : B * (s.marks.map (seenOf q W I s₀ u D)).sum ≤ B * (q.fan * (I.own W u D).length) := Nat.mul_le_mul_left _ sm
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega

theorem seen_self (D : ℕ) (l w : ℤ) : seen W I D D l w = 0 := seen_nil ((own_nil_iff le_rfl).1 (dated_self _)) l w

/-- **`renew`** costs nothing. -/
theorem act_renew {u D κ N : ℕ} {fin : Prop} {s : St σs σl} (h : StIs K q W I s₀ u D κ N fin s) : let r := s.act K D .renew
    StIs K q W I s₀ D D κ N False r.val ∧ r.cost = 0 ∧ r.val.ids = s.ids ∧ r.val.info = s.info := by
  refine ⟨⟨⟨h.same.1, rfl, rfl⟩, h.tri, h.empty, _, h.empty, ⟨List.nodup_nil, fun j => ⟨fun a => absurd a List.not_mem_nil, fun a => absurd rfl a⟩⟩, fun i a => absurd rfl a, fun e he => ?_⟩, rfl, rfl, rfl⟩
  obtain ⟨F, -, -, -, f4⟩ := h.gaps
  obtain ⟨x, x1, -⟩ := f4 e he
  exact ⟨x, x1, seen_self D _ _⟩

end RangeLIS.Short.Leaf
