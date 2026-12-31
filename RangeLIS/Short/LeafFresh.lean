import RangeLIS.Short.LeafView

/-!
# Leaf units, part 20: the names of the terms, and their sizes

**Paper (short proof):** `lem:small`: "leaf units with `m_j` points have `≲ 1 + m_j/S` terms and pivots"; the rows for `lem:cold-general`.

`fresh_zero`: at the birth the rows and the points of a term are right; `stays`: the terms of two dates have the same rectangles and pivots; `narrow_at`; **`sizes_le`**: `S ∑ size ≤ c (S + |Z|)`, `points_le`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps WaveLIS
open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Little hiding Dense
open RangeLIS.Curve.Ind (Truth Place)
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band strip mem_band)
open RangeLIS.BelowHalf.Piece (Keep)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Little.Parts} {b : ℕ} {W : Truth} {I : Place} {q : Site} {s₀ now : ℕ}
variable {u D κ N ω : ℕ} {fin : Prop} {s : St σs σl}

theorem fresh_zero (S : Sit b W I q s₀ now) {e : Little.Item} (he : e ∈ ents q W I s₀) (x : Cell σs σl) (g : Option Gap) (u D : ℕ) : Fresh W I s₀ (termOf K q u D e x g) := by
  have T := term_in S.given he
  have hh := S.given.story.holds le_rfl S.given.story.span
  have len : e.pts.length ≤ q.n := by rw [T.pts]; exact (List.length_filter_le _ _).trans hh.size
  have nk : (e.pts.map Prod.snd).Nodup := by rw [T.pts]; exact hh.heights.sublist (List.filter_sublist.map _)
  obtain ⟨r1, r2, -⟩ := rows_spec T.site.1 nk len
  have m : ∀ c : PaperText.Below.Pt, c ∈ e.pts ↔ c ∈ I.pop W s₀ ∧ e.term.l < c.2 ∧ c.2 ≤ e.term.w := fun c => by
    rw [T.pts, mem_band]; exact and_congr_left fun _ => PaperText.Below.mem_pl
  refine ⟨⟨r1, fun y => (r2 y).trans ?_⟩, ?_⟩
  · change (e.term.l ≤ y ∧ y ≤ e.term.h) ∧ _ ↔ (e.term.l ≤ y ∧ y ≤ e.term.h) ∧ (y = e.term.h ∨ _)
    refine and_congr_right fun ⟨y1, y2⟩ => ?_
    by_cases c : y = e.term.h
    · simp [c]
    · refine or_congr_right (exists_congr fun p => ?_)
      rw [m p]
      have := T.site.2.2.2
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega, by omega⟩, h.2⟩⟩
  · change ((I.pop W s₀).filter fun c => e.term.l < c.2 ∧ c.2 ≤ e.term.w).card ≤ e.pts.length
    refine le_trans (Finset.card_le_card fun c hc => ?_) (List.toFinset_card_le e.pts)
    exact List.mem_toFinset.2 ((m c).2 (Finset.mem_filter.1 hc))

/-- **The terms stay.** -/
theorem stays {D D' u u' : ℕ} {e : Little.Item} {x x' : Cell σs σl} (g g' : Option Gap) (h : CellIs P K V q (listOf W I) (actOn W I) s₀ D e x) (h' : CellIs P K V q (listOf W I) (actOn W I) s₀ D' e x') : Stays (termOf K q u D e x g) (termOf K q u' D' e x' g') := by
  have cs := cellPs_same h h'
  refine ⟨rfl, rfl, by change 1 + cellPs x' = 1 + cellPs x; rw [cs], rfl, ?_⟩
  match x, x', h, h' with
  | .ord _, .ord _, _, _ => trivial
  | .high c, .high c', h, h' =>
    change (layersT K q c' u' D' 0 c'.lays (highGap g')).val.map LayerView.ps = (layersT K q c u D 0 c.lays (highGap g)).val.map LayerView.ps
    rw [(layers_spec ..).2.1, (layers_spec ..).2.1]; exact ps_same h h'
  | .ord _, .high _, h, h' => exact absurd h'.1 h.1
  | .high _, .ord _, h, h' => exact absurd h.1 h'.1

theorem narrow_at (S : Sit b W I q s₀ now) {e : Little.Item} (he : e ∈ ents q W I s₀) {x : Cell σs σl} (g : Option Gap) (h : CellIs P K V q (listOf W I) (actOn W I) s₀ D e x) {ls : List LayerView} (hl : (termOf K q u D e x g).body = .high ls) :
    ∀ l ∈ ls, l.ps.size ≤ 8 * (q.M + 1) * q.S := by
  match x, h, hl with
  | .high c, h, hl =>
    have : ls = (layersT K q c u D 0 c.lays (highGap g)).val := by injection hl with hl; exact hl.symm
    subst this
    intro v hv
    have hm : v.ps ∈ c.lays.map Lay.ps := by rw [← (layers_spec K q c u D c.lays 0 (highGap g)).2.1]; exact List.mem_map_of_mem hv
    obtain ⟨l, l1, l2⟩ := List.mem_map.1 hm
    rw [← l2]
    exact ((((cell_ok S he h (N := 8 * (q.M + 1) * q.S) le_rfl).lays c rfl).2.2 l l1).few).1

/-! ### Sizes -/

theorem sum_mul_le {α : Type} (l : List α) (f g : α → ℕ) (c : ℕ) (h : ∀ x ∈ l, f x * c ≤ g x) : (l.map f).sum * c ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have a := h x List.mem_cons_self
    have b := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]; omega

theorem sum_lin {α : Type} (l : List α) (f : α → ℕ) (a c : ℕ) : (l.map fun x => a + c * f x).sum = a * l.length + c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

/-- The pivots of a term: `≲ m/S`. -/
theorem cellPs_le {e : Little.Item} (T : TermIn q (listOf W I s₀) e) {x : Cell σs σl} (h : CellIs P K V q (listOf W I) (actOn W I) s₀ D e x) : cellPs x * q.S ≤ q.ws.length * (4 * (q.M + 1)) * e.pts.length := by
  match x, h with
  | .ord _, _ => change 0 * q.S ≤ _; rw [Nat.zero_mul]; exact Nat.zero_le _
  | .high c, h =>
    obtain ⟨-, a, k, _, _, U⟩ := h
    rw [cellPs_high, List.map_map]
    refine (sum_mul_le c.lays _ (fun _ => 4 * (q.M + 1) * e.pts.length) q.S fun l hl => ?_).trans ?_
    · have w := (U.lays l hl).wide
      rw [a, ← T.pts] at w
      refine le_trans ?_ w
      change l.ps.size * q.S ≤ _
      refine Nat.mul_le_mul_right _ ?_
      nlinarith [Nat.zero_le (2 ^ k), Nat.zero_le (l.ps.size * 2 ^ k)]
    · rw [List.map_const', List.sum_replicate, U.count, smul_eq_mul]; exact le_of_eq (by ring)

theorem points_le (S : Sit b W I q s₀ now) : ((ents q W I s₀).map fun e => e.pts.length).sum ≤ q.fan * (listOf W I s₀).length := by
  refine le_trans (le_of_eq ?_) ((tree_facts S.given).mass (listOf W I s₀))
  exact congrArg List.sum (List.map_congr_left fun e he => by rw [(term_in S.given he).pts])

/-- The factor of the sizes. -/
def sizeUnit (q : Site) : ℕ := q.fan * (1 + q.ws.length * (4 * (q.M + 1)))

/-- **All sizes together**: `S ∑ size ≤ c (S + |Z|)`. -/
theorem sizes_le (S : Sit b W I q s₀ now) (hP : P.Good K V) (h0 : s₀ ≤ u) (h1 : u ≤ D) (h : D ≤ now) (hs : Full K q W I s₀ u D κ N fin s) (hω : Wide P q κ ω) :
    ((s.view K).all.val.map fun j => (((((s.view K).term j).val.map TermView.size).getD 0))).sum * q.S ≤ sizeUnit q * (q.S + (listOf W I s₀).length) := by
  have tf := tree_facts S.given
  change (s.ids.map fun j => ((((s.term K j).val.map TermView.size).getD 0))).sum * q.S ≤ _
  rw [hs.ids, List.map_map]
  refine (sum_mul_le _ _ (fun e => q.S + q.ws.length * (4 * (q.M + 1)) * e.pts.length) q.S fun e he => ?_).trans ?_
  · obtain ⟨x, g, a1, -, a3, -⟩ := term_val S hP h0 h1 h hs hω he
    change (((s.term K e.id).val.map TermView.size).getD 0) * q.S ≤ _
    rw [a3]
    change (1 + cellPs x) * q.S ≤ _
    have := cellPs_le (term_in S.given he) a1
    rw [Nat.add_mul, Nat.one_mul]; omega
  · rw [sum_lin]
    have a := Nat.mul_le_mul_left (q.ws.length * (4 * (q.M + 1))) (points_le (q := q) S)
    have c : q.S * (ents q W I s₀).length ≤ q.fan * (q.S + (listOf W I s₀).length) := tf.count
    calc _ ≤ q.fan * (q.S + (listOf W I s₀).length) + q.ws.length * (4 * (q.M + 1)) * (q.fan * (listOf W I s₀).length) := Nat.add_le_add c a
      _ ≤ q.fan * (q.S + (listOf W I s₀).length) + q.ws.length * (4 * (q.M + 1)) * (q.fan * (q.S + (listOf W I s₀).length)) := by gcongr; omega
      _ = _ := by unfold sizeUnit; ring

end RangeLIS.Short.Leaf
