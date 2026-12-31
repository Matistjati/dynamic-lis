import RangeLIS.Short.LeafLives
import RangeLIS.Short.LeafTree

/-!
# Leaf units, part 17: the helpers of one term

**Paper (short proof):** `lem:small`, `lem:prices`, `lem:history`, `eq:pivots`.

`Wide`: a number `ω` for all prices.  **`ord_side`**: the helper of an ordinary term, on its whole box; **`lay_good`**: a layer of a high term; **`dense_good`**: few layers miss a pair; **`thin_good`**: `W Λ ≲ m`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps WaveLIS
open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Little hiding Dense
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Shape)
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band strip)
open RangeLIS.BelowHalf.Piece (Keep)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Little.Parts} {b : ℕ} {W : Truth} {I : Place} {q : Site} {s₀ now : ℕ}

/-- **`ω` is large enough** for the price `κ` of an exact test. -/
structure Wide (P : Little.Parts) (q : Site) (κ ω : ℕ) : Prop where
  exact : κ ≤ ω
  sum : sumGood.1.unit q.n κ ≤ ω
  ord : (ordPrice₂ P.PS P.PM).1.unit q.n 0 ≤ ω
  leg : q.reads P.PL ≤ ω
  two : 2 ≤ ω
  bins : 2 * q.M ≤ ω
  look : 2 * q.look + q.ws.length + 2 ≤ ω
  walk : 2 * ((q.many + 2) * lg q.n + 1) + 2 * (q.many * lg q.n + 1) + 2 ≤ ω
  tree : lg q.n + 1 ≤ ω ∧ q.many ≤ ω

theorem masks_abs {S : Shape} {k : ℕ} {D : Mat} (h : Masks S k D) : ∀ i z, S.Feas i z → |D i z| ≤ k := by
  induction h with
  | zero e => intro i z f; rw [e i z f]; simp
  | step _ o ih =>
    intro i z f
    have a := ih i z f
    obtain ⟨A, o | o⟩ := o
    · by_cases c : A i z
      · have g := o.gain i z c; push_cast; rw [abs_le] at a ⊢; omega
      · have g := o.same i z f c; push_cast; rw [abs_le] at a ⊢; omega
    · by_cases c : A i z
      · have g := o.gain i z c; push_cast; rw [abs_le] at a ⊢; omega
      · have g := o.same i z f c; push_cast; rw [abs_le] at a ⊢; omega

/-! ### Ordinary terms -/

theorem ord_reads (S : Sit b W I q s₀ now) (hP : P.Good K V) {D : ℕ} (h : D ≤ now) {e : Little.Item} {o : Ordi σs} (ho : CellIs P K V q (listOf W I) (actOn W I) s₀ D e (.ord o)) {κ ω : ℕ} (hω : Wide P q κ ω) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ D) :
    (ordRead K q o s).Reads (full e.term.l e.term.h e.term.v e.term.w) (transAt W I s) ω := by
  obtain ⟨-, a, _, _, c⟩ := ho
  have g := ord_good hP.quick S.given h c hω.ord
  intro x z f
  have f' := feas_full.1 f
  unfold ordRead transAt transfer
  by_cases c : x ≤ z
  · rw [if_pos c, if_pos c]
    have := g.read s h1 h2 x z (by rw [a]; exact ⟨f'.1.1, f'.1.2, f'.2.1, f'.2.2, c⟩)
    rw [pts_list S.hW, ← S.site.slab.1, ← S.site.slab.2]
    exact this
  · rw [if_neg c, if_neg c, S.slope]; exact ⟨rfl, Nat.zero_le _⟩

/-- **The helper of an ordinary term.** -/
theorem ord_side (S : Sit b W I q s₀ now) (hP : P.Good K V) {u D : ℕ} (h0 : s₀ ≤ u) (h1 : u ≤ D) (h : D ≤ now) {e : Little.Item} {o : Ordi σs} (ho : CellIs P K V q (listOf W I) (actOn W I) s₀ D e (.ord o)) {κ N ω : ℕ} (hω : Wide P q κ ω)
    (cx : CellOk I q e.term N (.ord o : Little.Cell σs σl)) {fin : Prop} {g : Option Gap} (hg : GapOk W I e.term u D κ N fin (.ord o : Little.Cell σs σl) g) :
    (sideOf (ordRead K q o u) (ordRead K q o D) (ordGap g)).Good (full e.term.l e.term.h e.term.v e.term.w) (transAt W I u) (transAt W I D) (seen W I u D e.term.l e.term.w) ω ω (2 * seen W I u D e.term.l e.term.w) (ω * seen W I u D e.term.l e.term.w) fin := by
  have pl := cx.place S
  refine side_good sumGood.2 (box_of cx.takes) (gap_ord S cx h1 hg) (trans_near S.hW S.slab h1 pl.1 pl.2 le_rfl le_rfl) hω.exact hω.sum (ord_reads S hP h ho hω h0 h1) (ord_reads S hP h ho hω (h0.trans h1) le_rfl) (fun f p => ?_) fun z => ?_
  · match g, hg with
    | none, hg => exact absurd hg (by change 0 < _ at p; intro c; change seen W I u D e.term.l e.term.w = 0 at c; omega)
    | some (.ord a), hg => exact hg.2.2 f
  · match g, hg with
    | none, hg => rfl
    | some (.ord a), hg => exact absurd z (by have := hg.1; omega)

/-! ### Layers -/

theorem lay_reads (S : Sit b W I q s₀ now) (hP : P.Good K V) {D : ℕ} (h : D ≤ now) {e : Little.Item} {c : High σl} (hc : CellIs P K V q (listOf W I) (actOn W I) s₀ D e (.high c)) {κ ω : ℕ} (hω : Wide P q κ ω) {γ : ℕ} {l : Lay} (hγ : c.lays[γ]? = some l) (hl : Pivots I e.term l.ps) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ D) :
    (Entry.Reads (fun x p => (c.stand K q γ l).rA s x (p - 1)) (full e.term.l e.term.h 1 l.ps.size) (flAt W I l.ps s) ω) ∧ Entry.Reads (fun p z => (c.stand K q γ l).rC s (p - 1) z) (full 1 l.ps.size e.term.v e.term.w) (slAt W I l.ps s) ω := by
  obtain ⟨-, a, k, _, _, u⟩ := hc
  obtain ⟨r1, r2⟩ := stand_reads hP.quick S.given.site u S.given.story h hγ h1 h2
  have la : l.last = (l.ps.size : ℤ) - 1 := rfl
  constructor
  · intro x p f
    have f' := feas_full.1 f
    have := r1 x (p - 1) (feas_full.2 ⟨by rw [a]; exact f'.1, by omega, by omega⟩)
    rw [fl_lay S hl s f'.1.1 f'.2.1 f'.2.2, ← a]
    exact ⟨this.1, this.2.trans hω.leg⟩
  · intro p z f
    have f' := feas_full.1 f
    have := r2 (p - 1) z (feas_full.2 ⟨⟨by omega, by omega⟩, by rw [a]; exact f'.2⟩)
    rw [sl_lay S hl s f'.2.2 f'.1.1 f'.1.2, ← a]
    exact ⟨this.1, this.2.trans hω.leg⟩

/-- **A layer of a high term**, with its accumulators `a`. -/
theorem lay_good (S : Sit b W I q s₀ now) (hP : P.Good K V) {u D : ℕ} (h0 : s₀ ≤ u) (h1 : u ≤ D) (h : D ≤ now) {e : Little.Item} {c : High σl} (hc : CellIs P K V q (listOf W I) (actOn W I) s₀ D e (.high c)) {κ N ω : ℕ} (hω : Wide P q κ ω)
    (cx : CellOk I q e.term N (.high c : Little.Cell σs σl)) (hk : e.term.h < e.term.v) {γ : ℕ} {l : Lay} (hγ : c.lays[γ]? = some l) {fin : Prop} {a : Acc × Acc}
    (ha : a.1.Is e.term.l e.term.h 1 l.ps.size (flAt W I l.ps u) (flAt W I l.ps D) (seen W I u D e.term.l e.term.w) κ N ∧ a.2.Is 1 l.ps.size e.term.v e.term.w (slAt W I l.ps u) (slAt W I l.ps D) (seen W I u D e.term.l e.term.w) κ N)
    (hf : fin → 0 < seen W I u D e.term.l e.term.w → (∃ T, a.1.flat = some T ∧ Exact T (full e.term.l e.term.h 1 l.ps.size) (fun i z => flAt W I l.ps D i z - flAt W I l.ps u i z) κ) ∧
      ∃ T, a.2.flat = some T ∧ Exact T (full 1 l.ps.size e.term.v e.term.w) (fun i z => slAt W I l.ps D i z - slAt W I l.ps u i z) κ)
    (hz : seen W I u D e.term.l e.term.w = 0 → a.1.flat = none ∧ a.2.flat = none) : (layerOf K q c u D γ l a).Good W I u D ω ω ω ω fin (boxT e.term) (seen W I u D e.term.l e.term.w) := by
  have pl := cx.place S
  obtain ⟨-, x2, x3⟩ := cx.lays c rfl
  have L := x3 l (List.mem_of_getElem? hγ)
  obtain ⟨b1, b2⟩ := L.boxes (box_of cx.takes)
  have r := fun s (h1 : s₀ ≤ s) (h2 : s ≤ D) => lay_reads S hP h hc hω hγ L.piv h1 h2
  have two : 2 * seen W I u D e.term.l e.term.w ≤ ω * seen W I u D e.term.l e.term.w := Nat.mul_le_mul_right _ hω.two
  refine ⟨L.piv.marks, L.piv.up, fun p p1 p2 => ⟨(L.piv.inside p p1 p2).1, (L.piv.inside p p1 p2).2⟩, ?_, ?_⟩
  · exact (side_good sumGood.2 b1 ha.1 (first_near S.hW S.slab h1 pl.1 pl.2 L.piv.marks le_rfl fun p h1 h2 => (L.piv.inside p h1 h2).2) hω.exact hω.sum (r u h0 h1).1 (r D (h0.trans h1) le_rfl).1 (fun f p => (hf f p).1) fun z => (hz z).1).mono le_rfl le_rfl two le_rfl
  · exact (side_good sumGood.2 b2 ha.2 (second_near S.hW S.slab h1 pl.1 pl.2 L.piv.marks le_rfl fun p h1 h2 => (L.piv.inside p h1 h2).1.le) hω.exact hω.sum (r u h0 h1).2 (r D (h0.trans h1) le_rfl).2 (fun f p => (hf f p).2) fun z => (hz z).2).mono le_rfl le_rfl two le_rfl

/-! ### Scores -/

theorem trans_strip (S : Sit b W I q s₀ now) (s : ℕ) {x z : ℤ} (h : x ≤ z) : transAt W I s x z = strip (listOf W I s) q.a q.b x z := by
  unfold transAt transfer strip; rw [if_pos h, pts_list S.hW, S.site.slab.1, S.site.slab.2]

/-- **eq:pivots**: `Λ` is twice the score at the birth. -/
theorem thin_good (S : Sit b W I q s₀ now) {D : ℕ} (h0 : s₀ ≤ D) (h : D ≤ now) {e : Little.Item} (he : e ∈ ents q W I s₀) (hk : e.term.kind = .high) {c : High σl} {D' : ℕ} (hc : CellIs P K V q (listOf W I) (actOn W I) s₀ D' e (.high c)) :
    transAt W I D e.term.l e.term.w ≤ (2 * DynLIS.lis (e.pts.map Prod.snd) : ℕ) ∧ ∀ l ∈ c.lays, l.ps.size * (2 * DynLIS.lis (e.pts.map Prod.snd)) ≤ 2 * q.M * e.pts.length := by
  have T := term_in S.given he
  have hh := S.given.story.holds le_rfl S.given.story.span
  have w : e.term.l ≤ e.term.w := T.site.1.trans T.site.2.2.2
  have ls := lis_strip hh w T.labels.1 T.labels.2
  rw [← T.pts, ← trans_strip S s₀ w] at ls
  have hi := (T.high hk).1
  rw [← trans_strip S s₀ w, ← ls] at hi
  have hi' : q.M * q.quota ≤ DynLIS.lis (e.pts.map Prod.snd) := by exact_mod_cast hi
  have sn := seen_quota S le_rfl h0 h e.term.l e.term.w
  have pl : I.d ≤ e.term.l ∧ e.term.w ≤ I.e := by rw [← S.site.labels.1, ← S.site.labels.2]; exact T.labels
  have m := masks_abs (trans_near (l := e.term.l) (w := e.term.w) (x₀ := e.term.l) (x₁ := e.term.l) (z₀ := e.term.w) (z₁ := e.term.w) S.hW S.slab h0 pl.1 pl.2 le_rfl le_rfl).masks e.term.l e.term.w (feas_full.2 ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩)
  beta_reduce at m
  have q1 : q.quota ≤ q.M * q.quota := Nat.le_mul_of_pos_left _ (by have := S.given.site.bins.1; omega)
  refine ⟨by rw [abs_le] at m; push_cast; omega, fun l hl => ?_⟩
  obtain ⟨-, a, k, _, _, u⟩ := hc
  have t := (u.lays l hl).thin
  rw [a, ← T.pts] at t
  calc _ = 2 * (l.ps.size * DynLIS.lis (e.pts.map Prod.snd)) := by ring
    _ ≤ 2 * (q.M * e.pts.length) := Nat.mul_le_mul_left _ t
    _ = _ := by ring

/-! ### The layers that miss a pair -/

theorem countP_fin {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] : l.countP (fun x => decide (p x)) = Nat.card {γ : Fin l.length // p (l.get γ)} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.countP_eq_length_filter, ← List.map_id (List.ofFn l.get), List.ofFn_eq_map, List.map_map, List.filter_map, List.length_map, Finset.card_def]
  congr 2

open Classical in
theorem dense_good (S : Sit b W I q s₀ now) (hP : P.Good K V) {D : ℕ} (h : D ≤ now) {e : Little.Item} (he : e ∈ ents q W I s₀) (hk : e.term.kind = .high) {c : High σl} (hc : CellIs P K V q (listOf W I) (actOn W I) s₀ D e (.high c)) (hη : q.η = PaperText.Below.bits W.n ^ 3)
    {ls : List LayerView} (hls : ls.map LayerView.ps = c.lays.map Lay.ps) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ D) : Dense W I ls (boxT e.term) s := by
  obtain ⟨-, a, k, _, _, u⟩ := hc
  have T := term_in S.given he
  have G := high_good hP.quick S.given he hk a u h
  obtain ⟨A, C, ht, at_, st, li⟩ := G.stand
  have cv := (st q.L le_rfl).cover
  have ln : ls.length = c.lays.length := by have := congrArg List.length hls; simpa using this
  have lE : (c.stands K q).length = c.lays.length := by unfold High.stands; rw [List.length_mapIdx]
  intro x z hx hz
  have cr := T.cross (by rw [hk]; decide)
  have xz : x ≤ z := by
    have g1 : x ≤ e.term.h := hx.2
    have g2 : e.term.v ≤ z := hz.1
    omega
  have cv' := cv s x z h1 h2 (by rw [a]; exact ⟨hx, hz⟩)
  rw [countP_fin ls fun l => ¬ (l.at_ W I s).Hits (transAt W I s) x z]
  have L3 : Curve.Text.L W.n ^ 3 = q.η := by rw [hη]; unfold Curve.Text.L PaperText.Below.bits; rfl
  rw [L3]
  refine le_trans (Nat.mul_le_mul_left _ ?_) ((cv'.trans_eq lE).trans_eq ln.symm)
  refine Nat.card_le_card_of_injective (fun γ => ⟨⟨γ.1.1, by have := γ.1.2; omega⟩, fun hh => γ.2 ?_⟩) fun γ γ' h => Subtype.ext (Fin.ext (by simpa using h))
  obtain ⟨p, p1, -, p3⟩ := hh
  have i1 : γ.1.1 < c.lays.length := by have := γ.1.2; omega
  have E1 : (c.stands K q).get ⟨γ.1.1, by omega⟩ = c.stand K q γ.1.1 c.lays[γ.1.1] := by unfold High.stands; simp
  have E2 : (ls.get γ.1).ps = c.lays[γ.1.1].ps := by
    have := congrArg (fun L => L[γ.1.1]?) hls
    simpa [List.getElem?_eq_getElem i1, List.getElem?_eq_getElem γ.1.2] using this
  obtain ⟨γ', l, g1, g2, g3, -⟩ := li _ (List.get_mem (c.stands K q) ⟨γ.1.1, by omega⟩)
  rw [E1] at g2
  have g4 : γ' = γ.1.1 := (congrArg StandLayer.id g2).symm
  subst g4
  rw [List.getElem?_eq_getElem i1, Option.some_inj] at g1
  subst g1
  have ax := (u.lays _ (List.getElem_mem i1))
  have pv : Pivots I e.term c.lays[γ.1.1].ps := a ▸ pivots_of S.site ax
  rw [(g3 s).1, (g3 s).2, a] at p3
  rw [E1] at p1
  have p1' : 0 ≤ p ∧ p ≤ (c.lays[γ.1.1].ps.size : ℤ) - 1 := p1
  refine ⟨p + 1, ⟨by omega, ?_⟩, ?_⟩
  · change p + 1 ≤ ((ls.get γ.1).ps.size : ℤ); rw [E2]; omega
  · rw [at_fl, at_sl, E2, fl_lay S pv s hx.1 (by omega) (by omega), sl_lay S pv s hz.2 (by omega) (by omega), show p + 1 - 1 = p by ring, p3]
    unfold Story.T Curve.trans transAt transfer
    rw [if_pos xz, if_pos xz, pts_list S.hW, S.site.slab.1, S.site.slab.2]

end RangeLIS.Short.Leaf
