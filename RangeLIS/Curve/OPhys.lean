import RangeLIS.Curve.OMask
import RangeLIS.PaperText.FArt

/-!
# Physical sources: what paper 2 supplies for a row of groups

**Paper:** `lem:low-step`.

`Near S k M M'`: a path of `k` signed unit masks from `M` to a matrix that has the entries of `M'` (`Path` itself asks for equal functions, also where there are no entries).

`Src` is a row of consecutive slot groups with physical names: vertices `p i`, "ordered by increasing height and decreasing slot", that may begin inside the row (P4, "In the second the name is a physical source inside a group").
All profiles are scores of paper 2: `F k s i x = ch (p i) (cut k, x)`, `M k s x j = T_s(x, j)` in the slab `(cut k, cut (k+1)]`.

* `Src.good`: such a row satisfies **all** hypotheses `Row.Good` of `PDefs.lean`, with `D` = the number of events in the box of the row.  "The same mask condition on the true prefix profiles at all the cuts" is one mask for each event **at every cut directly by the event mask of paper 2**, because every profile is a score from one vertex; the product-mask lemma is not needed here.
* `Src.near`, `Src.raw_near`: the same as paths, for the profiles and for the groups.

Supplied by paper 2 (`PaperText/F*.lean`): `ch_tr_split`, `ch_tr_join` (composition), `ch_monge` (increasing differences), `WaveLIS.point_box` (event mask).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit)
open RangeLIS.Curve.High (mx le_mx mx_mem mx_le mx_congr)
open RangeLIS.Curve.Pass (Row)
open RangeLIS.PaperText.Below

/-! ### Paths up to the entries that do not exist -/

/-- A path of `k` steps from `M` to a matrix with the entries of `M'`. -/
def Near (S : Shape) (k : ℕ) (M M' : Mat) : Prop := ∃ N, Path S k M N ∧ ∀ p j, S.Feas p j → N p j = M' p j

section near

variable {S : Shape} {k m : ℕ} {M M' M'' N : Mat}

theorem rising_congr (h : Rising S M) (e : ∀ p j, S.Feas p j → N p j = M p j) (hS : ∀ i i', S.Row i → S.Row i' → i ≤ i' → S.adm i ≤ S.adm i') : Rising S N := fun s t j k rs st ft jk hk => by
  have m := hS s t rs ft.1 st
  have h1 := ft.2.1
  rw [e s k ⟨rs, by omega, hk⟩, e t j ft, e s j ⟨rs, by omega, ft.2.2⟩, e t k ⟨ft.1, by omega, hk⟩]
  exact h s t j k rs st ft jk hk

theorem OneStep.congr (h : OneStep S M M') (e : ∀ p j, S.Feas p j → N p j = M p j) (e' : ∀ p j, S.Feas p j → M'' p j = M' p j) : OneStep S N M'' := by
  obtain ⟨A, h | h⟩ := h
  · exact ⟨A, Or.inl ⟨h.sub, h.box, fun p j a => by rw [e' p j (h.sub p j a), e p j (h.sub p j a)]; exact h.gain p j a, fun p j f a => by rw [e' p j f, e p j f]; exact h.same p j f a⟩⟩
  · exact ⟨A, Or.inr ⟨h.sub, h.box, fun p j a => by rw [e' p j (h.sub p j a), e p j (h.sub p j a)]; exact h.gain p j a, fun p j f a => by rw [e' p j f, e p j f]; exact h.same p j f a⟩⟩

theorem OneStep.symm (h : OneStep S M M') : OneStep S M' M := by
  obtain ⟨A, h | h⟩ := h
  · exact ⟨A, Or.inr h⟩
  · exact ⟨A, Or.inl h⟩

theorem OneStep.none (e : ∀ p j, S.Feas p j → M' p j = M p j) : OneStep S M M' :=
  ⟨fun _ _ => False, Or.inl ⟨fun _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim, fun _ _ h => h.elim, fun p j f _ => e p j f⟩⟩

theorem Path.symm (h : Path S k M M') : Path S k M' M := by
  induction h with
  | refl h => exact .refl h
  | @step k M M' M'' p o r ih =>
    have := (Path.step (Path.refl r) (OneStep.symm o) p.rising.2).trans ih
    rwa [Nat.add_comm] at this

/-- An empty step. -/
theorem Path.more (h : Path S k M M') (hk : k ≤ m) : Path S m M M' := by
  induction m, hk using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact .step ih (OneStep.none fun _ _ _ => rfl) ih.rising.2

theorem _root_.RangeLIS.Curve.Path.near (h : Path S k M M') : Near S k M M' := ⟨M', h, fun _ _ _ => rfl⟩

theorem Near.more (h : Near S k M M') (hk : k ≤ m) : Near S m M M' := by
  obtain ⟨N, h, e⟩ := h; exact ⟨N, Path.more h hk, e⟩

theorem Near.masks (h : Near S k M M') : Masks S k fun p j => M' p j - M p j := by
  obtain ⟨N, h, e⟩ := h
  exact h.masks.congr fun p j f => by rw [e p j f]

theorem Path.start (hS : ∀ i i', S.Row i → S.Row i' → i ≤ i' → S.adm i ≤ S.adm i') (h : Path S k M M') (e : ∀ p j, S.Feas p j → N p j = M p j) : Near S k N M' := by
  induction h with
  | refl h => exact ⟨N, .refl (rising_congr h e hS), e⟩
  | @step k M M' M'' p o r ih =>
    obtain ⟨N', h', e'⟩ := ih e
    exact ⟨M'', .step h' (OneStep.congr o e' fun _ _ _ => rfl) r, fun _ _ _ => rfl⟩

theorem Near.trans (hS : ∀ i i', S.Row i → S.Row i' → i ≤ i' → S.adm i ≤ S.adm i') (h : Near S k M M') (h' : Near S m M' M'') : Near S (k + m) M M'' := by
  obtain ⟨N, h, e⟩ := h
  obtain ⟨N', h', e'⟩ := h'
  obtain ⟨N'', h'', e''⟩ := Path.start hS h' e
  exact ⟨N'', h.trans h'', fun p j f => (e'' p j f).trans (e' p j f)⟩

end near

/-! ### One vertex to one vertex -/

section physical

variable {P : Finset Pt} {u v u' v' t y : Pt} {c : Pt} {w x₀ x₁ d e₁ : ℤ}

/-- The event mask of paper 2 for any vertices: `u, t, u'` and `v, y, v'` go from south-east to north-west. -/
theorem ch_patch (hP : SlotInj P) (h1 : ch (P.erase c) u v < ch P u v) (h2 : ch (P.erase c) u' v' < ch P u' v') (a : WaveLIS.NW u t) (b : WaveLIS.NW t u') (a' : WaveLIS.NW v y) (b' : WaveLIS.NW y v') :
    ch (P.erase c) t y < ch P t y := by
  have e : ∀ u v : Pt, ch (P.erase c) u v < ch P u v ↔ WaveLIS.Changed (pl P) c u v := fun u v => by
    unfold WaveLIS.Changed
    rw [← ch_eq_score hP, ← ch_erase_score hP]; exact Int.ofNat_lt.symm
  rw [e] at h1 h2 ⊢
  exact WaveLIS.point_box (pl_sorted hP) h1 h2 a b a' b'

/-- The names of a cut: the vertices `p i` in or before the slot `c₀`, their heights do not decrease and their slots do not increase. -/
structure Fan (S : Shape) (p : ℤ → Pt) (c₀ : ℤ) : Prop where
  adm : ∀ i, S.Row i → S.adm i = (p i).2
  west : ∀ i, S.Row i → (p i).1 ≤ c₀
  nw : ∀ i i', S.Row i → S.Row i' → i ≤ i' → WaveLIS.NW (p i) (p i')

variable {S : Shape} {p : ℤ → Pt} {c₀ : ℤ}

theorem Fan.mono (h : Fan S p c₀) : ∀ i i', S.Row i → S.Row i' → i ≤ i' → S.adm i ≤ S.adm i' := fun i i' r r' q => by
  rw [h.adm i r, h.adm i' r']; exact (h.nw i i' r r' q).2

/-- The scores from the vertices to the slot `c₀`. -/
def scores (P : Finset Pt) (p : ℤ → Pt) (c₀ : ℤ) : Mat := fun i x => (ch P (p i) (c₀, x) : ℤ)

theorem Fan.rising (h : Fan S p c₀) (hP : SlotInj P) : Rising S (scores P p c₀) := fun s t j k rs st ft jk hk => by
  have m := h.nw s t rs ft.1 st
  have h1 := ft.2.1
  rw [h.adm t ft.1] at h1
  have := ch_monge hP (u := p s) (u' := p t) (v := (c₀, j)) (v' := (c₀, k)) m.1 m.2 le_rfl jk ⟨h.west t ft.1, h1⟩ ⟨h.west s rs, m.2.trans (h1.trans jk)⟩
  unfold scores; exact_mod_cast this

/-- **One point more or less changes the scores by one mask.** -/
theorem Fan.edit (h : Fan S p c₀) (hP : SlotInj P) (c : Pt) : ∃ A, Edit S (scores (P.erase c) p c₀) (scores P p c₀) A := by
  refine ⟨fun i x => S.Feas i x ∧ ch (P.erase c) (p i) (c₀, x) < ch P (p i) (c₀, x), fun _ _ a => a.1, ?_, fun i x a => ?_, fun i x f a => ?_⟩
  · rintro i i' j j' q y ⟨f, g⟩ ⟨f', g'⟩ iq qi' jy yj'
    have rq : S.Row q := ⟨f.1.1.trans iq, lt_of_le_of_lt qi' f'.1.2⟩
    have k := ch_patch hP g g' (h.nw i q f.1 rq iq) (h.nw q i' rq f'.1 qi') (y := (c₀, y)) ⟨le_rfl, jy⟩ ⟨le_rfl, yj'⟩
    refine ⟨⟨rq, ?_, lt_of_le_of_lt yj' f'.2.2⟩, k⟩
    by_contra n
    have n : ¬ (p q).2 ≤ y := by rwa [h.adm q rq] at n
    rw [ch_erase_eq fun z => n (z.1.2.le.trans z.2.2)] at k
    exact lt_irrefl _ k
  · have := a.2
    have := ch_le_erase (P := P) c (p i) (c₀, x)
    unfold scores; omega
  · have : ¬ ch (P.erase c) (p i) (c₀, x) < ch P (p i) (c₀, x) := fun n => a ⟨f, n⟩
    have := ch_erase_le (P := P) c (p i) (c₀, x)
    unfold scores; omega

theorem Fan.event (h : Fan S p c₀) (hP : OneEach P) {e : Ev} (he : e.Ok P) : OneStep S (scores P p c₀) (scores (e.app P) p c₀) := by
  obtain ⟨A, hA⟩ := h.edit (Ev.one_hi hP he).slotInj e.c
  rw [← Ev.lo_eq] at hA
  rcases Ev.states he with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · rw [h2]; nth_rewrite 1 [h1]; exact ⟨A, Or.inl hA⟩
  · rw [h2]; nth_rewrite 1 [h1]; exact ⟨A, Or.inr hA⟩

/-- An event outside of the box of a pair does not change its score. -/
theorem ch_app_far {e : Ev} (h : ¬ (u ≺ e.c ∧ e.c ≤ v)) (P : Finset Pt) : ch (e.app P) u v = ch P u v := by
  unfold Ev.app
  split_ifs
  · by_cases m : e.c ∈ P
    · rw [Finset.insert_eq_of_mem m]
    · have := ch_erase_eq (P := insert e.c P) h
      rwa [Finset.erase_insert m, eq_comm] at this
  · exact ch_erase_eq h

/-- **A sequence of events**: one mask for each event with its point in the box `(w, c₀] × (d, e₁]` that contains all pairs. -/
theorem Fan.near (h : Fan S p c₀) (hw : ∀ i, S.Row i → w ≤ (p i).1 ∧ d ≤ (p i).2) (he : S.stop = e₁ + 1) : ∀ (es : List Ev) (P : Finset Pt), OneEach P → OkRun P es →
    Near S (es.countP fun e => decide (Ev.InBox w c₀ d e₁ e)) (scores P p c₀) (scores (runEv P es) p c₀)
  | [], P, hP, _ => (Path.refl (h.rising hP.slotInj)).near
  | e :: es, P, hP, ok => by
    have ih := h.near hw he es (e.app P) (Ev.one_app hP ok.1) ok.2
    have r := h.rising (Ev.one_app hP ok.1).slotInj
    rw [List.countP_cons]
    by_cases b : Ev.InBox w c₀ d e₁ e
    · rw [ite_eq_left (by simpa using b), Nat.add_comm]
      exact Near.trans h.mono (Path.step (Path.refl (h.rising hP.slotInj)) (h.event hP ok.1) r).near ih
    · rw [ite_eq_right (by simpa using b), Nat.add_zero, ← Nat.zero_add (List.countP _ _)]
      refine Near.trans h.mono ⟨_, Path.refl (h.rising hP.slotInj), fun i x f => ?_⟩ ih
      unfold scores
      rw [ch_app_far fun z => b ?_]
      have := hw i f.1
      have := f.2.2
      exact ⟨by have := z.1.1; omega, z.2.1, by have := z.1.2; omega, by have := z.2.2; simp only at this; omega⟩

/-! ### The slab as a special case -/

/-- The transfer of the slab `(x₀, x₁]` as a matrix. -/
def slab (P : Finset Pt) (x₀ x₁ : ℤ) : Mat := fun x j => (tr P x₀ x₁ x j : ℤ)

theorem fan_slab (h : x₀ ≤ x₁) (d stop : ℤ) : Fan (wedge d stop) (fun x => (x₀, x)) x₁ := ⟨fun _ _ => rfl, fun _ _ => h, fun _ _ _ _ q => ⟨le_rfl, q⟩⟩

theorem slab_rising (hP : OneEach P) (h : x₀ ≤ x₁) (d stop : ℤ) : Rising (wedge d stop) (slab P x₀ x₁) := (fan_slab h d stop).rising hP.slotInj

theorem slab_event (hP : OneEach P) (h : x₀ ≤ x₁) (d stop : ℤ) {e : Ev} (he : e.Ok P) : OneStep (wedge d stop) (slab P x₀ x₁) (slab (e.app P) x₀ x₁) := (fan_slab h d stop).event hP he

theorem slab_near (h : x₀ ≤ x₁) (d e₁ : ℤ) (es : List Ev) (hP : OneEach P) (ok : OkRun P es) :
    Near (wedge d (e₁ + 1)) (es.countP fun e => decide (Ev.InBox x₀ x₁ d e₁ e)) (slab P x₀ x₁) (slab (runEv P es) x₀ x₁) :=
  (fan_slab h d (e₁ + 1)).near (fun _ r => ⟨le_rfl, r.1⟩) rfl es P hP ok

/-- **Composition at a cut**: the score to the next cut is the maximum over the heights at this one. -/
theorem ch_next (hP : SlotInj P) {c₁ x : ℤ} (h1 : u.1 ≤ c₀) (h2 : c₀ ≤ c₁) (h3 : u.2 ≤ x) : (ch P u (c₁, x) : ℤ) = mx u.2 x fun s => (ch P u (c₀, s) : ℤ) + tr P c₀ c₁ s x := by
  refine le_antisymm ?_ (mx_le h3 fun s s1 s2 => by exact_mod_cast ch_tr_join hP h1 h2 s1 s2)
  obtain ⟨s, s1, s2, e⟩ := ch_tr_split hP h1 h2 h3
  rw [e]
  have := le_mx (f := fun s => (ch P u (c₀, s) : ℤ) + tr P c₀ c₁ s x) s1 s2
  push_cast; exact this

end physical

/-! ### A row with physical names -/

/-- Consecutive slot groups `(cut k, cut (k+1)]`, `k < g`, on the labels `d … e`; the points `P` at the date `u` and the events up to `t`; the names `a k … n₁` have their vertices `p i` in or before the slot `cut k`. -/
structure Src where
  g : ℕ
  cut : ℕ → ℤ
  d : ℤ
  e : ℤ
  n₁ : ℤ
  a : ℕ → ℤ
  p : ℤ → Pt
  P : Finset Pt
  es : List Ev

namespace Src

variable (Z : Src)

/-- The points at the date `u` (`false`) or `t` (`true`). -/
def pts (s : Bool) : Finset Pt := if s then runEv Z.P Z.es else Z.P

/-- The row of `PDefs.lean`. -/
def row : Row where
  g := Z.g
  d := Z.d
  e := Z.e
  n₁ := Z.n₁
  a := Z.a
  l i := (Z.p i).2
  F k s := scores (Z.pts s) Z.p (Z.cut k)
  M k s := slab (Z.pts s) (Z.cut k) (Z.cut (k + 1))

/-- What is assumed: a valid array and valid events, ordered cuts, "ordered by increasing height and decreasing slot", and every name begins at the cut that `a` says.  `w` is a slot to the left of all vertices. -/
structure Ok (w : ℤ) : Prop where
  one : OneEach Z.P
  run : OkRun Z.P Z.es
  cuts : ∀ k < Z.g, Z.cut k ≤ Z.cut (k + 1)
  names : ∀ k < Z.g, Z.a (k + 1) ≤ Z.a k
  begun : ∀ k ≤ Z.g, ∀ i, Z.a k ≤ i → i ≤ Z.n₁ → (Z.p i).1 ≤ Z.cut k
  order : ∀ i i', Z.a Z.g ≤ i → i ≤ i' → i' ≤ Z.n₁ → (Z.p i).2 ≤ (Z.p i').2 ∧ (Z.p i').1 ≤ (Z.p i).1
  labels : ∀ i, Z.a Z.g ≤ i → i ≤ Z.n₁ → Z.d ≤ (Z.p i).2 ∧ (Z.p i).2 ≤ Z.e
  west : ∀ i, Z.a Z.g ≤ i → i ≤ Z.n₁ → w ≤ (Z.p i).1

/-- The events with a point in `(x₀, x₁] × (d, e]`. -/
def count (x₀ x₁ : ℤ) : ℕ := Z.es.countP fun e => decide (Ev.InBox x₀ x₁ Z.d Z.e e)

variable {Z} {w : ℤ}

theorem Ok.after (h : Z.Ok w) (s : Bool) : OneEach (Z.pts s) := by
  cases s
  · exact h.one
  · exact OkRun.one h.one h.run

theorem Ok.last (h : Z.Ok w) {k : ℕ} (hk : k ≤ Z.g) : Z.a Z.g ≤ Z.a k := by
  have : ∀ m, k ≤ m → m ≤ Z.g → Z.a m ≤ Z.a k := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ m _ ih => exact fun q => (h.names m (by omega)).trans (ih (by omega))
  exact this Z.g hk le_rfl

theorem Ok.fan (h : Z.Ok w) {k : ℕ} (hk : k ≤ Z.g) : Fan (Z.row.shape k) Z.p (Z.cut k) where
  adm _ _ := rfl
  west i r := h.begun k hk i r.1 (Int.lt_add_one_iff.1 r.2)
  nw i i' r r' q := by
    have := h.order i i' ((h.last hk).trans r.1) q (Int.lt_add_one_iff.1 r'.2)
    exact ⟨this.2, this.1⟩

/-- **The true prefix profiles at every cut**: one signed mask for each event in the box to the left of the cut. -/
theorem Ok.near (h : Z.Ok w) {k : ℕ} (hk : k ≤ Z.g) : Near (Z.row.shape k) (Z.count w (Z.cut k)) (Z.row.F k false) (Z.row.F k true) :=
  (h.fan hk).near (fun i r => ⟨h.west i ((h.last hk).trans r.1) (Int.lt_add_one_iff.1 r.2), (h.labels i ((h.last hk).trans r.1) (Int.lt_add_one_iff.1 r.2)).1⟩) rfl Z.es Z.P h.one h.run

/-- The raw transfer of a group: one signed mask for each event of the group. -/
theorem Ok.raw_near (h : Z.Ok w) {k : ℕ} (hk : k < Z.g) : Near Z.row.pairs (Z.count (Z.cut k) (Z.cut (k + 1))) (Z.row.M k false) (Z.row.M k true) :=
  slab_near (h.cuts k hk) Z.d Z.e Z.es h.one h.run

theorem count_mono {x₀ x₁ y₀ y₁ : ℤ} (h : y₀ ≤ x₀) (h' : x₁ ≤ y₁) : Z.count x₀ x₁ ≤ Z.count y₀ y₁ :=
  List.countP_mono_left fun e _ q => by
    rw [decide_eq_true_eq] at q ⊢
    exact ⟨lt_of_le_of_lt h q.1, q.2.1.trans h', q.2.2⟩

/-- **A row of physical names satisfies everything that `PASSAGE` assumes of a row**; `D` bounds the events with a point in the box of the row. -/
theorem Ok.good (h : Z.Ok w) {D : ℕ} (hD : Z.count w (Z.cut Z.g) ≤ D) : Z.row.Good D where
  names := h.names
  clip i i' h1 h2 h3 := ⟨(h.labels i h1 (h2.trans h3)).1, (h.order i i' h1 h2 h3).1, (h.labels i' (h1.trans h2) h3).2⟩
  next k hk s i j f := ch_next (h.after s).slotInj (h.begun k hk.le i f.1.1 (Int.lt_add_one_iff.1 f.1.2)) (h.cuts k hk) f.2.1
  rises k hk s := (h.fan hk).rising (h.after s).slotInj
  raw k hk s := slab_rising (h.after s) (h.cuts k hk) _ _
  masks k hk := by
    have c : ∀ m, k ≤ m → m ≤ Z.g → Z.cut k ≤ Z.cut m := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ m _ ih => exact fun q => (ih (by omega)).trans (h.cuts m (by omega))
    exact ((h.near hk).more ((count_mono le_rfl (c Z.g hk le_rfl)).trans hD)).masks

end Src

end RangeLIS.Curve.Low
