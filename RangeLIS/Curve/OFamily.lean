import RangeLIS.Curve.OInput

/-!
# O1: the family on all entrances of a low crossing

**Paper:** `lem:artificial`, `lem:family`.  `fam_drops` belongs to `lem:family`; `fam_event` belongs to `lem:family`.

`Low` is a low crossing in a slab of `g` consecutive slot groups: "starts `[a, μ-1]` and ends `[μ, b]`", the points `P` at the date `u` and the events up to `t`.
`Low.row` is its row in the sense of `PASSAGE`: names `a … μ`, sites `a … b`, full domains, and `F k s` = the inputs `Q_s` passed through the first `k` groups **at the single date `s`**.

| O1, sentence by sentence | here |
|---|---|
| "Omit an empty crossing" | `Low.Ok.order`: `a < μ ≤ b` |
| "`q_s(x) = T_s(min(x,μ), μ)`, `Q_s(i,x) = min(0, q_s(i) - q_s(x))`, `a ≤ i ≤ μ`, `a ≤ x ≤ b`" | `divider`, `art` |
| "The product of `Q_s` and `T_s` on the crossing equals `T_s(i,j)`. … The extra name `i = μ` also satisfies this" | `Low.exact` |
| "Take any prefix of consecutive slot groups, possibly empty … The empty prefix gives `Q_s`" | every cut `k ≤ g`; `Low.empty_prefix` |
| "The name and site domains are full" | `Low.row`: `l = a`, and all names reach every cut |
| "The values have increasing differences" | `Low.good`, field `rises` |
| "and lie in `[-V, V]`", for `T_s(a,b) ≤ V` | `Low.bounds` |
| "The terminal steps are zero or one" | `Low.steps` |
| "there is no change if `q_s` is unchanged there. At each unit drop there is a decrement by one on a **single nonempty prefix** of the site order" | `Low.names` |
| "There are at most `V` drops" | `Low.drops` |
| "For every physical event the old and new prefix profiles are connected through ordered families with at most three successive signed unit masks … both `Q` and the prefix geometry may have changed" | `fam_event` (one event, a `Path` of 3 steps), `Low.near` (a sequence of events, 3 for each) |
| "Ignore events outside its point span `(a,b]`" | the number of events is `Low.count`: slot in the slab, height in `(a,b]` |

`Low.good`: with `D ≥ 3 · count` the row satisfies all hypotheses `Row.Good` of `PDefs.lean`.  Nothing is assumed beyond a valid array, valid events and ordered cuts.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit)
open RangeLIS.Curve.High (mx le_mx mx_mem mx_le mx_congr)
open RangeLIS.Curve.Pass (Row)
open RangeLIS.PaperText.Below

variable {P : Finset Pt} {x₀ x₁ y a μ b : ℤ}

/-- The inputs `Q` passed through the slots `(x₀, y]`; the crossing is in the slab `(x₀, x₁]`. -/
def fam (P : Finset Pt) (x₀ x₁ y a μ : ℤ) : Mat := prod (fun _ => a) (art (divider P x₀ x₁ μ)) (slab P x₀ y)

theorem le_fam {i s x : ℤ} (h1 : a ≤ s) (h2 : s ≤ x) : art (divider P x₀ x₁ μ) i s + (tr P x₀ y s x : ℤ) ≤ fam P x₀ x₁ y a μ i x :=
  le_mx (f := fun s => art (divider P x₀ x₁ μ) i s + slab P x₀ y s x) h1 h2

theorem fam_le {i x c : ℤ} (hx : a ≤ x) (h : ∀ s, a ≤ s → s ≤ x → art (divider P x₀ x₁ μ) i s + (tr P x₀ y s x : ℤ) ≤ c) : fam P x₀ x₁ y a μ i x ≤ c :=
  mx_le (f := fun s => art (divider P x₀ x₁ μ) i s + slab P x₀ y s x) hx h

theorem fam_mem (P : Finset Pt) (x₀ x₁ y μ i : ℤ) {x : ℤ} (hx : a ≤ x) : ∃ s, a ≤ s ∧ s ≤ x ∧ fam P x₀ x₁ y a μ i x = art (divider P x₀ x₁ μ) i s + (tr P x₀ y s x : ℤ) :=
  mx_mem (f := fun s => art (divider P x₀ x₁ μ) i s + slab P x₀ y s x) hx

theorem tr_same (P : Finset Pt) (x₀ y x : ℤ) : (tr P x₀ y x x : ℤ) = 0 := by rw [tr_self]; rfl

theorem clip_full (a μ b : ℤ) : Clip (full a μ a b) a := ⟨fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩

theorem mono_full (a μ b : ℤ) : ∀ i i', (full a μ a b).Row i → (full a μ a b).Row i' → i ≤ i' → (full a μ a b).adm i ≤ (full a μ a b).adm i' := fun _ _ _ _ _ => le_rfl

theorem fam_rising (hP : OneEach P) (h : x₀ ≤ y) (x₁ a μ b : ℤ) : Rising (full a μ a b) (fam P x₀ x₁ y a μ) :=
  prod_rising (clip_full a μ b) (art_rising (divider_ok P x₀ x₁ μ).anti a μ a b) (slab_rising hP h a (b + 1))

/-! ### The product with the whole slab -/

/-- "The product of `Q_s` and `T_s` on the crossing equals `T_s(i,j)`": "`x = i` attains. Later `x` cannot gain by inclusion. For earlier `x`, increasing differences give `T(x,j) - T(i,j) ≤ q(x) - q(i)`". -/
theorem fam_exact (hP : OneEach P) (h : x₀ ≤ x₁) {i j : ℤ} (hi : a ≤ i ∧ i ≤ μ) (hj : μ ≤ j) : fam P x₀ x₁ x₁ a μ i j = tr P x₀ x₁ i j := by
  refine le_antisymm (fam_le (hi.1.trans (hi.2.trans hj)) fun x h1 h2 => ?_) ?_
  · rcases le_total i x with c | c
    · have : tr P x₀ x₁ x j ≤ tr P x₀ x₁ i j := tr_mono_start c
      unfold art; omega
    · have e := tr_cross hP.slotInj h c hi.2 hj
      have e1 : divider P x₀ x₁ μ i = tr P x₀ x₁ i μ := by unfold divider; rw [min_eq_left hi.2]
      have e2 : divider P x₀ x₁ μ x = tr P x₀ x₁ x μ := by unfold divider; rw [min_eq_left (c.trans hi.2)]
      unfold art; rw [e1, e2]; omega
  · have := le_fam (P := P) (x₀ := x₀) (x₁ := x₁) (y := x₁) (μ := μ) (i := i) hi.1 (hi.2.trans hj)
    rwa [show art (divider P x₀ x₁ μ) i i = 0 from art_of_ge le_rfl, zero_add] at this

/-- "The empty prefix gives `Q_s`." -/
theorem fam_empty (P : Finset Pt) (x₀ x₁ μ : ℤ) {i x : ℤ} (hx : a ≤ x) : fam P x₀ x₁ x₀ a μ i x = art (divider P x₀ x₁ μ) i x := by
  have z : ∀ s, (tr P x₀ x₀ s x : ℤ) = 0 := fun s => by unfold tr; rw [ch_zero (u := (x₀, s)) (v := (x₀, x)) fun h => lt_irrefl _ h.1]; rfl
  refine le_antisymm (fam_le hx fun s h1 h2 => ?_) ?_
  · have := (divider_ok P x₀ x₁ μ).anti s x h2
    rw [z]; unfold art; omega
  · have := le_fam (P := P) (x₀ := x₀) (x₁ := x₁) (y := x₀) (μ := μ) (i := i) hx (le_refl x)
    rwa [z, add_zero] at this

/-- One more group. -/
theorem fam_next (hP : OneEach P) {z i j : ℤ} (h : x₀ ≤ y) (h' : y ≤ z) (hj : a ≤ j) : fam P x₀ x₁ z a μ i j = mx a j fun x => fam P x₀ x₁ y a μ i x + slab P y z x j := by
  refine le_antisymm (fam_le hj fun s h1 h2 => ?_) (mx_le hj fun x h1 h2 => ?_)
  · obtain ⟨x, s1, s2, e⟩ := ch_tr_split hP.slotInj (v := (x₀, s)) h h' h2
    have e : tr P x₀ z s j = tr P x₀ y s x + tr P y z x j := e
    have s1 : s ≤ x := s1
    have k1 := le_mx (f := fun x => fam P x₀ x₁ y a μ i x + slab P y z x j) (h1.trans s1) s2
    have k2 := le_fam (P := P) (x₀ := x₀) (x₁ := x₁) (y := y) (μ := μ) (i := i) h1 s1
    refine le_trans ?_ k1
    unfold slab
    rw [e]; push_cast; omega
  · obtain ⟨s, s1, s2, e⟩ := fam_mem P x₀ x₁ y μ i h1
    have k := ch_tr_join hP.slotInj (v := (x₀, s)) h h' s2 h2
    have k : tr P x₀ y s x + tr P y z x j ≤ tr P x₀ z s j := k
    have k1 := le_fam (P := P) (x₀ := x₀) (x₁ := x₁) (y := z) (μ := μ) (i := i) s1 (s2.trans h2)
    simp only [e]
    unfold slab
    omega

/-! ### Values and steps -/

/-- "Value bounds follow from the input bounds and the true prefix length, which is at most `T_s(a,b)`." -/
theorem fam_bounds (h : y ≤ x₁) (hμ : μ ≤ b) {V : ℕ} (hV : tr P x₀ x₁ a b ≤ V) (i : ℤ) {x : ℤ} (hx : a ≤ x ∧ x ≤ b) : -(V : ℤ) ≤ fam P x₀ x₁ y a μ i x ∧ fam P x₀ x₁ y a μ i x ≤ V := by
  have q0 : ∀ s, 0 ≤ divider P x₀ x₁ μ s := fun s => by unfold divider; omega
  constructor
  · refine le_trans ?_ (le_fam hx.1 le_rfl)
    have m := (divider_ok P x₀ x₁ μ).anti a x hx.1
    have q1 : divider P x₀ x₁ μ a ≤ V := by
      unfold divider
      refine le_trans ?_ (Int.ofNat_le.2 hV)
      rcases le_total a μ with c | c
      · rw [min_eq_left c]; exact_mod_cast tr_mono_end hμ
      · rw [min_eq_right c, tr_same]; positivity
    have := q0 i
    rw [tr_same]; unfold art; omega
  · refine fam_le hx.1 fun s h1 h2 => ?_
    have : tr P x₀ y s x ≤ tr P x₀ x₁ a b := ch_mono_box ⟨le_rfl, h1⟩ ⟨h, hx.2⟩
    unfold art; omega

/-- "The terminal steps are zero or one": "the old candidates have such steps and a newly feasible site at `x+1` has weight at most the preceding site's weight plus one". -/
theorem fam_steps (P : Finset Pt) (x₀ x₁ y μ i : ℤ) {x : ℤ} (hx : a ≤ x) : fam P x₀ x₁ y a μ i x ≤ fam P x₀ x₁ y a μ i (x + 1) ∧ fam P x₀ x₁ y a μ i (x + 1) ≤ fam P x₀ x₁ y a μ i x + 1 := by
  constructor
  · refine fam_le hx fun s h1 h2 => le_trans ?_ (le_fam h1 (by omega))
    have : tr P x₀ y s x ≤ tr P x₀ y s (x + 1) := tr_mono_end (by omega)
    omega
  · refine fam_le (by omega) fun s h1 h2 => ?_
    rcases (show s ≤ x ∨ s = x + 1 by omega) with c | rfl
    · have k := le_fam (P := P) (x₀ := x₀) (x₁ := x₁) (y := y) (μ := μ) (i := i) h1 c
      have : tr P x₀ y s (x + 1) ≤ tr P x₀ y s x + 1 := tr_unit_end
      omega
    · have k := le_fam (P := P) (x₀ := x₀) (x₁ := x₁) (y := y) (μ := μ) (i := i) hx (le_refl x)
      have u := (divider_ok P x₀ x₁ μ).unit x
      rw [tr_same] at k ⊢
      unfold art at *; omega

/-- "Across a name step at a drop, maximization gives differences in `{-1,0}`, nondecreasing in `x`. At the first label the value is still `Q(i,a)` by the unique feasible entrance. Thus the loss is a nonempty prefix." -/
theorem fam_names (hP : OneEach P) (h : x₀ ≤ y) (hb : a ≤ b) {i : ℤ} (hi : a < i ∧ i ≤ μ) :
    (divider P x₀ x₁ μ i = divider P x₀ x₁ μ (i - 1) → ∀ x, fam P x₀ x₁ y a μ i x = fam P x₀ x₁ y a μ (i - 1) x) ∧
    (divider P x₀ x₁ μ i ≠ divider P x₀ x₁ μ (i - 1) → divider P x₀ x₁ μ i = divider P x₀ x₁ μ (i - 1) - 1 ∧
      ∃ w, (a ≤ w ∧ w ≤ b) ∧ ∀ x, a ≤ x → x ≤ b → fam P x₀ x₁ y a μ i x = fam P x₀ x₁ y a μ (i - 1) x - if x ≤ w then 1 else 0) := by
  classical
  obtain ⟨d1, d2⟩ := art_drop (divider_ok P x₀ x₁ μ) i
  refine ⟨fun e x => by unfold fam prod; rw [d1 e], fun e => ⟨(d2 e).1, ?_⟩⟩
  obtain ⟨-, d2⟩ := d2 e
  set F := fam P x₀ x₁ y a μ with hF
  have two : ∀ x, a ≤ x → F i x = F (i - 1) x - 1 ∨ F i x = F (i - 1) x := fun x hx => by
    have l1 : F i x ≤ F (i - 1) x := fam_le hx fun s h1 h2 => by
      refine le_trans ?_ (le_fam h1 h2)
      rw [d2 s]; split_ifs <;> omega
    have l2 : F (i - 1) x ≤ F i x + 1 := fam_le hx fun s h1 h2 => by
      have k : _ ≤ F i x := le_fam h1 h2
      rw [d2 s] at k; split_ifs at k <;> omega
    omega
  have first : F i a = F (i - 1) a - 1 := by
    have e : ∀ i, F i a = art (divider P x₀ x₁ μ) i a := fun i => by
      refine le_antisymm (fam_le le_rfl fun s h1 h2 => ?_) ?_
      · obtain rfl : s = a := le_antisymm h2 h1
        rw [tr_same, add_zero]
      · have k : _ ≤ F i a := le_fam (le_refl a) le_rfl
        rwa [tr_same, add_zero] at k
    rw [e, e, d2 a, ite_eq_left (by omega)]
  set J := (Finset.Icc a b).filter fun x => F i x = F (i - 1) x - 1 with hJ
  have mem : ∀ {x}, x ∈ J ↔ (a ≤ x ∧ x ≤ b) ∧ F i x = F (i - 1) x - 1 := fun {x} => by rw [hJ, Finset.mem_filter, Finset.mem_Icc]
  have ne : J.Nonempty := ⟨a, mem.2 ⟨⟨le_rfl, hb⟩, first⟩⟩
  have m := mem.1 (J.max'_mem ne)
  refine ⟨J.max' ne, m.1, fun x h1 h2 => ?_⟩
  split_ifs with c
  · have r : F (i - 1) (J.max' ne) + F i x ≤ F (i - 1) x + F i (J.max' ne) := fam_rising hP h x₁ a μ b (i - 1) i x (J.max' ne) (row_full.2 ⟨by omega, by omega⟩) (by omega) (feas_full'.2 ⟨⟨hi.1.le, hi.2⟩, h1, h2⟩) c (Int.lt_add_one_iff.2 m.1.2)
    have := m.2
    rcases two x h1 with k | k
    · exact k
    · omega
  · rcases two x h1 with k | k
    · exact (c (J.le_max' x (mem.2 ⟨⟨h1, h2⟩, k⟩))).elim
    · rw [k, sub_zero]

/-- The number of drops of a divider up to `m` is its total fall. -/
theorem drops_eq {q : ℤ → ℤ} (hq : Divider q) {m : ℤ} (h : a ≤ m) : (((Finset.Ioc a m).filter fun i => q i ≠ q (i - 1)).card : ℤ) = q a - q m := by
  induction m, h using Int.leInduction with
  | base => simp
  | succ m hm ih =>
    have e : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have h1 := hq.anti m (m + 1) (by omega)
    have h2 := hq.unit m
    rw [e, Finset.filter_insert, add_sub_cancel_right]
    split_ifs with c
    · rw [Finset.card_insert_of_notMem (by simp)]; push_cast; omega
    · rw [not_not] at c; omega

/-- "There are at most `V` drops." -/
theorem fam_drops (ha : a ≤ μ) (hμ : μ ≤ b) {V : ℕ} (hV : tr P x₀ x₁ a b ≤ V) : ((Finset.Ioc a μ).filter fun i => divider P x₀ x₁ μ i ≠ divider P x₀ x₁ μ (i - 1)).card ≤ V := by
  have e := drops_eq (divider_ok P x₀ x₁ μ) ha
  rw [divider_end P x₀ x₁ le_rfl, sub_zero] at e
  have : divider P x₀ x₁ μ a ≤ V := by
    unfold divider; rw [min_eq_left ha]
    exact_mod_cast (tr_mono_end hμ).trans hV
  omega

/-! ### Events -/

/-- The path from the state without the point to the state with it: the two rectangles of (18) through the old prefix, then the geometry of the prefix. -/
theorem fam_erase (hP : OneEach P) (h : x₀ ≤ y) (c : Pt) (x₁ a μ b : ℤ) : Path (full a μ a b) 3 (fam (P.erase c) x₀ x₁ y a μ) (fam P x₀ x₁ y a μ) := by
  have hP' : OneEach (P.erase c) := hP.subset (Finset.erase_subset _ _)
  have two : Near (full a μ a b) 2 (art (divider (P.erase c) x₀ x₁ μ)) (art (divider P x₀ x₁ μ)) := by
    rcases divider_erase hP c a (x₀ := x₀) (x₁ := x₁) (μ := μ) with e | ⟨l, r, i, e⟩
    · exact Near.more ⟨_, .refl (art_rising (divider_ok (P.erase c) x₀ x₁ μ).anti _ _ _ _), fun i x f => by
        have f := feas_full'.1 f
        unfold art; rw [e i f.1.1, e x f.2.1]⟩ (Nat.zero_le 2)
    · exact (art_path ⟨divider_ok _ _ _ _, divider_ok _ _ _ _, e, i⟩ b).near
  obtain ⟨N, p, e⟩ := two
  have g : OneStep (wedge a (b + 1)) (slab (P.erase c) x₀ y) (slab P x₀ y) := by
    obtain ⟨A, hA⟩ := (fan_slab h a (b + 1)).edit hP.slotInj c
    exact ⟨A, Or.inl hA⟩
  have r := art_rising (divider_ok P x₀ x₁ μ).anti a μ a b
  have p1 := p.first (clip_full a μ b) (slab_rising hP' h a (b + 1))
  have eN : ∀ i x, (full a μ a b).Feas i x → prod (fun _ => a) N (slab P x₀ y) i x = fam P x₀ x₁ y a μ i x := fun i x f => mx_congr fun s h1 h2 => by
    rw [e i s (feas_full'.2 ⟨(feas_full'.1 f).1, h1, h2.trans (feas_full'.1 f).2.2⟩)]
  refine .step p1 (OneStep.congr (g.last (clip_full a μ b) p.rising.2 (slab_rising hP' h a (b + 1)) (slab_rising hP h a (b + 1))) (fun _ _ _ => rfl) fun i x f => (eN i x f).symm) (fam_rising hP h x₁ a μ b)

/-- **"For every physical event the old and new prefix profiles are connected through ordered families with at most three successive signed unit masks."** -/
theorem fam_event (hP : OneEach P) (h : x₀ ≤ y) (x₁ a μ b : ℤ) {e : Ev} (he : e.Ok P) : Path (full a μ a b) 3 (fam P x₀ x₁ y a μ) (fam (e.app P) x₀ x₁ y a μ) := by
  have k := fam_erase (Ev.one_hi hP he) h e.c x₁ a μ b
  rw [← Ev.lo_eq] at k
  rcases Ev.states he with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · rw [h2]; nth_rewrite 1 [h1]; exact k
  · rw [h2]; nth_rewrite 1 [h1]; exact Path.symm k

/-- An event outside of `(x₀, x₁] × (a, b]` changes nothing. -/
theorem fam_far (h : y ≤ x₁) (hμ : μ ≤ b) {e : Ev} (he : ¬ Ev.InBox x₀ x₁ a b e) (P : Finset Pt) {i x : ℤ} (hi : a ≤ i) (hx : a ≤ x ∧ x ≤ b) : fam (e.app P) x₀ x₁ y a μ i x = fam P x₀ x₁ y a μ i x := by
  have q : ∀ s, a ≤ s → divider (e.app P) x₀ x₁ μ s = divider P x₀ x₁ μ s := fun s hs => by
    unfold divider tr
    rcases le_total s μ with c | c
    · rw [min_eq_left c, ch_app_far fun z => he ⟨z.1.1, z.2.1, lt_of_le_of_lt hs z.1.2, z.2.2.trans hμ⟩]
    · rw [min_eq_right c]
      have t : ∀ Q : Finset Pt, ch Q (x₀, μ) (x₁, μ) = 0 := fun Q => ch_zero fun z => lt_irrefl _ z.2
      rw [t, t]
  refine mx_congr fun s h1 h2 => ?_
  have e1 : slab (e.app P) x₀ y s x = slab P x₀ y s x := by
    unfold slab tr
    rw [ch_app_far fun z => he ⟨z.1.1, z.2.1.trans h, lt_of_le_of_lt h1 z.1.2, z.2.2.trans hx.2⟩]
  unfold art
  rw [e1, q i hi, q s h1]

/-- **A sequence of events**: three masks for each event in the box of the crossing. -/
theorem fam_near (h : x₀ ≤ y) (h' : y ≤ x₁) (hμ : μ ≤ b) : ∀ (es : List Ev) (P : Finset Pt), OneEach P → OkRun P es →
    Near (full a μ a b) (3 * es.countP fun e => decide (Ev.InBox x₀ x₁ a b e)) (fam P x₀ x₁ y a μ) (fam (runEv P es) x₀ x₁ y a μ)
  | [], P, hP, _ => (Path.refl (fam_rising hP h x₁ a μ b)).near
  | e :: es, P, hP, ok => by
    have ih := fam_near h h' hμ es (e.app P) (Ev.one_app hP ok.1) ok.2
    rw [List.countP_cons]
    by_cases c : Ev.InBox x₀ x₁ a b e
    · rw [ite_eq_left (by simpa using c), Nat.mul_add, Nat.add_comm]
      exact Near.trans (mono_full a μ b) (fam_event hP h x₁ a μ b ok.1).near ih
    · rw [ite_eq_right (by simpa using c), Nat.add_zero, ← Nat.zero_add (3 * _)]
      exact Near.trans (mono_full a μ b) ⟨_, Path.refl (fam_rising hP h x₁ a μ b), fun i x f => (fam_far h' hμ c P (feas_full'.1 f).1.1 (feas_full'.1 f).2).symm⟩ ih

/-! ### The row -/

end RangeLIS.Curve.Low

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx)
open RangeLIS.Curve.Pass (Row)
open RangeLIS.PaperText.Below
open RangeLIS.Curve.Low (fam fam_exact fam_empty fam_next fam_bounds fam_steps fam_names fam_drops fam_near fam_rising slab slab_rising slab_near divider Near)

/-- A low crossing with the starts `a … μ-1` and the ends `μ … b` in the slab `(cut 0, cut g]` of `g` consecutive slot groups; the points `P` at the date `u`, the events `es` up to `t`. -/
structure Low where
  g : ℕ
  cut : ℕ → ℤ
  a : ℤ
  μ : ℤ
  b : ℤ
  P : Finset Pt
  es : List Ev

namespace Low

variable (Z : Low)

/-- The points at the date `u` (`false`) or `t` (`true`). -/
def pts (s : Bool) : Finset Pt := if s then runEv Z.P Z.es else Z.P

/-- `q_s`. -/
def q (s : Bool) : ℤ → ℤ := divider (Z.pts s) (Z.cut 0) (Z.cut Z.g) Z.μ

/-- `T_s`, "the actual transfer on the slab". -/
def T (s : Bool) : Mat := slab (Z.pts s) (Z.cut 0) (Z.cut Z.g)

/-- **The artificial family as a row of `PASSAGE`.** -/
def row : Row where
  g := Z.g
  d := Z.a
  e := Z.b
  n₁ := Z.μ
  a _ := Z.a
  l _ := Z.a
  F k s := fam (Z.pts s) (Z.cut 0) (Z.cut Z.g) (Z.cut k) Z.a Z.μ
  M k s := slab (Z.pts s) (Z.cut k) (Z.cut (k + 1))

/-- A valid array, valid events, ordered cuts, and a crossing that is not empty. -/
structure Ok : Prop where
  one : OneEach Z.P
  run : OkRun Z.P Z.es
  cuts : ∀ k < Z.g, Z.cut k ≤ Z.cut (k + 1)
  order : Z.a < Z.μ ∧ Z.μ ≤ Z.b

/-- The events with a point in the slab and a height in `(a, b]`. -/
def count : ℕ := Z.es.countP fun e => decide (Ev.InBox (Z.cut 0) (Z.cut Z.g) Z.a Z.b e)

variable {Z}

theorem Ok.after (h : Z.Ok) (s : Bool) : OneEach (Z.pts s) := by
  cases s
  · exact h.one
  · exact OkRun.one h.one h.run

theorem Ok.between (h : Z.Ok) {k : ℕ} (hk : k ≤ Z.g) : Z.cut 0 ≤ Z.cut k ∧ Z.cut k ≤ Z.cut Z.g := by
  have c : ∀ i m, i ≤ m → m ≤ Z.g → Z.cut i ≤ Z.cut m := fun i m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ m _ ih => exact fun q => (ih (by omega)).trans (h.cuts m (by omega))
  exact ⟨c 0 k (Nat.zero_le _) hk, c k Z.g hk le_rfl⟩

/-- The profiles after the whole slab are the scores of the crossing, for all names `a … μ`, `μ` included. -/
theorem exact (h : Z.Ok) (s : Bool) {i j : ℤ} (hi : Z.a ≤ i ∧ i ≤ Z.μ) (hj : Z.μ ≤ j) : Z.row.F Z.g s i j = Z.T s i j :=
  fam_exact (h.after s) (h.between le_rfl).1 hi hj

/-- "The empty prefix gives `Q_s`." -/
theorem empty_prefix (s : Bool) {i x : ℤ} (hx : Z.a ≤ x) : Z.row.F 0 s i x = min 0 (Z.q s i - Z.q s x) := fam_empty _ _ _ _ hx

theorem bounds (h : Z.Ok) (s : Bool) {V : ℕ} (hV : Z.T s Z.a Z.b ≤ V) {k : ℕ} (hk : k ≤ Z.g) (i : ℤ) {x : ℤ} (hx : Z.a ≤ x ∧ x ≤ Z.b) :
    -(V : ℤ) ≤ Z.row.F k s i x ∧ Z.row.F k s i x ≤ V :=
  fam_bounds (h.between hk).2 h.order.2 (Int.ofNat_le.1 hV) i hx

theorem steps (s : Bool) (k : ℕ) (i : ℤ) {x : ℤ} (hx : Z.a ≤ x) : Z.row.F k s i x ≤ Z.row.F k s i (x + 1) ∧ Z.row.F k s i (x + 1) ≤ Z.row.F k s i x + 1 :=
  fam_steps _ _ _ _ _ _ hx

/-- **One name step**, at every cut: nothing, or minus one on one nonempty prefix `a … w` of the sites. -/
theorem names (h : Z.Ok) (s : Bool) {k : ℕ} (hk : k ≤ Z.g) {i : ℤ} (hi : Z.a < i ∧ i ≤ Z.μ) :
    (Z.q s i = Z.q s (i - 1) → ∀ x, Z.row.F k s i x = Z.row.F k s (i - 1) x) ∧
    (Z.q s i ≠ Z.q s (i - 1) → Z.q s i = Z.q s (i - 1) - 1 ∧
      ∃ w, (Z.a ≤ w ∧ w ≤ Z.b) ∧ ∀ x, Z.a ≤ x → x ≤ Z.b → Z.row.F k s i x = Z.row.F k s (i - 1) x - if x ≤ w then 1 else 0) :=
  fam_names (h.after s) (h.between hk).1 (by have := h.order; omega) hi

/-- "There are at most `V` drops." -/
theorem drops (h : Z.Ok) (s : Bool) {V : ℕ} (hV : Z.T s Z.a Z.b ≤ V) : ((Finset.Ioc Z.a Z.μ).filter fun i => Z.q s i ≠ Z.q s (i - 1)).card ≤ V :=
  fam_drops h.order.1.le h.order.2 (Int.ofNat_le.1 hV)

/-- **At most three signed masks for each event, at every cut, through ordered families.** -/
theorem near (h : Z.Ok) {k : ℕ} (hk : k ≤ Z.g) : Near (Z.row.shape k) (3 * Z.count) (Z.row.F k false) (Z.row.F k true) :=
  fam_near (h.between hk).1 (h.between hk).2 h.order.2 Z.es Z.P h.one h.run

/-- **The artificial row satisfies everything that `PASSAGE` assumes of a row.** -/
theorem good (h : Z.Ok) {D : ℕ} (hD : 3 * Z.count ≤ D) : Z.row.Good D where
  names _ _ := le_rfl
  clip _ _ _ _ _ := ⟨le_rfl, le_rfl, h.order.1.le.trans h.order.2⟩
  next k hk s _ _ f := fam_next (h.after s) (h.between hk.le).1 (h.cuts k hk) f.2.1
  rises k hk s := fam_rising (h.after s) (h.between hk).1 _ _ _ _
  raw k hk s := slab_rising (h.after s) (h.cuts k hk) _ _
  masks k hk := ((Low.near h hk).more hD).masks

/-- The raw transfer of a group: one signed mask for each of its events. -/
theorem raw_near (h : Z.Ok) {k : ℕ} (hk : k < Z.g) : Near Z.row.pairs (Z.es.countP fun e => decide (Ev.InBox (Z.cut k) (Z.cut (k + 1)) Z.a Z.b e)) (Z.row.M k false) (Z.row.M k true) :=
  slab_near (h.cuts k hk) Z.a Z.b Z.es h.one h.run

end Low

end RangeLIS.Curve
