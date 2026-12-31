import RangeLIS.Machine.BelowAskView

/-!
# A query of the n^(4/9) structure fits into words (7): one change of a name

* `name_shift`: the weights of `c … d` change by one. `name_apply`: a ticket, that is one point enters or leaves the piece.
* `seek_ok`: the search of a ticket. `unite_ok`: the intervals of all changed terms.

The numbers of the next name are `Piece.shift_size`, `Piece.apply_size` (`SizeName.lean`). It is not said that the results are right.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask

open RangeLIS RangeLIS.BelowHalf RangeLIS.Steps
open BlocksSafe (Far Top far_top far_pos)
open BelowStart (TabOk table_get table_put table_put_ok vec_add)
open C.RangeLIS.BelowHalf

variable {σ : Setting} {σs σl : Type} {K : Piece.Inner σs σl} {q : Piece.Spot} {I : Piece.Ink} {D : Doms σs σl} {I0 : ℤ → ℤ → Prop} {I1 : ℤ → Prop} {Y V W M₀ : ℤ} {k d : ℕ}
  {s : Piece.Inst σs σl} {g : Piece.Geo σs σl} {tk : Piece.Ticket σs σl} {v : Piece.Name} {P : σl → Prop}

/-! ### The weights change -/

section Shift

variable (R : Space σ Y V) (hV : Piece.cap W M₀ Y + W + 6 * k + 14 ≤ V) (hI : InkOk Y W q I I0 I1) (h : PlotOk K q I Y V W M₀ d s) (hG : Views σ K q D V s g) (hg : g.Slim Y) (hv : NameOk Y W M₀ k v)

include R hV hI h hG hg hv in
theorem shiftOne_ok (up : Bool) {a b y : ℤ} (ha : |a| + 2 ≤ V) (hb : |b| + 2 ≤ V) (hy : |y| + 2 ≤ V) {e : Entry} (he : Fine Y e) {T : Store.Table Piece.TermName} (hT : TabOk σ T) :
    Piece.shiftOne.Safe σ σs σl K q I s g v up a b y e T D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 := by
  obtain ⟨-, w⟩ := site_near hI hv he
  have r1 := R.one; have r2 := R.le
  have t := he.1.2.1
  refine ⟨fun _ _ _ => termOf_ok R hV hI h hG hg hv he, ?_, ?_, ?_, ?_⟩
  · rintro - _ - _ rfl U u -
    obtain ⟨a1, a2, a3, a4⟩ := termOf_view h hG hv he u
    exact term_weight R (by omega) hI a1 a2 a3 a4 up ha hb
  · rintro - _ - _ - U - - N -; exact table_put hT _ _
  · rintro - _ - _ rfl U u -
    obtain ⟨a1, a2, a3, a4⟩ := termOf_view h hG hv he u
    exact term_weight R (by omega) hI a1 a2 a3 a4 _ hy (by omega)
  · rintro - _ - _ - U - - N -; exact table_put hT _ _

omit R hV hI h hG hg hv in
theorem shiftOne_tab (up : Bool) (a b y : ℤ) (e : Entry) {T : Store.Table Piece.TermName} (hT : TabOk σ T) : TabOk σ (Piece.shiftOne K q I s g v up a b y e T).val := by
  simp only [Piece.shiftOne, val_bind, val_ite]
  split_ifs
  all_goals first | exact hT | (split <;> exact hT)

omit R hV hI h hG hg hv in
theorem shiftAll_tab (up : Bool) (a b y : ℤ) : ∀ (es : List Entry) {T : Store.Table Piece.TermName}, TabOk σ T → TabOk σ (Piece.shiftAll K q I s g v up a b y es T).val
  | [], _, hT => hT
  | e :: es, _, hT => by simp only [Piece.shiftAll, val_bind]; exact shiftAll_tab up a b y es (shiftOne_tab up a b y e hT)

include R hV hI h hG hg hv in
theorem shiftAll_ok (up : Bool) {a b y : ℤ} (ha : |a| + 2 ≤ V) (hb : |b| + 2 ≤ V) (hy : |y| + 2 ≤ V) {es : List Entry} (he : ∀ e ∈ es, Fine Y e) {T : Store.Table Piece.TermName} (hT : TabOk σ T) :
    Piece.shiftAll.Safe σ σs σl K q I s g v up a b y es T D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 := by
  refine ⟨fun q' s' g' v' up' a' b' y' es T => (q' = q ∧ s' = s ∧ g' = g ∧ v' = v ∧ up' = up ∧ a' = a ∧ b' = b ∧ y' = y) ∧ (∀ e ∈ es, Fine Y e) ∧ TabOk σ T, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, he, hT⟩, ?_⟩
  rintro q s g v up a b y es T ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, he, hT⟩
  refine ⟨?_, ?_⟩
  · rintro x xs rfl; exact shiftOne_ok R hV hI h hG hg hv _ ha hb hy (he x List.mem_cons_self) hT
  · rintro x xs rfl _ rfl; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun e m => he e (List.mem_cons_of_mem _ m), shiftOne_tab _ _ _ _ _ hT⟩

end Shift

/-- **The weights of `c … d` change by one.** -/
theorem name_shift (R : Space σ Y V) (hV : Piece.cap W M₀ Y + W + 6 * k + 20 ≤ V) (hI : InkOk Y W q I I0 I1) (h : PlotOk K q I Y V W M₀ d s) (hG : Views σ K q D V s g) (hg : g.Slim Y)
    (hv : NameOk Y W M₀ k v) (up : Bool) {c d : ℤ} (hc : |c| + 3 ≤ V) (hd : |d| + 3 ≤ V) :
    Piece.shift.Safe σ σs σl K q I s g v up c d D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := Max.room R
  have w := (abs_nonneg _).trans (hI.size 0 0)
  have cp := Piece.cap_pos (k := k) hI.size h.zero h.near.pos
  have hd' : |d + 1| + 2 ≤ V := by have := abs_add_le d 1; rw [abs_one] at this; omega
  have fd : σ.fits (d + 1) = true := Max.fit_v R (by omega)
  have cold : (v.cold I).Small W := ⟨fun i => hI.size v.i i, fun _ _ => by simpa [Piece.Name.cold, Store.Cold.points] using w⟩
  have sg : |Piece.sign up| ≤ 1 := by unfold Piece.sign; split_ifs <;> simp
  have a1 := hv.ends.1; have a2 := hv.ends.2.1
  have t0 := slim_ok R hv.sites.2.1
  refine ⟨?_, fun _ => fd, fun _ => fd, ?_, ?_, ?_⟩
  · rintro - _ rfl; exact shiftAll_ok R (by omega) hI h hG hg hv up (by omega) (by omega) (by omega) (h.fine c) t0
  · rintro - _ rfl _ rfl _ rfl; exact shiftAll_ok R (by omega) hI h hG hg hv up (by omega) (by omega) hd' (h.fine (d + 1)) (shiftAll_tab up c d c _ t0)
  · intro _
    exact vec_add cold le_rfl (fun _ _ => trivial) (by omega) (by unfold BelowStart.Wd; omega) (by unfold BelowStart.Wd; omega) (by unfold BelowStart.Wd; rw [abs_le] at *; omega) hv.after.b
  · rintro hcd _ rfl _ rfl _ rfl _ rfl _ rfl N rfl
    have n1 : NameOk Y W M₀ (k + 1) (if up = true then ⟨v.i, v.lo, (v.b.add (v.cold I) c d (Piece.sign up)).val, (Piece.shiftAll K q I s g v up c d (d + 1) (nearS (d + 1) s.p).val
        (Piece.shiftAll K q I s g v up c d c (nearS c s.p).val v.t).val).val⟩ else v) := by
      split_ifs
      · have e : (Piece.shift K q I s g v up c d).val.1 = ⟨v.i, v.lo, (v.b.add (v.cold I) c d (Piece.sign up)).val, (Piece.shiftAll K q I s g v up c d (d + 1) (nearS (d + 1) s.p).val
            (Piece.shiftAll K q I s g v up c d c (nearS c s.p).val v.t).val).val⟩ := by simp only [Piece.shift, hcd, ite_true, val_bind, val_pure]
        have a := Piece.shift_size h.small hv.after g up c d
        rw [e] at a
        exact ⟨a, ⟨hv.sites.1, Piece.shiftAll_sites h.near hv.sites up c d _ _ (fun e m => (h.fine _ e m).1) _ (Piece.shiftAll_sites h.near hv.sites up c d _ _ (fun e m => (h.fine _ e m).1) _ hv.sites.2)⟩, hv.lo, hv.ends⟩
      · exact ⟨hv.after.next, hv.sites, hv.lo, hv.ends⟩
    exact Max.both_safe (H := Y) r3 hv.lo hI.last (fun j _ => ⟨name_ask R (by push_cast; omega) hI h hG hg n1 j, fd⟩) fun j _ => ⟨name_ask R (by push_cast; omega) hI h hG hg n1 j, fd⟩

/-! ### A ticket -/

/-- **The search of a ticket**, for a test that may be asked everywhere. -/
theorem seek_ok (R : Space σ Y V) {test : ℤ → Steps (Bool × ℤ)} {E : ℤ → Prop} (hE : ∀ x, E x) (f : ℤ) {a c : ℤ} (ha : |a| ≤ V + 1) (hc : |c| ≤ V + 1) : Piece.seekS.Safe σ test f a c E := by
  have r := R.val; have r1 := R.one; have r2 := R.le
  refine ⟨fun _ a c => |a| ≤ V + 1 ∧ |c| ≤ V + 1, ⟨ha, hc⟩, ?_⟩
  rintro f a c ⟨ha, hc⟩
  rw [abs_le] at ha hc
  have s : σ.fits (a + c) = true := R.fits (by rw [abs_le]; omega)
  refine ⟨fun _ => s, fun _ => hE _, fun _ _ _ _ => s, ?_, fun _ _ _ _ _ => s, ?_, ?_, fun _ _ _ _ _ => s⟩
  · intro l _ _ _ _; exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩
  · intro l _ _ _ _; exact R.fits (by rw [abs_le]; omega)
  · intro l _ _ _ _; exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩

/-- The intervals of the changed terms, for a name that can be asked. -/
theorem unite_ok (R : Space σ Y V) (hV : Piece.cap W M₀ Y + W + 6 * k + 14 ≤ V) (hI : InkOk Y W q I I0 I1) (h : PlotOk K q I Y V W M₀ d s) (hG : Views σ K q D V s g) (hg : g.Slim Y)
    (hv : NameOk Y W M₀ k v) {l : List (Entry × (ℤ × ℤ))} (hl : ∀ y ∈ l, Fine Y y.1 ∧ Piece.Close V y.2) :
    Piece.unite.Safe σ σs σl K q I s g v l D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := Max.room R
  refine ⟨fun q' s' g' v' l => (q' = q ∧ s' = s ∧ g' = g ∧ v' = v) ∧ ∀ y ∈ l, Fine Y y.1 ∧ Piece.Close V y.2, ⟨⟨rfl, rfl, rfl, rfl⟩, hl⟩, ?_⟩
  rintro q s g v l ⟨⟨rfl, rfl, rfl, rfl⟩, hl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x xs rfl; exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun y m => hl y (List.mem_cons_of_mem _ m)⟩
  · rintro x xs rfl
    have := (hl x List.mem_cons_self).2.2
    exact Max.fit_v R (by rw [abs_le] at *; omega)
  · rintro x xs rfl
    obtain ⟨a, b, c⟩ := hl x List.mem_cons_self
    exact seek_ok R (fun j => tie_ok R hV hI h hG hg hv j a) _ (by omega) (by rw [abs_le] at *; omega)
  · rintro x xs rfl _ rfl m e
    obtain ⟨a, b, c⟩ := hl x List.mem_cons_self
    have r := Piece.seekS_range _ _ _ _ _ le_rfl m e
    exact Max.around_safe (H := V) (by omega) (neg_le_of_abs_le b) c (by rw [abs_le] at *; omega) fun j => tie_ok R hV hI h hG hg hv j a

/-- The terms that a ticket reports are terms of the ticket. -/
theorem repairAll_from (t : Piece.Ticket σs σl) {F : Entry → Prop} : ∀ (xs : List (Entry × Piece.TermEdit)), (∀ x ∈ xs, F x.1) → ∀ T, ∀ y ∈ (Piece.repairAll K q I s t v xs T).val.2, F y.1
  | [], _, T, y, m => by simp [Piece.repairAll] at m
  | x :: xs, hx, T, y, m => by
    have ih := fun T => repairAll_from t xs (fun x m => hx x (List.mem_cons_of_mem _ m)) T
    simp only [Piece.repairAll, val_bind] at m
    split at m
    · simp only [val_bind, val_pure, List.mem_cons] at m
      rcases m with rfl | m
      · exact hx x List.mem_cons_self
      · exact ih _ y m
    · exact ih _ y m

section Repair

variable (R : Space σ Y V) (hV : Piece.cap W M₀ Y + W + 6 * k + 20 ≤ V) (hI : InkOk Y W q I I0 I1) (h : PlotOk K q I Y V W M₀ d s) (hG : Views σ K q D V s tk.g) (hG' : Views σ K q D V s tk.g')
  (gs : tk.g.Slim Y) (gs' : tk.g'.Slim Y) (hv : NameOk Y W M₀ k v)
include R hV hI h hG hG' gs gs' hv

/-- **The changed terms.** -/
theorem repairAll_ok {xs : List (Entry × Piece.TermEdit)} (hx : ∀ x ∈ xs, Fine Y x.1 ∧ x.2.In q.n (Y + q.n + 1)) {T : Store.Table Piece.TermName} (hT : TabOk σ T) :
    Piece.repairAll.Safe σ σs σl K q I s tk v xs T D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 := by
  have w := (abs_nonneg _).trans (hI.size 0 0)
  refine ⟨fun q' s' t' v' xs T => (q' = q ∧ s' = s ∧ t' = tk ∧ v' = v) ∧ (∀ x ∈ xs, Fine Y x.1 ∧ x.2.In q.n (Y + q.n + 1)) ∧ TabOk σ T, ⟨⟨rfl, rfl, rfl, rfl⟩, hx, hT⟩, ?_⟩
  rintro q s tk v xs T ⟨⟨rfl, rfl, rfl, rfl⟩, hx, hT⟩
  have next : ∀ {x : Entry × Piece.TermEdit} {ys : List (Entry × Piece.TermEdit)} {T' : Store.Table Piece.TermName}, xs = x :: ys → TabOk σ T' → (q = q ∧ s = s ∧ tk = tk ∧ v = v) ∧ (∀ x ∈ ys, Fine Y x.1 ∧ x.2.In q.n (Y + q.n + 1)) ∧ TabOk σ T' := by
    rintro x ys T' rfl hT'; exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun y m => hx y (List.mem_cons_of_mem _ m), hT'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ys rfl; exact termOf_ok R (by omega) hI h hG gs hv (hx x List.mem_cons_self).1
  · rintro x ys rfl; exact geoAt_ok R h.near gs' _
  · intro x ys e; exact next e hT
  · intro x ys e _ _ _ _; exact next e hT
  · rintro x ys rfl _ rfl _ rfl U u G e
    obtain ⟨a, b⟩ := hx x List.mem_cons_self
    obtain ⟨a1, a2, a3, a4⟩ := termOf_view h hG hv a u
    exact term_repair R (by omega) hI a1 a2 (geoAt_view hG' e) a3 a4 _ b
  · rintro x ys rfl _ - _ - U - G - N -; exact table_put hT _ _
  · rintro x ys e _ - _ - U - G - N - _ rfl; exact next e (table_put_ok hT _ _)

end Repair

/-- **A ticket.** -/
theorem name_apply (R : Space σ Y V) (hV : Piece.cap W M₀ Y + W + 6 * k + 20 ≤ V) (hI : InkOk Y W q I I0 I1) (h : PlotOk K q I Y V W M₀ d s) (hG : Views σ K q D V s tk.g)
    (hG' : Views σ K q D V s tk.g') (ht : Piece.TicketIn P Y s q.n tk) (hx : ∀ x ∈ tk.ts, x.1.term.Near Y) (hv : NameOk Y W M₀ k v) :
    Piece.apply.Safe σ σs σl K q I s tk v D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 := by
  have w := (abs_nonneg _).trans (hI.size 0 0)
  have fine : ∀ x ∈ tk.ts, Fine Y x.1 := fun x m => ⟨ht.term x m, hx x m⟩
  have g1 : tk.g.Slim Y := ht.old.slim
  have g2 : tk.g'.Slim Y := ht.new.slim
  have out : ∀ y ∈ (Piece.repairAll K q I s tk v tk.ts v.t).val.2, Fine Y y.1 ∧ Piece.Close V y.2 := fun y m =>
    ⟨repairAll_from tk tk.ts fine _ y m, (Piece.repairAll_close h.small h.near hv.after hv.sites tk tk.ts (fun x m => ⟨hx x m, ht.term x m⟩) _ y m).mono (by omega)⟩
  refine ⟨repairAll_ok R hV hI h hG hG' g1 g2 hv (fun x m => ⟨fine x m, ht.masks x m⟩) (slim_ok R hv.sites.2.1), ?_, ?_⟩
  · rintro _ rfl -; exact unite_ok R (by omega) hI h hG g1 hv out
  · rintro _ rfl _ rfl -
    have n1 : NameOk Y W M₀ (k + 1) ⟨v.i, v.lo, v.b, (Piece.repairAll K q I s tk v tk.ts v.t).val.1⟩ :=
      ⟨⟨hv.after.next.b, Piece.repairAll_size h.small hv.after tk _ hx _ hv.after.next.t⟩, ⟨hv.sites.1, Piece.repairAll_sites h.near hv.sites tk _ ht.term _ hv.sites.2⟩, hv.lo, hv.ends⟩
    exact unite_ok R (by push_cast; omega) hI h hG' g2 n1 out

end RangeLIS.Machine.Below.Ask
