import RangeLIS.Curve.USPop

/-!
# The tale of a term, from what the group says of it

**Paper:** `lem:joint`, `lem:layer-solvers`.

`taleOf`, `flatOf`: the tale of a term, read off one state of the group (a late one).  `high_tale`, `flat_tale`: it is a true one.  `high_tells`, `flat_tells`, `high_turns`: an earlier state, or this one, tells it rightly until its own date; `Alike` is what `Frame.same` says of two states.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open WaveLIS (Point Sorted score)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind (Fam TermKit Depth Meaning HighTerm FlatTerm PtsAre)
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Sel (Marks)
open DynLIS.CubeOuter (lg)

/-- What `f` says of the layer number `γ` of `C`; `d`: for a number that no layer has. -/
def onLay {α : Type} (T : TermKit) (C : Term) (γ : ℕ) (d : α) (f : StandLayer → α) : α := (((T.stand C)[γ]?).map f).getD d

theorem onLay_eq {α : Type} {T : TermKit} {C : Term} {γ : ℕ} {l : StandLayer} (h : (T.stand C)[γ]? = some l) (d : α) (f : StandLayer → α) : onLay T C γ d f = f l := by unfold onLay; rw [h]; rfl

/-- **The tale of a high cell**, born at `u`. -/
noncomputable def taleOf (W : Ind.Truth) (I : Ind.Place) (T : TermKit) (Y : Depth) (u : ℕ) (C : Term) : Tale where
  z := C.dom
  a := I.a
  b := I.b
  ext := T.ext
  u := u
  m := (T.stand C).length
  p₀ γ := onLay T C γ 0 StandLayer.p₀
  p₁ γ := onLay T C γ 0 StandLayer.p₁
  pl γ q := (T.mark C γ q).val
  Z := popL W I C.dom
  A γ := onLay T C γ (fun _ _ _ => 0) (Y.A C)
  C γ := onLay T C γ (fun _ _ _ => 0) (Y.C C)
  ad γ := onLay T C γ id (Y.at_ C)

/-- **The tale of another term.** -/
noncomputable def flatOf (W : Ind.Truth) (I : Ind.Place) (T : TermKit) (u : ℕ) (C : Term) : FlatTale := ⟨C.dom, I.a, I.b, u, popL W I C.dom, I.score W, fun t => (T.last C t).val⟩

variable {B K D w : ℕ} {N : Ind.Num} {W : Ind.Truth} {I : Ind.Place} {M : Meaning} {Y Y' : Depth} {T T' : TermKit} {g : Gen} {C : Term}

/-- Heights that rise from one pivot to the next rise. -/
theorem rise_step {f : ℤ → ℤ} {a b : ℤ} (h : ∀ q, a ≤ q → q < b → f q < f (q + 1)) {p q : ℤ} (h1 : a ≤ p) (h2 : p < q) (h3 : q ≤ b) : f p < f q := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, q = p + 1 + k := ⟨(q - p - 1).toNat, by omega⟩
  induction k with
  | zero => simpa using h p h1 (by omega)
  | succ k ih =>
    have := h (p + 1 + k) (by omega) (by push_cast at h3; omega)
    have := ih (by omega) (by push_cast at h3 ⊢; omega)
    push_cast at *
    rw [show p + 1 + ((k : ℤ) + 1) = p + 1 + k + 1 by ring]
    omega

/-- **A high cell has a true tale**, for all dates of its life. -/
theorem high_tale (hW : W.Ok B) (hI : I.Ok W) (hb : I.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ I.e) (H : HighTerm N K W I M Y T D g C) : (taleOf W I T Y (I.date W g.birth) C).Ok I.d I.e (I.seen W C.dom) W.n (I.until_ W M.G g D) := by
  obtain ⟨H₀, st⟩ := H.stand
  obtain ⟨mk, -, pt, geo⟩ := H.geo
  have lay : ∀ γ < (T.stand C).length, ∃ l, (T.stand C)[γ]? = some l ∧ l ∈ T.stand C := fun γ h => ⟨_, List.getElem?_eq_getElem h, List.getElem_mem h⟩
  constructor
  · obtain ⟨-, a, b, c, d⟩ := st.some
    exact ⟨hb, ⟨a, c⟩, ⟨b, d⟩, H.apart⟩
  · exact fun t _ _ => popL_spec hW hI C.dom t
  · intro γ hγ
    obtain ⟨l, hl, ml⟩ := lay γ hγ
    obtain ⟨g1, g2, g3, -⟩ := geo γ l hl
    have e : ∀ q, l.p₀ ≤ q → q ≤ l.p₁ → (T.mark C γ q).val = mk γ q := fun q h1 h2 => (g2 q h1 h2).1
    simp only [taleOf, onLay_eq hl]
    refine ⟨⟨(H.few.2 γ l hl).1, (st.axes l ml).1.2.1⟩, ⟨fun p h1 h2 => by rw [e p h1 h2]; exact g1.col p h1 h2, fun i j hi hj hij => by rw [e i hi.1 hi.2, e j hj.1 hj.2]; exact g1.nw i j hi hj hij⟩, fun p q h1 h2 h3 => ?_⟩
    rw [e p h1 (by omega), e q (by omega) h3]
    exact rise_step (f := fun q => (mk γ q).2) g3 h1 h2 h3
  · intro γ hγ t h1 h2
    obtain ⟨l, hl, ml⟩ := lay γ hγ
    obtain ⟨-, g2, -, g4⟩ := geo γ l hl
    obtain ⟨g5, g6⟩ := g4 t ⟨h1, h2⟩
    have ep := (pts_eq hW hI pt ⟨h1, h2⟩).1
    simp only [Tale.first, Tale.second, taleOf, onLay_eq hl]
    constructor
    · intro x p f
      obtain ⟨⟨f1, f2⟩, f3, f4⟩ := feas_full.1 f
      rw [g5 x p f1 f2 f3 f4, ep]; unfold legFirst; simp only [(g2 p f3 f4).1]
    · intro p j f
      obtain ⟨⟨f1, f2⟩, f3, f4⟩ := feas_full.1 f
      rw [g6 p j f1 f2 f3 f4, ep]; unfold legSecond; simp only [(g2 p f1 f2).1]
  · intro γ hγ
    obtain ⟨l, hl, ml⟩ := lay γ hγ
    simp only [taleOf, onLay_eq hl]
    exact ⟨(st.legs l ml).2.1.dates, (st.legs l ml).1⟩
  · intro γ hγ s t h1 h2 h3
    obtain ⟨l, hl, ml⟩ := lay γ hγ
    obtain ⟨e0, l1, l2⟩ := st.legs l ml
    simp only [Tale.first, Tale.second, taleOf, onLay_eq hl]
    exact ⟨l1.path s t (by rw [e0]; exact h1) h2 h3, l2.path s t (by rw [e0]; exact h1) h2 h3⟩

/-- **What two states say of one high cell**: the earlier one, with the present date `D`, and the later one (`Frame.same`). -/
structure Alike (T T' : TermKit) (Y Y' : Depth) (C : Term) (D : ℕ) : Prop where
  high : T'.high C = T.high C
  stand : (T'.stand C).map (fun l => (l.p₀, l.p₁, l.id)) = (T.stand C).map fun l => (l.p₀, l.p₁, l.id)
  lay : ∀ (γ : ℕ) (l l' : StandLayer), (T.stand C)[γ]? = some l → (T'.stand C)[γ]? = some l' → (∀ q, l.p₀ ≤ q → q ≤ l.p₁ → (T'.mark C γ q).val = (T.mark C γ q).val) ∧ ∀ i, Y.at_ C l i ≤ D ∨ Y'.at_ C l' i ≤ D → Y'.at_ C l' i = Y.at_ C l i

theorem Alike.size (h : Alike T T' Y Y' C D) : (T'.stand C).length = (T.stand C).length := by simpa using congrArg List.length h.stand

theorem Alike.pair (h : Alike T T' Y Y' C D) {γ : ℕ} {l : StandLayer} (hl : (T.stand C)[γ]? = some l) : ∃ l', (T'.stand C)[γ]? = some l' ∧ l'.p₀ = l.p₀ ∧ l'.p₁ = l.p₁ := by
  have := congrArg (fun L => L[γ]?) h.stand
  simp only [List.getElem?_map, hl, Option.map_some] at this
  obtain ⟨l', e1, e2⟩ := Option.map_eq_some_iff.1 this
  simp only [Prod.mk.injEq] at e2
  exact ⟨l', e1, e2.1, e2.2.1⟩

/-- **Both states have the same legs** at every date of the life so far. -/
theorem alike_legs (hW : W.Ok B) (hI : I.Ok W) {D' : ℕ} (H : HighTerm N K W I M Y T D g C) (H' : HighTerm N K W I M Y' T' D' g C) (h : Alike T T' Y Y' C D) (hE : I.until_ W M.G g D ≤ I.until_ W M.G g D') (he : T'.ext = T.ext) {γ : ℕ} {l l' : StandLayer} (hl : (T.stand C)[γ]? = some l)
    (hl' : (T'.stand C)[γ]? = some l') (e1 : l'.p₀ = l.p₀) (e2 : l'.p₁ = l.p₁) {t : ℕ} (h1 : I.date W g.birth ≤ t) (h2 : t ≤ I.until_ W M.G g D) :
    (∀ x p, (full C.dom.r₁ C.dom.r₂ l.p₀ l.p₁).Feas x p → Y'.A C l' t x p = Y.A C l t x p) ∧ ∀ p j, (full l.p₀ l.p₁ C.dom.c₁ C.dom.c₂).Feas p j → Y'.C C l' t p j = Y.C C l t p j := by
  obtain ⟨mk, -, pt, geo⟩ := H.geo
  obtain ⟨mk', -, pt', geo'⟩ := H'.geo
  obtain ⟨-, g2, -, g4⟩ := geo γ l hl
  obtain ⟨-, g2', -, g4'⟩ := geo' γ l' hl'
  obtain ⟨g5, g6⟩ := g4 _ ⟨h1, h2⟩
  obtain ⟨g5', g6'⟩ := g4' _ ⟨h1, h2.trans hE⟩
  have ep := (pts_eq hW hI pt ⟨h1, h2⟩).1
  have ep' := (pts_eq hW hI pt' ⟨h1, h2.trans hE⟩).1
  have em : ∀ q, l.p₀ ≤ q → q ≤ l.p₁ → mk' γ q = mk γ q := fun q q1 q2 => by
    rw [← (g2' q (by omega) (by omega)).1, ← (g2 q q1 q2).1]; exact (h.lay γ l l' hl hl').1 q q1 q2
  constructor
  · intro x p f
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := feas_full.1 f
    rw [g5 x p f1 f2 f3 f4, g5' x p f1 f2 (by omega) (by omega), ep, ep', he]; unfold legFirst; rw [em p f3 f4]
  · intro p j f
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := feas_full.1 f
    rw [g6 p j f1 f2 f3 f4, g6' p j (by omega) (by omega) f3 f4, ep, ep', he]; unfold legSecond; rw [em p f1 f2]

/-- **The earlier state tells the tale of the later one.** -/
theorem high_tells (hW : W.Ok B) (hI : I.Ok W) {D' : ℕ} (H : HighTerm N K W I M Y T D g C) (H' : HighTerm N K W I M Y' T' D' g C) (hh : T.high C = true) (h : Alike T T' Y Y' C D) (hE : I.until_ W M.G g D ≤ D ∧ I.until_ W M.G g D ≤ I.until_ W M.G g D') (he : T'.ext = T.ext) :
    Tells T C (taleOf W I T' Y' (I.date W g.birth) C) W.n K (I.until_ W M.G g D) := by
  obtain ⟨H₀, st⟩ := H.stand
  obtain ⟨mk, -, pt, geo⟩ := H.geo
  refine ⟨rfl, hh, he.symm, h.size.symm, fun γ l hl => ?_, fun γ l hl q q1 q2 => ?_, fun γ l hl i hi => ?_, fun t t1 t2 => pts_eq hW hI pt ⟨t1, t2⟩⟩
  · obtain ⟨l', hl', e1, e2⟩ := h.pair hl
    obtain ⟨⟨-, -, a3⟩, a4, -, a6⟩ := st.axes l (List.mem_of_getElem? hl)
    simp only [taleOf, onLay_eq hl']
    exact ⟨⟨e1.symm, e2.symm⟩, a3, a4, a6⟩
  · obtain ⟨l', hl', e1, e2⟩ := h.pair hl
    simp only [taleOf, onLay_eq hl', e1, e2] at q1 q2 ⊢
    exact ⟨((h.lay γ l l' hl hl').1 q q1 q2).symm, ((geo γ l hl).2.1 q q1 q2).2.1⟩
  · obtain ⟨l', hl', e1, e2⟩ := h.pair hl
    simp only [Tale.first, Tale.second, taleOf, onLay_eq hl', e1, e2] at hi ⊢
    have ml := List.mem_of_getElem? hl
    have ea := (h.lay γ l l' hl hl').2 i (Or.inr (hi.trans hE.1))
    rw [ea] at hi ⊢
    obtain ⟨r1, r2⟩ := st.reads l ml i hi
    have bi : I.date W g.birth ≤ Y.at_ C l i := by
      obtain ⟨e0, l1, -⟩ := st.legs l ml
      rw [← e0]; exact l1.dates.monotone (Nat.zero_le i)
    obtain ⟨a1, a2⟩ := alike_legs hW hI H H' h hE.2 he hl hl' e1 e2 bi hi
    exact ⟨fun x p f => ⟨(r1 x p f).1.trans (a1 x p f).symm, (r1 x p f).2⟩, fun p j f => ⟨(r2 p j f).1.trans (a2 p j f).symm, (r2 p j f).2⟩⟩

/-- **What the last event has turned**, for the tale of the later state. -/
theorem high_turns (hW : W.Ok B) (hI : I.Ok W) {D' : ℕ} (H : HighTerm N K W I M Y T D g C) (H' : HighTerm N K W I M Y' T' D' g C) (h : Alike T T' Y Y' C D) (hg : g ∈ M.G.V (I.loc W D)) (hE : D ≤ I.until_ W M.G g D') (he : T'.ext = T.ext) (hs : ∃ s, s + 1 = D ∧ 1 ≤ I.seen W C.dom s) :
    Turns T C (taleOf W I T' Y' (I.date W g.birth) C) (I.seen W C.dom) K D := by
  obtain ⟨H₀, st⟩ := H.stand
  have eD : I.until_ W M.G g D = D := by unfold Ind.Place.until_; exact if_pos hg
  have at_ : ∀ (γ : ℕ) (l l' : StandLayer), (T.stand C)[γ]? = some l → (T'.stand C)[γ]? = some l' → ∀ i, Y.at_ C l i ≤ D ∨ Y'.at_ C l' i ≤ D → Y'.at_ C l' i = Y.at_ C l i := fun γ l l' h1 h2 => (h.lay γ l l' h1 h2).2
  have lay : ∀ γ < (T'.stand C).length, ∃ l, (T.stand C)[γ]? = some l := fun γ hγ => ⟨_, List.getElem?_eq_getElem (h.size ▸ hγ)⟩
  constructor
  · intro γ hγ i h1 h2
    obtain ⟨l, hl⟩ := lay γ hγ
    obtain ⟨l', hl', e1, e2⟩ := h.pair hl
    have ml := List.mem_of_getElem? hl
    simp only [Tale.first, Tale.second, Tale.marks, taleOf, onLay_eq hl', e1, e2] at h1 h2 ⊢
    have a1 := at_ γ l l' hl hl' i (Or.inr h1.le)
    have a2 := at_ γ l l' hl hl' (i + 1) (Or.inr h2.ge)
    rw [a1] at h1 ⊢
    rw [a2] at h2
    obtain ⟨-, L, VA, VC, t1, t2, t3, t4, t5, t6⟩ := H.turned hg γ l i hl h1 h2
    obtain ⟨e0, l1, -⟩ := st.legs l ml
    have b0 : I.date W g.birth ≤ Y.at_ C l i := by rw [← e0]; exact l1.dates.monotone (Nat.zero_le i)
    obtain ⟨c1, c2⟩ := alike_legs hW hI H H' h (by rw [eD]; exact hE) he hl hl' e1 e2 b0 (by rw [eD]; exact h1.le)
    obtain ⟨d1, d2⟩ := alike_legs hW hI H H' h (by rw [eD]; exact hE) he hl hl' e1 e2 (b0.trans h1.le) eD.ge
    refine ⟨L, VA, VC, t1, t2, t3, fun x p f => ?_, fun p j f => ?_, t6, ?_⟩
    · rw [d1 x p f, c1 x p f]; exact t4 x p f
    · rw [d2 p j f, c2 p j f]; exact t5 p j f
    · have := (l1.index i (by rw [eD]; exact h2.ge)).1
      rw [← h2] at this; exact this
  · obtain ⟨s, s1, s2⟩ := hs
    rcases H.quiet hg s s1 s2 with q | q
    · exact Or.inl q
    · right
      intro γ hγ
      obtain ⟨l, hl⟩ := lay γ hγ
      obtain ⟨l', hl', e1, e2⟩ := h.pair hl
      obtain ⟨i, i1, i2⟩ := q γ l hl
      simp only [taleOf, onLay_eq hl']
      exact ⟨i, by rw [at_ γ l l' hl hl' i (Or.inl i1.le)]; exact i1, by rw [at_ γ l l' hl hl' (i + 1) (Or.inl i2.ge)]; exact i2⟩

/-! ### Another term -/

/-- **A flat term has a true tale.** -/
theorem flat_tale (hW : W.Ok B) (hI : I.Ok W) (hb : I.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ I.e) (hp : C.dom.Proper) (H : FlatTerm K W I M T D g C) : (flatOf W I T (I.date W g.birth) C).Ok I.d I.e (I.seen W C.dom) W.n (K * (M.PC C + 1)) (I.until_ W M.G g D) := by
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hp
  have l := hI.labels
  refine ⟨⟨hb, ⟨p1, by show C.dom.r₂ - C.dom.r₁ ≤ _; omega⟩, ⟨p2, by show C.dom.c₂ - C.dom.c₁ ≤ _; omega⟩, p3, p4⟩, hI.slab.2.1, fun t _ _ => ?_, fun t _ _ x j f => ?_, fun t t1 t2 => ?_⟩
  · obtain ⟨a, b, c⟩ := popL_spec hW hI C.dom t
    refine ⟨⟨a, b, fun c hc => ?_⟩, c⟩
    obtain ⟨h1, h2⟩ := mem_popL.1 hc
    exact ⟨(pop_file.1 h1).2.1, h2⟩
  · obtain ⟨⟨f1, f2⟩, f3, f4⟩ := Ind.feas_half.1 f
    exact (popL_score hW hb f1 f4).symm
  · obtain ⟨k1, k2, -⟩ := H.kept t ⟨t1, t2⟩
    exact ⟨⟨k1.1.1, k1.2⟩, k2⟩

/-- **The earlier state tells it.** -/
theorem flat_tells (hW : W.Ok B) (hI : I.Ok W) (H : FlatTerm K W I M T D g C) (hh : T.high C = false) (hc : ¬ C.dom.r₂ ≤ C.dom.c₁ → g.dom.Small) (hl : ∀ t, I.Serving W M.G g D t → (T'.last C t).val = (T.last C t).val) :
    FlatTells T C (flatOf W I T' (I.date W g.birth) C) K (I.until_ W M.G g D) :=
  ⟨rfl, hh, fun c t t1 t2 => pts_eq hW hI (H.pts (hc c)) ⟨t1, t2⟩, fun t t1 t2 => by
    obtain ⟨k1, k2, k3, k4⟩ := H.kept t ⟨t1, t2⟩
    have e := hl t ⟨t1, t2⟩
    exact ⟨e.symm, k3, by show (T.kept C (T'.last C t).val).Reads (One.half C.dom) (I.score W (T'.last C t).val) K; rw [e]; exact k4⟩⟩

end RangeLIS.Curve.Quest
