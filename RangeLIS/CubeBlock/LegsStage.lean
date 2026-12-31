module

public import RangeLIS.CubeBlock.LegsHead

/-!
# The invariant of a stage, and one source whose scores change

`Kit`: what is assumed of the other parts. `EnvOk`: the sources and the snapshot of the points at the build (`Zb`). `StageOk W g`: the stage `g`
has the right cuts, the right strip and a selector for the shelf whose scores are the static ones plus the log, and for source `i` these are the
scores of the grid `W i`. Between two changes `W` is constant; inside the loop over the sources it is not, and then only `Shelf.Good` holds.

* `see`, `good`: the eyes of a stage see its shelf in `ec n` steps, and the shelf satisfies the hypotheses of parts 4 and 6.
* `lift_ok`: logging a change of one source, with the repair of the selector.
* `eachS_ok`: the loop over the sources, for any invariant.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K8

open WaveLIS CubeOuter RangeLIS Steps K3
open DirectLIS (Grid)

/-- The parts below this one, with their invariants and prices, and the statements about grids that are used. -/
structure Kit {γ τ σ δ : Type} (A : Parts γ τ σ δ) where
  iD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop
  iS : σ → Shelf → Prop
  iT : ℕ → ℕ → ℤ → ℤ → (ℤ → ℤ) → (ℤ → ℤ) → τ → Grid → Prop
  pD : Price
  pN : Price
  pS : Price
  pT : Price
  pW : Price
  dom : DomGood A.dom iD pD
  snap : SnapGood A.snap pN
  sel : SelGood A.sel iS pS
  strip : StripGood A.strip iT pT
  wave : WaveGood A.wave pW
  stripS : StripStmt
  splitS : SplitStmt
  unitS : UnitStmt
  readS : ReadStmt
  toggleS : ToggleStmt
  rankS : RankCutStmt
  heightS : HeightStmt

variable {γ τ σ δ : Type} {A : Parts γ τ σ δ} (K : Kit A) (E : Env γ)

/-- One use of the eyes. -/
def Kit.ec (n : ℕ) : ℕ := rc n + K.pN.unit n 0 + K.pD.unit (n + 1) 0 + K.pT.unit n (rc n)

/-- One change of one source in one stage. -/
def Kit.lc (n : ℕ) : ℕ := 1 + 4 * K.pD.unit (n + 1) 0 + K.pS.unit n (K.ec n)

structure EnvOk (Zb : Grid) : Prop where
  hX : 0 ≤ E.X
  hY : 0 ≤ E.Y
  hn : E.X + E.Y ≤ E.n
  anti : Antichain E.src
  len : E.src.length ≤ E.n
  box : ∀ p ∈ E.src, 0 ≤ p.1 ∧ p.1 ≤ E.X ∧ 0 ≤ p.2 ∧ p.2 ≤ E.Y
  low : ∀ p ∈ E.src, vertex (low E.X E.Y E.src) (p.2 - p.1) = p
  snap : ∀ (i : ℕ) (p v : Point), E.src[i]? = some p → p ≤ v → v.1 ≤ E.n → v.2 ≤ E.n →
    (A.snap.read E.snap i v).val = score Zb p v ∧ (A.snap.read E.snap i v).cost ≤ K.pN.unit E.n 0

/-- The static scores. -/
def base (src : List Point) (Zb : Grid) (i : ℕ) (v : Point) : ℤ := (src[i]?).elim 0 fun p => score Zb p v

def shelf (Zb : Grid) (P Q : ℤ → ℤ) (Z₀ Zs : Grid) (F : ℤ → ℤ → ℤ) : Shelf :=
  ⟨E.X, E.Y, P, Q, Z₀, Zs, E.src, fun i w => base E.src Zb i (vertex P w) + F i w⟩

/-- What does not change about a strip. -/
structure Walls (P Q : ℤ → ℤ) (Z₀ : Grid) : Prop where
  cutP : IsCut E.X E.Y P
  cutQ : IsCut E.X E.Y Q
  under : Under E.X E.Y P Q
  below : Under E.X E.Y (low E.X E.Y E.src) P
  tight : Tight E.X E.Y P Z₀
  old : InGrid E.X E.Y Z₀ ∧ between P Q Z₀ = Z₀

/-- `Zs` are the points of the strip, `h` bounds their height. -/
structure StageOk (Zb : Grid) (P Q : ℤ → ℤ) (Zs : Grid) (h : ℕ) (W : ℕ → Grid) (g : Stage τ σ δ) : Prop where
  lo : Reads P (cutS E.X E.Y g.lo) (rc E.n)
  hi : Reads Q (cutS E.X E.Y g.hi) (rc E.n)
  strip : K.iT E.n (rc E.n) E.X E.Y P Q g.strip Zs
  sel : ∃ F Z₀, Walls E P Q Z₀ ∧ K.iD (E.n + 1) g.log F ∧ K.iS g.sel (shelf E Zb P Q Z₀ Zs F) ∧
    ∀ i < E.src.length, (shelf E Zb P Q Z₀ Zs F).From i (W i)
  high : lis (Zs.map Prod.snd) ≤ h

variable {K E} {Zb Zs Z₀ : Grid} {P Q : ℤ → ℤ} {F : ℤ → ℤ → ℤ} {h : ℕ} {W W' : ℕ → Grid} {g : Stage τ σ δ}

theorem vertex_box {X Y : ℤ} {C : ℤ → ℤ} (hC : IsCut X Y C) {s : ℤ} (hs : IsV X Y s) : 0 ≤ C s ∧ C s ≤ X ∧ 0 ≤ C s + s ∧ C s + s ≤ Y := by
  have a := K2.cut_mono hC le_rfl hs.1 hs.2
  have b := K2.cut_mono hC hs.1 hs.2 le_rfl
  rw [hC.first] at a
  rw [hC.last] at b
  omega

theorem mem_of_get {src : List Point} {i : ℕ} {p : Point} (h : src[i]? = some p) : p ∈ src := List.mem_of_getElem? h

theorem lt_of_get {src : List Point} {i : ℕ} {p : Point} (h : src[i]? = some p) : i < src.length := (List.getElem?_eq_some_iff.1 h).1

theorem Walls.src (w : Walls E P Q Z₀) (e : EnvOk K E Zb) : ∀ p ∈ E.src, IsV E.X E.Y (p.2 - p.1) ∧ p ≤ vertex P (p.2 - p.1) := fun p hp => by
  have b := e.box p hp
  have v : IsV E.X E.Y (p.2 - p.1) := by unfold IsV; omega
  have l := e.low p hp
  have u := w.below _ v
  have l1 : low E.X E.Y E.src (p.2 - p.1) = p.1 := congrArg Prod.fst l
  refine ⟨v, ?_⟩
  rw [Prod.le_def]; simp only [vertex]
  omega

theorem good (e : EnvOk K E Zb) (w : Walls E P Q Z₀) (fr : ∀ i < E.src.length, (shelf E Zb P Q Z₀ Zs F).From i (W i)) :
    (shelf E Zb P Q Z₀ Zs F).Good E.n where
  size := ⟨e.hn, e.len⟩
  cutP := w.cutP
  cutQ := w.cutQ
  under := w.under
  tight := w.tight
  old := w.old
  anti := e.anti
  src p hp := ⟨(e.box p hp).1, (e.box p hp).2.2.1, _, w.src e p hp⟩
  each i hi := ⟨W i, fr i hi⟩

theorem see (e : EnvOk K E Zb) (w : Walls E P Q Z₀) {lo hi : Cut} {s : τ} {l : δ} (h1 : Reads P (cutS E.X E.Y lo) (rc E.n))
    (h2 : Reads Q (cutS E.X E.Y hi) (rc E.n)) (h3 : K.iT E.n (rc E.n) E.X E.Y P Q s Zs) (h4 : K.iD (E.n + 1) l F) :
    (shelf E Zb P Q Z₀ Zs F).See (eyes A E lo hi s l) (K.ec E.n) := by
  have c1 : rc E.n ≤ K.ec E.n := by unfold Kit.ec; omega
  refine ⟨fun i => ⟨(h1 i).1, (h1 i).2.trans c1⟩, fun i => ⟨(h2 i).1, (h2 i).2.trans c1⟩, fun i p x hp hx le => ?_, fun x t hx ht => ?_⟩
  · have hp : E.src[i]? = some p := hp
    have hx : IsV E.X E.Y x := hx
    have b := vertex_box w.cutP hx
    have hn := e.hn
    have := e.hX
    have := e.hY
    have hi := lt_of_get hp
    have := e.len
    have r := e.snap i p (vertex P x) hp le (by simp only [vertex]; omega) (by simp only [vertex]; omega)
    have q := ((K.dom (E.n + 1)).2 l F h4).2 i x (by unfold Fit; omega) (by unfold Fit IsV at *; omega)
    simp only [eyes, scoreS, val_bind, val_pure, cost_bind, cost_pure, (h1 x).1]
    refine ⟨?_, ?_⟩
    · rw [q.1]
      change (A.snap.read E.snap i (vertex P x)).val + _ = base E.src Zb i (vertex P x) + F i x
      rw [r.1, base, hp]; rfl
    · have := (h1 x).2
      have := r.2
      have := q.2
      unfold Kit.ec
      change (cutS E.X E.Y lo x).cost + ((A.snap.read E.snap i (vertex P x)).cost + ((A.dom.sum l i x).cost + 0)) ≤ _
      omega
  · have r := ((K.strip E.n (rc E.n) E.X E.Y P Q e.hX e.hY e.hn w.cutP w.cutQ w.under).2 s Zs h3).1 x t hx ht
    exact ⟨r.1, r.2.trans (by unfold Kit.ec; omega)⟩

/-- Other grids with the same strip and the same scores at the lower cut. -/
theorem StageOk.change (s : StageOk K E Zb P Q Zs h W g) (hW : ∀ i < E.src.length, InGrid E.X E.Y (W' i) ∧ between P Q (W' i) = Zs ∧
    ∀ p, E.src[i]? = some p → ∀ w, IsV E.X E.Y w → p ≤ vertex P w → score (W' i) p (vertex P w) = score (W i) p (vertex P w)) :
    StageOk K E Zb P Q Zs h W' g := by
  obtain ⟨F, Z₀, w, d, sl, fr⟩ := s.sel
  refine ⟨s.lo, s.hi, s.strip, ⟨F, Z₀, w, d, sl, fun i hi => ?_⟩, s.high⟩
  obtain ⟨a, b, c⟩ := hW i hi
  exact ⟨a, b, fun p hp x hx le => ((fr i hi).2.2 p hp x hx le).trans (c p hp x hx le).symm⟩

/-! ### The log -/

theorem box_ok {n i : ℕ} {a b v : ℤ} {d : δ} (hd : K.iD n d F) (hi : i < n) (ha : -n < a) (hab : a ≤ b) (hb : b ≤ n) :
    K.iD n (boxS A d i a b v).val (fun s t => F s t + if s = i ∧ a ≤ t ∧ t ≤ b then v else 0) ∧
      (boxS A d i a b v).cost ≤ 1 + 4 * K.pD.unit n 0 := by
  have ad := fun d F (h : K.iD n d F) => ((K.dom n).2 d F h).1
  have f1 : Fit n ((i : ℤ) - 1) := by unfold Fit; omega
  have f2 : Fit n (i : ℤ) := by unfold Fit; omega
  have f3 : Fit n (a - 1) := by unfold Fit; omega
  have f4 : Fit n b := by unfold Fit; omega
  have s1 := ad _ _ hd _ _ v f1 f3
  have s2 := ad _ _ s1.1 _ _ (-v) f1 f4
  have s3 := ad _ _ s2.1 _ _ (-v) f2 f3
  have s4 := ad _ _ s3.1 _ _ v f2 f4
  constructor
  · refine cast (congrArg (K.iD n _) ?_) s4.1
    funext s t
    split_ifs <;> omega
  · have := s1.2
    have := s2.2
    have := s3.2
    have := s4.2
    simp only [boxS, cost_bind, cost_tick]
    omega

/-- The scores of source `i` change to those of the grid `W' i`. -/
theorem lift_ok (e : EnvOk K E Zb) (s : StageOk K E Zb P Q Zs h W g) {i : ℕ} (hi : i < E.src.length) {a b v : ℤ} (ha : IsV E.X E.Y a)
    (hb : IsV E.X E.Y b) (hab : a ≤ b) (other : ∀ j < E.src.length, j ≠ i → W' j = W j) (grid : InGrid E.X E.Y (W' i))
    (same : between P Q (W' i) = Zs) (new : ∀ p, E.src[i]? = some p → ∀ w, IsV E.X E.Y w → p ≤ vertex P w →
      score (W' i) p (vertex P w) = score (W i) p (vertex P w) + if a ≤ w ∧ w ≤ b then v else 0) :
    StageOk K E Zb P Q Zs h W' (liftS A E v g i a b).val ∧ (liftS A E v g i a b).cost ≤ K.lc E.n := by
  obtain ⟨F, Z₀, w, d, sl, fr⟩ := s.sel
  have := e.hn
  have := e.len
  have := e.hX
  have := e.hY
  unfold IsV at ha hb
  obtain ⟨d1, d2⟩ := box_ok (v := v) (a := a) (b := b) (i := i) d (by omega) (by push_cast; omega) hab (by push_cast; omega)
  set F' : ℤ → ℤ → ℤ := fun s t => F s t + if s = i ∧ a ≤ t ∧ t ≤ b then v else 0 with hF'
  have fr' : ∀ j < E.src.length, (shelf E Zb P Q Z₀ Zs F').From j (W' j) := fun j hj => by
    obtain ⟨f1, f2, f3⟩ := fr j hj
    by_cases ji : j = i
    · subst ji
      refine ⟨grid, same, fun p hp x hx le => ?_⟩
      have := f3 p hp x hx le
      change base E.src Zb j (vertex P x) + F j x = score (W j) p (vertex P x) at this
      change base E.src Zb j (vertex P x) + (F j x + if (j : ℤ) = j ∧ a ≤ x ∧ x ≤ b then v else 0) = score (W' j) p (vertex P x)
      rw [new p hp x hx le, ← this]
      simp only [true_and]; omega
    · rw [other j hj ji]
      refine ⟨f1, f2, fun p hp x hx le => ?_⟩
      have := f3 p hp x hx le
      change base E.src Zb j (vertex P x) + F j x = score (W j) p (vertex P x) at this
      change base E.src Zb j (vertex P x) + (F j x + if (j : ℤ) = i ∧ a ≤ x ∧ x ≤ b then v else 0) = score (W j) p (vertex P x)
      rw [← this, ite_eq_right (by simp [ji]), add_zero]
  have g1 := good e w fr
  have g2 := good e w fr'
  have sees := see e w s.lo s.hi s.strip d1
  have src := (K.sel E.n (K.ec E.n) _ _ g2 sees).2.2.1 g.sel (shelf E Zb P Q Z₀ Zs F) i a b v sl g1 hi ha hb hab (by
    simp only [shelf, Shelf.mk.injEq, true_and, hF']
    funext j x
    simp only [Nat.cast_inj]; omega)
  refine ⟨⟨s.lo, s.hi, s.strip, ⟨F', Z₀, w, d1, src.1, fr'⟩, s.high⟩, ?_⟩
  have := src.2
  simp only [liftS, cost_bind, cost_pure]
  unfold Kit.lc
  exact (Nat.add_le_add d2 this).trans (by omega)

/-! ### The loop over the sources -/

theorem eachS_ok {α : Type} (f : α → ℕ → ℤ → ℤ → Steps α) (Inv : ℕ → α → Prop) (c : ℕ) (R : Point → Span → Prop) (src : List Point)
    (skip : ∀ i x p, src[i]? = some p → R p none → Inv i x → Inv (i + 1) x)
    (move : ∀ i x p I, src[i]? = some p → R p (some I) → Inv i x → Inv (i + 1) (f x i I.1 I.2).val ∧ (f x i I.1 I.2).cost ≤ c) :
    ∀ (ps : List Point) (o : List Span) (pre : List Point) (x : α), src = pre ++ ps → List.Forall₂ R ps o → Inv pre.length x →
      Inv src.length (eachS f x pre.length o).val ∧ (eachS f x pre.length o).cost ≤ (c + 1) * ps.length + 1 := by
  intro ps o pre x e r
  induction r generalizing pre x with
  | nil => intro i; subst e; simpa [eachS] using i
  | @cons p o ps os hp _ ih =>
    intro inv
    have get : src[pre.length]? = some p := by simp [e]
    have next := fun y => ih (pre ++ [p]) y (by simp [e])
    simp only [List.length_append, List.length_singleton] at next
    rw [List.length_cons, Nat.mul_succ]
    cases o with
    | none =>
      have := next x (skip _ _ _ get hp inv)
      simp only [eachS, val_bind, cost_bind, cost_tick]
      exact ⟨this.1, by omega⟩
    | some I =>
      obtain ⟨m1, m2⟩ := move _ _ _ _ get hp inv
      have := next _ m1
      simp only [eachS, val_bind, cost_bind, cost_tick]
      exact ⟨this.1, by omega⟩

end DynLIS.CubeBlock.K8
