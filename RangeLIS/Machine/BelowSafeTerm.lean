import RangeLIS.Machine.BelowSafeTermCtx

/-!
# A query of the n^(4/9) structure fits into words: one term

The four operations on one name in one term (`PieceTermOps.lean`): the first version (`term_make`), its answer (`term_ask`), a change of the weights (`term_weight`), and the repair after the indices went from `G` to `G'`
(`term_repair`). Each is proved for a layer first. In a layer the second cell gets the interval that the first returns; it is at most `cap W M₀ Y + 5 k + 2` (`Cell.weight_close`, `Cell.matrix_close` in `SizeHighWave.lean`), so
it can be used as an interval of changed weights.

Not said here: that the results are right or fast, and nothing about the next state; its bounds are in `SizeTerm.lean` and `SizeHighCell.lean`. The state is assumed to have at most `k` changes, with `cap W M₀ Y + 5 k + 10 ≤ V`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask

open RangeLIS RangeLIS.BelowHalf RangeLIS.Steps
open BlocksSafe (Far Top far_top far_pos)
open C.RangeLIS.BelowHalf

variable {σ : Setting} {Y V W M₀ : ℤ} {k : ℕ}
variable {σs σl : Type} {K : Piece.Inner σs σl} {q : Piece.Spot} {I : Piece.Ink} {D : Doms σs σl} {I0 : ℤ → ℤ → Prop} {I1 : ℤ → Prop}
variable {t : Term} {B : Piece.Birth σs σl} {G G' : Piece.TermGeo σs σl} {n : Piece.TermName}

/-! ### The vote of the layers -/

theorem count_le (x : ℤ) : ∀ Vs : List (ℤ × ℤ), (Piece.count x Vs).val ≤ Vs.length
  | [] => by simp [Piece.count]
  | J :: Js => by
    have := count_le x Js
    simp only [Piece.count, val_bind, val_pure, List.length_cons]
    split_ifs <;> omega

theorem count_safe (x : ℤ) {Vs : List (ℤ × ℤ)} (h : (Vs.length : ℤ) ≤ Far σ) : Piece.count.Safe σ x Vs := by
  refine ⟨fun _ Vs => (Vs.length : ℤ) ≤ Far σ, h, ?_⟩
  intro x Vs h
  refine ⟨?_, ?_⟩ <;> rintro J Js rfl
  · rw [List.length_cons] at h; push_cast at h; omega
  · rintro _ rfl _
    have := count_le x Js; have := far_pos (σ := σ)
    rw [List.length_cons] at h
    exact BlocksSafe.fit_far (by rw [abs_le]; push_cast at *; omega)

/-- **The outputs that more than half of the layers change.** -/
theorem most_safe {Vs : List (ℤ × ℤ)} (h : 2 * (Vs.length : ℤ) ≤ Far σ) : Piece.most.Safe σ Vs := by
  have f := far_pos (σ := σ)
  have len : Vs.length ≤ 2 ^ (σ.L - 1) := by
    have e : BlocksSafe.Top σ = ((2 ^ (σ.L - 1) : ℕ) : ℤ) := by unfold BlocksSafe.Top; push_cast; rfl
    have t := far_top σ
    rw [e] at t; omega
  have c : ∀ x, σ.fits ((2 * (Piece.count x Vs).val : ℕ) : ℤ) = true := by
    intro x
    have l := count_le x Vs
    refine BlocksSafe.fit_far ?_
    rw [abs_le]; push_cast; omega
  refine ⟨lenL_safe σ len, ?_⟩
  rintro _ rfl
  refine ⟨fun _ Us _ => Us = Vs, rfl, ?_⟩
  rintro d _ l rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro J Js rfl
  · rfl
  · exact fun _ => count_safe _ (by omega)
  · exact fun _ => count_safe _ (by omega)
  · rintro _ _ rfl; exact c _
  · rintro _ _ rfl; exact c _

/-- The layers one after the other. -/
theorem from_safe {β : Type} {f : ℕ → Steps β} {Q : ℕ → Prop} {d : ℕ} (hd : (d : ℤ) ≤ Far σ) (h : ∀ j, Q j) : Piece.eachFrom.Safe σ β f 0 d Q := by
  have := BelowStart.each_safe (f := f) hd fun j _ => h j
  exact this

/-- A mask with values up to `a` has values up to `b`. -/
theorem mask_more {m : ℕ} {a b : ℤ} {M : Store.Mask} (h : M.In m a) (hb : a ≤ b) : M.In m b := by
  have seg : ∀ s : DynLIS.CubeBlock.K3.Seg, Store.Seg.In a s → Store.Seg.In b s := fun s => by
    induction s with
    | leaf v => exact fun h => le_trans h hb
    | node l r hl hr => exact fun h => ⟨hl h.1, hr h.2⟩
  have map : ∀ {s : DynLIS.CubeBlock.SegMap}, Store.Map.In m a s → Store.Map.In m b s := fun h => ⟨seg _ h.1, h.2⟩
  have dir : ∀ {D : Store.Dir}, D.In m a → D.In m b := fun h => ⟨map h.1, map h.2.1, map h.2.2.1, map h.2.2.2⟩
  exact ⟨dir h.1, dir h.2⟩

theorem size_far (R : Space σ Y V) (h : TermOk σ K q D Y V M₀ t B) {Ls : Array (Option Piece.LayerSt)} (hL : B.1 = .high Ls) : 2 * (Ls.size : ℤ) ≤ Far σ := by
  have := h.layers Ls hL; have := R.val; have := R.le; have := R.one; omega

/-! ### The first version -/

theorem term_make (R : Space σ Y V) (hV : Piece.cap W M₀ Y + 10 ≤ V) (hI : InkOk Y W q I I0 I1) (h : TermOk σ K q D Y V M₀ t B) {i : ℤ} (hi : |i| ≤ Y) (c : ℤ) :
    Piece.makeTerm.Safe σ σs σl K q I t B i c D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 := by
  refine ⟨fun T hT => cell_make R (ctxS_ok hI h hT) hi c, ?_, fun Ls hL => from_safe (by have := size_far R h hL; have := far_pos (σ := σ); omega) fun j => ?_⟩
  · rintro T hT _ rfl; exact fun _ _ => trivial
  · refine ⟨fun L hj => (legs_safe R h hL hj _).1, fun L hj => cell_make R (ctxA_ok R hI h hL hj) hi c, fun L hj => (legs_safe R h hL hj _).2, fun L hj => cell_make R (ctxB_ok R hI h hL hj (by omega)) hi c⟩

/-! ### Operations on a state with `k` changes -/

/-- **The answer of a term.** -/
theorem term_ask (R : Space σ Y V) (hV : Piece.cap W M₀ Y + 5 * k + 10 ≤ V) (hI : InkOk Y W q I I0 I1) (h : TermOk σ K q D Y V M₀ t B) (hG : Eyes σ K q D V G)
    (hn : n.After (Piece.cap W M₀ Y) W k) (hs : n.Sites Y) (x : ℤ) : Piece.askTerm.Safe σ σs σl K q I t B G n x D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 := by
  have far := far_pos (σ := σ); have val := R.val; have y1 := R.one; have y2 := R.le
  refine ⟨?_, ?_⟩
  · rintro T hT C rfl
    exact cell_ask R hV (ctxS_ok hI h hT) ⟨hn, hs⟩ (fun z x _ _ _ _ _ _ _ => hG.s z x) hG.sn x
  · rintro Ls hL Cs rfl
    refine from_safe (by have := size_far R h hL; omega) fun j => ?_
    have one : ∀ L C, Ls.getD j none = some L → Cs.getD j none = some C → ∀ y, _ := fun L C hj e y =>
      cell_ask R hV (ctxA_ok R hI h hL hj) ⟨(hn j C e).1, (hs j C e).1⟩ (dm := fun z x => ∀ (N m : ℕ), m ≤ N → True → ∀ m₁ ≤ m, DomA σ K q D G j z x) (fun z x _ _ _ _ _ _ _ => hG.a j z x) (hG.an j) y
    refine ⟨fun L hj C _ _ => (legs_safe R h hL hj _).2, fun L hj C e _ => ?_, fun L hj C _ _ => (legs_safe R h hL hj _).1, fun L hj C e _ r _ => one L C hj e _, fun L hj C _ _ => (legs_safe R h hL hj _).1, fun L hj C e _ r _ => one L C hj e _⟩
    exact cell_ask R hV (ctxB_ok R hI h hL hj (by omega)) ⟨(hn j C e).2, (hs j C e).2⟩ (fun z x hz _ _ _ _ _ _ => hG.b j z x (hz.trans (by omega))) (hG.bn j) x

/-- The second cell of a layer: the weights of the marks `J` change. -/
theorem second_weight (R : Space σ Y V) (hV : Piece.cap W M₀ Y + 5 * k + 10 ≤ V) (hI : InkOk Y W q I I0 I1) (h : TermOk σ K q D Y V M₀ t B) (hG : Eyes σ K q D V G)
    (hn : n.After (Piece.cap W M₀ Y) W k) (hs : n.Sites Y) {Ls : Array (Option Piece.LayerSt)} {Cs : Array (Option (Piece.Cell × Piece.Cell))} {j : ℕ} {L : Piece.LayerSt} {C : Piece.Cell × Piece.Cell} (hL : B.1 = .high Ls) (hj : Ls.getD j none = some L)
    (e : Cs.getD j none = some C) (en : n = .high Cs) (up : Bool) {J : ℤ × ℤ} (hJ : Piece.Close (Piece.cap W M₀ Y + 5 * k + 2) J) :
    Piece.Cell.weight.Safe σ (Piece.ctxB K q I t B.2 j L) (G.eyeB K q j) C.2 up J.1 J.2
      (fun a b => True → Sel.Tree.best.Safe σ (Piece.srcL K q I t B.2 j L.ps).src1 (q.frame2 t L.ps.size).one L.two.one a b (q.frame2 t L.ps.size).s0 (q.frame2 t L.ps.size).s1 I0 I1
        (fun a b => True → DomA σ K q D B.2 j a b) (UpDom σ L.ps))
      (fun a => Sel.Layer.low2.Safe σ (Piece.srcL K q I t B.2 j L.ps) (q.frame2 t L.ps.size) a I0 I1 (fun a b => True → DomA σ K q D B.2 j a b) (UpDom σ L.ps) (fun a b => True → DomB σ K q D B.2 j a b) (fun _ => True))
      (fun a b => True → DomB σ K q D B.2 j a b) (fun _ => True) (fun z x => ∀ (N m : ℕ), m ≤ N → True → ∀ m₁ ≤ m, DomB σ K q D G j z x) := by
  subst en
  have far := far_pos (σ := σ); have val := R.val; have y1 := R.one; have y2 := R.le
  obtain ⟨j1, j2⟩ := hJ
  exact cell_weight R hV (ctxB_ok R hI h hL hj (by omega)) ⟨(hn j C e).2, (hs j C e).2⟩ (fun z x hz _ _ _ _ _ _ => hG.b j z x (hz.trans (by omega))) (hG.bn j) up (by omega) (by omega)

/-- **The weights of the sites `c … d` change by one.** -/
theorem term_weight (R : Space σ Y V) (hV : Piece.cap W M₀ Y + 5 * k + 10 ≤ V) (hI : InkOk Y W q I I0 I1) (h : TermOk σ K q D Y V M₀ t B) (hG : Eyes σ K q D V G)
    (hn : n.After (Piece.cap W M₀ Y) W k) (hs : n.Sites Y) (up : Bool) {c d : ℤ} (hc : |c| + 2 ≤ V) (hd : |d| + 2 ≤ V) :
    Piece.weightTerm.Safe σ σs σl K q I t B G n up c d D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 := by
  refine ⟨?_, ?_⟩
  · rintro T hT C rfl
    exact cell_weight R hV (ctxS_ok hI h hT) ⟨hn, hs⟩ (fun z x _ _ _ _ _ _ _ => hG.s z x) hG.sn up hc hd
  · rintro Ls hL Cs rfl
    refine from_safe (by have := size_far R h hL; have := far_pos (σ := σ); omega) fun j => ?_
    refine ⟨fun L hj C _ => (legs_safe R h hL hj _).1, fun L hj C e => ?_, fun L hj C _ => (legs_safe R h hL hj _).2, ?_⟩
    · exact cell_weight R hV (ctxA_ok R hI h hL hj) ⟨(hn j C e).1, (hs j C e).1⟩ (fun z x _ _ _ _ _ _ _ => hG.a j z x) (hG.an j) up hc hd
    · rintro L hj C e _ rfl
      have a := ctxA_ok R hI h hL hj
      exact second_weight R hV hI h hG hn hs hL hj e rfl up (Piece.Cell.weight_close a.small a.frame.x1 (hn j C e).1 (hs j C e).1 _ _ _ _)

/-- **The repair of a term.** -/
theorem term_repair (R : Space σ Y V) (hV : Piece.cap W M₀ Y + 5 * k + 10 ≤ V) (hI : InkOk Y W q I I0 I1) (h : TermOk σ K q D Y V M₀ t B) (hG : Eyes σ K q D V G) (hG' : Eyes σ K q D V G')
    (hn : n.After (Piece.cap W M₀ Y) W k) (hs : n.Sites Y) (up : Bool) {E : Piece.TermEdit} (hE : E.In q.n (Y + q.n + 1)) :
    Piece.repair.Safe σ σs σl K q I t B G G' n up E D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 := by
  have far := far_pos (σ := σ); have val := R.val; have y1 := R.one; have y2 := R.le; have g := hI.grid
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro T hT C rfl M rfl
    exact cell_matrix R hV (ctxS_ok hI h hT) ⟨hn, hs⟩ (fun z x _ _ _ _ _ _ _ => hG.s z x) hG.sn (fun z x _ _ _ _ _ _ _ => hG'.s z x) hG'.sn up g (mask_more hE (by omega))
  · rintro Ls hL Cs rfl Ds rfl
    refine from_safe (by have := size_far R h hL; omega) fun j => ?_
    refine ⟨fun L hj _ _ _ _ _ _ => (legs_safe R h hL hj _).1, ?_, fun L hj _ _ _ _ _ _ => (legs_safe R h hL hj _).2, ?_, fun L hj _ _ _ _ _ _ => (legs_safe R h hL hj _).2, ?_⟩
    · rintro L hj C e _ d M rfl
      exact cell_matrix R hV (ctxA_ok R hI h hL hj) ⟨(hn j C e).1, (hs j C e).1⟩ (fun z x _ _ _ _ _ _ _ => hG.a j z x) (hG.an j) (fun z x _ _ _ _ _ _ _ => hG'.a j z x) (hG'.an j) up g (mask_more (hE j _ d) (by omega))
    · rintro L hj C e _ d M rfl _ rfl
      have a := ctxA_ok R hI h hL hj
      exact second_weight R hV hI h hG hn hs hL hj e rfl up (Piece.Cell.matrix_close a.small a.frame.x1 (hn j C e).1 (hs j C e).1 _ _ _ _)
    · rintro L hj C e _ d M rfl
      exact cell_matrix R hV (ctxB_ok R hI h hL hj (by omega)) ⟨(hn j C e).2, (hs j C e).2⟩ (fun z x hz _ _ _ _ _ _ => hG.b j z x (hz.trans (by omega))) (hG.bn j)
        (fun z x hz _ _ _ _ _ _ => hG'.b j z x (hz.trans (by omega))) (hG'.bn j) up g (mask_more (hE j _ d) (by omega))
  · rintro Ls hL Cs rfl Ds rfl _ rfl; exact mapL_safe σ fun _ _ => trivial
  · rintro Ls hL Cs rfl Ds rfl _ rfl; exact mapL_safe σ fun _ _ => trivial
  · rintro Ls hL Cs rfl Ds rfl _ rfl _ rfl
    refine most_safe ?_
    have := size_far R h hL
    simpa [val_mapL, Piece.val_eachFrom] using this

end RangeLIS.Machine.Below.Ask
