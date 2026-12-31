import RangeLIS.PaperText.PDefs
import RangeLIS.BelowHalf.SizeThin
import RangeLIS.BelowHalf.SizeWordsPiece

/-!
# The sizes of all numbers that the selector of one layer stores

"All other stored numbers are slots, heights, scores, differences of scores, and sums of polynomially many numbers `±1`.  So each of them fits into `O(1)` words" ("Space" of a section of an earlier version of the text), for `pickT` (`PDefs.lean`).

* **`Pick.words B f st`**: the list of all numbers in the state `st`: each is between `-B` and `B`; `f` is the list for one state of the legs (the present one, and the one of the last build).  Also the lengths of the arrays that are searched: the
  heights, and the breakpoints at each node of a tree.
* **`Pick.Kept Y q f st`**: what stays true, with `Y` a bound for the rectangle, the period, `2n+1`, and the heights and the number of the pivots.  `kept_build`, `kept_event`, `Kept.mono` (when the bounds for the legs grow), **`Kept.words`**: every number is at most `2Y + 3`.

Nothing is asked of the legs or of the reports: the answers of the readers may be wrong, and a report may have any length and any numbers.  So it holds on every tape.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Pick

open RangeLIS.Steps
open RangeLIS.BelowHalf (Words.tree Words.dir)
open DynLIS.CubeOuter (Band Jump)
open RangeLIS.BelowHalf.Store (Rect Dir Mask)
open RangeLIS.BelowHalf.Sel (Src Frame Tree upto)

variable {σ : Type}

/-! ### The list -/

/-- A tree: its numbers, and the number of breakpoints at each node. -/
def treeWords (B : ℤ) (T : Tree) : Prop := Words.tree B T ∧ T.Thin B

/-- The legs at the last build, both trees, the step functions of the log, the number of events in it. -/
def bigWords (B : ℤ) (f : σ → Prop) : Big σ → Prop
  | ⟨old, low, high, log, num⟩ => f old ∧ (∀ T, low = some T → treeWords B T) ∧ (∀ T, high = some T → treeWords B T) ∧ (∀ e ∈ log, Words.dir B e.1 ∧ Words.dir B e.2) ∧ (num : ℤ) ≤ B

/-- **All numbers of a selector.** -/
def words (B : ℤ) (f : σ → Prop) : State σ → Prop
  | ⟨ys, mid, now, big⟩ => ((ys.size : ℤ) ≤ B ∧ ∀ y ∈ ys, |y| ≤ B) ∧ |mid| ≤ B ∧ f now ∧ ∀ b, big = some b → bigWords B f b

/-! ### What stays true -/

/-- `Y` bounds the rectangle and the period. -/
structure BoxIn (Y : ℤ) (q : PickBox) : Prop where
  x1 : |q.x1| ≤ Y
  x2 : |q.x2| ≤ Y
  z1 : |q.z1| ≤ Y
  z2 : |q.z2| ≤ Y
  period : (q.D : ℤ) ≤ Y
  two : 2 ≤ q.n
  num : 2 * (q.n : ℤ) + 1 ≤ Y

/-- The part with the trees and the log. -/
structure BigKept (Y : ℤ) (q : PickBox) (f : σ → Prop) (b : Big σ) : Prop where
  old : f b.old
  low : ∀ T, b.low = some T → T.In (Y + 2) ∧ T.Thin (2 * Y + 3)
  high : ∀ T, b.high = some T → T.In (Y + 2) ∧ T.Thin (2 * Y + 3)
  log : ∀ e ∈ b.log, e.1.In (2 * q.n) (Y + 1) ∧ e.2.In (2 * q.n) (Y + 1)
  num : b.num ≤ q.D

/-- **The state of a selector**: `Y` bounds the heights of the pivots and their number. -/
structure Kept (Y : ℤ) (q : PickBox) (f : σ → Prop) (st : State σ) : Prop where
  size : (st.ys.size : ℤ) ≤ Y
  ys : ∀ y ∈ st.ys, |y| ≤ Y
  mid : 0 ≤ st.mid ∧ st.mid ≤ st.ys.size
  now : f st.now
  big : ∀ b, st.big = some b → BigKept Y q f b

variable {Y : ℤ} {q : PickBox} {f g : σ → Prop} {L : PickLegs σ} {st : State σ}

/-- The bounds for the legs grow. -/
theorem Kept.mono (h : Kept Y q f st) (up : ∀ s, f s → g s) : Kept Y q g st :=
  ⟨h.size, h.ys, h.mid, up _ h.now, fun b e => let c := h.big b e; ⟨up _ c.old, c.low, c.high, c.log, c.num⟩⟩

/-! ### The trees -/

theorem half_in {S : Src} {B : Frame} (h : B.In Y S) : ∀ T, (halfT S B).val = some T → T.In (Y + 2) ∧ T.Thin (2 * Y + 3) := by
  intro T e
  unfold halfT at e
  split_ifs at e with hs
  · simp only [val_bind, val_pure, Option.some.injEq] at e
    subst e
    have es : ∀ y ∈ (upto B.s1 (B.s0 + 1)).val, |y| ≤ Y := fun y hy => by
      have := BelowHalf.Sel.upto_in _ _ _ le_rfl y hy
      have a := abs_le.1 h.s0; have b := abs_le.1 h.s1
      rw [abs_le]; omega
    exact ⟨BelowHalf.Sel.build_in h es, BelowHalf.Sel.build_thin h es⟩

theorem start_kept (hq : BoxIn Y q) (L : PickLegs σ) {ys : Array ℤ} {mid : ℤ} (hs : (ys.size : ℤ) ≤ Y) (hm : 0 ≤ mid ∧ mid ≤ ys.size) {s : σ} (h : f s) :
    BigKept Y q f (startT q L ys mid s).val := by
  have n := hq.num; have n2 := hq.two
  have z1 := hq.z1; have x2 := hq.x2
  simp only [startT, val_bind, val_pure]
  refine ⟨h, half_in ⟨hq.x1, hq.x2, by change |(0 : ℤ)| ≤ Y; rw [abs_zero]; omega, by change |mid - 1| ≤ Y; rw [abs_le]; omega, hq.z2, fun z _ => ?_⟩,
    half_in ⟨by change |-q.z2| ≤ Y; rw [abs_neg]; exact hq.z2, by change |-q.z1| ≤ Y; rw [abs_neg]; exact hq.z1, by change |-((ys.size : ℤ) - 1)| ≤ Y; rw [abs_le]; omega,
      by change |-mid| ≤ Y; rw [abs_le]; omega, by change |-q.x1| ≤ Y; rw [abs_neg]; exact hq.x1, fun z _ => ?_⟩, fun e he => by simp at he, Nat.zero_le _⟩
  · change |q.z1| ≤ Y + 2; omega
  · change |-q.x2| ≤ Y + 2; rw [abs_neg]; omega

theorem first_ok (k : ℕ) (p : ℤ → Steps Bool) : 0 ≤ (DynLIS.CubeBlock.K3.first 0 ((k : ℤ) - 1) p).val ∧ (DynLIS.CubeBlock.K3.first 0 ((k : ℤ) - 1) p).val ≤ k := by
  have := BelowHalf.Dual.first_near p 0 ((k : ℤ) - 1); omega

/-- **Build**, for any list of points. -/
theorem kept_build (hq : BoxIn Y q) (L : PickLegs σ) {ps : List E.Pt} (hl : (ps.length : ℤ) ≤ Y) (hp : ∀ p ∈ ps, |p.2| ≤ Y) {s : σ} (h : f s) : Kept Y q f (pickT.build q L ps s).val := by
  change Kept Y q f (buildT q L ps s).val
  have key : ∀ (ys : Array ℤ) (mid : ℤ), (ys.size : ℤ) ≤ Y → (∀ y ∈ ys, |y| ≤ Y) → 0 ≤ mid ∧ mid ≤ ys.size →
      Kept Y q f (if ys.size ≤ q.D then return ⟨ys, mid, s, none⟩ else do let b ← startT q L ys mid s; return ⟨ys, mid, s, some b⟩ : Steps (State σ)).val := fun ys mid h1 h2 h3 => by
    split_ifs
    · exact ⟨h1, h2, h3, h, fun b e => by simp at e⟩
    · simp only [val_bind, val_pure]
      refine ⟨h1, h2, h3, h, fun b e => ?_⟩
      obtain rfl := Option.some.inj e
      exact start_kept hq L h1 h3 h
  simp only [buildT, val_bind, val_mapL, val_toArrayL]
  refine key _ _ (by simpa using hl) (fun y hy => ?_) ?_
  · obtain ⟨p, h1, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hy); exact hp p h1
  · exact first_ok _ _

/-! ### The log -/

/-- A product that is not empty has small corners. -/
def Fine (V : ℤ) (r : Rect) : Prop := r.a < r.b → r.u < r.v → r.Small V

theorem put_in {n : ℕ} {V : ℤ} : ∀ (rs : List Rect) (D : Dir), (∀ r ∈ rs, Fine V r) → D.In n V → (D.putAll n rs).val.In n V
  | [], D, _, h => h
  | r :: rs, D, hr, h => by
    simp only [Dir.putAll, val_bind]
    refine put_in rs _ (fun r h => hr r (List.mem_cons_of_mem _ h)) ?_
    simp only [Dir.put, val_ite, val_bind, val_pure]
    split_ifs with c
    · obtain ⟨a, b, u, v⟩ := hr r List.mem_cons_self c.1 c.2
      exact ⟨BelowHalf.Store.cut_in h.1 _ u, BelowHalf.Store.cut_in h.2.1 _ (by rwa [abs_neg]), BelowHalf.Store.cut_in h.2.2.1 _ (by rwa [abs_neg]), BelowHalf.Store.cut_in h.2.2.2 _ a⟩
    · exact h

theorem cols_in {n : ℕ} {V R R' L L' : ℤ} (hn : (n : ℤ) + 1 ≤ V) (h1 : |R| ≤ V) (h2 : |R' + 1| ≤ V) {rs : List Rect} (hr : ∀ r ∈ rs, Fine V r) :
    (Mask.build n R R' L L' rs).val.cols.In n V := by
  simp only [Mask.build, val_bind, val_pure, val_mapL]
  refine put_in _ _ (fun r h => ?_) (BelowHalf.Store.empty_in hn h1 h2)
  obtain ⟨r', h', rfl⟩ := List.mem_map.1 h
  intro a b
  obtain ⟨a, b, u, v⟩ := hr r' h' b a
  exact ⟨u, v, a, b⟩

theorem band_fine (hq : BoxIn Y q) {i y : ℤ} (hi : 0 ≤ i ∧ i < Y) (o : Option Band) : Fine (Y + 1) (bandRect q i y o) := by
  have x1 := abs_le.1 hq.x1; have x2 := abs_le.1 hq.x2
  cases o with
  | none => intro _ h; exact absurd h (lt_irrefl _)
  | some B =>
    intro _ h
    simp only [bandRect] at h
    simp only [bandRect, Rect.Small, abs_le]; omega

theorem jump_fine (hq : BoxIn Y q) {i y : ℤ} (hi : 0 ≤ i ∧ i < Y) (o : Option Jump) : Fine (Y + 1) (jumpRect q i y o) := by
  have z1 := abs_le.1 hq.z1; have z2 := abs_le.1 hq.z2
  cases o with
  | none => intro _ h; exact absurd h (lt_irrefl _)
  | some I =>
    intro _ h
    simp only [jumpRect] at h
    simp only [jumpRect, Rect.Small, abs_le]; omega

theorem rects_fine (hq : BoxIn Y q) {ys : Array ℤ} (hs : (ys.size : ℤ) ≤ Y) : ∀ (rep : PickReport) (i : ℕ),
    (∀ r ∈ (rectsT q ys i rep).val.1, Fine (Y + 1) r) ∧ ∀ r ∈ (rectsT q ys i rep).val.2, Fine (Y + 1) r
  | [], i => by simp [rectsT]
  | o :: os, i => by
    obtain ⟨a, b⟩ := rects_fine hq hs os (i + 1)
    simp only [rectsT, val_bind, val_ite]
    split_ifs with h
    · simp only [val_pure, List.mem_cons]
      have hi : (0 : ℤ) ≤ i ∧ (i : ℤ) < Y := by omega
      exact ⟨fun r hr => hr.elim (fun e => e ▸ band_fine hq hi _) (a r), fun r hr => hr.elim (fun e => e ▸ jump_fine hq hi _) (b r)⟩
    · simp

/-- The step functions of any report. -/
theorem entry_in (hq : BoxIn Y q) {ys : Array ℤ} (hs : (ys.size : ℤ) ≤ Y) (rep : PickReport) : (entryT q ys rep).val.1.In (2 * q.n) (Y + 1) ∧ (entryT q ys rep).val.2.In (2 * q.n) (Y + 1) := by
  have n := hq.num
  obtain ⟨a, b⟩ := rects_fine hq hs rep 0
  have x1 := abs_le.1 hq.x1; have x2 := abs_le.1 hq.x2; have z1 := abs_le.1 hq.z1; have z2 := abs_le.1 hq.z2
  simp only [entryT, val_bind, val_pure]
  exact ⟨cols_in (by push_cast; omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega) a, cols_in (by push_cast; omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega) b⟩

/-- **An event**, with any report; `s'` are the legs after it. -/
theorem kept_event (hq : BoxIn Y q) (L : PickLegs σ) (h : Kept Y q f st) {s' : σ} (h' : f s') (rep : PickReport) : Kept Y q f (pickT.event q L st s' rep).val := by
  change Kept Y q f (eventT q L st s' rep).val
  obtain ⟨ys, mid, now, big⟩ := st
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  cases big with
  | none => simp only [eventT, val_bind, val_pure]; exact ⟨h1, h2, h3, h', fun b e => by simp at e⟩
  | some b =>
    have c := h5 b rfl
    simp only [eventT, val_bind, val_ite]
    split_ifs with hD
    · simp only [val_pure]
      refine ⟨h1, h2, h3, h', fun b' e => ?_⟩
      obtain rfl := Option.some.inj e
      exact ⟨c.old, c.low, c.high, fun e he => (List.mem_cons.1 he).elim (fun e' => e' ▸ entry_in hq h1 rep) (c.log e), hD.le⟩
    · simp only [val_pure]
      refine ⟨h1, h2, h3, h', fun b' e => ?_⟩
      obtain rfl := Option.some.inj e
      exact start_kept hq L h1 h3 h'

/-! ### From the condition to the list -/

theorem dir_of {n : ℕ} {V B : ℤ} {D : Dir} (h : D.In n V) (hV : V ≤ B) (hn : 3 ≤ n) (hB : 2 * (n : ℤ) + 1 ≤ B) : Words.dir B D := by
  obtain ⟨lo, up, past, next⟩ := D
  obtain ⟨a, b, c, d⟩ := h
  exact ⟨BelowHalf.Words.map_of a hV hn hB, BelowHalf.Words.map_of b hV hn hB, BelowHalf.Words.map_of c hV hn hB, BelowHalf.Words.map_of d hV hn hB⟩

theorem thin_mono {N N' : ℤ} (h : N ≤ N') : ∀ T : Tree, T.Thin N → T.Thin N'
  | .one _ _, _ => trivial
  | .two _ _ _ p q, ⟨a, b, c⟩ => ⟨a.trans h, thin_mono h p b, thin_mono h q c⟩

/-- **Every stored number is at most `2 Y + 3`**, beside those of the legs. -/
theorem Kept.words (hq : BoxIn Y q) (h : Kept Y q f st) (hf : ∀ s, f s → g s) {B : ℤ} (hB : 2 * Y + 3 ≤ B) : words B g st := by
  have n := hq.num; have n2 := hq.two; have D := hq.period
  obtain ⟨ys, mid, now, big⟩ := st
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  refine ⟨⟨by omega, fun y hy => (h2 y hy).trans (by omega)⟩, by rw [abs_le]; omega, hf _ h4, fun b e => ?_⟩
  obtain ⟨old, low, high, log, num⟩ := b
  obtain ⟨c1, c2, c3, c4, c5⟩ := h5 _ e
  dsimp only at c1 c2 c3 c4 c5
  have tree : ∀ T : Tree, T.In (Y + 2) ∧ T.Thin (2 * Y + 3) → treeWords B T := fun T h => ⟨BelowHalf.Words.tree_of (by omega) T h.1, thin_mono hB T h.2⟩
  exact ⟨hf _ c1, fun T e => tree T (c2 T e), fun T e => tree T (c3 T e), fun e he => ⟨dir_of (c4 e he).1 (by omega) (by omega) (by push_cast; omega), dir_of (c4 e he).2 (by omega) (by omega) (by push_cast; omega)⟩, by omega⟩

end RangeLIS.PaperText.Below.Pick
