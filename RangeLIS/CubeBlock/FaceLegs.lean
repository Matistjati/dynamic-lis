module

public import RangeLIS.CubeBlock.FaceBase

/-!
# The legs of one layer: `LegsGoodS`

Lemmas for `faceLegs` in `FaceLegsMain.lean`: the invariant, one side at a build, a reading and an event, and the readings of the interface.

The state is right (`legInv`) if both sides are right for the upper and the lower list of the window's points; each side has its own age, at most that
of the state, since an event changes one side only. The bound for the height at the build is `H = 800 T 2^k`, so `1 + H / T ≤ 800 (1 + 2^k)`.
* *Readings*: `front_eq`, `after_eq`. The threshold `i = p.2` is not a column of the lower side, and has score 0.
* *Events*: the other side keeps its list, so its half of the report is empty. Spans become intervals of values by `jump_spec`, `band_spec`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter
open DirectLIS (Grid)

namespace K9

open RangeLIS Steps K3

variable {σ : Type}

abbrev SideInv (σ : Type) := ℕ → ℕ → ℕ → ℤ → ℤ → (ℤ → ℤ) → List Point → σ → Grid → ℕ → Prop

def height (T k : ℕ) : ℕ := 800 * (T * 2 ^ k)

/-- One side is right for the list `Z`. -/
def Right (inv : SideInv σ) (T n k : ℕ) (F : Frame) (V : ℤ → ℤ) (src : List Point) (s : σ) (Z : Grid) (age : ℕ) : Prop :=
  ∃ a ≤ age, inv (size n) T (height T k) F.X F.Y V src s Z a

/-- The invariant of the legs of a layer. -/
def legInv (inv : SideInv σ) (T n : ℕ) (l r : ℤ) (s : Face σ) (w : Win) (X : Grid) (ps : List Point) (age : ℕ) : Prop :=
  let F := frame n l r; let src := ps.map F.pivot
  Base n l r w ps ∧ Pts n l r (w.pts X l r) ∧ s.piv = ps.toArray ∧
    Right inv T n w.k F (cutV F src) src s.up (upper F ps (w.pts X l r)) age ∧
    Right inv T n w.k F (cutT F src) (backs F ps) s.dn (lower F ps (w.pts X l r)) age

section

variable {O : SideOps σ} {inv : SideInv σ} {R : Price} {T n k : ℕ} {l r : ℤ} {w : Win} {ps : List Point} {X : Grid} {V : ℤ → ℤ} {src : List Point}

theorem ratio (hT : 1 ≤ T) : 1 + height T k / T = 1 + 800 * 2 ^ k := by
  rw [height, show 800 * (T * 2 ^ k) = 800 * 2 ^ k * T by ring, Nat.mul_div_cancel _ hT]

/-- `SideGood` for a side whose cut and sources are ready. -/
theorem side_build (h : SideGood O inv R) (hT : 1 ≤ T) (b : Wide n l r) (rd : Ready n (frame n l r) V src) {v : ℤ → Run ℤ} {Z : Grid} {κ : ℕ}
    (hv : Reads V v κ) (hZ : InGrid (frame n l r).X (frame n l r).Y Z) (past : ∀ z ∈ Z, Past V z ∧ ∀ p ∈ src, z.1 ≠ p.1 ∧ z.2 ≠ p.2)
    (low : lis (Z.map Prod.snd) ≤ height T k) : let out := O.build (size n) T (frame n l r).X (frame n l r).Y v src Z
    Right inv T n k (frame n l r) V src out.val Z 0 ∧ out.cost ≤ R.unit (size n) 0 * (Z.length + (src.length + 1) * (1 + 800 * 2 ^ k)) := by
  have := (h (size n) T (height T k) _ _ V src hT b.zeroX b.zeroY b.fits rd.1 rd.2.1 rd.2.2.1 rd.2.2.2).1 v Z κ hv hZ past low
  rw [ratio hT] at this
  exact ⟨⟨0, le_rfl, this.1⟩, this.2⟩

theorem side_read (h : SideGood O inv R) (hT : 1 ≤ T) (b : Wide n l r) (rd : Ready n (frame n l r) V src) {s : σ} {Z : Grid} {age : ℕ}
    (hs : Right inv T n k (frame n l r) V src s Z age) {i : ℕ} {p : Point} {j : ℤ} (hp : src[i]? = some p) (h1 : p.2 ≤ j)
    (h2 : j ≤ (frame n l r).Y) : (O.read s i j).val = score Z p ((frame n l r).X, j) ∧ (O.read s i j).cost ≤ R.unit (size n) 0 := by
  obtain ⟨a, _, hs⟩ := hs
  exact ((h (size n) T (height T k) _ _ V src hT b.zeroX b.zeroY b.fits rd.1 rd.2.1 rd.2.2.1 rd.2.2.2).2 s Z a hs).1 i p j hp h1 h2

/-- An event on one side: the state after it, and the spans. -/
theorem side_event (h : SideGood O inv R) (hT : 1 ≤ T) (b : Wide n l r)
    (rd : Ready n (frame n l r) V src) {s : σ} {lo hi : Grid} {age : ℕ} {z : Point}
    {add : Bool} (hs : Right inv T n k (frame n l r) V src s (if add then lo else hi) age) (ha : age < T) (t : Turn lo hi z)
    (hZ : InGrid (frame n l r).X (frame n l r).Y hi) (past : Past V z) : let out := O.toggle s z
    Right inv T n k (frame n l r) V src out.val.1 (if add then hi else lo) (age + 1) ∧ out.val.2.length = src.length ∧
      (∀ (i : ℕ) p (o : Span), src[i]? = some p → out.val.2[i]? = some o → ∀ j, p.2 ≤ j → j ≤ (frame n l r).Y →
        score hi p ((frame n l r).X, j) = score lo p ((frame n l r).X, j) + if In' o j then 1 else 0) ∧
      out.cost ≤ R.unit (size n) 0 * (T + (src.length + 1) * (1 + 800 * 2 ^ k)) := by
  obtain ⟨a, aa, hs⟩ := hs
  obtain ⟨f1, f2, f3⟩ := t.flip add
  have := ((h (size n) T (height T k) _ _ V src hT b.zeroX b.zeroY b.fits rd.1 rd.2.1 rd.2.2.1 rd.2.2.2).2 s _ a hs).2 (if add then hi else lo) z
    (by omega) f1 (by rw [f2]; exact hZ) past
  rw [f2, f3, ratio hT] at this
  exact ⟨⟨a + 1, by omega, this.1⟩, this.2.1, this.2.2.1, this.2.2.2⟩

/-! ### Readings -/

theorem backs_get (F : Frame) {t : ℕ} {p : Point} (h : ps[t]? = some p) : (backs F ps)[ps.length - 1 - t]? = some (F.back (F.pivot p)) := by
  have lt := (List.getElem?_eq_some_iff.1 h).1
  unfold backs
  rw [List.getElem?_reverse (by rw [List.length_map]; omega), List.length_map,
    show ps.length - 1 - (ps.length - 1 - t) = t by omega, List.getElem?_map, h]
  rfl

theorem back_key (b : Base n l r w ps) {p : Point} (hp : p ∈ ps) {i : ℤ} (hi : i < p.2) : let F := frame n l r
    (F.back (F.pivot p)).2 ≤ F.Y - F.key (F.clamp i) ∧ F.Y - F.key (F.clamp i) ≤ F.Y := by
  intro F
  obtain ⟨_, h2, _⟩ := b.piv p hp
  have h := (b.held p hp).pivot_value (F.clamp i)
  have h3 := key_nonneg (F := F) b.M (i := F.clamp i) (by unfold Frame.clamp; simp only [F, frame]; omega)
  have lt : F.clamp i < p.2 := by unfold Fit at h2; simp only [F, frame, Frame.clamp]; omega
  have h4 : ¬ (F.pivot p).2 < F.key (F.clamp i) := fun c => by have := h.1 c; omega
  simp only [Frame.back]; omega

theorem pivot_key (b : Base n l r w ps) {p : Point} (hp : p ∈ ps) {j : ℤ} (hj : p.2 ≤ j) : let F := frame n l r
    (F.pivot p).2 ≤ F.key (F.clamp j) ∧ F.key (F.clamp j) ≤ F.Y := by
  intro F
  obtain ⟨_, h2, _⟩ := b.piv p hp
  have h := (b.held p hp).pivot_value (F.clamp j)
  have le : p.2 ≤ F.clamp j := by unfold Fit at h2; simp only [F, frame, Frame.clamp]; omega
  exact ⟨(h.2 le).le, key_le_top b.M (min_le_right _ _)⟩

theorem leg_reads (h : SideGood O inv R) (hT : 1 ≤ T) {P : Price} (hP : R.unit (size n) 0 + 1 ≤ P.unit n 0) {s : Face σ} {age : ℕ}
    (hs : legInv inv T n l r s w X ps age) : LegReads (legOps O T n l r) P n l r s w X ps := by
  obtain ⟨b, pts, piv, up, dn⟩ := hs
  intro t p ht
  have hp := List.mem_of_getElem? ht
  constructor
  · intro i hi hc
    simp only [legOps, legFrontS, val_bind, cost_bind, val_ite, cost_ite, cost_tick, piv, getD_of ht, val_pure, cost_pure, List.size_toArray]
    split_ifs with e
    · obtain rfl : i = p.2 := le_antisymm hi e
      exact ⟨(score_self _ _).symm, by omega⟩
    · have k := back_key b hp (not_le.1 e)
      have := side_read h hT b.toWide (down_ready b) dn (backs_get _ ht) k.1 k.2
      rw [front_eq b pts hp hi hc]
      exact ⟨this.1, by omega⟩
  · intro j hj hc
    have k := pivot_key b hp hj
    have := side_read h hT b.toWide (up_ready b) up (i := t) (by rw [List.getElem?_map, ht]; rfl) k.1 k.2
    simp only [legOps, legBackS, val_bind, cost_bind, cost_tick]
    rw [after_eq b pts hp hc]
    exact ⟨this.1, by omega⟩

/-! ### Build -/

theorem upper_facts (b : Base n l r w ps) (pts : Pts n l r X) (hp : ∀ p ∈ ps, p ∈ X) : let F := frame n l r
    ∀ z ∈ upper F ps X, Past (cutV F (ps.map F.pivot)) z ∧ ∀ q ∈ ps.map F.pivot, z.1 ≠ q.1 ∧ z.2 ≠ q.2 := by
  intro F y hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  obtain ⟨hz, high⟩ := List.mem_filter.1 hz
  rw [decide_eq_true_eq] at high
  refine ⟨(past_point (pts.held z hz) b.held).2 high, fun q hq => ?_⟩
  obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hq
  refine ⟨fun e => ?_, (pts.held z hz).pivot_ne (b.held p hp')⟩
  have e1 : (F.point z).1 = 2 * (z.1 - F.l) := rfl
  have e2 : (F.pivot p).1 = 2 * (p.1 - F.l) := rfl
  have e3 : z = p := by
    rcases pairwise_total pts.sorted hz (hp p hp') with h | h | h
    · exact h
    · omega
    · omega
  subst e3
  obtain ⟨q, hq, h1, h2⟩ := high
  rcases pairwise_total b.stairs hq hp' with rfl | h | h <;> omega

theorem lower_facts (b : Base n l r w ps) (pts : Pts n l r X) : let F := frame n l r
    ∀ z ∈ lower F ps X, Past (cutT F (ps.map F.pivot)) z ∧ ∀ q ∈ backs F ps, z.1 ≠ q.1 ∧ z.2 ≠ q.2 := by
  intro F y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  obtain ⟨hz, high⟩ := List.mem_filter.1 hz
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at high
  refine ⟨past_turn.2 (mt (past_point (pts.held z hz) b.held).1 high), fun q hq => ?_⟩
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hq)
  simp only [Frame.turn, Frame.back, Frame.point, Frame.pivot, Frame.X, Frame.Y, codePoint, codePivot, slot, mul_assoc]
  constructor <;> omega

theorem lis_turned (F : Frame) {Z : Grid} (h : InGrid F.X F.Y Z) : lis ((turned F Z).map Prod.snd) = lis (Z.map Prod.snd) := by
  have all : ∀ {Z : Grid}, InGrid F.X F.Y Z → score Z (0, 0) (F.X, F.Y) = lis (Z.map Prod.snd) := fun {Z} h => by
    unfold score
    rw [List.filter_eq_self.2 fun z hz => by have := h.box z hz; simp only [WaveLIS.interior, decide_eq_true_eq]; omega]
  have e := score_turn (F := F) h.sorted (0, 0) (F.X, F.Y)
  have e1 : F.back (F.X, F.Y) = (0, 0) := by simp [Frame.back]
  have e2 : F.back (0, 0) = (F.X, F.Y) := by simp [Frame.back]
  rw [e1, e2, all h, all (turned_grid h)] at e
  exact_mod_cast e

end

end K9

end DynLIS.CubeBlock
