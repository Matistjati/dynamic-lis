import RangeLIS.Curve.USFlatStatements
import RangeLIS.Curve.USCell
import RangeLIS.Curve.USClipPick
import RangeLIS.Curve.TCrossGood

/-!
# The selector of a flat term: `flatPickGood`

**Paper:** `lem:regions`.

R2: "For a restricted search in the finite extensions clip to physical sites first".  The exits of the term are the marks `(b, j)`, so the matrix with its steep extension is a first leg (`beyond_leg`).

* `beyond_rising`, `beyondT_reads`: increasing differences and the reader of the extended matrix.
* `flat_fit`, `flat_names`: the clips of the term in the forms of `USClipPick.lean` and of the two selectors.
* `tree_pick`: an answer of a selector about the physical sites becomes a restricted oracle for all pairs.
* `leafPick`, `crossPick`: the two cases of `flatPickT`; **`flatPickPrf`**: the statement `FlatPickGood`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps WaveLIS
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Ord (PMat offer)
open RangeLIS.BelowHalf.Sel (Src Frame Tree Names NameReads IsAnswer Marks legA shortSrc buildShort shortSel MatReads)
open RangeLIS.BelowHalf.Store (part)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {n κ : ℕ} {X : Slab} {a b Λ ext : ℤ} {Z : List Point} {M g : Mat} {lo : ℤ → ℤ}

theorem slab_half_feas {x j : ℤ} : (Slab.half X).Feas x j ↔ ((X.x₀ ≤ x ∧ x ≤ X.x₁) ∧ X.p₀ ≤ j ∧ j ≤ X.p₁) ∧ x ≤ j := by
  unfold Slab.half One.half Shape.Feas Shape.Row
  simp only [max_le_iff]; omega

/-- The exit `j` as a mark. -/
def exitMark (b : ℤ) : ℤ → Point := fun j => (b, j)

theorem exit_marks (hab : a ≤ b) (p₀ p₁ : ℤ) : Marks a b p₀ p₁ (exitMark b) := ⟨fun _ _ _ => ⟨hab, le_rfl⟩, RangeLIS.BelowHalf.Ord.column_nw b _⟩

/-- **The matrix with its steep extension is a first leg.** -/
theorem beyond_leg (hF : FlatFacts X a b Z M n) {x j : ℤ} (h : X.right.Feas x j) : beyond ext M x j = legFirst Z a (exitMark b) ext x j := by
  have f := feas_full.1 h
  unfold beyond legFirst exitMark
  by_cases c : x ≤ j
  · rw [if_pos c, if_pos c]; exact hF.score x j (slab_half_feas.2 ⟨f, c⟩)
  · rw [if_neg c, if_neg c]

theorem beyond_rising (hF : FlatFacts X a b Z M n) (hL : 1 ≤ ext) : Rising X.right (beyond ext M) :=
  rising_congr (first_rising hF.points.1.sorted hF.points.1.keys (exit_marks hF.width X.p₀ X.p₁) hL X.x₀ X.x₁) fun _ _ k => beyond_leg hF k

theorem beyondT_reads {r : Entry} (hr : r.Reads (Slab.half X) M κ) (L : ℤ) : (beyondT L r).Reads X.right (beyond L M) κ := fun x j k => by
  unfold beyondT beyond
  by_cases c : x ≤ j
  · rw [if_pos c, if_pos c]; exact hr x j (slab_half_feas.2 ⟨feas_full.1 k, c⟩)
  · rw [if_neg c, if_neg c]; exact ⟨rfl, Nat.zero_le _⟩

/-- A smaller bound for the scores. -/
theorem Bent.less {x₀ x₁ l L N N' : ℤ} {w : ℤ → ℤ} (h : Bent x₀ x₁ l Λ L N w) (h0 : 0 ≤ N') (h1 : N' ≤ N) : Bent x₀ x₁ l Λ L N' w :=
  ⟨h.clip, h.fall, fun x y a b c => ⟨(h.grow x y a b c).1, by have := (h.grow x y a b c).2; omega⟩, by have := h.steep; omega, h0⟩

theorem flat_fit (hF : FlatFacts X a b Z M n) (hN : FlatNames X g lo Λ ext n) : ClipFit X a b Λ ext Z (exitMark b) g lo :=
  ⟨hF.points.1.sorted, exit_marks hF.width _ _, fun _ _ _ h _ => h, fun i i1 i2 => Bent.less (hN.bent i i1 i2) (by positivity) (by exact_mod_cast hF.points.2)⟩

/-- The slope of the extension is positive: there is a name. -/
theorem FlatNames.slope (hX : X.Good n) (hN : FlatNames X g lo Λ ext n) : 1 ≤ ext := (hN.bent X.i₀ le_rfl hX.names.1).L_pos

theorem flat_names (hN : FlatNames X g lo Λ ext n) : Names X.i₀ X.i₁ X.x₀ X.x₁ (clipMat X g lo) lo :=
  ⟨fun i z => ⟨fun k => ⟨(feas_full.1 k.1).1, (feas_full.1 k.1).2, k.2⟩, fun k => ⟨feas_full.2 ⟨k.1, k.2.1⟩, k.2.2⟩⟩, hN.mono,
    fun i t j k it jk o1 o2 => by
      have o1' := feas_full.1 o1.1; have o2' := feas_full.1 o2.1
      have m := hN.mono i t o1'.1.1 it o2'.1.2
      exact ⟨⟨⟨feas_full.2 ⟨o1'.1, o2'.2⟩, m.trans o2.2⟩, ⟨feas_full.2 ⟨o2'.1, o1'.2⟩, o2.2.trans jk⟩⟩, rising_full.1 hN.rising i t j k o1'.1.1 it o2'.1.2 o2'.2.1 jk o1'.2.2⟩,
    fun i z o1 o2 => ((hN.bent i (feas_full.1 o1.1).1.1 (feas_full.1 o1.1).1.2).grow z (z + 1) o1.2 (by omega) (feas_full.1 o2.1).2.2).1⟩

/-- **From a selector to a restricted oracle.**  `Mx`: the matrix of the selector; on the box it has the entries `x ≤ j` with the raw scores. -/
theorem tree_pick {S : Src} {B : Frame} {T : Tree} {low : ℤ → Steps ℤ} {Mx : PMat} {c : ℕ} (hF : FlatFacts X a b Z M n) (hN : FlatNames X g lo Λ ext n) (hl : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → (low i).val = lo i ∧ (low i).cost ≤ κ)
    (ok : ∀ x j, X.right.Feas x j → (Mx.ok x j ↔ x ≤ j)) (val : ∀ x j, X.right.Feas x j → x ≤ j → Mx.val x j = score Z (a, x) (b, j))
    (hT : ∀ i j s t, X.Asks i j s t → IsAnswer (BelowHalf.Sel.within (offer (clipMat X g lo) Mx i) s t) j (T.read S B i j s t).val ∧ (T.read S B i j s t).cost ≤ c) : (treePick S B T low).Good X g (beyond ext M) (c + κ) := by
  intro i j s t h
  have H := flat_fit hF hN
  obtain ⟨hr, hc⟩ := hT i j s t h
  have h' := h
  obtain ⟨hi, hp, h1, h2, h3⟩ := h
  have fe : ∀ x, s ≤ x → x ≤ t → X.right.Feas x j := fun x x1 x2 => feas_full.2 ⟨⟨h1.trans x1, x2.trans h3⟩, hp⟩
  have B' := H.bent i hi.1 hi.2
  have l := hl i hi.1 hi.2
  have scr : ∀ x, 0 ≤ score Z (a, x) (exitMark b j) ∧ score Z (a, x) (exitMark b j) ≤ (Z.length : ℤ) := fun x => score_small H.sorted _ _
  have okk : ∀ x, s ≤ x → x ≤ t → ((clipMat X g lo).ok i x ∧ Mx.ok x j ↔ lo i ≤ x ∧ x ≤ j) := fun x x1 x2 =>
    ⟨fun k => ⟨k.1.2, (ok x j (fe x x1 x2)).1 k.2⟩, fun k => ⟨⟨feas_full.2 ⟨hi, h1.trans x1, x2.trans h3⟩, k.1⟩, (ok x j (fe x x1 x2)).2 k.2⟩⟩
  have wc : Winners s t (fun x => g i x + beyond ext M x j) = Winners s t fun x => g i x + legFirst Z a (exitMark b) ext x j :=
    winners_congr (c := 0) fun x x1 x2 => by simp only [beyond_leg (ext := ext) hF (fe x x1 x2), add_zero]
  have ev : (treePick S B T low i j s t).val = (sitesT low i s t (T.read S B i j s t).val).val := by simp only [treePick, val_bind]
  have ec : (treePick S B T low i j s t).cost = (T.read S B i j s t).cost + (sitesT low i s t (T.read S B i j s t).val).cost := by simp only [treePick, cost_bind]
  rw [ev, ec, wc]
  generalize (T.read S B i j s t).val = r at hr
  match r, hr with
  | none, hr =>
    have no := answer_none (phys := fun x => lo i ≤ x ∧ x ≤ j) okk hr
    obtain ⟨k1, k2⟩ := site_none B' (h := (exitMark b j).2) scr h1 h2 h3 no
    have e : (sitesT low i s t none).val = (clipSite (lo i) s t, clipSite (lo i) s t) := by simp only [sitesT, val_bind, val_pure, l.1]
    have c' : (sitesT low i s t none).cost ≤ κ := by simp only [sitesT, cost_bind, cost_pure]; have := l.2; omega
    rw [e]
    have w := only_winner (φ := fun x => g i x + legFirst Z a (exitMark b) ext x j) k1 k2
    exact ⟨w.1, w.2, Nat.add_le_add hc c'⟩
  | some v, hr =>
    have w := answer_some (φ := fun x => g i x + legFirst Z a (exitMark b) ext x j) (phys := fun x => lo i ≤ x ∧ x ≤ j) okk
      (fun x x1 x2 k => by
        have q : x ≤ (exitMark b j).2 := k.2
        simp only [legFirst, if_pos q, val x j (fe x x1 x2) k.2]; rfl)
      (fun z z1 z2 z3 y y1 y2 y3 => site_some B' (h := (exitMark b j).2) scr h1 h3 z1 z2 z3 y1 y2 y3) hr
    exact ⟨w.1, w.2, Nat.add_le_add hc (Nat.zero_le _)⟩

/-- **A leaf**: "the occupied heights for row compression", one price for each point. -/
theorem leafPick {P : Price} (hP : RangeLIS.BelowHalf.Sel.ShortSel P) {f r : Entry} {low : ℤ → Steps ℤ} (hF : FlatFacts X a b Z M n) (hN : FlatNames X g lo Λ ext n) (h1 : f.Reads X.left g κ) (h2 : r.Reads (Slab.half X) M κ)
    (hl : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → (low i).val = lo i ∧ (low i).cost ≤ κ) : let B : Frame := ⟨X.i₀, X.i₁, X.x₀, X.x₁, X.p₁⟩; let T := buildShort (shortSrc f low r X.p₀) B Z
    (treePick (shortSrc f low r X.p₀) B T.val low).Good X g (beyond ext M) (P.unit n κ + κ) ∧ T.cost ≤ P.unit n κ * (Z.length + 1) := by
  intro B T
  have hX := hF.slab
  have okP : ∀ x j, X.right.Feas x j → ((part Z a b X.x₀ X.x₁ X.p₀ X.p₁).ok x j ↔ x ≤ j) := fun x j k => ⟨fun q => q.2.2, fun q => ⟨feas_full.1 k, hF.width, q⟩⟩
  obtain ⟨c, R⟩ := hP n κ Z a b X.p₀ B (clipMat X g lo) lo f low r hF.points.1.sorted hF.points.1.keys hF.width hF.points.2 ⟨hX.names.2, hX.sites.1, hX.sites.2.1, by
      show X.p₁ - max X.p₀ X.x₀ ≤ n
      have := hX.pivots.2; have := le_max_left X.p₀ X.x₀; omega⟩ (flat_names hN) ⟨fun i z k => h1 i z k.1, hl⟩ fun x j k => by
        have f : (Slab.half X).Feas x j := slab_half_feas.2 ⟨k.1, k.2.2⟩
        have := h2 x j f
        exact ⟨this.1.trans (hF.score x j f), this.2⟩
  exact ⟨tree_pick hF hN hl okP (fun _ _ _ _ => rfl) fun i j s t k => (R i j s t k.1.1 k.1.2 k.2.1.2).1, c⟩

/-- **A small crossing** (T1): the stored entries only, one price for each unit of its length. -/
theorem crossPick {P₁ P₂ : Price} (hP₁ : CrossGood P₁) (hP₂ : CrossSelGood P₂) {f r : Entry} {low : ℤ → Steps ℤ} (hF : FlatFacts X a b Z M n) (hN : FlatNames X g lo Λ ext n) (hx : X.x₁ ≤ X.p₀) (h1 : f.Reads X.left g κ) (h2 : r.Reads (Slab.half X) M κ)
    (hl : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → (low i).val = lo i ∧ (low i).cost ≤ κ) : let B : Frame := ⟨X.i₀, X.i₁, X.x₀, X.x₁, X.p₁⟩; let c := crossT r X.x₀ X.x₁ X.p₀ X.p₁
    let T := crossSelT f low r X.i₀ X.i₁ X.x₀ X.x₁ X.p₀ X.p₁ c.val.1
    (treePick (crossSrc f low r X.p₀) B T.val low).Good X g (beyond ext M) (P₂.unit n κ + κ) ∧ c.cost + T.cost ≤ (P₁.unit n κ + P₂.unit n κ) * ((M X.x₀ X.p₁).toNat + 1) := by
  intro B c T
  have hX := hF.slab
  have all : ∀ x j, X.right.Feas x j → x ≤ j ∧ (Slab.half X).Feas x j := fun x j k => by
    have f := feas_full.1 k
    have q : x ≤ j := f.1.2.trans (hx.trans f.2.1)
    exact ⟨q, slab_half_feas.2 ⟨f, q⟩⟩
  have tv : ∀ x j, X.right.Feas x j → trans Z a b x j = M x j ∧ trans Z a b x j = score Z (a, x) (b, j) := fun x j k => by
    have e : trans Z a b x j = score Z (a, x) (b, j) := if_pos (all x j k).1
    exact ⟨e.trans (hF.score x j (all x j k).2).symm, e⟩
  have corner : X.right.Feas X.x₀ X.p₁ := feas_full.2 ⟨⟨le_rfl, hX.sites.1⟩, hX.pivots.1, le_rfl⟩
  have K := transferCrossing Z a b X.x₀ X.x₁ X.p₀ X.p₁ (M X.x₀ X.p₁).toNat hF.points.1.sorted hF.points.1.keys hF.width hX.sites.1 hx hX.pivots.1 (by
    rw [← (tv _ _ corner).2, (tv _ _ corner).1]; exact Int.self_le_toNat _)
  have rd : r.Reads (full X.x₀ X.x₁ X.p₀ X.p₁) (trans Z a b) κ := fun x j k => by
    have := h2 x j (all x j k).2
    exact ⟨this.1.trans (tv x j k).1.symm, this.2⟩
  obtain ⟨-, -, -, -, c1⟩ := hP₁ n κ _ _ r _ _ _ _ K hX.sites.2.1 hX.pivots.2 rd
  obtain ⟨R, c2⟩ := hP₂ n κ _ _ r f low (clipMat X g lo) lo X.i₀ X.i₁ _ _ _ _ K hX.names.2 hX.sites.2.1 hX.pivots.2 (flat_names hN) ⟨fun i z k => h1 i z k.1, hl⟩ rd
  refine ⟨tree_pick (Mx := crossMat (trans Z a b) X.x₀ X.x₁ X.p₀ X.p₁) hF hN hl (fun x j k => ⟨fun _ => (all x j k).1, fun _ => feas_full.1 k⟩) (fun x j k _ => (tv x j k).2) fun i j s t k => (R i j s t k.1.1 k.1.2 k.2.1.2).1, ?_⟩
  rw [add_mul]
  exact Nat.add_le_add c1 c2

/-- **The selector of a flat term**, on all pairs of the box. -/
def flatPickPrf : {P // FlatPickGood P} := by
  obtain ⟨P₁, h₁⟩ := crossGood
  obtain ⟨P₂, h₂⟩ := crossSelGood
  obtain ⟨P₃, h₃⟩ := shortSel
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₁.unit n κ + P₂.unit n κ + P₃.unit n κ + κ := by cheap
  refine ⟨P, fun n κ X a b Λ ext Z M g lo f r low pts hF hN hf hr hl hpts => ?_⟩
  have hp := hP n κ
  beta_reduce at hp
  by_cases c : X.x₁ ≤ X.p₀
  · obtain ⟨g1, g2⟩ := crossPick h₁ h₂ hF hN c hf hr hl
    simp only [flatPickT, if_pos c, flatNeed, val_bind, cost_bind, val_pure, cost_pure, add_zero]
    exact ⟨g1.mono (by omega), g2.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · obtain ⟨g1, g2⟩ := leafPick h₃ hF hN hf hr hl
    obtain ⟨p1, p2⟩ := hpts c
    simp only [flatPickT, if_neg c, flatNeed, val_bind, cost_bind, val_pure, cost_pure, add_zero, p1]
    refine ⟨g1.mono (by omega), ?_⟩
    calc _ ≤ κ * (Z.length + 1) + P₃.unit n κ * (Z.length + 1) := Nat.add_le_add p2 g2
      _ = (κ + P₃.unit n κ) * (Z.length + 1) := (add_mul _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end RangeLIS.Curve.Quest
