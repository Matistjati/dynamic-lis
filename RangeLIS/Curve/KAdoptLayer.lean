import RangeLIS.Curve.KAdoptMain
import RangeLIS.Curve.KGrab

/-!
# D4, one adoption of a layer: **the per-pivot changes** in the coordinates of the cell

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| "At the final cut retain … the per-pivot changes" | `Moving.line_two`, `Moving.line_one`: the list `V` of a leg is the change of the leg between the two adoptions, zero on the steep extension |
| "Use R1 on each leg" | `index_two`, `index_one` |
| "all older versions stay readable" | `Layer.Moved.push` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Curve.Little (Log)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D K κ P Φ nn b h v : ℕ} {T T' : ℕ → ℕ} {N N' : Num} {I : Place} {q : Plot} {L L' : Layer A}

/-- **One more version of the changes.** -/
theorem Layer.Moved.push {two : Bool} (m : L.Moved W I q T h κ two) (el : L'.lay = L.lay) {y : Ver} (eg : (L'.side two).log = ((L.side two).log.push D y).val) (hs : (L.side two).log.size + 1 ≤ W.n) (mono : StrictMono T') (hT : ∀ i ≤ (L.side two).log.size, T' i = T i) (hD : T' ((L.side two).log.size + 1) = D)
    (n1 : ∀ v ∈ y.V, (0 ≤ v.1 ∧ v.1 ≤ L.lay.last) ∧ v.2.1 ≤ v.2.2.1) (n2 : y.V.length ≤ h)
    (n3 : ∀ a b, (L.shape q.dom two).Feas a b → L.true_ W I q two D a b = L.true_ W I q two (T (L.side two).log.size) a b + if two then nameLine y.V a b else nameLine y.V b a)
    (n4 : ∃ X, y.index = some X ∧ Exact X.testT (L.shape q.dom two) (fun a b => L.true_ W I q two D a b - L.true_ W I q two (T (L.side two).log.size) a b) κ) : L'.Moved W I q T' h κ two := by
  have et : ∀ t, L'.true_ W I q two t = L.true_ W I q two t := fun t => by unfold Layer.true_; rw [el]
  have es : L'.shape q.dom two = L.shape q.dom two := by unfold Layer.shape; rw [el]
  obtain ⟨ver, lo, v0, old⟩ := m
  have lo' : (L.side two).log.Is W.n T' ver := lo.congr mono hT fun _ _ => rfl
  obtain ⟨ver', p1, p2, p3, p4, -⟩ := lo'.pushed (by omega) hD y
  refine ⟨ver', by rw [eg]; exact p1, by rw [p3 0 (Nat.zero_le _)]; exact v0, fun i hi => ?_⟩
  rw [eg, p2] at hi
  simp only [et, es, el]
  by_cases c : i = (L.side two).log.size
  · subst c
    rw [p4, hD, hT _ le_rfl]
    exact ⟨n1, n2, n3, n4⟩
  · have o := old i (by omega)
    rw [p3 (i + 1) (by omega), hT (i + 1) (by omega), hT i (by omega)]
    exact o

/-- The price of one question to an index of at most `n (2 n + 1)` intervals. -/
def idxC (n : ℕ) : ℕ := rectGood.1.unit (n + n * (2 * n + 1)) 0

theorem index_two {V : List Shift} {n : ℕ} {l c₁ c₂ : ℤ} (hl : 0 ≤ l ∧ l ≤ n) (hc : c₁ ≤ c₂ ∧ c₂ - c₁ ≤ n) (hV : ∀ v ∈ V, v.2.1 ≤ v.2.2.1) (len : V.length ≤ n * (2 * n + 1)) {M : BelowHalf.Meet.Mat} (hM : ∀ a b, (full 0 l c₁ c₂).Feas a b → M a b = nameLine V a b) :
    let x := (do let R ← Little.rectsC V; rectsT 0 l c₁ c₂ R : Steps RectIndex)
    Exact x.val.testT (full 0 l c₁ c₂) M (idxC n) ∧ x.cost ≤ (idxC n + 1) * (V.length + 1) := by
  intro x
  have lR : (Little.rectsC V).val.length = V.length := by simp only [Little.rectsC, val_mapL, List.length_map]
  have u : rectGood.1.unit (n + (Little.rectsC V).val.length) 0 ≤ idxC n := DynLIS.CubeBlock.K3.unit_mono_left rectGood.1 0 (by omega)
  obtain ⟨g1, -, g3⟩ := rectGood.2 n 0 l c₁ c₂ (Little.rectsC V).val hl.1 (by omega) hc.1 hc.2 fun r hr => by
    simp only [Little.rectsC, val_mapL, List.mem_map] at hr
    obtain ⟨w, hw, rfl⟩ := hr; exact ⟨le_rfl, hV w hw⟩
  have ev : x.val = (rectsT 0 l c₁ c₂ (Little.rectsC V).val).val := rfl
  have ec : x.cost = (V.length + 1) + (rectsT 0 l c₁ c₂ (Little.rectsC V).val).cost := by
    show (Little.rectsC V).cost + _ = _
    simp only [Little.rectsC, cost_mapL]
  refine ⟨fun Q hQ => ?_, ?_⟩
  · rw [ev]
    obtain ⟨a, c⟩ := g3 Q hQ
    refine ⟨fun w => (a w).trans (forall_congr' fun i => forall_congr' fun j => imp_congr_right fun hx => ?_), c.trans u⟩
    rw [Little.rectsC_sum, hM i j (hQ.2 i j hx)]
  · rw [ec, Nat.add_mul, Nat.one_mul]
    rw [lR] at g1 u
    have := Nat.mul_le_mul_right (V.length + 1) u
    omega

theorem index_one {V : List Shift} {n : ℕ} {l r₁ r₂ : ℤ} (hl : 0 ≤ l ∧ l ≤ n) (hc : r₁ ≤ r₂ ∧ r₂ - r₁ ≤ n) (hV : ∀ v ∈ V, v.2.1 ≤ v.2.2.1) (len : V.length ≤ n * (2 * n + 1)) {M : BelowHalf.Meet.Mat} (hM : ∀ a b, (full r₁ r₂ 0 l).Feas a b → M a b = nameLine V b a) :
    let x := (do let R ← Little.rectsA V; rectsT r₁ r₂ 0 l R : Steps RectIndex)
    Exact x.val.testT (full r₁ r₂ 0 l) M (idxC n) ∧ x.cost ≤ (idxC n + 1) * (V.length + 1) := by
  intro x
  have lR : (Little.rectsA V).val.length = V.length := by simp only [Little.rectsA, val_mapL, List.length_map]
  have u : rectGood.1.unit (n + (Little.rectsA V).val.length) 0 ≤ idxC n := DynLIS.CubeBlock.K3.unit_mono_left rectGood.1 0 (by omega)
  obtain ⟨g1, -, g3⟩ := rectGood.2 n r₁ r₂ 0 l (Little.rectsA V).val hc.1 hc.2 hl.1 (by omega) fun r hr => by
    simp only [Little.rectsA, val_mapL, List.mem_map] at hr
    obtain ⟨w, hw, rfl⟩ := hr; exact ⟨hV w hw, le_rfl⟩
  have ev : x.val = (rectsT r₁ r₂ 0 l (Little.rectsA V).val).val := rfl
  have ec : x.cost = (V.length + 1) + (rectsT r₁ r₂ 0 l (Little.rectsA V).val).cost := by
    show (Little.rectsA V).cost + _ = _
    simp only [Little.rectsA, cost_mapL]
  refine ⟨fun Q hQ => ?_, ?_⟩
  · rw [ev]
    obtain ⟨a, c⟩ := g3 Q hQ
    refine ⟨fun w => (a w).trans (forall_congr' fun i => forall_congr' fun j => imp_congr_right fun hx => ?_), c.trans u⟩
    rw [Little.rectsA_sum, hM i j (hQ.2 i j hx)]
  · rw [ec, Nat.add_mul, Nat.one_mul]
    rw [lR] at g1 u
    have := Nat.mul_le_mul_right (V.length + 1) u
    omega

section
variable (hS : Site W I N q v) (hW : W.Ok B) (g : L.Good Z W p k κ₀ B κ I q T D)
include hS hW g

/-- **The changes of the second leg**, from what `Moving.adopt` says of `V`. -/
theorem line_two {V : List Shift} {t u : ℕ} (hV : ∀ i, L.two.n₀ ≤ i → i ≤ L.two.n₁ → ∀ c, L.two.c₀ ≤ c → c ≤ L.two.c₁ → c ≤ L.two.J.e → nameLine V i c = if (L.two.at_ i).2 ≤ c then L.two.kept W t L.two.J.b i c - L.two.kept W u L.two.J.b i c else 0) :
    ∀ a b, (L.shape q.dom true).Feas a b → L.true_ W I q true t a b = L.true_ W I q true u a b + nameLine V a b := fun a b f => by
  have f : (0 ≤ a ∧ a < L.lay.last + 1) ∧ q.dom.c₁ ≤ b ∧ b < q.dom.c₂ + 1 := f
  obtain ⟨l1, ⟨l2, l3⟩, ⟨l5, l6⟩, l4⟩ := g.linked.two
  have a1 : a ≤ L.lay.last := by omega
  have je : L.two.J.e = q.dom.c₂ := by rw [l1]; rfl
  rw [g.true_two hS hW f.1.1 a1 (by omega), g.true_two hS hW f.1.1 a1 (by omega), hV a (by omega) (by omega) b (by omega) (by omega) (by omega), l4 a f.1.1 a1]
  split_ifs <;> ring

/-- **The changes of the first leg**, in the turned grid. -/
theorem line_one {V : List Shift} {t u : ℕ} (hV : ∀ i, L.one.n₀ ≤ i → i ≤ L.one.n₁ → ∀ c, L.one.c₀ ≤ c → c ≤ L.one.c₁ → c ≤ L.one.J.e → nameLine V (-i) (q.fx.sd.n - c) = if (L.one.at_ i).2 ≤ c then L.one.kept W t L.one.J.b i c - L.one.kept W u L.one.J.b i c else 0) :
    ∀ a b, (L.shape q.dom false).Feas a b → L.true_ W I q false t a b = L.true_ W I q false u a b + nameLine V b a := fun a b f => by
  have f : (q.dom.r₁ ≤ a ∧ a < q.dom.r₂ + 1) ∧ 0 ≤ b ∧ b < L.lay.last + 1 := f
  obtain ⟨l1, ⟨l2, l3⟩, ⟨l5, l6⟩, l4⟩ := g.linked.one
  have en : (q.fx.sd.n : ℤ) = W.n := by rw [hS.fix]; rfl
  have b1 : b ≤ L.lay.last := by omega
  have je : L.one.J.e = q.fx.sd.n - q.dom.r₁ := by rw [l1]; rfl
  have e : (L.one.at_ (-b)).2 = W.n - (L.lay.pt b).2 := by rw [l4 b f.2.1 b1, hS.fix]; rfl
  have w := hV (-b) (by omega) (by omega) (W.n - a) (by omega) (by omega) (by omega)
  rw [e, neg_neg, en, sub_sub_cancel] at w
  rw [g.true_one hS hW f.2.1 b1 f.1.1, g.true_one hS hW f.2.1 b1 f.1.1, w]
  by_cases c : a ≤ (L.lay.pt b).2
  · rw [if_pos c, if_pos c, if_pos (by omega)]; ring
  · rw [if_neg c, if_neg c, if_neg (by omega)]; ring

end

end RangeLIS.Curve.Ind.Tall
