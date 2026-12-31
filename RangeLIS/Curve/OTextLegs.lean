import RangeLIS.Curve.OTextScreen
import RangeLIS.Curve.OTextSources

/-!
# The text word for word, §15.2: the screens of the second legs; **`cor_row_long_b`** (cor:row-long), **`lem_row_screen_b`** (lem:row-screen)

**Paper:** `cor:row-long`, `lem:row-screen`.

The setting is that of `lem_sources`: the slab `(w, cut g]` with `q = g + 1` groups, and the tree `N` that `layerT` makes.

| the text | here |
|---|---|
| "two dates of one period with `k'` events between them" | `W.es`: the events from `τ₀` to the first date; `es`: from the first to the second date; `k' = log.val.length`: those in the slab |
| the desks from `τ₀` to each of the two dates | `T s`, `N.Served (W.at_ es s)`, with the price `PG` |
| lem:dates for the touched groups | `raw r`: `W.own es r` events, the price `PR r` |
| the change of the second legs | `scores (W.at_ es true).now … - scores (W.at_ es false).now …` at the end `cut g` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Low (scores)
open RangeLIS.Curve.Pass

variable {ν : Type}

/-- **The two dates of the legs**: the points up to both dates, the tools at both dates, the values at `τ₀` read directly, the list of the slots of the events between the dates, and lem:dates for the touched groups. -/
structure TwoDates [Inhabited ν] {m : ℕ} (W : Field) (es : List Ev) (N : Nest m) (w y lo hi : ℤ) (T : Bool → Tools ν) (Note : Bool → Role → ℤ → ℤ → ν → Prop) (PG PR : Role → ℕ) (old : ℤ → ℤ → Steps ℤ) (log : Steps (List ℤ))
    (raw : Role → List (Case ν) → Steps (List Bool)) (F κ φ X n b h f : ℕ) : Prop where
  one : 1 ≤ X
  field : (W.later es).Good lo hi
  tools : ∀ s, (T s).Good W lo hi κ
  desks : ∀ s, N.Served (W.at_ es s) (Note s) κ φ (T s).desk PG
  sites : W.e - W.d < 2 ^ b ∧ b ≤ lg n + 1
  pairs : (hi + W.e) - (lo + W.d) + 1 < 2 ^ h ∧ h ≤ lg n + 1
  parts : N.width < 2 ^ f ∧ F ≤ 2 ^ f ∧ f ≤ lg n + 1
  old : ∀ i j, lo ≤ i → i ≤ hi → (W.p i).2 ≤ j → j ≤ W.e → (old i j).val = scores W.P W.p y i j ∧ (old i j).cost ≤ κ
  dates : ∀ r ∈ (N.net W y lo hi).touched log.val, TestGood (fun _ => (N.net W y lo hi).slabOf (fun s => (W.at_ es s).now) r) (fun _ s => Note s r) 0 (raw r) (X * W.own es r) ((κ + 1) * X) ((κ + 1) * (X * (W.own es r + 1) + PR r))
  log : (log.val = W.slots es w y ∧ log.cost ≤ κ * (log.val.length + 1)) ∧ m * log.val.length ≤ n

/-- The arithmetic: `U = c · lg n ^ e · (κ + 1)`, `Y = levels · (φ + 1) · X`. -/
theorem legs_price {l κ φ X c e m F g D A R lv : ℕ} (l1 : 1 ≤ l) (hF : 1 ≤ F) (hX : 1 ≤ X) (hm : 1 ≤ m) (hlv : lv ≤ 6 ^ m * l ^ m) (hlv1 : 1 ≤ lv) :
    40 * (c * l ^ e * (κ + 1)) ^ 2 * (lv * (φ + 1) * X) ^ 2 * m * ((1 + g + m * F) * (D + 1)) + (c * l ^ e * (κ + 1)) ^ 2 * (lv * (φ + 1) * X * A + R) ≤
      40 * m ^ 2 * c ^ 2 * 6 ^ (2 * m) * l ^ (2 * e + 2 * m) * ((κ + 1) * (φ + 1) * X) ^ 2 * ((1 + (g + 1) + F ^ 2) * (1 + D) + F * (A + R)) := by
  have h1 : F ≤ F ^ 2 := Nat.le_self_pow (by norm_num) F
  have h2 : 1 + g + m * F ≤ m * (1 + (g + 1) + F ^ 2) := by nlinarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = lv * (φ + 1) * X := ⟨_, rfl⟩
  have Y1 : 1 ≤ Y := hY ▸ Nat.mul_pos (Nat.mul_pos hlv1 (Nat.succ_pos _)) hX
  have Y2 : Y ≤ Y ^ 2 := Nat.le_self_pow (by norm_num) Y
  have Y3 : Y ^ 2 ≤ (6 ^ m * l ^ m) ^ 2 * ((φ + 1) * X) ^ 2 := by
    rw [hY, mul_assoc, mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlv 2)
  rw [← hY]
  obtain ⟨V, hV⟩ : ∃ V, V = (c * l ^ e * (κ + 1)) ^ 2 := ⟨_, rfl⟩
  rw [← hV]
  have a1 : Y * A + R ≤ Y ^ 2 * (F * (A + R)) := by
    have x1 : Y * A ≤ Y ^ 2 * A := Nat.mul_le_mul_right _ Y2
    have x2 : R ≤ Y ^ 2 * R := Nat.le_mul_of_pos_left _ (Nat.pow_pos Y1)
    calc _ ≤ Y ^ 2 * (A + R) := by rw [mul_add]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hF)
  have m2 : 1 ≤ 40 * m ^ 2 := Nat.mul_pos (by norm_num) (Nat.pow_pos hm)
  calc _ ≤ 40 * V * Y ^ 2 * m * (m * (1 + (g + 1) + F ^ 2) * (D + 1)) + V * (40 * m ^ 2 * (Y ^ 2 * (F * (A + R)))) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)) (Nat.mul_le_mul_left _ (a1.trans (Nat.le_mul_of_pos_left _ m2)))
    _ = 40 * m ^ 2 * V * Y ^ 2 * ((1 + (g + 1) + F ^ 2) * (1 + D) + F * (A + R)) := by ring
    _ ≤ 40 * m ^ 2 * V * ((6 ^ m * l ^ m) ^ 2 * ((φ + 1) * X) ^ 2) * ((1 + (g + 1) + F ^ 2) * (1 + D) + F * (A + R)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Y3)
    _ = _ := by rw [hV, pow_add l, pow_mul' 6 2 m, pow_mul' l 2 e, pow_mul' l 2 m]; ring

/-- **cor:row-long, the legs.**  "If the values at `τ₀` are read directly, then in lem:row-screen and for ordered lists of values the time is `≲ 1 + ℓ + (1+q+F²)(1+k) + F ∑_G (P_G - 1)`."

First part: the screen between the two dates, `≲ k'` flags.  Second part: if the first date is `τ₀`, the values at the second date on any ordered list of points.  `κ₀` is the constant of lem:sources. -/
theorem cor_row_long_b (κ₀ : ℕ) : ∃ c₀ e₀ : ℕ, ∀ (ν : Type) [Inhabited ν] (W : Field) (es : List Ev) (F g : ℕ) (w : ℤ) (cut a : ℕ → ℤ) (hi : ℤ) (slot : ℤ → Steps ℤ) (T : Bool → Tools ν) (Note : Bool → Role → ℤ → ℤ → ν → Prop) (PG PR : Role → ℕ)
    (old : ℤ → ℤ → Steps ℤ) (log : Steps (List ℤ)) (raw : Role → List (Case ν) → Steps (List Bool)) (κ φ X n b h f : ℕ), 2 ≤ F → Slab W F κ₀ g w cut a hi → (∀ i, a g ≤ i → i ≤ hi → (slot i).val = (W.p i).1 ∧ (slot i).cost ≤ κ) →
    let N := (Pass.layerT slot F (κ₀ + 1) w g cut a hi).val
    TwoDates W es N w (cut g) (a g) hi T Note PG PR old log raw F κ φ X n b h f →
    let q := g + 1
    let k := (W.later es).count w (cut g)
    let k' := log.val.length
    let A := (κ + 1) * (φ + 1) * X
    let S := (N.net W (cut g) (a g) hi).shape
    let leg := fun s : Bool => scores (W.at_ es s).now W.p (cut g)
    let K := c₀ * lg n ^ e₀ * (κ + 1)
    let ρ := c₀ * lg n ^ e₀ * A ^ 2 * ((1 + q + F ^ 2) * (1 + k) + F * (N.allow PG + (((N.net W (cut g) (a g) hi).touched log.val).map PR).sum))
    let Q := Net.netScreenT (nestTools T old log raw b h f N) h (h + 1)
    k' ≤ k ∧ Q.Good S (fun i z => leg true i z - leg false i z) K (c₀ * lg n ^ e₀ * A * k') ρ ∧
      (W.es = [] → ∀ L : List (ℤ × ℤ), (∀ x ∈ L, S.Feas x.1 x.2) → OrderedPts L →
        (dateT old Q L).val = L.map (fun x => leg true x.1 x.2) ∧ (dateT old Q L).cost ≤ (κ + K + 3) * (L.length + 1) + ρ) := by
  obtain ⟨P₁, h₁⟩ := Pass.layerGood
  obtain ⟨P, hP⟩ := nestScreenGood
  refine ⟨40 * (κ₀ + 2) ^ 2 * (P.c + 1) ^ 2 * 6 ^ (2 * (κ₀ + 2)), 2 * P.e + 2 * (κ₀ + 2), fun ν _ W es F g w cut a hi slot T Note PG PR old log raw κ φ X n b h f hF hS hslot => ?_⟩
  obtain ⟨⟨t1, t2, t3⟩, ⟨t4, -⟩, -⟩ := h₁ W slot κ F κ₀ g w cut a hi hF hS.pivots.1 hS.pivots.2.1 hS.pivots.2.2 hslot hS.cuts.1 hS.cuts.2 hS.starts hS.few
  intro N hD q k k' A S leg K ρ Q
  have l1 : 1 ≤ lg n := by unfold lg; omega
  have hF' : 1 ≤ F := by omega
  obtain ⟨g1, -, g2⟩ := hP ν W es T Note PG PR old log raw κ φ X n b h f (κ₀ + 2) F N w (cut g) (a g) hi ⟨hF', by omega, hD.one⟩ hD.field t1 t2 t4 hS.pivots.2.1 hD.tools hD.desks hD.sites hD.pairs hD.parts hD.old hD.log.1 hD.log.2 hD.dates
  have hw : N.width = g := t3
  have lv1 : 1 ≤ levels n (κ₀ + 2) := Nat.pow_pos (by omega)
  have eU : P.unit n κ ≤ (P.c + 1) * lg n ^ P.e * (κ + 1) := by unfold Price.unit; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have big : (P.c + 1) * lg n ^ P.e ≤ 40 * (κ₀ + 2) ^ 2 * (P.c + 1) ^ 2 * 6 ^ (2 * (κ₀ + 2)) * lg n ^ (2 * P.e + 2 * (κ₀ + 2)) := by
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right l1 (by omega))
    have x1 : P.c + 1 ≤ (P.c + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have x2 : 1 ≤ 40 * (κ₀ + 2) ^ 2 := Nat.mul_pos (by norm_num) (Nat.pow_pos (Nat.succ_pos _))
    have x3 : 1 ≤ 6 ^ (2 * (κ₀ + 2)) := Nat.pow_pos (by norm_num)
    calc _ ≤ 1 * (P.c + 1) ^ 2 * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ x2) x3
  have good : Q.Good S (fun i z => leg true i z - leg false i z) K (40 * (κ₀ + 2) ^ 2 * (P.c + 1) ^ 2 * 6 ^ (2 * (κ₀ + 2)) * lg n ^ (2 * P.e + 2 * (κ₀ + 2)) * A * k') ρ := by
    refine Screen.Good.looser g2 (eU.trans (Nat.mul_le_mul_right _ big)) ?_ ?_
    · -- flags
      have x1 : levels n (κ₀ + 2) ≤ 6 ^ (2 * (κ₀ + 2)) * lg n ^ (2 * P.e + 2 * (κ₀ + 2)) := (levels_le n _).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_le_pow_right l1 (by omega)))
      have x2 : 5 * (κ₀ + 2) ≤ 40 * (κ₀ + 2) ^ 2 * (P.c + 1) ^ 2 := by
        calc 5 * (κ₀ + 2) ≤ 40 * (κ₀ + 2) ^ 2 * 1 := by nlinarith
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_pos (Nat.succ_pos _))
      calc 5 * (levels n (κ₀ + 2) * (φ + 1) * X) * ((κ₀ + 2) * log.val.length) = 5 * (κ₀ + 2) * levels n (κ₀ + 2) * ((φ + 1) * X * k') := by ring
        _ ≤ 40 * (κ₀ + 2) ^ 2 * (P.c + 1) ^ 2 * (6 ^ (2 * (κ₀ + 2)) * lg n ^ (2 * P.e + 2 * (κ₀ + 2))) * ((κ + 1) * ((φ + 1) * X * k')) := Nat.mul_le_mul (Nat.mul_le_mul x2 x1) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        _ = _ := by ring
    · refine le_trans ?_ (legs_price (l := lg n) (κ := κ) (φ := φ) (X := X) (c := P.c + 1) (e := P.e) (m := κ₀ + 2) (F := F) (g := g) (D := k) (A := N.allow PG) (R := (((N.net W (cut g) (a g) hi).touched log.val).map PR).sum) l1 hF' hD.one (by omega) (levels_le n _) lv1)
      rw [hw]
      have x := Nat.pow_le_pow_left eU 2
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ x)))) (Nat.mul_le_mul_right _ x)
  refine ⟨g1, good, fun h0 L hL o => ?_⟩
  refine dateGood S (fun s => leg s) old Q κ K _ ρ (fun i z hz => ?_) good L hL o
  have hz' : ((a g ≤ i ∧ i < hi + 1) ∧ (W.p i).2 ≤ z ∧ z < W.e + 1) := hz
  obtain ⟨v1, v2⟩ := hD.old i z hz'.1.1 (by omega) hz'.2.1 (by omega)
  refine ⟨v1.trans ?_, v2⟩
  have : (W.at_ es false).now = W.P := by show runEv W.P W.es = W.P; rw [h0]; rfl
  show _ = scores (W.at_ es false).now W.p (cut g) i z
  rw [this]

/-- **lem:row-screen (Screen of a row), (b).**  "The same is true for the second legs of lem:sources, in the time (eq:sources-price)": the change between the two dates has a screen with `≲ k'` flags in the time `≲ (1+q+F)ℓ + (1+q+F²)(1+k) + F ∑_G (P_G - 1)`. -/
theorem lem_row_screen_b (κ₀ : ℕ) : ∃ c₀ e₀ : ℕ, ∀ (ν : Type) [Inhabited ν] (W : Field) (es : List Ev) (F g : ℕ) (w : ℤ) (cut a : ℕ → ℤ) (hi : ℤ) (slot : ℤ → Steps ℤ) (T : Bool → Tools ν) (Note : Bool → Role → ℤ → ℤ → ν → Prop) (PG PR : Role → ℕ)
    (old : ℤ → ℤ → Steps ℤ) (log : Steps (List ℤ)) (raw : Role → List (Case ν) → Steps (List Bool)) (κ φ X n b h f : ℕ), 2 ≤ F → Slab W F κ₀ g w cut a hi → (∀ i, a g ≤ i → i ≤ hi → (slot i).val = (W.p i).1 ∧ (slot i).cost ≤ κ) →
    let N := (Pass.layerT slot F (κ₀ + 1) w g cut a hi).val
    TwoDates W es N w (cut g) (a g) hi T Note PG PR old log raw F κ φ X n b h f →
    let q := g + 1
    let k := (W.later es).count w (cut g)
    let k' := log.val.length
    let A := (κ + 1) * (φ + 1) * X
    let leg := fun s : Bool => scores (W.at_ es s).now W.p (cut g)
    ∀ L : List Box, (∀ b ∈ L, b.In (N.net W (cut g) (a g) hi).shape) → Ordered L →
    let r := (Net.netScreenT (nestTools T old log raw b h f N) h (h + 1)).test L
    List.Forall₂ (fun b o => ∀ v ∈ o, ∀ i z, b.Has i z → leg true i z - leg false i z = v) L r.val ∧ r.val.countP Option.isNone ≤ c₀ * lg n ^ e₀ * A * k' ∧
      r.cost ≤ c₀ * lg n ^ e₀ * A ^ 2 * ((1 + q + F) * L.length + (1 + q + F ^ 2) * (1 + k) + F * (N.allow PG + (((N.net W (cut g) (a g) hi).touched log.val).map PR).sum)) := by
  obtain ⟨c₀, e₀, H⟩ := cor_row_long_b κ₀
  refine ⟨2 * c₀, e₀, fun ν _ W es F g w cut a hi slot T Note PG PR old log raw κ φ X n b h f hF hS hslot => ?_⟩
  intro N hD q k k' A leg L hL o r
  obtain ⟨r1, r2, r3⟩ := (H ν W es F g w cut a hi slot T Note PG PR old log raw κ φ X n b h f hF hS hslot hD).2.1.test L hL o
  refine ⟨r1, r2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))), r3.trans ?_⟩
  have A1 : κ + 1 ≤ A ^ 2 := (Nat.le_mul_of_pos_right _ (Nat.succ_pos φ)).trans ((Nat.le_mul_of_pos_right _ hD.one).trans (Nat.le_self_pow (by norm_num) _))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = F * (N.allow PG + (((N.net W (cut g) (a g) hi).touched log.val).map PR).sum) := ⟨_, rfl⟩
  show c₀ * lg n ^ e₀ * (κ + 1) * (L.length + 1) + c₀ * lg n ^ e₀ * A ^ 2 * ((1 + q + F ^ 2) * (1 + k) + F * (N.allow PG + (((N.net W (cut g) (a g) hi).touched log.val).map PR).sum)) ≤ _
  rw [← hZ]
  have s : (L.length + 1) + ((1 + q + F ^ 2) * (1 + k) + Z) ≤ 2 * ((1 + q + F) * L.length + (1 + q + F ^ 2) * (1 + k) + Z) := by
    have : L.length ≤ (1 + q + F) * L.length := Nat.le_mul_of_pos_left _ (by omega)
    have : 1 ≤ (1 + q + F ^ 2) * (1 + k) := Nat.mul_pos (by omega) (by omega)
    omega
  calc _ ≤ c₀ * lg n ^ e₀ * A ^ 2 * (L.length + 1) + c₀ * lg n ^ e₀ * A ^ 2 * ((1 + q + F ^ 2) * (1 + k) + Z) := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ A1)) _
    _ = c₀ * lg n ^ e₀ * A ^ 2 * ((L.length + 1) + ((1 + q + F ^ 2) * (1 + k) + Z)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ s).trans (le_of_eq (by ring))

end RangeLIS.Curve.Text
