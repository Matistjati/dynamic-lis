import RangeLIS.Curve.USCell
import RangeLIS.Curve.KSizeFindFlat

/-!
# The size of the stored numbers, searches 5: the births and the versions of a layer (`Birth`, `Cell`)

**Paper:** `sec:formal`, "The size of the numbers".

| here | says |
|---|---|
| `Plain`, `low_of` | the initial functions of a birth: the least values that a store may keep are at most `6 Z` |
| `birthN`, `cellN` | the visible numbers: axes, terminals; the log: its number of versions, dates, references, versions |
| `CellIn` | all of them are small; every version has `O ≤ G` |
| `cellBirth_in`, `cellRefit_in`, `cellFeed_in` | the three programs |

**Not covered**: `Birth.pick`, `Birth.base` (functions).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.BelowHalf (Dual.sign Dual.Base Dual.Roots Dual.Is Dual.start)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Cold Vec Table tableGood)
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Ind (unitsOf)
open RangeLIS.Curve.Quest

variable {T H V C₀ O O' G Z : ℤ} {n κ N a b t m : ℕ}

/-! ### A birth -/

/-- The stores of weights, maxima and witnesses never ask for a least value: their readers say `0`. -/
def Plain (K : Birth) : Prop := ∀ i l h, ((K.base i).b.least l h).val = 0 ∧ ((K.base i).G.least l h).val = 0 ∧ ((K.base i).u.least l h).val = 0

/-- The visible numbers of a birth. -/
def birthN (K : Birth) : List ℤ := [K.X.i₀, K.X.i₁, K.X.x₀, K.X.x₁, K.X.p₀, K.X.p₁, (K.X.d : ℤ), K.z₀, K.z₁]

/-- **The initial functions**, from the matrices at the birth. -/
theorem low_of {K : Birth} {W : Origin} (hK : K.Good W n κ) (hP : Plain K) (hZ : 0 ≤ Z) (mf : MatIn K.X.left Z W.f) (mA : MatIn K.X.right Z W.A) (mC : MatIn K.right Z W.C) {i : ℤ} (i1 : K.X.i₀ ≤ i) (i2 : i ≤ K.X.i₁) : BaseLow (K.base i) (6 * Z) := by
  have g := hK.base i i1 i2
  obtain ⟨b1, b2, b3, b4⟩ := hK.axes i
  have zero : ∀ {x : ℤ}, x = 0 → |x| ≤ 6 * Z := fun h => by rw [h, abs_zero]; omega
  refine ⟨fun l h _ _ _ => zero (hP i l h).1, fun l h _ _ _ => zero (hP i l h).2.1, fun l h _ _ _ => zero (hP i l h).2.2, fun l h h1 h2 h3 => ?_⟩
  obtain ⟨⟨p, p1, p2, p3⟩, -⟩ := g.coldZ.2 l h h1 h2 h3
  rw [b1] at h1; rw [b2] at h3
  have hp : K.right.Row p := row_full.2 ⟨by omega, by omega⟩
  have s := g.sit p hp
  have f := feas_full.1 s.1
  have q1 : |W.b i p| ≤ Z + Z := top_abs (hK.first i i1 i2) (fun x c d => mf i x (feas_full.2 ⟨⟨i1, i2⟩, c, d⟩)) (fun x q k => mA x q k) f.1.1 f.1.2
  have q2 : |W.G i (W.u i p)| ≤ (Z + Z) + Z := top_abs (r₀ := K.X.p₀) (r₁ := K.X.p₁) g.top (fun q c d => top_abs (hK.first i i1 i2) (fun x c d => mf i x (feas_full.2 ⟨⟨i1, i2⟩, c, d⟩)) (fun x q k => mA x q k) c d) (fun x q k => mC x q k) f.2.1 f.2.2
  have q3 := mC p _ s.1
  have e := g.gap p _ s
  rw [← p3, e]
  simp only [abs_le] at *; omega

/-! ### The log of a layer -/

def cellN (c : Quest.Cell) : List ℤ := birthN c.K ++ (c.L.size : ℤ) :: tabN (fun x : ℕ × ℕ × LayerSolver => (x.1 : ℤ) :: (x.2.1 : ℤ) :: layerN x.2.2) c.L.tab

/-- **A layer**: `t` bounds the keys and the references, `m` the number of versions, `G` the sums of tags. -/
structure CellIn (T H V C₀ G : ℤ) (t m : ℕ) (c : Quest.Cell) : Prop where
  birth : BirthIn H V C₀ c.K
  log : LogIn' T t m (fun x : ℕ × LayerSolver => x.1 ≤ t ∧ LayerIn T H V C₀ G x.2) c.L

theorem CellIn.mono {c : Quest.Cell} {G' : ℤ} {t' m' : ℕ} (h : CellIn T H V C₀ G t m c) (hG : G ≤ G') (ht : t ≤ t') (hm : m ≤ m') : CellIn T H V C₀ G' t' m' c :=
  ⟨h.birth, h.log.1.trans hm, h.log.2.imp fun _ k => ⟨k.1.trans ht, k.2.1.trans ht, k.2.2.mono hG⟩⟩

/-- **All visible numbers of a layer.** -/
theorem CellIn.sized {c : Quest.Cell} (h : CellIn T H V C₀ G t m c) (hX : c.K.X.Good n) (hs : |c.K.X.x₀| ≤ H ∧ |c.K.X.x₁| ≤ H) (hT : 0 ≤ T) (hC : 0 ≤ C₀) (hG : 0 ≤ G) (hm : m ≤ t) : Sized (T + 2 * H + V + C₀ + 2 * G + 3 + t + n) (cellN c) := by
  obtain ⟨H0, V0⟩ := h.birth.slab.pos
  have le : ∀ {x : ℤ}, |x| ≤ H → |x| ≤ T + 2 * H + V + C₀ + 2 * G + 3 + t + n := fun q => q.trans (by omega)
  refine sized_append.2 ⟨?_, sized_cons.2 ⟨by have : c.L.size ≤ m := h.log.1; rw [abs_of_nonneg (by positivity)]; omega, ?_⟩⟩
  · have d := hX.depth
    have l := lg_small n
    simp only [birthN, sized_cons]
    refine ⟨le h.birth.slab.names.1, le h.birth.slab.names.2, le hs.1, le hs.2, le h.birth.piv.1, le h.birth.piv.2, ?_, le h.birth.ends.2.1, le h.birth.ends.2.2, sized_nil⟩
    rw [abs_of_nonneg (by positivity)]; omega
  · refine h.log.2.sized (by omega) fun x k => sized_cons.2 ⟨?_, sized_cons.2 ⟨?_, (k.2.2.sized hT H0 V0 hC hG).mono (by omega)⟩⟩
    · rw [abs_of_nonneg (by positivity)]; have := k.1; omega
    · rw [abs_of_nonneg (by positivity)]; have := k.2.1; omega

variable {c : Quest.Cell} {X : Slab} {z₀ z₁ : ℤ} {Φ A C : ℕ → Mat} {R : ℕ → ℕ}

/-- **The birth.** -/
theorem cellBirth_in {B : Steps Birth} {W : Origin} (hK : B.val.Good W n κ) (hB : BirthIn H V C₀ B.val) (hT : 2 * H + 3 ≤ T) (hG : 0 ≤ G) (hN : (N : ℤ) + 3 ≤ T) (k v : ℕ) (hk : k ≤ t) (hv : v ≤ t) : CellIn T H V C₀ G t m (cellBirthT N k v B).val := by
  refine ⟨hB, ?_⟩
  simp only [cellBirthT, val_bind, val_pure]
  refine ⟨Nat.zero_le _, TabIn.put (tab_start (by simp; omega) ?_ (by omega) (by omega)) _ ⟨hk, hv, (birth_in hK hB hT).mono hG⟩⟩
  rw [abs_of_nonneg (by positivity)]; omega

/-- **An adoption**, with the hypotheses of `Cell.Is.refit`. -/
theorem cellRefit_in (h : c.Is X z₀ z₁ Φ A C R a b N n κ) {s e w : ℕ}
    {rf ra ra' rc : Entry} {VA VC : List Shift} (h1 : rf.Reads X.left (Φ b) κ) (h2 : ra.Reads X.right (A (R b)) κ) (h4 : rc.Reads (full X.p₀ X.p₁ z₀ z₁) (C (R b)) κ)
    (h5 : ∀ v ∈ VA ++ VC, v.2.1 ≤ v.2.2.1) (h5' : ∀ v ∈ VA, X.p₀ ≤ v.1 ∧ v.1 ≤ X.p₁) (h6 : ∀ x p, X.right.Feas x p → A (R s) x p = A (R b) x p + nameLine VA p x) (h7 : ∀ p j, (full X.p₀ X.p₁ z₀ z₁).Feas p j → C (R s) p j = C (R b) p j + nameLine VC p j)
    (h8 : Path X.right e (A (R b)) (A (R s))) (h9 : Path (full X.p₀ X.p₁ z₀ z₁) e (C (R b)) (C (R s))) (h10 : 1 ≤ e) (h11 : VA.length + VC.length ≤ w * (c.K.marks * e))
    (hZ : 1 ≤ Z) (mf : MatIn X.left Z (Φ b)) (mA : MatIn X.right Z (A (R b)) ∧ MatIn X.right Z (A (R s))) (mC : MatIn (full X.p₀ X.p₁ z₀ z₁) Z (C (R b)) ∧ MatIn (full X.p₀ X.p₁ z₀ z₁) Z (C (R s)))
    (hc : CellIn T H V C₀ O t m c) (hO : O + 50 * Z * (4 * e + 1) ≤ O') (hs : s ≤ t) (hR : R s ≤ t) : CellIn T H V C₀ O' t (m + 1) (c.refitT s (R s) rf ra ra' rc VA VC).val.1 := by
  obtain ⟨W, g, l⟩ := h.good
  obtain ⟨e1, e2, e3⟩ := h.axes
  have er : c.K.right = full X.p₀ X.p₁ z₀ z₁ := by unfold Birth.right; rw [e1, e2, e3]
  obtain ⟨⟨v, y⟩, t1, ⟨t2, t3⟩, -⟩ := l.top
  have O0 : O ≤ O' := by have : 0 ≤ 50 * Z * (4 * e + 1) := by positivity
                         omega
  have ev : (c.refitT s (R s) rf ra ra' rc VA VC).val.1 = ⟨c.K, (c.L.push s (R s, (RangeLIS.Curve.refitT c.K y rf ra ra' rc VA VC).val.1)).val⟩ := by simp only [Cell.refitT, val_bind, t1, val_pure]
  rw [ev]
  refine ⟨hc.birth, (LogIn'.push (m := m) (hc.mono O0 le_rfl le_rfl).log hs ⟨hR, ?_⟩)⟩
  exact refit_in (f := Φ b) (A := A (R b)) (C := C (R b)) (A' := A (R s)) (C' := C (R s)) (c := e) (w := w) g t3 (by rw [e1]; exact h1) (by rw [e1]; exact h2) (by rw [er]; exact h4) h5 (by rw [e1]; exact h5') (by rw [e1]; exact h6) (by rw [er]; exact h7) (by rw [e1]; exact h8) (by rw [er]; exact h9) h10 h11
    hZ (by rw [e1]; exact mf) (by rw [e1]; exact mA.1) (by rw [e1]; exact mA.2) (by rw [er]; exact mC.1) (by rw [er]; exact mC.2) hc.birth (top_in hc.log t1).2 hO

/-- The list of one name in `unitsByT` is not longer than all units. -/
theorem units_few {L : List (ℤ × List (Bool × ℤ × ℤ))} {u : ℤ × List (Bool × ℤ × ℤ)} (h : u ∈ L) : u.2.length + 1 ≤ (L.map fun u => u.2.length + 1).sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨u, h, rfl⟩)

/-- **A new family**, with the hypotheses of `Cell.Is.feed`. -/
theorem cellFeed_in (h : c.Is X z₀ z₁ Φ A C R a b N n κ) {s : ℕ} {rf rf' ra rc : Entry} {V' : List Shift} (h1 : rf.Reads X.left (Φ b) κ) (h2 : ra.Reads X.right (A (R b)) κ) (h4 : rc.Reads (full X.p₀ X.p₁ z₀ z₁) (C (R b)) κ)
    (hV : ∀ v ∈ V', X.i₀ ≤ v.1 ∧ v.1 ≤ X.i₁) (hf : ∀ i x, X.left.Feas i x → Φ s i x = Φ b i x + nameLine V' i x)
    (hZ : 1 ≤ Z) (mf : MatIn X.left Z (Φ b) ∧ MatIn X.left Z (Φ s)) (mA : MatIn X.right Z (A (R b))) (mC : MatIn (full X.p₀ X.p₁ z₀ z₁) Z (C (R b)))
    (hc : CellIn T H V C₀ O t m c) (hO : O + 50 * Z * (3 * unitsOf V' + 1) ≤ O') (hs : s ≤ t) : CellIn T H V C₀ O' t (m + 1) (c.feedT s rf rf' ra rc V').val := by
  obtain ⟨P₂, hT⟩ := tableGood
  obtain ⟨W, g, l⟩ := h.good
  obtain ⟨e1, e2, e3⟩ := h.axes
  have er : c.K.right = full X.p₀ X.p₁ z₀ z₁ := by unfold Birth.right; rw [e1, e2, e3]
  have hX : X.Good n := e1 ▸ g.slab
  obtain ⟨⟨v, y⟩, t1, ⟨t2, t3⟩, -⟩ := l.top
  obtain ⟨-, u2, -, u4, -⟩ := unitsByT_spec hT hX.names.1 hX.names.2 V' hV
  have O0 : O ≤ O' := by have : 0 ≤ 50 * Z * (3 * unitsOf V' + 1) := by positivity
                         omega
  have old := top_in hc.log t1
  have ev : (c.feedT s rf rf' ra rc V').val = ⟨c.K, (c.L.push s (v, (reweighT c.K y rf rf' ra rc (unitsByT X.i₀ X.i₁ V').val).val)).val⟩ := by simp only [Cell.feedT, val_bind, t1, val_pure, e1]
  rw [ev]
  refine ⟨hc.birth, (LogIn'.push (m := m) (hc.mono O0 le_rfl le_rfl).log hs ⟨old.1, ?_⟩)⟩
  exact reweigh_in (f := Φ b) (f' := fun i x => Φ b i x + nameLine V' i x) (A := A (R b)) (C := C (R b)) (m := unitsOf V') g t3 (by rw [e1]; exact h1) (by rw [e1]; exact h2) (by rw [er]; exact h4)
    (fun u hu => ⟨by rw [e1]; exact (u2 u hu).1, fun x => by rw [(u2 u hu).2 x]⟩) (fun u hu => by have := units_few hu; have := u4; omega)
    hZ (by rw [e1]; exact mf.1) (by rw [e1]; exact fun i x k => by show |Φ b i x + nameLine V' i x| ≤ Z; rw [← hf i x k]; exact mf.2 i x k) (by rw [e1]; exact mA) (by rw [er]; exact mC) hc.birth old.2 hO

end RangeLIS.Curve.Size
