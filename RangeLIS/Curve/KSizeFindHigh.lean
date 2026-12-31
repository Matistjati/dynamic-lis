import RangeLIS.Curve.USFlatLife
import RangeLIS.Curve.KSizeFindTale

/-!
# The size of the stored numbers, searches 8: a high cell under the three programs

**Paper:** `sec:formal`, "The size of the numbers".

`HighIn`: every layer is `LayerAt` the key `b`; `KinIn`: every birth is `BirthIn`.
`itemHigh_in`, `itemKin_in`: the birth; `moveHigh_in`: after an event; `feedHigh_in`: a new family.  The hypotheses are those of `item_high`, `item_kin`, `move_high`, `feed_high`, because a stored difference is small only where the reads are right.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.Ind (Fam Lent TermKit Desk₀ unitsOf)
open RangeLIS.Curve.Quest

variable {x : Desk₀} {φ : Fam} {W : Ind.Truth} {I : Ind.Place} {n S κ₀ K κ N D E π a b t : ℕ} {Λ : ℤ} {C : Term} {J : Tale} {ev : ℕ → ℕ} {Φ : ℕ → Mat} {T H Z G : ℤ} {cs : Array Quest.Cell}

def HighIn (T H Z G : ℤ) (t b : ℕ) (cs : Array Quest.Cell) : Prop := ∀ (γ : ℕ) (c : Quest.Cell), cs[γ]? = some c → LayerAt T H Z G t b c
def KinIn (H Z : ℤ) (Ks : Array Birth) : Prop := ∀ (γ : ℕ) (B : Birth), Ks[γ]? = some B → BirthIn H H (6 * Z + H) B

theorem HighIn.wait (h : HighIn T H Z G t b cs) (hG : 0 ≤ G) {b' : ℕ} (hb : b ≤ b') : HighIn T H Z G t b' cs := fun γ c hc => (h γ c hc).wait hG hb

/-- **What a high cell needs**: the bounds of the tale and of the numbers. -/
structure Room (T H Z G : ℤ) (J : Tale) (φ : Fam) (Λ : ℤ) (n N : ℕ) : Prop where
  tale : TaleIn H J φ
  one : 1 ≤ Z
  ext : 0 ≤ J.ext
  legs : (n : ℤ) + 2 * J.ext * H ≤ Z
  slope : 0 ≤ Λ
  wts : 2 * (n : ℤ) + Λ * n ≤ Z
  lines : 2 * H + 3 ≤ T
  log : (N : ℤ) + 3 ≤ T
  tags : 0 ≤ G

/-! ### The birth -/

section
variable {P : DynLIS.CubeOuter.Price} (hP : ClipBirthGood P) (hn : W.n ≤ n) (hJ : J.Ok I.d I.e ev n E) (hT : Quest.Tells x.kit C J n K D) (hL : LentOk x φ W I n S κ₀ Λ π) (hκ : K ≤ κ ∧ 4 * κ₀ ≤ κ) (hs : 2 * (n : ℤ) < J.ext ∧ J.ext + n < Λ) (hu : J.u = D ∧ D ≤ E) (hR : Room T H Z G J φ Λ n N)
include hP hn hJ hT hL hκ hs hu hR

theorem itemHigh_in (hk : keyOf π D ≤ t) (e : (itemT x true π D N C).val = .high cs) : HighIn T H Z G t (keyOf π D) cs := by
  obtain ⟨z1, -⟩ := hT.pts D hu.1.le le_rfl
  obtain ⟨-, s2, -⟩ := numberT_spec (fun γ l => cellBirthT N (keyOf π D) D (layerBirthT x π D C (J.Z D) γ l)) (x.kit.stand C) 0
  have ev' : (itemT x true π D N C).val = .high (numberT (fun γ l => cellBirthT N (keyOf π D) D (layerBirthT x π D C (J.Z D) γ l)) 0 (x.kit.stand C)).val.toArray := by simp only [itemT, val_bind, hT.high, if_true, z1, val_pure, val_toArrayL]
  rw [ev'] at e
  obtain rfl := Item.high.inj e
  intro γ c hc
  rw [List.getElem?_toArray] at hc
  obtain ⟨l, hl, rfl⟩ := s2 γ c hc
  rw [Nat.zero_add]
  have hγ : γ < J.m := hT.size ▸ (List.getElem?_eq_some_iff.1 hl).1
  obtain ⟨⟨O, o1, o2, o3, o4⟩, k1, k2, k3, -⟩ := layerBirth_good hP hn hJ hT hL hκ hs hu hl
  have hk' := keyOf_half π D
  exact cellBirth_in o4 (layerBirth_in hJ hR.tale hR.ext hR.legs hR.wts hL.ok hR.slope hu hγ o1 o2 o3 o4 k1 k2 k3) hR.lines (mul_nonneg hR.tags (Int.natCast_nonneg _)) hR.log _ _ hk (by omega)

theorem itemKin_in {Ks : Array Birth} {v : ℕ} (e : (itemT x false π D N C).val = .kin Ks v) : KinIn H Z Ks ∧ v = D := by
  obtain ⟨z1, -⟩ := hT.pts D hu.1.le le_rfl
  obtain ⟨-, s2, -⟩ := numberT_spec (layerBirthT x π D C (J.Z D)) (x.kit.stand C) 0
  have ev' : (itemT x false π D N C).val = .kin (numberT (layerBirthT x π D C (J.Z D)) 0 (x.kit.stand C)).val.toArray D := by simp only [itemT, val_bind, hT.high, if_true, z1, val_pure, val_toArrayL]; rfl
  rw [ev'] at e
  obtain ⟨rfl, rfl⟩ := Item.kin.inj e
  refine ⟨fun γ c hc => ?_, rfl⟩
  rw [List.getElem?_toArray] at hc
  obtain ⟨l, hl, rfl⟩ := s2 γ c hc
  rw [Nat.zero_add]
  have hγ : γ < J.m := hT.size ▸ (List.getElem?_eq_some_iff.1 hl).1
  obtain ⟨⟨O, o1, o2, o3, o4⟩, k1, k2, k3, -⟩ := layerBirth_good hP hn hJ hT hL hκ hs hu hl
  exact layerBirth_in hJ hR.tale hR.ext hR.legs hR.wts hL.ok hR.slope hu hγ o1 o2 o3 o4 k1 k2 k3

end

/-! ### After an event -/

/-- **After an event that the cell sees**; `H₀`: the events since any date. -/
theorem moveHigh_in (hJ : J.Ok I.d I.e ev n E) (hT : Quest.Tells x.kit C J n K D) (ht : Turns x.kit C J ev K D) (hL : LentOk x φ W I n S κ₀ Λ π) (hκ : K ≤ κ ∧ 4 * κ₀ ≤ κ) (hE : D ≤ E)
    (h : HighIs cs J φ Φ a b N n κ) (hb : b < 2 * D ∧ J.u ≤ a / 2) (no : ∀ γ < J.m, ∀ i, J.ad γ i < D → J.ad γ i ≤ b / 2) (hw : SameOn J.z φ (wts φ Λ J.z.r₁ π) (Φ b))
    (hR : Room T H Z G J φ Λ n N) {H₀ : ℕ} (hH : ∀ s, evs ev s D ≤ H₀) (hG : 50 * Z * (4 * H₀ + 1) ≤ G) (hd : 2 * D ≤ t) (hin : HighIn T H Z G t b cs) {cs' : Array Quest.Cell} (e : (moveItemT x π D C (.high cs)).val = .high cs') : HighIn T H Z G t (2 * D) cs' := by
  cases tL : x.kit.turned C with
  | none =>
    simp only [moveItemT, tL, val_pure] at e
    obtain rfl := Item.high.inj e
    exact hin.wait hR.tags hb.1.le
  | some L =>
    obtain ⟨z1, -⟩ := pairsT_spec (x.kit.stand C) L
    have all : ∀ γ < J.m, ∃ i, J.ad γ i < D ∧ D = J.ad γ (i + 1) := by
      rcases ht.quiet with q | q
      · rw [tL] at q; exact absurd q (by simp)
      · exact q
    have e1 : (moveItemT x π D C (.high cs)).val = .high (alongT (refitCellT x π D C) 0 ((x.kit.stand C).zip L) cs).val := by simp only [moveItemT, tL, val_bind, z1, val_pure]
    rw [e1] at e
    obtain rfl := Item.high.inj e
    intro γ c' hc'
    obtain ⟨c, c1, c2⟩ := (alongT_spec (refitCellT x π D C) ((x.kit.stand C).zip L) 0 cs).2.1 γ c' hc'
    rcases c2 with ⟨y, -, y2, rfl⟩ | ⟨-, rfl⟩
    · rw [Nat.sub_zero] at y2
      obtain ⟨hl, y3⟩ := List.getElem?_zip_eq_some.1 y2
      have hγ : γ < J.m := h.1 ▸ (Array.getElem?_eq_some_iff.1 c1).1
      obtain ⟨i, i1, i2⟩ := all γ hγ
      obtain ⟨L', VA, VC, l1, l2, t1, t2, t3, t4, t5⟩ := ht.turned γ hγ i i1 i2
      have eL : L' = L := by rw [tL] at l1; exact (Option.some.inj l1).symm
      rw [eL] at l2
      have ey : y = (y.1, VA, VC) := Prod.ext rfl (by rw [l2] at y3; exact (Option.some.inj y3).symm)
      rw [ey]
      obtain ⟨d, hd'⟩ := h.2 γ c c1
      obtain ⟨O, g, line⟩ := hd'.good
      have ab := line.span
      obtain ⟨⟨v, w⟩, y1, ⟨y4, -⟩, -⟩ := line.top
      obtain ⟨q1, q2⟩ := hJ.dates γ hγ
      have u0 : J.u ≤ J.ad γ i := by rw [← q2]; exact q1.monotone (Nat.zero_le i)
      have R2 : J.ref γ (2 * D / 2) = D := by rw [show 2 * D / 2 = D by omega]; exact (Tale.ref_eq q1 i2.ge (by rw [i2]; exact q1 (by omega))).trans i2.symm
      have Rb : J.ref γ (b / 2) = J.ad γ i := Tale.ref_eq q1 (no γ hγ i i1) (by omega)
      have ev0 : v = J.ad γ i := y4.trans Rb
      have bx := hJ.box
      have he : J.z.r₂ ≤ I.e := by omega
      have rf := hL.reads (C := C) (by rw [hT.dom]; omega) (by rw [hT.dom]; exact he)
      rw [hT.dom] at rf
      obtain ⟨r1, r2⟩ := hT.reads γ y.1 hl i i1.le
      obtain ⟨p1, p2⟩ := hJ.paths γ hγ _ D u0 i1.le hE
      have mono : ∀ {r : Entry} {S : Shape} {M : Mat} {k : ℕ}, r.Reads S M k → k ≤ κ → r.Reads S M κ := fun h hk y p f => ⟨(h y p f).1, (h y p f).2.trans hk⟩
      have mk : c.K.marks = J.marks γ := by unfold Birth.marks; rw [hd'.axes.1]; rfl
      obtain ⟨g1, g2⟩ := legs_in hJ hR.tale hR.ext hR.legs hγ u0 (i1.le.trans hE)
      obtain ⟨g3, g4⟩ := legs_in hJ hR.tale hR.ext hR.legs hγ (show J.u ≤ D by omega) hE
      have wt : MatIn (full φ.n₀ φ.n₁ J.z.r₁ J.z.r₂) Z (Φ b) := fun i' y' f => by rw [← hw i' y' f]; exact wts_in hL.ok hR.slope bx.2.1.2 he hR.wts i' y' f
      have grow : 50 * Z * (4 * (evs ev (J.ad γ i) D : ℕ) + 1) ≤ G := (mul_le_mul_of_nonneg_left (by have := hH (J.ad γ i); omega) (by have := hR.one; omega)).trans hG
      have r := cellRefit_in (e := evs ev (J.ad γ i) D) (w := K) (s := 2 * D) (rf := weightsT x π C) (ra := y.1.rA (J.ad γ i)) (ra' := y.1.rA D) (rc := y.1.rC (J.ad γ i)) (VA := VA) (VC := VC) (Z := Z) (O' := G * (2 * D : ℕ)) hd'
        (fun i' y' f => ⟨(rf i' y' f).1.trans (hw i' y' f), (rf i' y' f).2.trans hκ.2⟩) (by rw [Rb]; exact mono r1 hκ.1) (by rw [Rb]; exact mono r2 hκ.1)
        (fun v hv => by rcases List.mem_append.1 hv with k | k; exacts [(t1.1 v k).2, (t1.2 v k).2]) (fun v hv => (t1.1 v hv).1) (by rw [Rb, R2]; exact t2) (by rw [Rb, R2]; exact t3) (by rw [Rb, R2]; exact p1) (by rw [Rb, R2]; exact p2) t5 (by rw [mk]; exact t4)
        hR.one wt (by rw [Rb, R2]; exact ⟨g1, g3⟩) (by rw [Rb, R2]; exact ⟨g2, g4⟩) (hin γ c c1) (key_grow hR.tags grow hb.1) hd (by rw [R2]; omega)
      simp only [R2] at r
      have e2 : (refitCellT x π D C γ (y.1, VA, VC) c).val = (c.refitT (2 * D) D (weightsT x π C) (y.1.rA (J.ad γ i)) (y.1.rA D) (y.1.rC (J.ad γ i)) VA VC).val.1 := by simp only [refitCellT, val_bind, y1, ev0, val_pure]
      rw [e2]
      exact r.mono le_rfl le_rfl hb.1
    · exact (hin γ _ c1).wait hR.tags hb.1.le

/-! ### A new family -/

/-- **A new family**; `V`: the changes of the weights of the term. -/
theorem feedHigh_in (hJ : J.Ok I.d I.e ev n E) (hT : Quest.Tells x.kit C J n K D) (h0 : LentOk x φ W I n S κ₀ Λ π) (h1 : LentOk x φ W I n S κ₀ Λ D) (hκ : K ≤ κ ∧ 4 * κ₀ ≤ κ) (hE : D ≤ E)
    (h : HighIs cs J φ Φ a (2 * D) N n κ) (hu : J.u ≤ D) (hw : SameOn J.z φ (wts φ Λ J.z.r₁ π) (Φ (2 * D))) (hw' : SameOn J.z φ (Φ (2 * D + 1)) (wts φ Λ J.z.r₁ D)) {V : List Shift} (hV : ∀ v ∈ V, φ.n₀ ≤ v.1 ∧ v.1 ≤ φ.n₁)
    (hf : ∀ i y, (full φ.n₀ φ.n₁ J.z.r₁ J.z.r₂).Feas i y → Φ (2 * D + 1) i y = Φ (2 * D) i y + nameLine V i y)
    (hR : Room T H Z G J φ Λ n N) (hG : 50 * Z * (3 * unitsOf V + 1) ≤ G) (hd : 2 * D + 1 ≤ t) (hin : HighIn T H Z G t (2 * D) cs) {cs' : Array Quest.Cell} (e : (feedItemT x π D C V (.high cs)).val = .high cs') : HighIn T H Z G t (2 * D + 1) cs' := by
  have bx := hJ.box
  have he : J.z.r₂ ≤ I.e := by omega
  have dt : 2 * D / 2 = D := by omega
  have rf := h0.reads (C := C) (by rw [hT.dom]; omega) (by rw [hT.dom]; exact he)
  have rf' := h1.reads (C := C) (by rw [hT.dom]; omega) (by rw [hT.dom]; exact he)
  rw [hT.dom] at rf rf'
  have mono : ∀ {r : Entry} {S : Shape} {M : Mat} {k : ℕ}, r.Reads S M k → k ≤ κ → r.Reads S M κ := fun h hk y p f => ⟨(h y p f).1, (h y p f).2.trans hk⟩
  simp only [feedItemT, val_bind, val_pure] at e
  obtain rfl := Item.high.inj e
  intro γ c' hc'
  obtain ⟨c, c1, c2⟩ := (alongT_spec _ (x.kit.stand C) 0 cs).2.1 γ c' hc'
  rcases c2 with ⟨l, -, hl, rfl⟩ | ⟨-, rfl⟩
  · rw [Nat.sub_zero] at hl
    have hγ : γ < J.m := h.1 ▸ (Array.getElem?_eq_some_iff.1 c1).1
    obtain ⟨d, hd'⟩ := h.2 γ c c1
    obtain ⟨O, g, line⟩ := hd'.good
    obtain ⟨⟨v, w⟩, y1, ⟨y2, -⟩, -⟩ := line.top
    simp only [dt] at y2
    obtain ⟨-, i, i1, i2, -⟩ := ref_quiet hJ hγ hu le_rfl fun _ h => h
    have ev0 : v = J.ad γ i := y2.trans i1
    have u0 : J.u ≤ J.ad γ i := by obtain ⟨q1, q2⟩ := hJ.dates γ hγ; rw [← q2]; exact q1.monotone (Nat.zero_le i)
    obtain ⟨r1, r2⟩ := hT.reads γ l hl i i2
    obtain ⟨g1, g2⟩ := legs_in hJ hR.tale hR.ext hR.legs hγ u0 (i2.trans hE)
    have wt : MatIn (full φ.n₀ φ.n₁ J.z.r₁ J.z.r₂) Z (Φ (2 * D)) := fun i' y' f => by rw [← hw i' y' f]; exact wts_in h0.ok hR.slope bx.2.1.2 he hR.wts i' y' f
    have wt' : MatIn (full φ.n₀ φ.n₁ J.z.r₁ J.z.r₂) Z (Φ (2 * D + 1)) := fun i' y' f => by rw [hw' i' y' f]; exact wts_in h1.ok hR.slope bx.2.1.2 he hR.wts i' y' f
    have r := cellFeed_in (s := 2 * D + 1) (rf := weightsT x π C) (rf' := weightsT x D C) (ra := l.rA (J.ad γ i)) (rc := l.rC (J.ad γ i)) (V' := V) (Z := Z) (O' := G * (2 * D + 1 : ℕ)) hd'
      (fun i' y' f => ⟨(rf i' y' f).1.trans (hw i' y' f), (rf i' y' f).2.trans hκ.2⟩) (by rw [dt, i1]; exact mono r1 hκ.1) (by rw [dt, i1]; exact mono r2 hκ.1) hV hf
      hR.one ⟨wt, wt'⟩ (by rw [dt, i1]; exact g1) (by rw [dt, i1]; exact g2) (hin γ c c1) (key_grow hR.tags hG (Nat.lt_succ_self _)) hd
    simp only [val_bind, y1, ev0]
    exact r
  · exact (hin γ _ c1).wait hR.tags (Nat.le_succ _)

end RangeLIS.Curve.Size
