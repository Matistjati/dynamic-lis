import RangeLIS.Curve.USTale

/-!
# The searches of one high cell at its birth

**Paper:** `lem:joint`, `lem:layer-solvers`.

R2 (5): "the two initial restricted oracles in H therefore cost `≲ 1 + m + r + N`"; B5: "For each high layer install R2 and R5 at birth"; O4: "There is no loop over names".

* `layerBirth_good`: the restricted oracles of one layer, for real and artificial names.
* `HighIs`, `KinIs`: a high cell is right under real names, on a range of keys; under artificial names, from its birth on.
* `item_high`, `item_kin`: the program `itemT` sets them up.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps WaveLIS
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Ind (Fam Lent TermKit Desk₀ refOf)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Sel (Marks legA legB MatReads)
open DynLIS.CubeOuter (Price lg)

variable {x : Desk₀} {φ : Fam} {W : Ind.Truth} {I : Ind.Place} {n S κ₀ K κ κ' N D E π : ℕ} {Λ : ℤ} {C : Term} {J : Tale} {ev : ℕ → ℕ}

/-- The slab of a layer of the tale. -/
def Tale.slab (J : Tale) (φ : Fam) (γ d : ℕ) : Slab := ⟨φ.n₀, φ.n₁, J.z.r₁, J.z.r₂, J.p₀ γ, J.p₁ γ, d⟩

/-- An extended leg is the physical one where this exists. -/
theorem reads_legs {γ : ℕ} {l : StandLayer} {i : ℕ} (hJ : J.Ok I.d I.e ev n E) (hT : Tells x.kit C J n K D) (hl : (x.kit.stand C)[γ]? = some l) (hγ : γ < J.m) (h1 : J.ad γ i ≤ D) (h2 : D ≤ E) :
    MatReads (l.rA (J.ad γ i)) K (legA (J.Z (J.ad γ i)) J.a J.z.r₁ J.z.r₂ (J.p₀ γ) (J.p₁ γ) (J.pl γ)) ∧ MatReads (l.rC (J.ad γ i)) K (legB (J.Z (J.ad γ i)) J.b (J.p₀ γ) (J.p₁ γ) J.z.c₁ J.z.c₂ (J.pl γ)) := by
  obtain ⟨r1, r2⟩ := hT.reads γ l hl i h1
  have u : J.u ≤ J.ad γ i := by rw [← (hJ.dates γ hγ).2]; exact (hJ.dates γ hγ).1.monotone (Nat.zero_le i)
  obtain ⟨e1, e2⟩ := hJ.legs γ hγ _ u (h1.trans h2)
  constructor
  · rintro y p ⟨⟨h3, h4⟩, -, h5⟩
    have f : (J.first γ).Feas y p := feas_full.2 ⟨h3, h4⟩
    obtain ⟨a, b⟩ := r1 y p f
    refine ⟨a.trans ((e1 y p f).trans ?_), b⟩
    exact if_pos h5
  · rintro p j ⟨⟨h3, h4⟩, -, h5⟩
    have f : (J.second γ).Feas p j := feas_full.2 ⟨h3, h4⟩
    obtain ⟨a, b⟩ := r2 p j f
    refine ⟨a.trans ((e2 p j f).trans ?_), b⟩
    exact if_pos h5

/-- **The restricted oracles of one layer** at its birth `D`, for the family of the period `π`. -/
theorem layerBirth_good {P : Price} (hP : ClipBirthGood P) (hn : W.n ≤ n) (hJ : J.Ok I.d I.e ev n E) (hT : Tells x.kit C J n K D) (hL : LentOk x φ W I n S κ₀ Λ π) (hκ : K ≤ κ ∧ 4 * κ₀ ≤ κ) (hs : 2 * (n : ℤ) < J.ext ∧ J.ext + n < Λ)
    (hu : J.u = D ∧ D ≤ E) {γ : ℕ} {l : StandLayer} (hl : (x.kit.stand C)[γ]? = some l) : let B := layerBirthT x π D C (J.Z D) γ l
    (∃ O : Origin, O.f = wts φ Λ J.z.r₁ π ∧ (∀ y p, (J.first γ).Feas y p → J.A γ D y p = O.A y p) ∧ (∀ p j, (J.second γ).Feas p j → J.C γ D p j = O.C p j) ∧ B.val.Good O n (P.unit n κ)) ∧
      B.val.X = J.slab φ γ l.d ∧ B.val.z₀ = J.z.c₁ ∧ B.val.z₁ = J.z.c₂ ∧ B.cost ≤ P.unit n κ * ((J.Z D).length + (l.p₁ + 1 - l.p₀).toNat + 1) := by
  have hγ : γ < J.m := hT.size ▸ (List.getElem?_eq_some_iff.1 hl).1
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ⟨b5, b6⟩, b7⟩ := hJ.box
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := hT.axes γ l hl
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := hJ.marks γ hγ
  obtain ⟨p1, p2, p3⟩ := hJ.points D hu.1.le hu.2
  have d0 : J.ad γ 0 = D := (hJ.dates γ hγ).2.trans hu.1
  have he : J.z.r₂ ≤ I.e := by omega
  have eX : layerSlab x C l = J.slab φ γ l.d := by unfold layerSlab Tale.slab; rw [hT.dom, a1, a2, hL.right.names.1, hL.right.names.2]
  have hX : (J.slab φ γ l.d).Good n := ⟨⟨hL.ok.names.1, hL.ok.names.2⟩, ⟨b3, b4, a4⟩, ⟨m1, m2⟩, a5⟩
  have rf := hL.reads (C := C) (by rw [hT.dom]; exact b3) (by rw [hT.dom]; exact he)
  rw [hT.dom] at rf
  have rL := reads_legs hJ hT hl hγ (i := 0) (by rw [d0]) hu.2
  rw [d0] at rL
  have fit : ClipFit (J.slab φ γ l.d) J.a J.b Λ J.ext (J.Z D) (J.pl γ) (wts φ Λ J.z.r₁ π) fun i => termClip J.z.r₁ J.z.r₂ (φ.lo i) :=
    ⟨p1, m3, m4, fun i i1 i2 => steep_bent hL.ok ⟨b3, he⟩ (Int.natCast_nonneg _) (by omega) (by omega) ⟨i1, i2⟩ _⟩
  have mono : ∀ {r : Entry} {k k' : ℕ} {M}, MatReads r k M → k ≤ k' → MatReads r k' M := fun h hk y p f => ⟨(h y p f).1, (h y p f).2.trans hk⟩
  have ht : ∀ p, J.p₀ γ ≤ p → p ≤ J.p₁ γ → (heightT x C γ p).val = (J.pl γ p).2 ∧ (heightT x C γ p).cost ≤ κ := fun p h1 h2 => by
    obtain ⟨c1, c2⟩ := hT.mark γ l hl p h1 h2
    exact ⟨by simp only [heightT, val_bind, val_pure, c1], by simp only [heightT, cost_bind, cost_pure]; omega⟩
  have lw : ∀ i, φ.n₀ ≤ i → i ≤ φ.n₁ → (clipsT x C i).val = termClip J.z.r₁ J.z.r₂ (φ.lo i) ∧ (clipsT x C i).cost ≤ κ := fun i h1 h2 => by
    obtain ⟨c1, c2⟩ := hL.clips C h1 h2
    exact ⟨by rw [c1, hT.dom], by omega⟩
  obtain ⟨⟨O, o1, o2, o3, o4⟩, k1, k2, k3, -, -, k6⟩ := hP n κ (J.slab φ γ l.d) J.z.c₁ J.z.c₂ J.a J.b Λ J.ext (J.Z D) (J.pl γ) (wts φ Λ J.z.r₁ π) (fun i => termClip J.z.r₁ J.z.r₂ (φ.lo i)) (weightsT x π C) (l.rA D) (l.rC D) (clipsT x C) (heightT x C γ)
    hX (by show J.p₁ γ - J.p₀ γ < _; rw [← a1, ← a2]; exact a3) b5 b6 b7 p2 p3 fit (fun i k h1 h2 h3 => termClip_mono hL.ok h1 h2 h3) ht lw (hL.rising (by omega) he) (fun i y f => ⟨(rf i y f).1, (rf i y f).2.trans hκ.2⟩) (mono rL.1 hκ.1) (mono rL.2 hκ.1)
  have eB : layerBirthT x π D C (J.Z D) γ l = clipBirthT (J.slab φ γ l.d) J.z.c₁ J.z.c₂ (weightsT x π C) (clipsT x C) (l.rA D) (l.rC D) (heightT x C γ) J.ext (J.Z D) := by unfold layerBirthT; rw [eX, hT.dom, hT.ext]
  obtain ⟨e1, e2⟩ := hJ.legs γ hγ D hu.1.le hu.2
  intro B
  have eB' : B = _ := eB
  rw [eB']
  refine ⟨⟨O, o1, fun y p f => by rw [e1 y p f, o2], fun p j f => by rw [e2 p j f, o3], o4⟩, k1, k2, k3, k6.trans (Nat.mul_le_mul_left _ ?_)⟩
  have : (J.p₁ γ - J.p₀ γ).toNat ≤ (l.p₁ + 1 - l.p₀).toNat := by rw [a1, a2]; omega
  exact Nat.succ_le_succ (Nat.add_le_add_left this _)

/-! ### The invariants of a high cell -/

/-- **Real names**: every layer is right on the keys `a … b`; `Φ k`: the weights at the key `k`. -/
def HighIs (cs : Array Cell) (J : Tale) (φ : Fam) (Φ : ℕ → Mat) (a b N n κ : ℕ) : Prop := cs.size = J.m ∧
  ∀ (γ : ℕ) (c : Cell), cs[γ]? = some c → ∃ d, c.Is (J.slab φ γ d) J.z.c₁ J.z.c₂ Φ (J.A γ) (J.C γ) (fun k => J.ref γ (k / 2)) a b N n κ

/-- **Artificial names**: what is fixed at the birth. -/
def KinIs (Ks : Array Birth) (J : Tale) (φ : Fam) (g : Mat) (n κ : ℕ) : Prop := Ks.size = J.m ∧
  ∀ (γ : ℕ) (B : Birth), Ks[γ]? = some B → (∃ d, B.X = J.slab φ γ d) ∧ (B.z₀ = J.z.c₁ ∧ B.z₁ = J.z.c₂) ∧ ∃ O : Origin, B.Good O n κ ∧
    (∀ i y, B.X.left.Feas i y → O.f i y = g i y) ∧ (∀ y p, B.X.right.Feas y p → O.A y p = J.A γ J.u y p) ∧ ∀ p j, B.right.Feas p j → O.C p j = J.C γ J.u p j

theorem HighIs.mono {cs : Array Cell} {Φ : ℕ → Mat} {a b : ℕ} (h : HighIs cs J φ Φ a b N n κ) (hk : κ ≤ κ') : HighIs cs J φ Φ a b N n κ' := ⟨h.1, fun γ c hc => by
  obtain ⟨d, e, O, g, l⟩ := h.2 γ c hc
  exact ⟨d, e, O, g.mono hk, l⟩⟩

theorem KinIs.mono {Ks : Array Birth} {g : Mat} (h : KinIs Ks J φ g n κ) (hk : κ ≤ κ') : KinIs Ks J φ g n κ' := ⟨h.1, fun γ B hB => by
  obtain ⟨a, b, O, g, l⟩ := h.2 γ B hB
  exact ⟨a, b, O, g.mono hk, l⟩⟩

/-! ### The programs -/

theorem numberT_spec {α β : Type} (f : ℕ → α → Steps β) : ∀ (L : List α) (γ : ℕ), (numberT f γ L).val.length = L.length ∧ (∀ (i : ℕ) (y : β), (numberT f γ L).val[i]? = some y → ∃ a, L[i]? = some a ∧ y = (f (γ + i) a).val) ∧
    ∀ g : α → ℕ, (∀ i a, L[i]? = some a → (f (γ + i) a).cost ≤ g a) → (numberT f γ L).cost ≤ (L.map g).sum + L.length + 1
  | [], γ => ⟨rfl, fun i y h => by simp [numberT] at h, fun _ _ => by simp [numberT]⟩
  | a :: L, γ => by
    obtain ⟨h1, h2, h3⟩ := numberT_spec f L (γ + 1)
    refine ⟨by simp only [numberT, val_bind, val_pure, List.length_cons, h1], fun i y h => ?_, fun g hg => ?_⟩
    · simp only [numberT, val_bind, val_pure] at h
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; exact ⟨a, rfl, h.symm⟩
      | succ i =>
        rw [List.getElem?_cons_succ] at h
        obtain ⟨b, b1, b2⟩ := h2 i y h
        exact ⟨b, by rw [List.getElem?_cons_succ]; exact b1, by rw [b2]; congr 2; omega⟩
    · have a1 := hg 0 a rfl
      have a2 := h3 g fun i b hb => by have := hg (i + 1) b (by rw [List.getElem?_cons_succ]; exact hb); rwa [show γ + (i + 1) = γ + 1 + i by omega] at this
      simp only [numberT, cost_bind, cost_tick, cost_pure, List.map_cons, List.sum_cons, List.length_cons, Nat.add_zero] at a1 a2 ⊢
      omega

/-- The keys of a birth. -/
theorem keyOf_half (π t : ℕ) : keyOf π t / 2 = t := by unfold keyOf; split_ifs <;> omega

theorem ref_birth (hJ : J.Ok I.d I.e ev n E) {γ : ℕ} (hγ : γ < J.m) : J.ref γ J.u = J.u := by
  obtain ⟨h1, h2⟩ := hJ.dates γ hγ
  have := Tale.ref_eq h1 (i := 0) (v := J.u) h2.le (by rw [← h2]; exact h1 (by omega))
  unfold Tale.ref; rw [this, h2]

/-- **R2 and R5 at the birth of a high cell** under real names. -/
theorem item_high {P P₁ : Price} (hP : ClipBirthGood P) (hP₁ : BirthGood P₁) (hn : W.n ≤ n) (hJ : J.Ok I.d I.e ev n E) (hT : Tells x.kit C J n K D) (hL : LentOk x φ W I n S κ₀ Λ π) (hκ : K ≤ κ ∧ 4 * κ₀ ≤ κ) (hs : 2 * (n : ℤ) < J.ext ∧ J.ext + n < Λ)
    (hu : J.u = D ∧ D ≤ E) {Φ : ℕ → Mat} (hΦ : Φ (keyOf π D) = wts φ Λ J.z.r₁ π) :
    ∃ cs, (itemT x true π D N C).val = .high cs ∧ HighIs cs J φ Φ (keyOf π D) (keyOf π D) N n (P.unit n κ) ∧
      (itemT x true π D N C).cost ≤ (P.unit n κ + P₁.unit n 0 + Log.price.1.unit N 0 + 4) * (((x.kit.stand C).map fun l => (J.Z D).length + (l.p₁ + 1 - l.p₀).toNat + (φ.n₁ + 1 - φ.n₀).toNat + 1).sum + 1) + K * ((J.Z D).length + 1) := by
  obtain ⟨z1, z2⟩ := hT.pts D hu.1.le le_rfl
  set f : ℕ → StandLayer → Steps Cell := fun γ l => cellBirthT N (keyOf π D) D (layerBirthT x π D C (J.Z D) γ l) with ef
  have one : ∀ γ l, (x.kit.stand C)[γ]? = some l → (∃ d, (f γ l).val.Is (J.slab φ γ d) J.z.c₁ J.z.c₂ Φ (J.A γ) (J.C γ) (fun k => J.ref γ (k / 2)) (keyOf π D) (keyOf π D) N n (P.unit n κ)) ∧
      (f γ l).cost ≤ P.unit n κ * ((J.Z D).length + (l.p₁ + 1 - l.p₀).toNat + 1) + P₁.unit n 0 * ((φ.n₁ + 1 - φ.n₀).toNat + 1) + Log.price.1.unit N 0 := fun γ l hl => by
    have hγ : γ < J.m := hT.size ▸ (List.getElem?_eq_some_iff.1 hl).1
    obtain ⟨⟨O, o1, o2, o3, o4⟩, k1, k2, k3, k4⟩ := layerBirth_good hP hn hJ hT hL hκ hs hu hl
    have r : J.ref γ (keyOf π D / 2) = D := by rw [keyOf_half, ← hu.1]; exact ref_birth hJ hγ
    obtain ⟨c1, -, c3⟩ := cellBirth_is (N := N) (a := keyOf π D) (Φ := Φ) (A := J.A γ) (C := J.C γ) (R := fun k => J.ref γ (k / 2)) hP₁ ⟨k1, k2, k3⟩ o4 (fun i y _ => by rw [hΦ, o1]) (by simp only [r]; exact o2) (by simp only [r]; exact o3)
    simp only [r] at c1 c3
    have nm : (layerBirthT x π D C (J.Z D) γ l).val.names = (φ.n₁ + 1 - φ.n₀).toNat := by unfold Birth.names; rw [k1]; rfl
    rw [nm] at c3
    have k5 := Nat.mul_le_mul_left (P₁.unit n 0) (le_refl ((φ.n₁ + 1 - φ.n₀).toNat + 1))
    exact ⟨⟨l.d, c1⟩, by have c4 : (f γ l).cost ≤ _ := c3; omega⟩
  obtain ⟨s1, s2, s3⟩ := numberT_spec f (x.kit.stand C) 0
  have ev' : (itemT x true π D N C).val = .high (numberT f 0 (x.kit.stand C)).val.toArray := by simp only [itemT, val_bind, hT.high, if_true, z1, val_pure, val_toArrayL]; rfl
  have ec : (itemT x true π D N C).cost = 1 + ((x.kit.pts C D).cost + ((numberT f 0 (x.kit.stand C)).cost + ((numberT f 0 (x.kit.stand C)).val.length + 1))) := by
    simp only [itemT, cost_bind, val_bind, hT.high, if_true, z1, cost_pure, cost_tick, cost_toArrayL, Nat.add_zero]; rfl
  refine ⟨_, ev', ⟨by rw [List.size_toArray, s1, hT.size], fun γ c hc => ?_⟩, ?_⟩
  · rw [List.getElem?_toArray] at hc
    obtain ⟨l, l1, rfl⟩ := s2 γ c hc
    rw [Nat.zero_add]
    exact (one γ l l1).1
  · have c := s3 (fun l => P.unit n κ * ((J.Z D).length + (l.p₁ + 1 - l.p₀).toNat + 1) + P₁.unit n 0 * ((φ.n₁ + 1 - φ.n₀).toNat + 1) + Log.price.1.unit N 0) fun i l hl => by rw [Nat.zero_add]; exact (one i l hl).2
    rw [ec, s1]
    have sum : ∀ E : List StandLayer, (E.map fun l => P.unit n κ * ((J.Z D).length + (l.p₁ + 1 - l.p₀).toNat + 1) + P₁.unit n 0 * ((φ.n₁ + 1 - φ.n₀).toNat + 1) + Log.price.1.unit N 0).sum + 2 * E.length ≤
        (P.unit n κ + P₁.unit n 0 + Log.price.1.unit N 0 + 4) * (E.map fun l => (J.Z D).length + (l.p₁ + 1 - l.p₀).toNat + (φ.n₁ + 1 - φ.n₀).toNat + 1).sum := fun E => by
      induction E with
      | nil => simp
      | cons l E ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        generalize (J.Z D).length = p at *
        generalize (l.p₁ + 1 - l.p₀).toNat = r at *
        generalize (φ.n₁ + 1 - φ.n₀).toNat = q at *
        have : (P.unit n κ + P₁.unit n 0 + Log.price.1.unit N 0 + 4) * (p + r + q + 1) = P.unit n κ * (p + r + 1) + P₁.unit n 0 * (q + 1) + Log.price.1.unit N 0 + 4 + (P.unit n κ * q + P₁.unit n 0 * (p + r) + Log.price.1.unit N 0 * (p + r + q) + 4 * (p + r + q)) := by ring
        rw [Nat.mul_add _ (p + r + q + 1)]
        omega
    have := sum (x.kit.stand C)
    rw [Nat.mul_add _ _ 1, Nat.mul_one]
    omega

/-- **O4 at the birth of a high cell** under artificial names: nothing depends on the number of names. -/
theorem item_kin {P : Price} (hP : ClipBirthGood P) (hn : W.n ≤ n) (hJ : J.Ok I.d I.e ev n E) (hT : Tells x.kit C J n K D) (hL : LentOk x φ W I n S κ₀ Λ π) (hκ : K ≤ κ ∧ 4 * κ₀ ≤ κ) (hs : 2 * (n : ℤ) < J.ext ∧ J.ext + n < Λ)
    (hu : J.u = D ∧ D ≤ E) : ∃ Ks, (itemT x false π D N C).val = .kin Ks D ∧ KinIs Ks J φ (wts φ Λ J.z.r₁ π) n (P.unit n κ) ∧
      (itemT x false π D N C).cost ≤ (P.unit n κ + 4) * (((x.kit.stand C).map fun l => (J.Z D).length + (l.p₁ + 1 - l.p₀).toNat + 0 + 1).sum + 1) + K * ((J.Z D).length + 1) := by
  obtain ⟨z1, z2⟩ := hT.pts D hu.1.le le_rfl
  set f : ℕ → StandLayer → Steps Birth := layerBirthT x π D C (J.Z D) with ef
  obtain ⟨s1, s2, s3⟩ := numberT_spec f (x.kit.stand C) 0
  have ev' : (itemT x false π D N C).val = .kin (numberT f 0 (x.kit.stand C)).val.toArray D := by simp only [itemT, val_bind, hT.high, if_true, z1, val_pure, val_toArrayL]; rfl
  have ec : (itemT x false π D N C).cost = 1 + ((x.kit.pts C D).cost + ((numberT f 0 (x.kit.stand C)).cost + ((numberT f 0 (x.kit.stand C)).val.length + 1))) := by
    simp only [itemT, cost_bind, val_bind, hT.high, if_true, z1, cost_pure, cost_tick, cost_toArrayL, Nat.add_zero]; rfl
  refine ⟨_, ev', ⟨by rw [List.size_toArray, s1, hT.size], fun γ B hB => ?_⟩, ?_⟩
  · rw [List.getElem?_toArray] at hB
    obtain ⟨l, l1, rfl⟩ := s2 γ B hB
    rw [Nat.zero_add]
    obtain ⟨⟨O, o1, o2, o3, o4⟩, k1, k2, k3, -⟩ := layerBirth_good hP hn hJ hT hL hκ hs hu l1
    refine ⟨⟨_, k1⟩, ⟨k2, k3⟩, O, o4, fun i y _ => by rw [o1], fun y p k => ?_, fun p j k => ?_⟩
    · rw [k1] at k; rw [hu.1]; exact (o2 y p k).symm
    · unfold Birth.right at k; rw [k1, k2, k3] at k; rw [hu.1]; exact (o3 p j k).symm
  · have c := s3 (fun l => P.unit n κ * ((J.Z D).length + (l.p₁ + 1 - l.p₀).toNat + 1)) fun i l hl => by rw [Nat.zero_add]; exact (layerBirth_good hP hn hJ hT hL hκ hs hu hl).2.2.2.2
    rw [ec, s1]
    have sum : ∀ E : List StandLayer, (E.map fun l => P.unit n κ * ((J.Z D).length + (l.p₁ + 1 - l.p₀).toNat + 1)).sum + 2 * E.length ≤ (P.unit n κ + 4) * (E.map fun l => (J.Z D).length + (l.p₁ + 1 - l.p₀).toNat + 0 + 1).sum := fun E => by
      induction E with
      | nil => simp
      | cons l E ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        generalize (J.Z D).length + (l.p₁ + 1 - l.p₀).toNat = p at *
        have : (P.unit n κ + 4) * (p + 0 + 1) = P.unit n κ * (p + 1) + 4 * (p + 1) := by ring
        rw [Nat.mul_add _ (p + 0 + 1)]
        omega
    have := sum (x.kit.stand C)
    rw [Nat.mul_add _ _ 1, Nat.mul_one]
    omega

end RangeLIS.Curve.Quest
