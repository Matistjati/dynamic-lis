import RangeLIS.Curve.RBLegs

/-!
# (5), the birth of a layer: `legBirthGood`

**Paper:** `lem:signed`, `lem:history`, `lem:new-maxima`.

"At a high cell of birth population `m` with `r` pivots … the two initial restricted oracles in H therefore cost `≲ 1 + m + r`"; "with (5) and R4 initialize a live maximum".
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps WaveLIS
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Ord (PMat IsProd offer exists_prod)
open RangeLIS.BelowHalf.Sel (Marks MatReads legA legB legSel LegSel Names NameReads Right IsAnswer within Frame2 legSrc buildLegs)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {n κ : ℕ} {X : Slab} {z₀ z₁ a b L : ℤ} {Z : List Point} {mk : ℤ → Point} {f : Mat}

theorem extA_reads {ra : Entry} {h : ℤ → Steps ℤ} (hm : Marks a b X.p₀ X.p₁ mk) (hh : ∀ p, X.p₀ ≤ p → p ≤ X.p₁ → (h p).val = (mk p).2 ∧ (h p).cost ≤ κ) (hr : MatReads ra κ (legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk)) :
    (extA ra h L).Reads X.right (legFirst Z a mk L) (2 * κ) := fun x p k => by
  obtain ⟨hx, hp⟩ := feas_full.1 k
  obtain ⟨h1, h2⟩ := hh p hp.1 hp.2
  simp only [extA, val_bind, cost_bind, h1, legFirst]
  by_cases c : x ≤ (mk p).2
  · have := hr x p ⟨⟨hx, hp⟩, (hm.col p hp.1 hp.2).1, c⟩
    simp only [if_pos c]
    exact ⟨this.1, by have := this.2; omega⟩
  · simp only [if_neg c, val_pure, cost_pure]; exact ⟨trivial, by omega⟩

theorem extC_reads {rc : Entry} {h : ℤ → Steps ℤ} (hm : Marks a b X.p₀ X.p₁ mk) (hh : ∀ p, X.p₀ ≤ p → p ≤ X.p₁ → (h p).val = (mk p).2 ∧ (h p).cost ≤ κ) (hr : MatReads rc κ (legB Z b X.p₀ X.p₁ z₀ z₁ mk)) :
    (extC rc h L).Reads (full X.p₀ X.p₁ z₀ z₁) (legSecond Z b mk L) (2 * κ) := fun p j k => by
  obtain ⟨hp, hj⟩ := feas_full.1 k
  obtain ⟨h1, h2⟩ := hh p hp.1 hp.2
  simp only [extC, val_bind, cost_bind, h1, legSecond]
  by_cases c : (mk p).2 ≤ j
  · have := hr p j ⟨⟨hp, hj⟩, (hm.col p hp.1 hp.2).2, c⟩
    simp only [if_pos c]
    exact ⟨this.1, by have := this.2; omega⟩
  · simp only [if_neg c, val_pure, cost_pure]; exact ⟨trivial, by omega⟩

/-- The products of the physical entries are the maxima of the extended matrix. -/
theorem prod_max (H : Steep X a b L Z mk f) (hx : X.x₀ ≤ X.x₁) {i : ℤ} (hi : X.i₀ ≤ i ∧ i ≤ X.i₁) {W : ℤ → ℤ} (hW : Top X.right (f i) (legFirst Z a mk L) W) {C : PMat}
    (hC : IsProd (weightMat X f) (legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk) C) (p : ℤ) (p1 : X.p₀ ≤ p) (p2 : p ≤ X.p₁) : C.ok i p ∧ C.val i p = W p := by
  obtain ⟨x, x1, x2, x3⟩ := first_max H hx hi hW ⟨p1, p2⟩
  have ok : ∀ y, X.x₀ ≤ y ∧ y ≤ X.x₁ → y ≤ (mk p).2 → (weightMat X f).ok i y ∧ (legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk).ok y p := fun y y1 y2 =>
    ⟨feas_full.2 ⟨hi, y1⟩, ⟨y1, p1, p2⟩, (H.marks.col p p1 p2).1, y2⟩
  have o : C.ok i p := (hC i p).1.2 ⟨x, ok x x1 x2⟩
  refine ⟨o, ?_⟩
  obtain ⟨z, ⟨z1, z2⟩, z3⟩ := (hC i p).2 o
  have z' := (feas_full.1 z1.1).2
  have z'' : z ≤ (mk p).2 := z1.2.2.2
  have up := z2 x (ok x x1 x2)
  have dn := hW.le z p (feas_full.2 ⟨z', p1, p2⟩)
  simp only [legFirst, if_pos z''] at dn
  have e : C.val i p = f i z + score Z (a, z) (mk p) := z3.symm
  have e' : f i x + score Z (a, x) (mk p) ≤ f i z + score Z (a, z) (mk p) := up
  rw [e, x3]; rw [x3] at dn; omega

/-- **(5) and the start: the birth of a layer.** -/
def legBirthGood : {P // LegBirthGood P} := by
  obtain ⟨P₁, h₁⟩ := legSel
  obtain ⟨P₂, h₂⟩ := soloGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₂.unit n (P₁.unit n κ + 4 * κ) + P₁.unit n κ + 2 * κ := by cheap
  refine ⟨P, fun n κ X z₀ z₁ a b L Z mk f rf ra rc h hX hpd hz hzn hZ hn hZn hm hst hh hf hr h1 h2 h3 => ?_⟩
  have hp := hP n κ
  beta_reduce at hp
  have H : Steep X a b L Z mk f := ⟨hZ, hm, hst, fun p p1 p2 => (hh p p1 p2).1, hr⟩
  have hh' : ∀ p, X.p₀ ≤ p → p ≤ X.p₁ → (h p).val = (mk p).2 ∧ (h p).cost ≤ κ := fun p p1 p2 => (hh p p1 p2).2
  have hL : 1 ≤ L := by
    have o := feas_full.2 (show (X.i₀ ≤ X.i₀ ∧ X.i₀ ≤ X.i₁) ∧ X.x₀ ≤ X.x₀ ∧ X.x₀ ≤ X.x₁ from ⟨⟨le_rfl, hX.names.1⟩, le_rfl, hX.sites.1⟩)
    have := (hr X.i₀ X.x₀ X.x₀ o o le_rfl).2; omega
  have rA := extA_reads (L := L) hm hh' h2
  have rC := extC_reads (L := L) hm hh' h3
  have nm : Names X.i₀ X.i₁ X.x₀ X.x₁ (weightMat X f) fun _ => X.x₀ := ⟨fun i z => ⟨fun k => ⟨(feas_full.1 k).1, (feas_full.1 k).2, (feas_full.1 k).2.1⟩, fun k => feas_full.2 ⟨k.1, k.2.1⟩⟩, fun _ _ _ _ _ => le_rfl,
    fun i t j k it jk o1 o2 => by
      have o1' := feas_full.1 o1; have o2' := feas_full.1 o2
      exact ⟨⟨feas_full.2 ⟨o1'.1, o2'.2⟩, feas_full.2 ⟨o2'.1, o1'.2⟩⟩, rising_full.1 hf i t j k o1'.1.1 it o2'.1.2 o2'.2.1 jk o1'.2.2⟩,
    fun i z o1 o2 => (hr i z (z + 1) o1 o2 (by omega)).1⟩
  obtain ⟨C, hC⟩ := exists_prod (F := weightMat X f) (M := legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk) (lo := X.x₀) (hi := X.x₁) fun i z k => (feas_full.1 k).2
  obtain ⟨D, hD⟩ := exists_prod (F := legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk) (M := legB Z b X.p₀ X.p₁ z₀ z₁ mk) (lo := X.p₀) (hi := X.p₁) fun i z k => k.1.2
  set B : Frame2 := ⟨X.i₀, X.i₁, X.x₀, X.x₁, X.p₀, X.p₁, z₁⟩ with eB
  set S := legSrc rf (fun _ => return X.x₀) ra rc h X.p₀ X.p₁ z₀ with eS
  obtain ⟨c1, ⟨R1, R2⟩, -⟩ := h₁ n κ Z a b z₀ B mk (weightMat X f) (fun _ => X.x₀) rf (fun _ => return X.x₀) ra rc h hZ hn hZn hm ⟨hX.names.2, ⟨hX.sites.1, hX.sites.2.1⟩, hX.pivots, hzn⟩ nm
    ⟨fun i z k => h1 i z k, fun _ _ _ => ⟨rfl, Nat.zero_le _⟩⟩ h2 h3 hh' C D hC hD
  set T := buildLegs S B Z
  obtain ⟨K, eK⟩ : ∃ K, K = legBirthT X z₀ z₁ rf ra rc h L Z := ⟨_, rfl⟩
  have pv : ∀ i p s t, (K.val.pick i p s t).val = orFirst s (T.val.one.read S.src1 B.one i p s t).val ∧ (K.val.pick i p s t).cost = (T.val.one.read S.src1 B.one i p s t).cost := fun i p s t => by
    rw [eK]; exact ⟨rfl, rfl⟩
  have pg : K.val.pick.Good X f (legFirst Z a mk L) (P₁.unit n κ) := fun i p s t k => by
    have q := (R1 i p s t k.1.1 k.1.2 k.2.1.2).1
    have w := first_pick H k q.1
    rw [(pv i p s t).1, (pv i p s t).2]
    exact ⟨w.1, w.2, q.2⟩
  let pick₂ : ℤ → Pick₂ := fun i j q q' => do
    let r ← T.val.two.read (S.src2 B T.val.one) B.two i j q q'
    return match r with
      | none => (q, q)
      | some v => v.2
  let W : ℤ → ℤ → Steps ℤ := fun i p => do
    let r ← K.val.pick i p X.x₀ X.x₁
    scoreT rf (extA ra h L) i p r.1
  have eb : K.val.base = fun i => soloBase (pick₂ i) (W i) (extC rc h L) X.p₀ X.p₁ z₀ z₁ := by simp only [pick₂, W, eK]; rfl
  have base : ∀ i, ∃ V G g u, X.i₀ ≤ i → i ≤ X.i₁ → Top X.right (f i) (legFirst Z a mk L) V ∧
      (K.val.base i).Good (P₂.unit n (P₁.unit n κ + 4 * κ)) (full X.p₀ X.p₁ z₀ z₁) (legSecond Z b mk L) V G g u := fun i => by
    by_cases hi : X.i₀ ≤ i ∧ i ≤ X.i₁
    · obtain ⟨V, hV, -⟩ := exists_top_off hX.sites.1 hX.pivots.1 (f i) (legFirst Z a mk L) (fun _ => 0)
      obtain ⟨G, g, u, q⟩ := h₂ n (P₁.unit n κ + 4 * κ) X.p₀ X.p₁ z₀ z₁ (pick₂ i) (W i) (extC rc h L) V (legSecond Z b mk L) hX.pivots.1 hX.pivots.2 hz hzn (second_rising hZ hn hm hL z₀ z₁)
        (fun p p1 p2 => by
          have k := pg i p X.x₀ X.x₁ ⟨hi, ⟨p1, p2⟩, le_rfl, hX.sites.1, le_rfl⟩
          have w := k.1.1
          rw [winners_wins hV ⟨p1, p2⟩] at w
          have s := scoreT_spec (h1.mono (show κ ≤ 2 * κ by omega)) rA hi ⟨p1, p2⟩ (feas_full.1 w.1).1
          refine ⟨?_, ?_⟩
          · simp only [W, val_bind, s.1]; exact w.2
          · have := k.2.2; have := s.2
            simp only [W, cost_bind]; omega)
        (rC.mono (by omega)) (fun j q q' j1 j2 q1 q2 q3 => by
          have k := (R2 i j q q' hi.1 hi.2 j2).1
          exact ⟨second_pick H hX.sites.1 hi hV (prod_max H hX.sites.1 hi hV hC) ⟨j1, j2⟩ q1 q2 q3 k.1, (show (pick₂ i j q q').cost ≤ P₁.unit n κ from k.2).trans (by omega)⟩)
      exact ⟨V, G, g, u, fun _ _ => ⟨hV, by rw [eb]; exact q⟩⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun i1 i2 => absurd ⟨i1, i2⟩ hi⟩
  choose V G g u hb using base
  have x1 : K.val.X = X := by rw [eK]; rfl
  have x2 : K.val.z₀ = z₀ := by rw [eK]; rfl
  have x3 : K.val.z₁ = z₁ := by rw [eK]; rfl
  have ax : ∀ i, (K.val.base i).lo = X.p₀ ∧ (K.val.base i).hi = X.p₁ ∧ (K.val.base i).x0 = z₀ ∧ (K.val.base i).x1 = z₁ := fun i => by rw [eb]; exact ⟨rfl, rfl, rfl, rfl⟩
  have eR : K.val.right = full X.p₀ X.p₁ z₀ z₁ := by unfold Birth.right; rw [x1, x2, x3]
  have kc : K.cost ≤ P₁.unit n κ * (Z.length + (X.p₁ - X.p₀).toNat + 1) := by
    have : K.cost = T.cost := by rw [eK]; rfl
    rw [this]; exact c1
  show (∃ O : Origin, O.f = f ∧ O.A = legFirst Z a mk L ∧ O.C = legSecond Z b mk L ∧ (legBirthT X z₀ z₁ rf ra rc h L Z).val.Good O n (P.unit n κ)) ∧ _
  rw [← eK]
  refine ⟨⟨⟨f, legFirst Z a mk L, legSecond Z b mk L, V, G, g, u⟩, rfl, rfl, rfl, ?_⟩, x1, x2, x3, rA.mono (by omega), rC.mono (by omega), kc.trans (Nat.mul_le_mul_right _ (by omega))⟩
  have small : K.val.Good ⟨f, legFirst Z a mk L, legSecond Z b mk L, V, G, g, u⟩ n (P₂.unit n (P₁.unit n κ + 4 * κ) + P₁.unit n κ) := {
    slab := by rw [x1]; exact hX
    pivots := by rw [x1]; exact hpd
    ends := by rw [x2, x3]; exact ⟨hz, hzn⟩
    names := by rw [x1]; exact hf
    legs := by rw [x1]; exact first_rising hZ hn hm hL _ _
    pick := by rw [x1]; exact pg.mono (by omega)
    axes := fun i => by rw [x1, x2, x3]; exact ax i
    base := fun i i1 i2 => by
      rw [x1] at i1 i2
      rw [eR]
      have q := (hb i i1 i2).2
      exact { q with
        adm := fun z k => ⟨(q.adm z k).1, (q.adm z k).2.trans (by omega)⟩
        coldB := Cold.Reads.mono' q.coldB (by omega)
        coldG := Cold.Reads.mono' q.coldG (by omega)
        coldU := Cold.Reads.mono' q.coldU (by omega)
        coldZ := ⟨Cold.Reads.mono' q.coldZ.1 (by omega), q.coldZ.2⟩ }
    first := fun i i1 i2 => by
      rw [x1] at i1 i2 ⊢
      exact (hb i i1 i2).1 }
  exact small.mono (by omega)

end RangeLIS.Curve
