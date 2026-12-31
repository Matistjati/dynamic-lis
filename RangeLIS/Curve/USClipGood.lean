import RangeLIS.Curve.USClipPick

/-!
# The birth of a layer for inputs with clips: `clipBirthGood`

**Paper:** `lem:joint`, `lem:layer-solvers`.

`ClipBirthGood` is `LegBirthGood` ((5) of R) with a clip `lo i` for every input.  Differences between the two:

* `L` is more than the range of the genuine weights only (`Bent.grow`); the slope `Λ` below the clips is a separate number, more than `L` and every score.
* The clips do not decrease with the names; they are inside the sites (a clip outside is moved to the nearer end).
* The sites are not after the terminals, `x₁ ≤ z₀`, as in a high cell.
* The marks may be lower than the first site.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps WaveLIS
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Ord (PMat IsProd offer exists_prod)
open RangeLIS.BelowHalf.Sel (Marks MatReads legA legB legSel LegSel Names NameReads Right IsAnswer within Frame2 legSrc buildLegs)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

/-- **(5): the birth, for inputs with clips.** -/
def ClipBirthGood (P : Price) : Prop := ∀ (n κ : ℕ) (X : Slab) (z₀ z₁ a b Λ L : ℤ) (Z : List Point) (mk : ℤ → Point) (f : Mat) (lo : ℤ → ℤ) (rf ra rc : Entry) (low h : ℤ → Steps ℤ), X.Good n → X.p₁ - X.p₀ < 2 ^ X.d →
  z₀ ≤ z₁ → z₁ - z₀ ≤ n → X.x₁ ≤ z₀ → (Z.map Prod.snd).Nodup → Z.length ≤ n → ClipFit X a b Λ L Z mk f lo → (∀ i k, X.i₀ ≤ i → i ≤ k → k ≤ X.i₁ → lo i ≤ lo k) →
  (∀ p, X.p₀ ≤ p → p ≤ X.p₁ → (h p).val = (mk p).2 ∧ (h p).cost ≤ κ) → (∀ i, X.i₀ ≤ i → i ≤ X.i₁ → (low i).val = lo i ∧ (low i).cost ≤ κ) → Rising X.left f → rf.Reads X.left f κ →
  MatReads ra κ (legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk) → MatReads rc κ (legB Z b X.p₀ X.p₁ z₀ z₁ mk) → let K := clipBirthT X z₀ z₁ rf low ra rc h L Z
    (∃ O : Origin, O.f = f ∧ O.A = legFirst Z a mk L ∧ O.C = legSecond Z b mk L ∧ K.val.Good O n (P.unit n κ)) ∧ K.val.X = X ∧ K.val.z₀ = z₀ ∧ K.val.z₁ = z₁ ∧
      (extA ra h L).Reads X.right (legFirst Z a mk L) (P.unit n κ) ∧ (extC rc h L).Reads (full X.p₀ X.p₁ z₀ z₁) (legSecond Z b mk L) (P.unit n κ) ∧
      K.cost ≤ P.unit n κ * (Z.length + (X.p₁ - X.p₀).toNat + 1)

/-- **(5) and the start: the birth of a layer, for inputs with clips.** -/
def clipBirthGood : {P // ClipBirthGood P} := by
  obtain ⟨P₁, h₁⟩ := legSel
  obtain ⟨P₂, h₂⟩ := soloGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₂.unit n (P₁.unit n κ + (lg n * (P₁.unit n κ + 5 * κ + 1) + 1 + 5 * (P₁.unit n κ + 5 * κ))) + P₁.unit n κ + 3 * κ := by cheap
  refine ⟨P, fun n κ X z₀ z₁ a b Λ L Z mk f lo rf ra rc low h hX hpd hz hzn hxz hn hZn H hlo hh hl hf h1 h2 h3 => ?_⟩
  have hp := hP n κ
  beta_reduce at hp
  obtain ⟨κ₂, e₂⟩ : ∃ k, k = P₁.unit n κ + (lg n * (P₁.unit n κ + 5 * κ + 1) + 1 + 5 * (P₁.unit n κ + 5 * κ)) := ⟨_, rfl⟩
  rw [← e₂] at hp
  have hZ := H.sorted
  have hm := H.marks
  have hh' := hh
  have hL : 1 ≤ L := (H.bent X.i₀ le_rfl hX.names.1).L_pos
  have rA := extA_reads (L := L) hm hh' h2
  have rC := extC_reads (L := L) hm hh' h3
  have nm : Names X.i₀ X.i₁ X.x₀ X.x₁ (clipMat X f lo) lo := ⟨fun i z => ⟨fun k => ⟨(feas_full.1 k.1).1, (feas_full.1 k.1).2, k.2⟩, fun k => ⟨feas_full.2 ⟨k.1, k.2.1⟩, k.2.2⟩⟩, hlo,
    fun i t j k it jk o1 o2 => by
      have o1' := feas_full.1 o1.1; have o2' := feas_full.1 o2.1
      have m := hlo i t o1'.1.1 it o2'.1.2
      exact ⟨⟨⟨feas_full.2 ⟨o1'.1, o2'.2⟩, m.trans o2.2⟩, ⟨feas_full.2 ⟨o2'.1, o1'.2⟩, o2.2.trans jk⟩⟩, rising_full.1 hf i t j k o1'.1.1 it o2'.1.2 o2'.2.1 jk o1'.2.2⟩,
    fun i z o1 o2 => ((H.bent i (feas_full.1 o1.1).1.1 (feas_full.1 o1.1).1.2).grow z (z + 1) o1.2 (by omega) (feas_full.1 o2.1).2.2).1⟩
  obtain ⟨C, hC⟩ := exists_prod (F := clipMat X f lo) (M := legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk) (lo := X.x₀) (hi := X.x₁) fun i z k => (feas_full.1 k.1).2
  obtain ⟨D, hD⟩ := exists_prod (F := legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk) (M := legB Z b X.p₀ X.p₁ z₀ z₁ mk) (lo := X.p₀) (hi := X.p₁) fun i z k => k.1.2
  set B : Frame2 := ⟨X.i₀, X.i₁, X.x₀, X.x₁, X.p₀, X.p₁, z₁⟩ with eB
  set S := legSrc rf low ra rc h X.p₀ X.p₁ z₀ with eS
  obtain ⟨c1, ⟨R1, R2⟩, -⟩ := h₁ n κ Z a b z₀ B mk (clipMat X f lo) lo rf low ra rc h hZ hn hZn hm ⟨hX.names.2, ⟨hX.sites.1, hX.sites.2.1⟩, hX.pivots, hzn⟩ nm
    ⟨fun i z k => h1 i z k.1, hl⟩ h2 h3 hh' C D hC hD
  set T := buildLegs S B Z
  obtain ⟨K, eK⟩ : ∃ K, K = clipBirthT X z₀ z₁ rf low ra rc h L Z := ⟨_, rfl⟩
  have pv : ∀ i p s t, (K.val.pick i p s t).val = (sitesT low i s t (T.val.one.read S.src1 B.one i p s t).val).val ∧
      (K.val.pick i p s t).cost = (T.val.one.read S.src1 B.one i p s t).cost + (sitesT low i s t (T.val.one.read S.src1 B.one i p s t).val).cost := fun i p s t => by rw [eK]; exact ⟨rfl, rfl⟩
  have pg : K.val.pick.Good X f (legFirst Z a mk L) (P₁.unit n κ + κ) := fun i p s t k => by
    have q := (R1 i p s t k.1.1 k.1.2 k.2.1.2).1
    have w := sites_pick H hl k q.1
    rw [(pv i p s t).1, (pv i p s t).2]
    exact ⟨w.1, w.2.1, Nat.add_le_add q.2 w.2.2⟩
  let W : ℤ → ℤ → Steps ℤ := fun i p => do
    let r ← K.val.pick i p X.x₀ X.x₁
    scoreT rf (extA ra h L) i p r.1
  let pick₂ : ℤ → Pick₂ := fun i j q q' => do
    let r ← T.val.two.read (S.src2 B T.val.one) B.two i j q q'
    pivotsT low (W i) (extC rc h L) h i j q q' r
  have eb : K.val.base = fun i => soloBase (pick₂ i) (W i) (extC rc h L) X.p₀ X.p₁ z₀ z₁ := by simp only [pick₂, W, eK]; rfl
  have wi : ∀ i, X.i₀ ≤ i ∧ i ≤ X.i₁ → ∀ V, Top X.right (f i) (legFirst Z a mk L) V → ∀ p, X.p₀ ≤ p → p ≤ X.p₁ → (W i p).val = V p ∧ (W i p).cost ≤ P₁.unit n κ + 5 * κ := fun i hi V hV p p1 p2 => by
    have k := pg i p X.x₀ X.x₁ ⟨hi, ⟨p1, p2⟩, le_rfl, hX.sites.1, le_rfl⟩
    have w := k.1.1
    rw [winners_wins hV ⟨p1, p2⟩] at w
    have s := scoreT_spec (h1.mono (show κ ≤ 2 * κ by omega)) rA hi ⟨p1, p2⟩ (feas_full.1 w.1).1
    refine ⟨?_, ?_⟩
    · simp only [W, val_bind, s.1]; exact w.2
    · have := k.2.2; have := s.2
      simp only [W, cost_bind]; omega
  have base : ∀ i, ∃ V G g u, X.i₀ ≤ i → i ≤ X.i₁ → Top X.right (f i) (legFirst Z a mk L) V ∧
      (K.val.base i).Good (P₂.unit n κ₂) (full X.p₀ X.p₁ z₀ z₁) (legSecond Z b mk L) V G g u := fun i => by
    by_cases hi : X.i₀ ≤ i ∧ i ≤ X.i₁
    · obtain ⟨V, hV, -⟩ := exists_top_off hX.sites.1 hX.pivots.1 (f i) (legFirst Z a mk L) (fun _ => 0)
      obtain ⟨G, g, u, q⟩ := h₂ n κ₂ X.p₀ X.p₁ z₀ z₁ (pick₂ i) (W i) (extC rc h L) V (legSecond Z b mk L) hX.pivots.1 hX.pivots.2 hz hzn (second_rising hZ hn hm hL z₀ z₁)
        (fun p p1 p2 => ⟨(wi i hi V hV p p1 p2).1, (wi i hi V hV p p1 p2).2.trans (by omega)⟩)
        (rC.mono (by omega)) (fun j q q' j1 j2 q1 q2 q3 => by
          have k := (R2 i j q q' hi.1 hi.2 j2).1
          have w := pivots_pick (κ := P₁.unit n κ + 5 * κ) H hX.pivots.2 (fun i i1 i2 => ⟨(hl i i1 i2).1, (hl i i1 i2).2.trans (by omega)⟩) (fun p p1 p2 => ⟨(hh p p1 p2).1, (hh p p1 p2).2.trans (by omega)⟩)
            (rC.mono (by omega)) hi hV (wi i hi V hV) hC ⟨j1, j2⟩ (hxz.trans j1) q1 q2 q3 k.1
          exact ⟨w.1, by rw [e₂]; exact Nat.add_le_add k.2 w.2⟩)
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
  show (∃ O : Origin, O.f = f ∧ O.A = legFirst Z a mk L ∧ O.C = legSecond Z b mk L ∧ (clipBirthT X z₀ z₁ rf low ra rc h L Z).val.Good O n (P.unit n κ)) ∧ _
  rw [← eK]
  refine ⟨⟨⟨f, legFirst Z a mk L, legSecond Z b mk L, V, G, g, u⟩, rfl, rfl, rfl, ?_⟩, x1, x2, x3, rA.mono (by omega), rC.mono (by omega), kc.trans (Nat.mul_le_mul_right _ (by omega))⟩
  have small : K.val.Good ⟨f, legFirst Z a mk L, legSecond Z b mk L, V, G, g, u⟩ n (P₂.unit n κ₂ + P₁.unit n κ + κ) := {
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
