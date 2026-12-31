import RangeLIS.Short.QueryJoin
import RangeLIS.Curve.ESelPParts
import RangeLIS.Curve.OLifeGood

/-!
# lem:query: one layer

**Paper:** `lem:query`, "High term of a crossing unit".

* **`small_ok`**: "`W ≤ ℓ_*` … we take the largest sum".
* **`large_ok`**: "`W > ℓ_*`": `A₀`, `C₀` are the legs when the selectors were built, `A₁`, `C₁` those at the last save, `A`, `C` those of now.  The changes from `A₀` to `A₁` are the sums of the finished periods `H` (`Told`), with `c` events together.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open Pass (Term)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Sel (movedCost)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve (Screen Line linesT sumScreen sumGood matSum countSum Masks Exact full linesC linesT_spec feas_full LOk)
open RangeLIS.Curve.Low (addScreen add_good)
open RangeLIS.Curve.Rates (Geo Scores Built Room Largest part_spec partT rc)

variable {t : Term} {l : LayerView} {x z : ℤ} {A₀ C₀ A₁ C₁ A C : Mat}

/-- The heights of the pivots. -/
def ht (l : LayerView) (p : ℤ) : ℤ := (l.mk' p).2

/-- The pivots that are eligible for `(x, z)`. -/
def Fit (l : LayerView) (x z p : ℤ) : Prop := (1 ≤ p ∧ p ≤ l.W) ∧ ht l p ∈ Set.Icc x z

theorem one_row (x : ℤ) (ps : List ℤ) (h : ps.Pairwise (· < ·)) : Curve.OrderedPts (ps.map fun p => (x, p)) := List.pairwise_map.2 (h.imp fun h => ⟨le_rfl, h.le⟩)
theorem one_col (z : ℤ) (ps : List ℤ) (h : ps.Pairwise (· < ·)) : Curve.OrderedPts (ps.map fun p => (p, z)) := List.pairwise_map.2 (h.imp fun h => ⟨h.le, le_rfl⟩)

/-- **`W ≤ ℓ_*`.** -/
theorem small_ok {ω κ φ ρ : ℕ} (hx : t.X₀ ≤ x ∧ x ≤ t.X₁) (hz : t.C₀ ≤ z ∧ z ≤ t.C₁)
    (rA : Curve.Entry.Reads l.fst.old (full t.X₀ t.X₁ 1 l.W) A₁ ω) (rC : Curve.Entry.Reads l.snd.old (full 1 l.W t.C₀ t.C₁) C₁ ω)
    (dA : l.fst.diff.Good (full t.X₀ t.X₁ 1 l.W) (fun x p => A x p - A₁ x p) κ φ ρ) (dC : l.snd.diff.Good (full 1 l.W t.C₀ t.C₁) (fun p z => C p z - C₁ p z) κ φ ρ) :
    Largest (Fit l x z) (fun p => A x p + C p z) (smallT l x z).val ∧ (smallT l x z).cost ≤ (2 * κ + 2 * ω + 4) * (l.ps.size + 1) + 2 * ρ := by
  obtain ⟨n1, n2, n3, n4⟩ := nums_ok l.ps.size 1
  obtain ⟨ps, hps⟩ : ∃ ps, ps = (numsT l.ps.size 1).val := ⟨_, rfl⟩
  rw [← hps] at n1 n2 n3
  have mem : ∀ p, p ∈ ps ↔ 1 ≤ p ∧ p ≤ l.W := fun p => by rw [n2 p]; unfold LayerView.W; omega
  obtain ⟨a1, a2⟩ := dA.points (ps.map fun p => (x, p)) (fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact feas_full.2 ⟨hx, (mem p).1 hp⟩) (one_row x ps n3)
  obtain ⟨c1, c2⟩ := dC.points (ps.map fun p => (p, z)) (fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact feas_full.2 ⟨(mem p).1 hp, hz⟩) (one_col z ps n3)
  rw [List.map_map] at a1 c1
  rw [List.length_map, n1] at a2 c2
  obtain ⟨b1, b2⟩ := best_ok (E := fun p => 1 ≤ p ∧ p ≤ l.W) (l := l) (x := x) (z := z) (A := fun p => A₁ x p) (C := fun p => C₁ p z) (a := fun p => A x p - A₁ x p) (c := fun p => C p z - C₁ p z) (ω := ω)
    (fun p _ _ hp => rA x p (feas_full.2 ⟨hx, hp⟩)) (fun p _ _ hp => rC p z (feas_full.2 ⟨hp, hz⟩)) ps fun p hp => (mem p).1 hp
  have e1 : (smallT l x z).val = (bestT l x z ps (ps.map fun p => A x p - A₁ x p) (ps.map fun p => C p z - C₁ p z)).val := by
    unfold smallT
    simp only [val_bind, val_mapL, ← hps]
    rw [a1, c1]; rfl
  have e2 : (smallT l x z).cost = (l.ps.size + 1) + ((l.ps.size + 1) + ((l.ps.size + 1) + ((l.fst.diff.points (ps.map fun p => (x, p))).cost + ((l.snd.diff.points (ps.map fun p => (p, z))).cost +
      (bestT l x z ps (ps.map fun p => A x p - A₁ x p) (ps.map fun p => C p z - C₁ p z)).cost)))) := by
    unfold smallT
    simp only [val_bind, cost_bind, val_mapL, cost_mapL, ← hps, n1, n4]
    rw [a1, c1]; rfl
  rw [e1, e2]
  rw [n1] at b2
  refine ⟨largest_congr b1 (fun p => ?_) fun p _ => by ring, ?_⟩
  · rw [mem p]; rfl
  · have : (2 * κ + 2 * ω + 4) * (l.ps.size + 1) = 2 * (κ * (l.ps.size + 1)) + (2 * ω + 1) * l.ps.size + 2 * ω + 3 * l.ps.size + 4 := by ring
    omega

/-- **The finished periods** for one leg: exact tests of the changes, with `c` events together. -/
def Told (S : BelowHalf.Meet.Shape) (B₀ B₁ : Mat) (ω c : ℕ) (ts : List Curve.BoxTest) : Prop :=
  ∃ Ds : List (Mat × ℕ), List.Forall₂ (fun t D => Exact t S D.1 ω ∧ Masks S D.2 D.1 ∧ 1 ≤ D.2) ts Ds ∧ countSum Ds ≤ c ∧ ∀ p j, S.Feas p j → B₁ p j = B₀ p j + matSum Ds p j

theorem screen_congr {S : BelowHalf.Meet.Shape} {D D' : Mat} {Q : Screen} {κ φ ρ φ' ρ' : ℕ} (h : Q.Good S D κ φ ρ) (e : ∀ p j, S.Feas p j → D' p j = D p j) (hφ : φ ≤ φ') (hρ : ρ ≤ ρ') : Q.Good S D' κ φ' ρ' where
  points L hL ho := by
    obtain ⟨a, b⟩ := h.points L hL ho
    exact ⟨a.trans (List.map_congr_left fun y hy => (e _ _ (hL y hy)).symm), by omega⟩
  test L hL ho := by
    obtain ⟨a, b, c⟩ := h.test L hL ho
    refine ⟨?_, b.trans hφ, by omega⟩
    exact (Curve.forall₂_mem a).imp fun bx o ⟨hb, g⟩ c hc p j hp => (e p j ((hL bx hb).2 p j hp)).trans (g c hc p j hp)

/-- "`Lemma history` screens all these periods together", and the helper for the time since the last save. -/
theorem both_ok {n ω c κ φ ρ : ℕ} {r₀ r₁ c₀ c₁ : ℤ} (hr : r₀ ≤ r₁ ∧ r₁ - r₀ ≤ n) (hc : c₀ ≤ c₁ ∧ c₁ - c₀ ≤ n) {B₀ B₁ B : Mat} {ts : List Curve.BoxTest} (T : Told (full r₀ r₁ c₀ c₁) B₀ B₁ ω c ts) {Q : Screen}
    (hQ : Q.Good (full r₀ r₁ c₀ c₁) (fun p j => B p j - B₁ p j) κ φ ρ) :
    (addScreen (sumScreen ts) Q).Good (full r₀ r₁ c₀ c₁) (fun p j => B p j - B₀ p j) (sumGood.1.unit n ω + κ + 1) (2 * c + φ) (sumGood.1.unit n ω * c + ρ) := by
  obtain ⟨Ds, h1, h2, h3⟩ := T
  refine screen_congr (add_good (sumGood.2 n ω r₀ r₁ c₀ c₁ ts Ds hr.1 hr.2 hc.1 hc.2 h1) hQ) (fun p j f => ?_) (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _)
  rw [h3 p j f]; ring

/-- The price of a question to one layer. -/
def layerC (n d ω κ c φ ρ : ℕ) : ℕ :=
  2 * linesC d 1 (sumGood.1.unit n ω + κ + 2) (2 * c + φ) (sumGood.1.unit n ω * c + ρ) + (2 * (1 + movedCost n (rc n ω)) + 1) * (2 * (d * (1 + 2 * (2 * c + φ)))) + 1

/-- **`W > ℓ_*`.** -/
theorem large_ok {b : LayerView × Curve.Rates.Selector} {H : List LayerView} {n d ω κ φ ρ c Λ : ℕ} (hω : 1 ≤ ω) (hx : t.X₀ ≤ x ∧ x ≤ t.X₁) (hz : t.C₀ ≤ z ∧ z ≤ t.C₁) (hps : b.1.ps = l.ps) (W1 : 1 ≤ l.W)
    (G : (geoOf t l.W).Ok (ht l)) (Sc : Scores (geoOf t l.W) (ht l) A₀ C₀ Λ) (Rm : Room (geoOf t l.W) n) (B : Built (geoOf t l.W) (ht l) A₀ C₀ n b.2.m b.2.low b.2.up)
    (hd : 2 * (l.W - 1) + 2 ≤ 2 ^ d)
    (rA : Curve.Entry.Reads b.1.fst.old (full t.X₀ t.X₁ 1 l.W) A₀ ω) (rC : Curve.Entry.Reads b.1.snd.old (full 1 l.W t.C₀ t.C₁) C₀ ω)
    (tA : Told (full t.X₀ t.X₁ 1 l.W) A₀ A₁ ω c (H.map fun h => h.fst.flat)) (tC : Told (full 1 l.W t.C₀ t.C₁) C₀ C₁ ω c (H.map fun h => h.snd.flat))
    (dA : l.fst.diff.Good (full t.X₀ t.X₁ 1 l.W) (fun x p => A x p - A₁ x p) κ φ ρ) (dC : l.snd.diff.Good (full 1 l.W t.C₀ t.C₁) (fun p z => C p z - C₁ p z) κ φ ρ) :
    Largest (Fit l x z) (fun p => A x p + C p z) (largeT d t l b H x z).val ∧ (largeT d t l b H x z).cost ≤ 2 * (H.length + 1) + layerC n d ω κ c φ ρ := by
  have xx : t.X₀ ≤ t.X₁ ∧ t.X₁ - t.X₀ ≤ n := ⟨hx.1.trans hx.2, Rm.X⟩
  have zz : t.C₀ ≤ t.C₁ ∧ t.C₁ - t.C₀ ≤ n := ⟨hz.1.trans hz.2, Rm.Z⟩
  have ww : (1 : ℤ) ≤ l.W ∧ l.W - 1 ≤ n := ⟨W1, by have := Rm.r; simp only [geoOf] at this; omega⟩
  have qA := Curve.turn_good (both_ok xx ww tA dA)
  have qC := both_ok ww zz tC dC
  obtain ⟨u1, u2, u3⟩ := linesT_spec qA (d := d) (L := [⟨1, l.W, x⟩]) (by
    intro s hs; rw [List.mem_singleton] at hs; subst hs
    exact ⟨⟨W1, le_rfl⟩, fun p j h => feas_full.2 ⟨h.1, by have := h.2; simp only [Line.box] at this; omega⟩⟩) (by
    intro s hs; rw [List.mem_singleton] at hs; subst hs; exact hd) (List.pairwise_singleton _ _)
  obtain ⟨v1, v2, v3⟩ := linesT_spec qC (d := d) (L := [⟨1, l.W, z⟩]) (by
    intro s hs; rw [List.mem_singleton] at hs; subst hs
    exact ⟨⟨W1, le_rfl⟩, fun p j h => feas_full.2 ⟨h.1, by have := h.2; simp only [Line.box] at this; omega⟩⟩) (by
    intro s hs; rw [List.mem_singleton] at hs; subst hs; exact hd) (List.pairwise_singleton _ _)
  obtain ⟨Ps, hPs⟩ : ∃ Ps, Ps = (linesT (addScreen (sumScreen (H.map fun h => h.fst.flat)) l.fst.diff).turn d [⟨1, l.W, x⟩]).val := ⟨_, rfl⟩
  obtain ⟨Qs, hQs⟩ : ∃ Qs, Qs = (linesT (addScreen (sumScreen (H.map fun h => h.snd.flat)) l.snd.diff) d [⟨1, l.W, z⟩]).val := ⟨_, rfl⟩
  rw [← hPs] at u1 u2
  rw [← hQs] at v1 v2
  obtain ⟨P, rfl, hP⟩ : ∃ P, Ps = [P] ∧ LOk (Curve.flip fun p j => A p j - A₀ p j) ⟨1, l.W, x⟩ P := by
    cases u1 with | cons a b => cases b; exact ⟨_, rfl, a⟩
  obtain ⟨Q, rfl, hQ⟩ : ∃ Q, Qs = [Q] ∧ LOk (fun p j => C p j - C₀ p j) ⟨1, l.W, z⟩ Q := by
    cases v1 with | cons a b => cases b; exact ⟨_, rfl, a⟩
  have eW : b.1.W = l.W := by unfold LayerView.W; rw [hps]
  have eh : ∀ p, (b.1.mk' p).2 = ht l p := fun p => by unfold ht LayerView.mk'; rw [hps]
  have reads : (legsOf b.1).Reads (geoOf t l.W) (ht l) A₀ C₀ ω := by
    refine ⟨fun p _ _ => ⟨eh p, hω⟩, fun x' p h => rA x' p (feas_full.2 ⟨h.1, h.2.1⟩), fun p j h => rC p j (feas_full.2 ⟨h.1, h.2.1⟩)⟩
  have part : ∀ a a', 1 ≤ a → a ≤ a' → a' ≤ l.W → Largest (fun p => (a ≤ p ∧ p ≤ a') ∧ ht l p ∈ Set.Icc x z) (fun p => A₀ x p + C₀ p z) (partT (legsOf b.1) (geoOf t b.1.W) b.2 x z a a').val ∧
      (partT (legsOf b.1) (geoOf t b.1.W) b.2 x z a a').cost ≤ 2 * (1 + movedCost n (rc n ω)) := fun a a' h1 h2 h3 => by
    rw [eW]
    obtain ⟨p1, p2⟩ := part_spec (e := 0) (f := 0) (a := a) (b := a') G Sc Sc Rm B reads hx.1 hx.2 hz.1 hz.2 fun k _ _ => ⟨fun _ => (add_zero _).symm, fun _ => (add_zero _).symm⟩
    refine ⟨largest_congr p1 (fun p => ⟨fun h => ⟨h.1, ⟨by omega, by show p ≤ l.W; omega⟩, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩) fun _ _ => rfl, p2⟩
  have len : P.length + Q.length ≤ 2 * (d * (1 + 2 * (2 * c + φ))) := by
    have a : Curve.tot [P] = P.length := by simp [Curve.tot]
    have b : Curve.tot [Q] = Q.length := by simp [Curve.tot]
    rw [a] at u2; rw [b] at v2
    simp only [List.length_singleton] at u2 v2
    omega
  obtain ⟨j1, j2⟩ := join_ok part _ 1 P Q len le_rfl (from_splits hP) (from_splits hQ)
  have e1 : (largeT d t l b H x z).val = (joinT (partT (legsOf b.1) (geoOf t b.1.W) b.2 x z) 1 P Q).val := by
    unfold largeT
    simp only [val_bind, val_mapL, ← hPs, ← hQs, List.headD_cons]
  have e2 : (largeT d t l b H x z).cost = (H.length + 1) + ((H.length + 1) + ((linesT (addScreen (sumScreen (H.map fun h => h.fst.flat)) l.fst.diff).turn d [⟨1, l.W, x⟩]).cost +
      ((linesT (addScreen (sumScreen (H.map fun h => h.snd.flat)) l.snd.diff) d [⟨1, l.W, z⟩]).cost + (joinT (partT (legsOf b.1) (geoOf t b.1.W) b.2 x z) 1 P Q).cost))) := by
    unfold largeT
    simp only [val_bind, cost_bind, val_mapL, cost_mapL, ← hPs, ← hQs, List.headD_cons]
  rw [e1, e2]
  refine ⟨largest_congr j1 (fun p => Iff.rfl) fun p _ => ?_, ?_⟩
  · simp only [Curve.flip]; ring
  · have mono : linesC d 1 (sumGood.1.unit n ω + κ + 1) (2 * c + φ) (sumGood.1.unit n ω * c + ρ) ≤ linesC d 1 (sumGood.1.unit n ω + κ + 2) (2 * c + φ) (sumGood.1.unit n ω * c + ρ) := by
      unfold linesC; gcongr; omega
    simp only [List.length_singleton] at u3 v3
    unfold layerC
    have u3' : (linesT (addScreen (sumScreen (H.map fun h => h.fst.flat)) l.fst.diff).turn d [⟨1, l.W, x⟩]).cost ≤ linesC d 1 (sumGood.1.unit n ω + κ + 2) (2 * c + φ) (sumGood.1.unit n ω * c + ρ) := u3
    omega

end RangeLIS.Short.Query
