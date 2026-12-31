import RangeLIS.Curve.ODivGood

/-!
# O2: the artificial row as a crew of P4 (`LowCrewGood`)

**Paper:** `lem:divider`, `lem:row`.

"They give the initial corrections on ordered segments too": all names begin at the first cut, and there the corrections of ordered segments come from the screen of the inputs by the ordered bisection of H1, `≲ b + k` for `b` segments.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.Pass (Row Desk Crew)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

theorem desk_dearer {ν : Type} {Q : Desk ν} {R : Row} {Note : ℤ → ℤ → ν → Prop} {k κ κ' φ D c P : ℕ} (h : Q.Good R Note k κ φ D c P) (hκ : κ ≤ κ') : Q.Good R Note k κ' φ D c P where
  points L a b := ⟨(h.points L a b).1, (h.points L a b).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hκ) _)⟩
  frozen L a b := ⟨(h.frozen L a b).1, (h.frozen L a b).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hκ) _)⟩
  before i j f := ⟨(h.before i j f).1, (h.before i j f).2.trans hκ⟩
  screen := screen_dearer h.screen hκ le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_right _ hκ) _)

/-- Coalescing every list of a batch. -/
theorem merge_all {α : Type} {g : α → ℤ → ℤ} {lo hi : α → ℤ} {L : List α} {B : List (List Piece)} (h : List.Forall₂ (fun q P => Splits (g q) (hi q) (lo q) P) L B) :
    List.Forall₂ (fun q P => Runs (g q) (lo q) (hi q) P) L (traverseL mergeT B).val ∧ (traverseL mergeT B).cost ≤ tot B + 2 * B.length + 1 := by
  rw [val_traverseL, cost_traverseL]
  refine ⟨List.forall₂_map_right_iff.2 (h.imp fun q P h => (mergeT_spec _ rfl h).1), ?_⟩
  have : (B.map fun P => (mergeT P).cost).sum ≤ tot B + B.length := by
    induction h with
    | nil => simp [tot]
    | @cons q P L B h _ ih =>
      have := (mergeT_spec _ rfl h).2.1
      simp only [tot, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
  omega

/-- The price of the corrections, for each of `N + D + 1`. -/
def firstC (d κ : ℕ) : ℕ := d * (2 * (κ * 5 + κ) + 30 + 6) + d * d * 5 + 1 + d * 5 + 4

theorem firstC_spec {d κ φ ρ N D : ℕ} (h1 : φ ≤ 2 * D) (h2 : ρ ≤ κ * D) : N + 1 + (linesC d N κ φ ρ + (d * (N + 2 * φ) + 2 * N + 1)) ≤ firstC d κ * (N + D + 1) := by
  set Y := N + D + 1 with hY
  have a1 : N + 2 * φ ≤ 5 * Y := by omega
  have a2 : κ * (N + 2 * φ + 1) + ρ ≤ (κ * 5 + κ) * Y := by
    calc _ ≤ κ * (5 * Y) + κ * Y := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (h2.trans (Nat.mul_le_mul_left _ (by omega)))
      _ = _ := by ring
  have a3 : d * (2 * (κ * (N + 2 * φ + 1) + ρ) + 6 * (N + 2 * φ) + 6) ≤ d * ((2 * (κ * 5 + κ) + 30 + 6) * Y) := Nat.mul_le_mul_left _ (by
    have : (2 * (κ * 5 + κ) + 30 + 6) * Y = 2 * ((κ * 5 + κ) * Y) + 30 * Y + 6 * Y := by ring
    omega)
  have a4 : d * d * (N + 2 * φ) ≤ d * d * (5 * Y) := Nat.mul_le_mul_left _ a1
  have a5 : d * (N + 2 * φ) ≤ d * (5 * Y) := Nat.mul_le_mul_left _ a1
  have e : firstC d κ * Y = d * ((2 * (κ * 5 + κ) + 30 + 6) * Y) + d * d * (5 * Y) + Y + d * (5 * Y) + 4 * Y := by unfold firstC; ring
  rw [e]
  unfold linesC
  omega

theorem firstC_mono {d d' κ : ℕ} (h : d ≤ d') : firstC d κ ≤ firstC d' κ := by unfold firstC; gcongr

/-- **The artificial row for P4.** -/
noncomputable def lowCrewGood : {P // LowCrewGood P} := by
  apply Classical.indefiniteDescription
  obtain ⟨P, hP⟩ : Cheap fun n κ => firstC (lg n + 2) (κ + 1) + 2 := by unfold firstC; cheap
  refine ⟨P, fun ν Z Note κ κ' φ D n d c PG Q desk hZ hD hd hn hn' hQ hdesk => ?_⟩
  have h0 := hP n κ'
  beta_reduce at h0
  obtain ⟨o1, o2⟩ := hZ.order
  refine ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun k hk L hL hin => ?_, fun k hk => desk_dearer (hdesk k hk) (Nat.le_add_right _ _)⟩
  cases k with
  | succ k =>
    have : L = [] := List.eq_nil_iff_forall_not_mem.2 fun q hq => by
      have h := (hin q hq).1
      have h1 : Z.a ≤ q.1 := h.1.1
      have h2 : q.1 < Z.a := h.2 0 (Nat.succ_pos _)
      omega
    subst this
    refine ⟨List.Forall₂.nil, ?_⟩
    show 0 + 1 ≤ (κ + P.unit n κ') * (0 + D + 1) + 0
    have : 1 ≤ (κ + P.unit n κ') * (0 + D + 1) := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
    omega
  | zero =>
    have hQ' : Q.Good (full Z.a Z.μ Z.a Z.b) (Z.row.turn 0) κ' (6 * Z.count) (κ' * Z.count) := hQ
    set S := L.map fun q : ℤ × ℤ × ℤ => (⟨q.2.1, q.2.2, q.1⟩ : Line) with hS
    have ql : ∀ q ∈ L, (Z.a ≤ q.1 ∧ q.1 ≤ Z.μ) ∧ Z.a ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ Z.b := fun q hq => (hin q hq).1.1 |> fun h => ⟨h, (hin q hq).2⟩
    obtain ⟨s1, s2, s3⟩ := linesT_spec (turn_good hQ') (d := d + 1) (L := S) (fun s hs => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
        obtain ⟨a1, a2, a3, a4⟩ := ql q hq
        refine ⟨⟨a3, le_rfl⟩, fun x i f => ?_⟩
        unfold Box.Has Line.box at f
        simp only at f
        exact feas_full.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
      (fun s hs => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
        obtain ⟨a1, a2, a3, a4⟩ := ql q hq
        simp only; rw [pow_succ]; omega)
      (by
        rw [hS, List.map_map]
        exact List.pairwise_map.2 (hL.imp fun h => ⟨h.2, h.1⟩))
    set B := linesT Q.turn (d + 1) S with hB
    obtain ⟨m1, m2⟩ := merge_all (g := fun (q : ℤ × ℤ × ℤ) x => Z.row.turn 0 q.1 x) (lo := fun q => q.2.1) (hi := fun q => q.2.2) (L := L) (B := B.val) (by
      rw [hS] at s1
      exact List.forall₂_map_left_iff.1 s1)
    have lS : S.length = L.length := List.length_map _
    have lB : B.val.length = L.length := by rw [← s1.length_eq, lS]
    refine ⟨m1, ?_⟩
    have ec : ((lowCrew Z.a Z.b Q d desk).init 0 L).cost = L.length + 1 + (B.cost + (traverseL mergeT B.val).cost) := by
      show (mapL (fun q : ℤ × ℤ × ℤ => (⟨q.2.1, q.2.2, q.1⟩ : Line)) L).cost + _ = _
      rw [cost_mapL]; rfl
    rw [ec]
    rw [lS] at s2 s3
    have k1 := firstC_spec (d := d + 1) (κ := κ' + 1) (φ := 6 * Z.count) (ρ := κ' * Z.count) (N := L.length) (D := D) (by omega) (Nat.mul_le_mul (by omega) (by omega))
    have k2 : firstC (d + 1) (κ' + 1) ≤ κ + P.unit n κ' := (firstC_mono (show d + 1 ≤ lg n + 2 by omega)).trans (by omega)
    calc _ ≤ L.length + 1 + (linesC (d + 1) L.length (κ' + 1) (6 * Z.count) (κ' * Z.count) + ((d + 1) * (L.length + 2 * (6 * Z.count)) + 2 * L.length + 1)) := by omega
      _ ≤ _ := k1
      _ ≤ (κ + P.unit n κ') * (L.length + D + 1) := Nat.mul_le_mul_right _ k2
      _ ≤ _ := Nat.le_add_right _ _

end RangeLIS.Curve.Low
