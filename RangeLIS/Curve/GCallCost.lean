import RangeLIS.Curve.GReadsGood

/-!
# One group: what the arrays of a call cost

**Paper:** `lem:group-points`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.High (sumL sumL_le sumL_const sumL_add)
open RangeLIS.Curve.Pass (Probe)
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K3 (wide_spec)

variable {σ τ α : Type} {N : Nums} {V : View σ τ} {G : Stand σ τ} {Φ : Family} {M : Mat} {n k r q miss κ B : ℕ} {L : List Probe}

/-- The corrections of the requests in arrays. -/
theorem corr_cost (hL : Listed Φ M L) : (traverseL (fun p : Probe => do let R ← mergeT p.runs; toArrayL R) L).cost ≤ (L.map Φ.weight).sum + 4 * L.length + 1 := by
  rw [cost_traverseL]
  have : (L.map fun p : Probe => (do let R ← mergeT p.runs; toArrayL R : Steps (Array Piece)).cost).sum ≤ sumL L fun p => Φ.weight p + 3 := by
    refine sumL_le fun p hp => ?_
    have a := hL.asked p hp
    obtain ⟨m1, m2, -⟩ := mergeT_spec _ rfl a.runs
    have := runs_length a.sites.2.1 m1
    simp only [cost_bind, cost_toArrayL]
    unfold Family.weight; omega
  rw [sumL_add, sumL_const] at this
  change _ ≤ (L.map Φ.weight).sum + _ at this
  omega

/-- The cost of `callT`, part by part. -/
theorem callT_parts (N : Nums) (V : View σ τ) (L : List Probe) :
    let H := walkT V.high CellS.box 0 [] none 0 (L.map Probe.j)
    let O := walkT V.low LowS.box 0 [] none 0 (L.map Probe.j)
    let A := seenT L.toArray H.val.1
    (callT N V L).cost = (L.length + 1) + (traverseL (fun p : Probe => do let R ← mergeT p.runs; toArrayL R) L).cost + (L.length + 1) + (L.length + 1) + H.cost + O.cost + A.cost + (A.val.length + 1) + (O.val.1.length + 1) + (O.val.1.length + 1) +
      (O.val.2.length + 1) + (DynLIS.CubeBlock.K3.wide (max A.val.length O.val.1.length)).cost + (mostT H.val.2).cost := by
  intro H O A
  have e : A.val.toArray.size = A.val.length := by simp
  simp only [callT, val_bind, cost_bind, cost_pure, val_toArrayL, cost_toArrayL, cost_mapL, val_mapL, val_traverseL, List.length_map, List.size_toArray]
  change _ + (_ + (_ + (_ + (H.cost + (O.cost + (A.cost + (_ + (_ + (_ + (_ + (_ + (_ + 0)))))))))))) = _
  ring

theorem lg_small (m : ℕ) : lg m ≤ m + 2 := DynLIS.CubeBlock.K3.lg_le_of_lt Nat.lt_two_pow_self

/-- The sum of the parts. -/
theorem call_fit {b w κ r g cw Q H O S A₁ O₁ O₂ H₂ Wd Ms lb : ℕ} (hQ : Q ≤ w + 4 * b + 1) (hH : H ≤ cw * (κ + r + 1) * (b + 1)) (hO : O ≤ cw * (κ + r + 1) * (b + 1)) {h₁ : ℕ} (hh : h₁ ≤ r * b)
    (hS : S ≤ (lb + 2 * r + 7) * h₁ + 3) (hl : lb ≤ g + 1) (hA : A₁ ≤ r * (r * b)) (hO₁ : O₁ ≤ r * b) (hO₂ : O₂ = b) (hH₂ : H₂ = b) (hW : Wd ≤ A₁ + O₁ + 4) (hM : Ms ≤ (r * (r + 3) + 3) * H₂ + 1) :
    (b + 1) + Q + (b + 1) + (b + 1) + H + O + S + (A₁ + 1) + (O₁ + 1) + (O₁ + 1) + (O₂ + 1) + Wd + Ms ≤ (40 + 2 * cw) * (g + 1) * (κ + r + 1) ^ 3 * (b + w + 1) := by
  rw [hH₂] at hM
  rw [hO₂]
  set u := κ + r + 1 with hu
  have ru : r ≤ u := by omega
  have u1 : 1 ≤ u := by omega
  set X := (g + 1) * u ^ 3 * (b + w + 1) with hX
  have p1 : b + w + 1 ≤ X := Nat.le_mul_of_pos_left _ (by positivity)
  have p2 : u * (b + 1) ≤ X := by
    refine Nat.mul_le_mul ?_ (by omega)
    calc u = 1 * u ^ 1 := by ring
      _ ≤ (g + 1) * u ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right u1 (by norm_num))
  have p3 : r * (r * b) ≤ X := by
    calc r * (r * b) ≤ u * (u * (b + w + 1)) := by gcongr; omega
      _ = 1 * u ^ 2 * (b + w + 1) := by ring
      _ ≤ (g + 1) * u ^ 3 * (b + w + 1) := by gcongr <;> omega
  have p4 : r * b ≤ X := (Nat.mul_le_mul ru (by omega)).trans p2
  have p5 : (lb + 2 * r + 7) * h₁ ≤ 10 * X := by
    calc _ ≤ (g + 1 + 2 * r + 7) * (r * b) := Nat.mul_le_mul (by omega) hh
      _ ≤ (10 * ((g + 1) * u)) * (u * (b + w + 1)) := by
        refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ru (by omega))
        have : g + 1 ≤ (g + 1) * u := Nat.le_mul_of_pos_right _ u1
        have : u ≤ (g + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
        omega
      _ = 10 * ((g + 1) * u ^ 2 * (b + w + 1)) := by ring
      _ ≤ _ := by rw [hX]; gcongr <;> omega
  have p6 : (r * (r + 3) + 3) * b ≤ 7 * X := by
    calc _ = r * (r * b) + 3 * (r * b) + 3 * b := by ring
      _ ≤ _ := by omega
  have p7 : cw * u * (b + 1) ≤ cw * X := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ p2
  have fin : (40 + 2 * cw) * (g + 1) * u ^ 3 * (b + w + 1) = 40 * X + 2 * (cw * X) := by rw [hX]; ring
  rw [fin]
  omega

/-- **The arrays of a call** cost a power of `κ + r + 1` for each request and each run. -/
theorem callT_cost : ∃ c : ℕ, ∀ (σ τ : Type) (N : Nums) (V : View σ τ) (G : Stand σ τ) (Φ : Family) (M : Mat) (n k r q miss κ B : ℕ) (L : List Probe),
    Base N V G Φ M n k r q miss κ B → Listed Φ M L → L.length ≤ 2 * n + 1 →
    (callT N V L).cost ≤ c * (lg n + 1) * (κ + r + 1) ^ 3 * (L.length + (L.map Φ.weight).sum + 1) := by
  obtain ⟨cw, W⟩ := walkGood
  refine ⟨40 + 2 * cw, fun σ τ N V G Φ M n k r q miss κ B L hB hL hl => ?_⟩
  have hv := hB.view
  have ex := hB.exits hL
  have up := hL.exits_up
  have few := fun j hj => hv.few j (ex j hj).1 (ex j hj).2
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := W (CellS σ τ) V.high CellS.box G.cells r κ (L.map Probe.j) up fun j hj =>
    ⟨(hv.high j (ex j hj).1 (ex j hj).2).1, (hv.high j (ex j hj).1 (ex j hj).2).2, by rw [(hv.high j (ex j hj).1 (ex j hj).2).1]; exact (few j hj).1⟩
  obtain ⟨-, -, -, o4, o5, o6⟩ := W (LowS τ) V.low LowS.box G.lows r κ (L.map Probe.j) up fun j hj =>
    ⟨(hv.low j (ex j hj).1 (ex j hj).2).1, (hv.low j (ex j hj).1 (ex j hj).2).2, by rw [(hv.low j (ex j hj).1 (ex j hj).2).1]; exact (few j hj).2⟩
  have parts := callT_parts N V L
  have o7 := (List.Forall₂.length_eq o4).symm
  have h7 := (List.Forall₂.length_eq h4).symm
  rw [List.length_map] at o5 o6 o7 h5 h6 h7
  dsimp only at parts
  generalize walkT V.low LowS.box 0 [] none 0 (L.map Probe.j) = O at *
  generalize walkT V.high CellS.box 0 [] none 0 (L.map Probe.j) = H at *
  have lays : ∀ x ∈ H.val.1, x.1.layers.length ≤ r := fun x hx => (hv.layers x.1 ((h2 x.1).1 (List.mem_map_of_mem hx)).1).2
  obtain ⟨sv, sc⟩ := seenT_spec (J := L.toArray) (H := H.val.1) lays
  have most := (mostT_spec (r := r) (s := r) H.val.2 fun N hN => by
    obtain ⟨j, hj, h, -⟩ := forall_right h4 N hN
    refine ⟨by rw [← List.length_map (f := Prod.snd), h.length_eq]; exact (few j hj).1, fun x hx => ?_⟩
    have : x.2 ∈ G.cells.filter fun x => exit j x.box := h.mem_iff.1 (List.mem_map_of_mem hx)
    exact (hv.layers _ (List.mem_filter.1 this).1).2).2.2
  have lenA : (seenT L.toArray H.val.1).val.length ≤ r * (r * L.length) := by
    rw [sv]
    have := layersOf_count (e := endOf L.toArray) (fun _ => true) H.val.1 0
    have e : (layersOf (endOf L.toArray) 0 H.val.1).length = sumL (H.val.1.map Prod.fst) fun D => D.layers.length := by simpa using this
    rw [e, High.sumL_map]
    calc _ ≤ sumL H.val.1 fun _ => r := sumL_le lays
      _ = H.val.1.length * r := sumL_const
      _ ≤ r * (r * L.length) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h5
  have wd := (wide_spec (max (seenT L.toArray H.val.1).val.length O.val.1.length)).2.2.2
  have wl := lg_small (max (seenT L.toArray H.val.1).val.length O.val.1.length)
  have wm : max (seenT L.toArray H.val.1).val.length O.val.1.length ≤ (seenT L.toArray H.val.1).val.length + O.val.1.length := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have cc := corr_cost hL
  have lgL : lg L.length ≤ lg n + 1 := DynLIS.CubeBlock.K3.lg_le_of_lt (by
    have := DynLIS.CubeBlock.K3.lt_two_pow_lg n
    have e : 2 ^ (lg n + 1) = 2 * 2 ^ lg n := by ring
    omega)
  rw [show L.toArray.size = L.length by simp] at sc
  generalize seenT L.toArray H.val.1 = A at *
  generalize (traverseL (fun p : Probe => do let R ← mergeT p.runs; toArrayL R) L).cost = Q at *
  generalize (DynLIS.CubeBlock.K3.wide (max A.val.length O.val.1.length)).cost = Wd at *
  rw [parts]
  exact call_fit cc h6 o6 h5 sc lgL lenA o5 o7 h7 (by omega) most

end RangeLIS.Curve.One
