module

public import RangeLIS.BelowHalf.PieceAInv
public import RangeLIS.BelowHalf.PieceAHigh
public import RangeLIS.BelowHalf.PieceBPart

/-!
# Part 7, the geometry of a small piece: the installation

* `parts_few`: `T · (splits) ≤ lg n · m` for `m` points, so there are at most `(Q + 1) lg n m + 1` terms, which together have `O(Q lg n) (m + T)` points and `T` for each term.
* `fill_price`: the steps to install all terms, from one price for one term.
* **`buildGood`**: the partition, for each term right selectors and indices (`make_spec`), and two tables.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store
open DynLIS.CubeOuter (lg Price)
open DynLIS.CubeBlock.K3 (Cheap two_le_lg)

variable {σs σl : Type} {A : Setup}

/-! ### How many terms -/

theorem fit_lg {q : Spot} (hq : q.Good) : q.b - q.a < 2 ^ lg q.n := by
  have := DynLIS.CubeBlock.K3.lt_two_pow_lg q.n
  have := hq.heights
  have : ((q.n : ℕ) : ℤ) < ((2 ^ lg q.n : ℕ) : ℤ) := by exact_mod_cast (by omega : q.n < 2 ^ lg q.n)
  push_cast at this; omega

/-- The points of all terms, and `T` for each term. -/
def massC (n : ℕ) : ℕ := ((400 * (lg n + 1)) ^ 2 + 2) * (2 * lg n + 1)

structure Few (A : Setup) (N : ℕ) : Prop where
  splits : (A.q.part A.Z₀).splits ≤ lg A.q.n * A.Z₀.length
  count : N ≤ (perNode A.q.B A.q.n + 1) * (lg A.q.n * A.Z₀.length) + 1
  table : N ≤ (perNode A.q.B A.q.n + 1) * (lg A.q.n * A.q.n) + 1
  deep : lg N + 2 ≤ 30 * lg A.q.n
  mass : ((A.q.part A.Z₀).entries.map fun e => e.pts.length + A.q.T).sum ≤ massC A.q.n * (A.Z₀.length + A.q.T)

theorem perNode_bound {q : Spot} (hB : q.B ≤ 400) : perNode q.B q.n ≤ (400 * (lg q.n + 1)) ^ 2 + 1 := by
  unfold perNode; gcongr

theorem sum_add {α : Type} (f : α → ℕ) (c : ℕ) : ∀ l : List α, (l.map fun x => f x + c).sum = (l.map f).sum + l.length * c
  | [] => by simp
  | x :: l => by simp only [List.map_cons, List.sum_cons, sum_add f c l, List.length_cons]; ring

theorem parts_few (hA : A.Good) : Few A (A.q.part A.Z₀).entries.length := by
  have hq := hA.spot
  have hT := hq.scale.1
  have hp := part_is hq hA.holds
  have fit := fit_lg hq
  have s := hp.splits_le _ fit
  have c := hp.entries_le
  have m := hp.mass_le (Nat.le_add_left 1 _) _ fit
  rw [hA.holds.band] at s m
  have size := hA.holds.size
  have Qb := perNode_bound hq.bins.2
  have tb := tables_le hq.bins.2
  unfold tabN at tb
  set N := (A.q.part A.Z₀).entries.length with eN
  set p := (A.q.part A.Z₀).splits
  set Q := perNode A.q.B A.q.n
  have s1 : p ≤ lg A.q.n * A.Z₀.length := (Nat.le_mul_of_pos_left _ hT).trans s
  have t1 : N ≤ (Q + 1) * (lg A.q.n * A.Z₀.length) + 1 := c.trans (by gcongr)
  have t2 : N ≤ (Q + 1) * (lg A.q.n * A.q.n) + 1 := t1.trans (by gcongr)
  refine ⟨s1, t1, t2, ?_, ?_⟩
  · have l := DynLIS.CubeBlock.K3.lg_poly_le (t2.trans tb)
    have two := two_le_lg A.q.n
    have k : lg (7680006 + 1) + 4 + 1 ≤ 29 := by
      have : lg (7680006 + 1) ≤ 24 := DynLIS.CubeBlock.K3.lg_le_of_lt (by norm_num)
      omega
    have := Nat.mul_le_mul_right (lg A.q.n) k
    omega
  · rw [sum_add, ← eN]
    have a : N * A.q.T ≤ (Q + 1) * (lg A.q.n * A.Z₀.length) + A.q.T := by
      calc N * A.q.T ≤ ((Q + 1) * p + 1) * A.q.T := Nat.mul_le_mul_right _ c
        _ = (Q + 1) * (A.q.T * p) + A.q.T := by ring
        _ ≤ _ := by gcongr
    unfold massC
    calc _ ≤ Q * (lg A.q.n + 1) * A.Z₀.length + ((Q + 1) * (lg A.q.n * A.Z₀.length) + A.q.T) := Nat.add_le_add m a
      _ ≤ (Q + 1) * (2 * lg A.q.n + 1) * (A.Z₀.length + A.q.T) := by
          have e : (Q + 1) * (2 * lg A.q.n + 1) * (A.Z₀.length + A.q.T) = Q * (lg A.q.n + 1) * A.Z₀.length + ((Q + 1) * (lg A.q.n * A.Z₀.length) + A.q.T) +
              (lg A.q.n * A.Z₀.length + A.Z₀.length + 2 * (Q * lg A.q.n * A.q.T) + Q * A.q.T + 2 * (lg A.q.n * A.q.T)) := by ring
          omega
      _ ≤ _ := by have : Q + 1 ≤ (400 * (lg A.q.n + 1)) ^ 2 + 2 := by omega
                  gcongr

/-! ### The steps -/

theorem sum_mul {α : Type} (f g : α → ℕ) (c : ℕ) : ∀ l : List α, (∀ x ∈ l, f x ≤ c * g x) → (l.map f).sum ≤ c * (l.map g).sum
  | [], _ => by simp
  | x :: l, h => by
    have a := h x (by simp)
    have b := sum_mul f g c l fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega

/-- The sum of the parts: the partition, the terms, the tables. `z`: points; `x = z + T`; `D`: one more than the number of layers. -/
theorem build_price {g Q N C M L p z x D d U R tN tP tF : ℕ} (hx : 1 ≤ x) (hz : z ≤ x) (hD : D = d + 1) (hp : p ≤ g * z) (hN : N ≤ (Q + 1) * (g * z) + 1) (hL : L + 2 ≤ 30 * g)
    (h1 : tP ≤ C * (2 * p + 1 + (g + 1) * z)) (h2 : tF ≤ U * D * (M * x) + (L + 3) * N + 1 + 4 * N)
    (hR : C * (3 * g + 2) + U * M + (30 * g + 5) * ((Q + 1) * g + 1) + 60 * g + 2 ≤ R) : tP + (d + 1) + (L + 1) + (tF + (L + 1)) + tN * 0 ≤ R * D ^ 2 * x := by
  have a1 : tP ≤ C * (3 * g + 2) * x := by
    refine h1.trans ?_
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have : (3 * g + 2) * x = 2 * (g * x) + 2 * x + g * x := by ring
    have : g * z ≤ g * x := Nat.mul_le_mul_left _ hz
    have : (g + 1) * z = g * z + z := by ring
    omega
  have a2 : N ≤ ((Q + 1) * g + 1) * x := by
    have : (Q + 1) * (g * z) ≤ (Q + 1) * (g * x) := by gcongr
    have : ((Q + 1) * g + 1) * x = (Q + 1) * (g * x) + x := by ring
    omega
  have a3 : (L + 3) * N + 4 * N ≤ (30 * g + 5) * ((Q + 1) * g + 1) * x := by
    calc _ = (L + 7) * N := by ring
      _ ≤ (30 * g + 5) * (((Q + 1) * g + 1) * x) := Nat.mul_le_mul (by omega) a2
      _ = _ := by ring
  have b : (C * (3 * g + 2) + U * M + (30 * g + 5) * ((Q + 1) * g + 1) + 60 * g + 2) * (D * x) ≤ R * D ^ 2 * x := by
    calc _ ≤ R * (D ^ 2 * x) := Nat.mul_le_mul hR (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _))
      _ = _ := by ring
  have pos : 1 ≤ D := by omega
  have xD : x ≤ D * x := Nat.le_mul_of_pos_left _ pos
  have D1 : D ≤ D * x := Nat.le_mul_of_pos_right _ hx
  have e : (C * (3 * g + 2) + U * M + (30 * g + 5) * ((Q + 1) * g + 1) + 60 * g + 2) * (D * x) =
      C * (3 * g + 2) * (D * x) + U * D * (M * x) + (30 * g + 5) * ((Q + 1) * g + 1) * (D * x) + 60 * g * (D * x) + 2 * (D * x) := by ring
  have c1 : C * (3 * g + 2) * x ≤ C * (3 * g + 2) * (D * x) := Nat.mul_le_mul_left _ xD
  have c2 : (30 * g + 5) * ((Q + 1) * g + 1) * x ≤ (30 * g + 5) * ((Q + 1) * g + 1) * (D * x) := Nat.mul_le_mul_left _ xD
  have c3 : 60 * g ≤ 60 * g * (D * x) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- **The installation.** -/
def buildGood (PL PS : Price) : {P : Price // ∀ {σs σl : Type} (K : Inner σs σl) (V : Keep σs σl), Imported K V PL PS → BuildGood K V P} := by
  obtain ⟨PM, hM⟩ := make_spec PL PS
  obtain ⟨P, hP⟩ : Cheap fun n κ => (8 * ((400 * (lg n + 1)) ^ 2 + 1) + 60 * lg n) * (3 * lg n + 2) + PM.unit n κ * (((400 * (lg n + 1)) ^ 2 + 2) * (2 * lg n + 1)) +
    (30 * lg n + 5) * (((400 * (lg n + 1)) ^ 2 + 1 + 1) * lg n + 1) + 60 * lg n + 2 := by cheap
  refine ⟨P, ?_⟩
  intro σs σl K V H A κ hA hκ
  have hq := hA.spot
  have hP := hP A.q.n A.κ
  beta_reduce at hP
  have few := parts_few hA
  obtain ⟨n1, n2⟩ := next_eq A.q.B A.q.T A.q.T ((A.q.b - A.q.a).toNat + 1) A.q.a A.q.b 0 A.Z₀
  have cost := partS_cost (P := A.q.T) hq.bins.1 hq.scale.1 hA.holds.sorted (fun z hz => (hA.holds.inside z hz).1) hA.holds.size ((A.q.b - A.q.a).toNat + 1) A.q.a A.q.b 0 _ hq.heights.2.1
    (Nat.lt_succ_self _) (fit_lg hq)
  rw [hA.holds.band] at cost
  change _ ≤ nodeCost A.q.B A.q.n * (2 * (A.q.part A.Z₀).splits + 1 + (lg A.q.n + 1) * A.Z₀.length) at cost
  change (A.q.part A.Z₀).entries.map Entry.id = List.range' 0 (A.q.part A.Z₀).entries.length at n1
  change _ = 0 + (A.q.part A.Z₀).entries.length at n2
  rw [Nat.zero_add] at n2
  have ids : ∀ e ∈ (A.q.part A.Z₀).entries, e.id ≤ (A.q.part A.Z₀).entries.length := fun e he => by
    have := List.mem_map_of_mem (f := Entry.id) he
    rw [n1, List.mem_range'_1] at this; omega
  have one := fun e (he : e ∈ (A.q.part A.Z₀).entries) => hM A e κ H hA (seat_of hq hA.holds he) (by
    refine le_trans ?_ hκ
    have : PM.unit A.q.n A.κ ≤ PM.unit A.q.n A.κ * (((400 * (lg A.q.n + 1)) ^ 2 + 2) * (2 * lg A.q.n + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
    omega)
  obtain ⟨t1, t2, -⟩ := tab_spec (α := TermSt × TermGeo σs σl) (m := (A.q.part A.Z₀).entries.length)
  obtain ⟨u1, u2, -⟩ := tab_spec (α := TermGeo σs σl) (m := (A.q.part A.Z₀).entries.length)
  obtain ⟨F, f1, f2, -, f4⟩ := fill_spec (make K A.q A.I A.q.ws.length) (A.q.part A.Z₀).entries _ _ t1 ids (ids_nodup _ _)
  obtain ⟨g1, g2⟩ := fillAll_eq (make K A.q A.I A.q.ws.length) (A.q.part A.Z₀) (Table.start 0 ((A.q.part A.Z₀).entries.length : ℤ)).val
  rw [← g1] at f1
  have get := (tab_spec (α := TermSt × TermGeo σs σl) (m := (A.q.part A.Z₀).entries.length)).2.2 _ _ f1
  have run : (build K A.q A.I A.Z₀).val = (⟨A.q.part A.Z₀, (fillAll (make K A.q A.I A.q.ws.length) (A.q.part A.Z₀) (Table.start 0 ((A.q.part A.Z₀).entries.length : ℤ)).val).val⟩,
      (Table.start 0 ((A.q.part A.Z₀).entries.length : ℤ)).val) := by
    simp only [build, val_bind, val_pure, val_lenL, n2]; rfl
  have runC : (build K A.q A.I A.Z₀).cost ≤ (partS A.q.B A.q.T A.q.T ((A.q.b - A.q.a).toNat + 1) A.q.a A.q.b 0 A.Z₀).cost + (A.q.ws.length + 1) + (lg (A.q.part A.Z₀).entries.length + 1) +
      ((fillAll (make K A.q A.I A.q.ws.length) (A.q.part A.Z₀) (Table.start 0 ((A.q.part A.Z₀).entries.length : ℤ)).val).cost + (lg (A.q.part A.Z₀).entries.length + 1)) + 0 * 0 := by
    simp only [build, cost_bind, val_lenL, cost_lenL, cost_pure, n2]
    change _ + (_ + ((Table.start (α := TermSt × TermGeo σs σl) 0 ((A.q.part A.Z₀).entries.length : ℤ)).cost +
      ((fillAll (make K A.q A.I A.q.ws.length) (A.q.part A.Z₀) (Table.start 0 ((A.q.part A.Z₀).entries.length : ℤ)).val).cost + _))) ≤ _
    omega
  have g30 : 30 * lg A.q.n ≤ κ := le_trans (by omega) hκ
  refine ⟨?_, ?_, ?_⟩
  · rw [run]
    refine ⟨rfl, fun e he => ?_, ?_, fun e he => ?_⟩
    · rw [f1.lo_eq, f1.hi_eq]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast ids e he⟩
    · rw [f1.lo_eq, f1.hi_eq]; exact ⟨Int.natCast_nonneg _, by rw [sub_zero]; exact_mod_cast few.table⟩
    · obtain ⟨⟨a1, a2⟩, -⟩ := get e.id (ids e he)
      obtain ⟨⟨b1, b2⟩, -, -⟩ := one e he
      exact ⟨a2.trans (few.deep.trans g30), _, a1.trans (f2 e he), b1, b2⟩
  · rw [run]
    refine ⟨hA.holds, _, F, _, few.deep, f1, u1, fun e he => ⟨ids e he, _, f2 e he, ?_⟩⟩
    have := (one e he).2.1
    rw [← (seat_of hq hA.holds he).pts]
    exact this
  · have sum := sum_mul (fun e => (make K A.q A.I A.q.ws.length e).cost) (fun e => e.pts.length + A.q.T) (PM.unit A.q.n A.κ * (A.q.ws.length + 1)) (A.q.part A.Z₀).entries fun e he => by
      rw [Nat.mul_assoc]; exact (one e he).2.2
    have sum := sum.trans (Nat.mul_le_mul_left _ few.mass)
    refine runC.trans (build_price (g := lg A.q.n) (Q := (400 * (lg A.q.n + 1)) ^ 2 + 1) (N := (A.q.part A.Z₀).entries.length) (C := 8 * ((400 * (lg A.q.n + 1)) ^ 2 + 1) + 60 * lg A.q.n)
      (M := massC A.q.n) (p := (A.q.part A.Z₀).splits) (z := A.Z₀.length) (U := PM.unit A.q.n A.κ) (by have := hq.scale.1; omega) (Nat.le_add_right _ _) rfl few.splits
      (few.count.trans (by have := perNode_bound hq.bins.2; gcongr)) few.deep (cost.trans (by unfold nodeCost; have := perNode_bound hq.bins.2; gcongr)) (by omega) hP)

end RangeLIS.BelowHalf.Piece
