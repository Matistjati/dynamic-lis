import RangeLIS.Short.UnitPay3

/-!
# Short proof, units, part 26: `lem:units` (c) and `lem:suspend` in the words of the paper

| words of the text | here |
|---|---|
| "At each date the sizes of all crossing units have the sum …  Consider … one depth of the height trees of its groups": `m + u x` points, "a point that disappears and comes back counts twice" | `cross_sizes`: in one group, `S²` times the sum of the sizes is `≤ 2 ℓ` times the number of the points that were ever there, `ℓ` depths |
| "All suspensions and replacements together cost `≤ K S` for each event" | **`lem_suspend`**: the births of everything that a group built after its own birth (structures of lem:fixed, new units), after each command |
| "The suspension costs `≤ K (S² x + S + S k)`": building, telling | `Pay.suspend_cost`, `Pay.sole_pay`, for the steps of the program |

The levels inside the units are in the contracts of the parts.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.Curve.Ind (Place Truth)

variable {b u τ D ℓ k K : ℕ} {W : Truth} {G : Given} {P : Part} {r : Life} {fin : Prop}

/-- The points at the birth of a unit were in the group. -/
theorem birth_told (hW : W.Ok b) (h : Fit u W G τ D fin P) : P.G.Z.length ≤ told' W G.I D P.G.I.d P.G.I.e := by
  have p : P.G.I.pop W P.G.I.D₀ = (part G.I P.G.I.d P.G.I.e).pop W P.G.I.D₀ := by
    obtain ⟨-, -, a1, a2, a3⟩ := h.same
    unfold part; rw [← a1, ← a2, ← a3]; rfl
  rw [show P.G.Z = ptsOf W P.G.I P.G.I.D₀ from h.right.list, pts_len, p]
  exact (Curve.Ind.Tall.pop_count hW h.birth.1).trans (told_mono h.birth.1 (h.birth.2.1.trans h.birth.2.2))

theorem size_mul_le (S m : ℕ) (hS : 1 ≤ S) : sizeOf S m * S ^ 2 ≤ m + S ^ 2 := by
  unfold sizeOf
  have p : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ hS
  rcases max_cases 1 ((m + S ^ 2 - 1) / S ^ 2) with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q]
  · omega
  · have := Nat.div_mul_le_self (m + S ^ 2 - 1) (S ^ 2); omega

/-- **lem:units (c)**, for the crossing units of one group. -/
theorem cross_sizes (hW : W.Ok b) (hS : 1 ≤ G.N.S) : ∀ {T : Tree} {d e : ℤ} (ℓ : ℕ), T.Ok u W G τ D fin d e → e - d < 2 ^ ℓ →
    T.sum (fun P => if P.kind = .cross then P.G.x else 0) * G.N.S ^ 2 ≤ 2 * ℓ * told' W G.I D d e
  | .leaf P, d, e, ℓ, h, _ => by
    rw [Tree.sum_leaf, ite_eq_right (by rw [h.2.2.1.1]; exact fun q => by cases q), Nat.zero_mul]; exact Nat.zero_le _
  | .cross P lo hi, d, e, ℓ, ⟨r, f, x, y, a, a'⟩, hl => by
    have y1 := y.1
    cases ℓ with
    | zero => simp at hl; omega
    | succ m =>
    rw [pow_succ] at hl
    have i := cross_sizes hW hS m a (by omega)
    have i' := cross_sizes hW hS m a' (by omega)
    rw [Tree.sum_cross, ite_eq_left x.1, x.2.2.1, f.same.1]
    have t1 := told_pop hW y.2
    have t2 := birth_told hW f
    rw [r.1, r.2] at t2
    have t3 := size_mul_le G.N.S P.G.Z.length hS
    have t4 := Nat.mul_le_mul_left (2 * m) (told_split (W := W) (G := G) (D := D) (d := d) (m := (d + e + 1) / 2 - 1) (m' := (d + e + 1) / 2) (e := e) (by omega) (by omega) (by omega))
    rw [Nat.mul_add] at t4
    have e1 : 2 * (m + 1) * told' W G.I D d e = 2 * m * told' W G.I D d e + 2 * told' W G.I D d e := by ring
    rw [e1, Nat.add_mul, Nat.add_mul]; omega

/-- **lem:suspend.**  `birth`: any prices of births with the bounds of the contracts.  What was built after the birth of the group costs `≲ K S` for each event, after every command. -/
theorem lem_suspend (hW : W.Ok b) (hn : Nice W.n r.G.N.S) (hr : r.Right W) (hl : r.G.I.e - r.G.I.d < 2 ^ ℓ) (g1 : 1 ≤ r.G.N.g) (gS : r.G.N.g ≤ r.G.N.S) (hk : k ≤ r.cs.length)
    (birth : Kind × Given → ℕ) (hB : ∀ J ∈ (clock (paper (quota W.n r.G.N.S)) r k).jobs (r.date k), birth J.key ≤ K * birthB J.key) :
    keys birth ((clock (paper (quota W.n r.G.N.S)) r k).jobs (r.date k)) ≤ keys birth ((State.birth r.G).jobs r.G.I.D₀) + K * gam ℓ (Curve.Sample.bins W.n) * (r.events k * r.G.N.S) := by
  obtain ⟨R, hR⟩ : ∃ R, R = paper (quota W.n r.G.N.S) := ⟨_, rfl⟩
  have ok := jobs_ok hW hn.quota.1 hr hk
  have money := money_all hW hn hr hl hk
  rw [← hR] at ok money hB ⊢
  obtain ⟨Js, hJs⟩ : ∃ Js, Js = (clock R r k).jobs (r.date k) := ⟨_, rfl⟩
  obtain ⟨new, perm⟩ := born_split R r k (r.date k)
  rw [← hJs] at ok money hB perm ⊢
  have sp : ∀ β : Kind × Given → ℕ, keys β Js = keys β ((State.birth r.G).jobs (r.date k)) + (new.map β).sum := fun β => by
    have := (perm.map β).sum_eq
    rw [List.map_append, List.sum_append, List.map_map, List.map_map] at this
    exact this
  have d0 : keys birth ((State.birth r.G).jobs (r.date k)) = keys birth ((State.birth r.G).jobs r.G.I.D₀) := by rw [jobs_keys, jobs_keys]
  have h1 : (new.map birth).sum ≤ K * 2 * (new.map baseB).sum := sum_mul_le fun a ha => by
    have : a ∈ Js.map Job.key := perm.mem_iff.2 (List.mem_append_right _ ha)
    obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 this
    have o := (ok J hJ).2
    rw [Nat.mul_assoc]
    refine (hB J hJ).trans (Nat.mul_le_mul_left _ (birth_base (by show 1 ≤ J.life.G.N.g; rw [o.1]; exact g1) (by show J.life.G.N.g ≤ J.life.G.N.S; rw [o.1]; exact gS) fun q => ?_))
    rw [show J.kind = .leg from q] at o
    show 2 * J.life.G.N.S < _; rw [o.1]; exact o.2.1
  rw [spent_split, sp baseB, birth_coins (D := r.date k)] at money
  have h4 : (new.map baseB).sum ≤ r.events k * fee ℓ W.n r.G.N.S := by omega
  have h5 := fee_le (ℓ := ℓ) (n := W.n) (S := r.G.N.S) (by have := hn.two; omega)
  rw [sp birth, d0]
  refine Nat.add_le_add_left (h1.trans ((Nat.mul_le_mul_left _ h4).trans ?_)) _
  calc K * 2 * (r.events k * fee ℓ W.n r.G.N.S) = K * (r.events k * (2 * fee ℓ W.n r.G.N.S)) := by ring
    _ ≤ K * (r.events k * (gam ℓ (Curve.Sample.bins W.n) * r.G.N.S)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

end RangeLIS.Short.Clock
