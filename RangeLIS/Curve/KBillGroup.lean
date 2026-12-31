import RangeLIS.Curve.KBillRoles
import RangeLIS.Curve.PCellGood
import RangeLIS.Curve.QHServed

/-!
# D4, (33): what the groups of one flank have cost

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| (33) for one group: `I_h(m) ≲ m + S`, `U_h ≲ S`, "Installing a given real input family, if required, is included" | `Script.Right.spent_le` |
| (27), (28): the sum over the roles; a group is charged once, not once for each source that passes through it | `Flank.Bill.le` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

variable {N : Num} {K : ℕ} {A : Maker} {Z : Spec A} {W : Truth} {r : Script A} {S κ₀ : ℕ}

/-- A second change of the family is not the first one. -/
theorem Script.starts_cons {m m' : ℕ} (h : m < m') {c : ℕ × Cmd A.Cap} (hc : r.cs[m]? = some c) (e : c.2.change = true) : r.starts m' ≠ [] := by
  intro h0
  have : c.1 ∈ r.starts m' := by
    unfold Script.starts
    refine List.mem_map.2 ⟨c, List.mem_filter.2 ⟨?_, e⟩, rfl⟩
    obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 hc
    exact List.mem_take_iff_getElem.2 ⟨m, by omega, e1⟩
  rw [h0] at this; exact absurd this List.not_mem_nil

/-- **(33) for one group with a family of real names**: birth, first family and all events. -/
theorem Script.Right.spent_le (R : r.Right Z W S κ₀) (h : Claims N K A Z W r) (hS : N.S = S) (h1 : 1 ≤ S) (hr : r.φ.real = true) :
    r.spent W.seed ≤ 11 * K ^ 2 * ((r.I.pop W r.I.D₀).card + S) + 48 * K ^ 4 * S * r.I.loc W r.now := by
  have hK : 1 ≤ K := by
    obtain ⟨Qs, -, -, q⟩ := h.life.ruled
    refine Nat.pos_of_ne_zero fun e => ?_
    rw [e, Nat.zero_mul] at q; omega
  have t := h.total hK R.upto
  rw [hS] at t
  have k2 : K ≤ K ^ 2 := Nat.le_self_pow (by norm_num) K
  have one : ∑ m ∈ (Finset.range r.cs.length).filter (fun m => r.starts m = [] ∧ ∃ c ∈ r.cs[m]?, c.2.change = true), r.price W.seed m ≤ 3 * K * ((r.I.pop W r.I.D₀).card + S) := by
    refine (Finset.sum_le_card_nsmul _ _ (3 * K * ((r.I.pop W r.I.D₀).card + S)) fun m hm => ?_).trans ?_
    · obtain ⟨-, h0, c, hc, e⟩ := Finset.mem_filter.1 hm
      have hc : r.cs[m]? = some c := hc
      obtain ⟨D, c⟩ := c
      cases c with
      | event v => exact absurd e (by simp [Cmd.change])
      | open_ C V => exact absurd (R.opened m D C V hc).1 (by rw [hr]; simp)
      | expose L =>
        have p := h.expose m D L hc
        have hL : L = [] := by
          rcases (R.exposed m D L hc).2 with q | ⟨π, q, -⟩
          · exact q.2.1
          · rw [h0] at q; exact absurd q (by simp)
        have f := (R.fam _ (List.mem_of_getElem? hc) e).few hr
        rw [if_pos h0, hL, hS] at p
        have u0 : unitsOf [] = 0 := rfl
        rw [u0] at p
        have f' : (r.φ.n₁ + 1 - r.φ.n₀).toNat ≤ S := by omega
        calc r.price W.seed m ≤ K * (1 + (r.φ.n₁ + 1 - r.φ.n₀).toNat + 0) + K * ((r.I.pop W r.I.D₀).card + S) := p
          _ ≤ K * (S + S + 0) + K * ((r.I.pop W r.I.D₀).card + S) := by gcongr
          _ ≤ _ := by nlinarith [Nat.zero_le (K * (r.I.pop W r.I.D₀).card)]
    · have c1 : ((Finset.range r.cs.length).filter (fun m => r.starts m = [] ∧ ∃ c ∈ r.cs[m]?, c.2.change = true)).card ≤ 1 := by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        obtain ⟨-, a0, c, ac, ae⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, b0, c', bc, be⟩ := Finset.mem_filter.1 hb
        rcases lt_trichotomy a b with q | q | q
        · exact absurd b0 (Script.starts_cons q ac ae)
        · exact q
        · exact absurd a0 (Script.starts_cons q bc be)
      rw [smul_eq_mul]
      exact (Nat.mul_le_mul_right _ c1).trans (Nat.one_mul _).le
  unfold Script.spent
  have := Nat.mul_le_mul_right ((r.I.pop W r.I.D₀).card + S) (Nat.mul_le_mul_left 3 k2)
  calc _ ≤ (8 * K ^ 2 * ((r.I.pop W r.I.D₀).card + S) + 48 * K ^ 4 * S * r.I.loc W r.now) + 3 * K * ((r.I.pop W r.I.D₀).card + S) := Nat.add_le_add t one
    _ ≤ (8 * K ^ 2 * ((r.I.pop W r.I.D₀).card + S) + 48 * K ^ 4 * S * r.I.loc W r.now) + 3 * K ^ 2 * ((r.I.pop W r.I.D₀).card + S) := Nat.add_le_add_left this _
    _ = _ := by ring

namespace Tall

open RangeLIS.Curve.Net (Role)

variable {B fan D : ℕ} {p : Par} {k : ℕ × ℕ} {F : Flank A} {T : ℕ → ℕ}

/-- **(27), (28) with (33), one flank**: `B + 1` rows on a branch. -/
theorem Flank.Bill.le {X : ℕ} (h : F.Bill Z W p k κ₀ T D X) (g : F.Good Z W p k κ₀ B fan T D) (H : Holds B p (p.num k.2) k κ₀ K A Z) (hW : W.Ok B) (hn : W.n = p.n) (h1 : 1 ≤ p.S) :
    X ≤ 11 * K ^ 2 * ((B + 1) * (F.J.pop W F.J.D₀).card + p.S * F.net.roles.length) + 48 * K ^ 4 * p.S * ((B + 1) * F.J.loc W D) := by
  obtain ⟨s, ⟨G, -, hs⟩, rfl⟩ := h
  have a : ∀ r ∈ F.net.roles.filter fun r => decide (r.p ≤ r.q), (s r).spent W.seed ≤ 11 * K ^ 2 * (((F.spot r).pop W F.J.D₀).card + p.S) + 48 * K ^ 4 * p.S * (F.spot r).loc W D := fun r hr => by
    obtain ⟨h2, h3⟩ := List.mem_filter.1 hr
    obtain ⟨X, -, x⟩ := hs r h2 (of_decide_eq_true h3)
    have := x.right.spent_le (H W hW hn _ x.right (by rw [x.now]; exact x.rank)) rfl h1 (by rw [x.place.2]; rfl)
    rw [x.place.1, x.now] at this; exact this
  refine (List.sum_le_sum a).trans ?_
  have sub : ∀ f : Role → ℕ, ((F.net.roles.filter fun r => decide (r.p ≤ r.q)).map f).sum ≤ (F.net.roles.map f).sum := fun f => (List.filter_sublist.map f).sum_le_sum fun _ _ => Nat.zero_le _
  refine (sub _).trans ?_
  have m1 := (g.tree.slabs (pops_add W F.J.g F.J.d F.J.e F.J.D₀ F.J.D₀)).trans (Nat.mul_le_mul_right _ g.sizes.1.2)
  have m2 := (g.tree.slabs (locs_add W F.J.g F.J.d F.J.e F.J.D₀ D)).trans (Nat.mul_le_mul_right _ g.sizes.1.2)
  have e : ∀ (R : List Role) (f u : Role → ℕ) (a b c : ℕ), (R.map fun r => a * (f r + c) + b * u r).sum = a * ((R.map f).sum + c * R.length) + b * (R.map u).sum := by
    intro R f u a b c
    induction R with
    | nil => simp
    | cons r R ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  rw [e]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right m1 _)) (Nat.mul_le_mul_left _ m2)

end Tall

end RangeLIS.Curve.Ind
