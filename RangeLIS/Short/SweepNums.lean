import RangeLIS.Short.SweepRunDefs

/-!
# Short proof: numbers of the sweep

**Paper:** `lem:sweep`: the prices are powers of `L`; the number of items of a group is below `many`, whose logarithm is `≲ 1`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (Ver Block Stair divider Divider)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeOuter (Price lg)
open Pass (Term)

variable {b : ℕ} {W : Truth} {I J : Place} {u D ω κ cφ cρ : ℕ} {fin : Prop} {V : GView} {src : List PaperText.Below.Pt} {i₀ : ℤ}

/-! ### Numbers -/

theorem two_le (n a : ℕ) : L n ^ a ≤ 2 ^ (a * L n) := by
  rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

/-- A number that is larger than the number of items of a group. -/
def many (n a : ℕ) : ℕ := 2 ^ ((2 * a + 3) * L n)

theorem lg_many (n a : ℕ) : lg (many n a) ≤ L n ^ (2 * a + 5) := by
  have h1 : lg (2 ^ ((2 * a + 3) * L n)) ≤ (2 * a + 3) * L n + 2 := DynLIS.CubeBlock.K3.lg_le_of_lt (by
    have : 0 < 2 ^ ((2 * a + 3) * L n) := by positivity
    rw [pow_add]; omega)
  have h2 := Text.const_le n (2 * a + 3)
  have L6 := Text.six_le n
  have h3 : 1 ≤ L n ^ (2 * a + 3) := Text.one_le_pow n _
  unfold many
  calc _ ≤ (2 * a + 3) * L n + 2 := h1
    _ ≤ L n ^ (2 * a + 3) * L n + L n ^ (2 * a + 3) * L n := by
      have := Nat.mul_le_mul_right (L n) h2; nlinarith
    _ ≤ L n ^ (2 * a + 3) * (L n * L n) := by nlinarith [Nat.mul_le_mul_left (L n ^ (2 * a + 3)) (Nat.mul_le_mul_right (L n) (show 2 ≤ L n by omega))]
    _ = _ := by rw [show 2 * a + 5 = (2 * a + 3) + 1 + 1 by ring, pow_succ, pow_succ]; ring

theorem le_many (n a : ℕ) : n ≤ many n a := by
  have := Text.lt_L n
  calc n ≤ 2 ^ L n := by omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by omega))

/-- A price of the library with a power of `L` as `lg`. -/
theorem unit_pow (P : Price) {n m g a κ : ℕ} (hm : lg m ≤ L n ^ g) (h : κ ≤ L n ^ a) : P.unit m κ ≤ L n ^ (P.c + g * P.e + a + 1) := by
  have h1 := Text.const_le n P.c
  have h2 : lg m ^ P.e ≤ L n ^ (g * P.e) := by rw [pow_mul]; exact Nat.pow_le_pow_left hm _
  have h3 : κ + 1 ≤ L n ^ (a + 1) := by
    have := Text.one_le_pow n a
    calc κ + 1 ≤ L n ^ a * 2 := by omega
      _ ≤ L n ^ a * L n := Nat.mul_le_mul_left _ (by have := Text.six_le n; omega)
      _ = _ := (pow_succ _ _).symm
  calc P.unit m κ = P.c * lg m ^ P.e * (κ + 1) := rfl
    _ ≤ L n ^ P.c * L n ^ (g * P.e) * L n ^ (a + 1) := by gcongr
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1

/-- "the number of terms and pivots" is small for a machine. -/
theorem psi_many {a : ℕ} (hW : W.Ok b) (hJ : J.Ok W) (hV : V.Good W J u D (L W.n ^ a) κ cφ cρ fin (Pairs J) src i₀) : L W.n ^ a * V.psi ≤ many W.n a := by
  have cor := view_corners hJ hV
  have few : V.all.val.length ≤ 2 ^ (2 * L W.n) := by
    classical
    have nd : (V.all.val.map fun j => (((V.term j).val.map fun τ => corner W.n τ.box).getD 0)).Nodup := by
      refine List.Nodup.map_on (fun j hj j' hj' e => ?_) hV.all.1
      obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 ((hV.term j).2.1.1 hj)
      obtain ⟨τ', h'⟩ := Option.ne_none_iff_exists'.1 ((hV.term j').2.1.1 hj')
      rw [h, h'] at e
      exact cor.2 j j' τ τ' h h' (by simpa using e)
    have := (nd.subperm (l₂ := List.range (2 ^ (2 * L W.n))) fun x hx => ?_).length_le
    · simpa using this
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 ((hV.term j).2.1.1 hj)
      rw [h, List.mem_range]; simpa using cor.1 j τ h
  have big : ∀ j τ, (V.term j).val = some τ → τ.count ≤ L W.n ^ a * (W.n + 2) := fun j τ e => by
    have t := (hV.term j).2.2 τ e
    have one := Text.one_le_pow W.n a
    unfold TermView.count
    cases eb : τ.body with
    | ord s => dsimp only; nlinarith
    | high ls =>
      dsimp only
      have l := (t.high ls eb).2.2.1
      have : (ls.map fun l => l.ps.size).sum ≤ ls.length * (W.n + 1) := by
        have := List.sum_le_card_nsmul (ls.map fun l => l.ps.size) (W.n + 1) fun x hx => by
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
          by_cases h0 : l.ps.size = 0
          · omega
          · have := (layer_rec hW hJ t one le_rfl eb hl h0).slab.pivots.2
            have : (l.ps.size : ℤ) - 1 ≤ W.n := this
            omega
        simpa using this
      have := Nat.mul_le_mul_right (W.n + 1) l
      nlinarith
  have s : V.psi ≤ V.all.val.length * (L W.n ^ a * (W.n + 2)) := by
    unfold GView.psi
    have := List.sum_le_card_nsmul (V.all.val.map fun j => (((V.term j).val.map TermView.count).getD 0)) (L W.n ^ a * (W.n + 2)) fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 ((hV.term j).2.1.1 hj)
      rw [h]; exact big j τ h
    simpa using this
  have t1 := two_le W.n a
  have t2 : W.n + 2 ≤ 2 ^ L W.n := by have := Text.lt_L W.n; omega
  calc _ ≤ 2 ^ (a * L W.n) * (2 ^ (2 * L W.n) * (2 ^ (a * L W.n) * 2 ^ L W.n)) := Nat.mul_le_mul t1 (s.trans (Nat.mul_le_mul few (Nat.mul_le_mul t1 t2)))
    _ = _ := by unfold many; rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring

end RangeLIS.Short
