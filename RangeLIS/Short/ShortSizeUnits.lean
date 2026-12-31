import RangeLIS.Short.ShortSizeLives
import RangeLIS.Short.ShortSizeLeaf
import RangeLIS.Short.LegOkay
import RangeLIS.Short.FixedScene

/-!
# Short proof, sizes 14: what is given is small, and the two units without parts

`given_poly`: everything that is given to a right and tame life is at most `base ^ c`; also the numbers of the site of a leaf unit.  **`leaf_num`**, **`bottom_num`**: `leaf_in` and `bottom_in` in the form of `GNum`, `SNum`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Little (partOf Kit)

variable {W : Truth} {E : Env} {r : Life} {G : Given} {k b M : ℕ}

theorem own_few (I : Place) (u D : ℕ) : (I.own W u D).length ≤ D := by
  unfold Place.own
  refine (List.length_filter_le _ _).trans ?_
  have q : ((W.es.take D).drop u).length ≤ D := by rw [List.length_drop, List.length_take]; omega
  unfold PaperText.Below.evsAt; split_ifs
  · rwa [List.length_map]
  · exact q

/-- The number of commands. -/
theorem cs_few (h : r.Right W) (hk : k ≤ r.cs.length) : k ≤ 3 * r.now ∧ r.events k ≤ r.now := by
  classical
  obtain ⟨⟨c1, c2⟩, c3, -⟩ := counts h hk
  have := events_own h hk
  have := own_few (W := W) r.G.I r.G.I.D₀ (r.date k)
  have := (Clock.date_now h hk).2
  constructor <;> omega

theorem src_small (h : r.Right W) : (r.G.src.length : ℤ) ≤ W.n + 1 := by
  have l := h.place.labels
  have := LegRects.src_few (ps := r.G.src) (a := r.G.I.a) (b := r.G.I.b) (c₀ := r.G.I.d) (c₁ := r.G.I.e) ⟨h.srcs.1, h.srcs.2.imp fun q => ⟨q.2, q.1⟩⟩ l.2.1
  omega

/-- **What is given is small.** -/
theorem given_poly (b : ℕ) : ∃ c, 4 ≤ c ∧ ∀ (E : Env) W r, E.b = b → r.Ok W E → Drawn W → Tame W r.G → ∀ C, base W E r ^ c ≤ C →
    (givenIn C r.G ∧ 12 * W.n + 5 ≤ C ∧ r.now ≤ C) ∧ (Curve.Size.siteIn (C : ℤ) (Leaf.siteOf r.G) ∧ r.G.sd.χ.size ≤ C) := by
  obtain ⟨c, c4, hc⟩ := nums_poly b
  refine ⟨c, c4, fun E W r eb ok dr t C hC => ?_⟩
  have hW := ok.truth
  have R := ok.right
  have n1 := hW.pos
  obtain ⟨c1, c2, c3, c5, c6, c7, -⟩ := hc W.n (base W E r) n1.1 (by unfold base; omega)
  have Q : W.Q = Curve.Sample.draws b W.n := by rw [← eb]; exact hW.layers
  rw [← Q] at c3
  have big : base W E r ≤ C := (Nat.le_self_pow (by omega) _).trans hC
  have big' : W.n + r.now + E.H + 2 ≤ C := big
  have z := ok.nums.2
  have sz := sizes_plain z
  have en := ok.size
  have pl := R.place.slab; have pl' := R.place.labels
  have X : (W.X : ℤ) ≤ 12 * W.n := by exact_mod_cast n1.2
  have sd := R.seed
  have sp := R.span
  have sl := src_small R
  have ab : ∀ x : ℤ, 0 ≤ x → x ≤ 12 * W.n + 5 → |x| ≤ (C : ℤ) := fun x h1 h2 => by rw [abs_le]; omega
  have size : r.G.sd.χ.size = W.Q := by rw [sd]; simp [Truth.seed]
  have given : givenIn C r.G := by
    refine ⟨⟨by omega, by omega, by rw [ok.nums.1]; omega⟩, ⟨by rw [sd]; show W.X ≤ C; omega, by rw [sd]; show W.n ≤ C; omega, fun w hw => ?_⟩,
      ⟨⟨ab _ (by omega) (by omega), ab _ (by omega) (by omega)⟩, ⟨ab _ (by omega) (by omega), ab _ (by omega) (by omega)⟩, by omega⟩, ⟨?_, fun p hp => ?_⟩, ⟨by omega, fun p hp => ?_⟩, ?_, by have := t.size; omega, ab _ t.mid.1 (by have := t.mid.2; omega)⟩
    · rw [sd] at hw
      obtain ⟨i, rfl⟩ : ∃ i, w = W.χ i := by
        have hw : w ∈ Array.ofFn W.χ := hw
        obtain ⟨i, e⟩ := Array.mem_ofFn.1 hw
        exact ⟨i, e.symm⟩
      exact (dr i).le.trans (c7.trans hC)
    · rw [R.list]
      have := Fixed.pts_le hW R.place r.G.I.D₀
      omega
    · rw [R.list, Clock.mem_pts] at hp
      have q := (Curve.Ind.Logs.mem_pop.1 hp).2
      exact ⟨ab _ (by omega) (by omega), ab _ (by omega) (by omega)⟩
    · have q := R.srcs.1 p hp
      exact ⟨ab _ (by omega) (by omega), ab _ (by omega) (by omega)⟩
    · have := t.first; have := t.last
      exact ab _ (by omega) (by omega)
  have cz : ((base W E r ^ c : ℕ) : ℤ) ≤ C := by exact_mod_cast hC
  exact ⟨⟨given, by omega, by omega⟩, Leaf.site_in R hW given (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩

theorem twenty_pow {y c M : ℕ} (hy : 2 ≤ y) (hM : y ^ (3 * c + 11) ≤ M) (c1 : 1 ≤ c) : 20 * (y ^ c + 3) ^ 3 ≤ M := by
  have h1 : y ^ c + 3 ≤ y ^ (c + 2) := by
    have : 2 ≤ y ^ c := hy.trans (Nat.le_self_pow (by omega) _)
    have : 4 * y ^ c ≤ y ^ (c + 2) := by rw [pow_add, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 2)
    omega
  refine le_trans ?_ hM
  calc 20 * (y ^ c + 3) ^ 3 ≤ y ^ 5 * (y ^ (c + 2)) ^ 3 := Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hy 5)) (Nat.pow_le_pow_left h1 3)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- The leaf unit; the two numbers count dates and versions. -/
def leafNum (M : ℕ) (s : Leaf.leaf.State) : Prop := ∃ t m, (t ≤ M ∧ m ≤ M) ∧ Leaf.leafIn (M : ℤ) t m s

/-- **Leaf units.** -/
theorem leaf_num (b : ℕ) : ∃ e, ∀ n H, GNum Leaf.leaf ⟨b, n, H⟩ (fun _ _ => True) e leafNum := by
  obtain ⟨c, c4, hc⟩ := given_poly b
  refine ⟨2 * (3 * c + 11) + 2, fun n H W r ok dr _ t M hM k hk => ?_⟩
  have y2 := two_base (W := W) (E := ⟨b, n, H⟩) (r := r)
  obtain ⟨y, hy⟩ : ∃ y, y = base W ⟨b, n, H⟩ r := ⟨_, rfl⟩
  obtain ⟨⟨g1, g2, g3⟩, g4, g5⟩ := hc _ W r rfl ok dr t (y ^ c) (by rw [hy])
  rw [← hy] at y2 hM
  obtain ⟨P, hP⟩ : ∃ P, P = y ^ (3 * c + 11) := ⟨_, rfl⟩
  have tw : 20 * (y ^ c + 3) ^ 3 ≤ P := twenty_pow y2 hP.ge (by omega)
  have PM : y ^ 2 * (P * P) ≤ M := by rw [hP, ← pow_add, ← pow_add]; exact (Nat.pow_le_pow_right (by omega) (by omega)).trans hM
  have y4 : 4 ≤ y ^ 2 := Nat.pow_le_pow_left y2 2
  have P1 : P ≤ P * P := Nat.le_mul_self P
  have P4 : 4 * (P * P) ≤ M := (Nat.mul_le_mul_right _ y4).trans PM
  have PZ : 20 * (((y ^ c : ℕ) : ℤ) + 3) ^ 3 ≤ (P : ℤ) := by exact_mod_cast tw
  -- the same life, with the bounds `P` and `M`
  have big := Leaf.leaf_in PaperText.Below.innerT ok.truth ok.right g1 g4 g5 g2 (PZ.trans (show (P : ℤ) ≤ (M : ℤ) by exact_mod_cast (show P ≤ M by omega))) k hk
  have s1 := ok.right.place.slab; have s2 := ok.right.place.labels
  have cube : y ^ c ≤ P := by nlinarith [Nat.zero_le ((y ^ c) ^ 3), Nat.zero_le ((y ^ c) ^ 2), show (y ^ c + 3) ^ 3 = (y ^ c) ^ 3 + 9 * (y ^ c) ^ 2 + 27 * y ^ c + 27 by ring]
  have few := (Size.tri_birth_in (Z := r.G.Z) PaperText.Below.innerT r.G.I.D₀ g4 (by rw [ok.right.list]; exact Bottom.pts_fit ok.truth _ _) ⟨s1.2.1, s2.2.1⟩ (by exact_mod_cast g1.2.2.2.1.1) (by positivity) PZ).few
  have cnt : (partOf (Leaf.siteOf r.G) r.G.Z).entries.length + 3 ≤ P := by exact_mod_cast few
  refine ⟨_, _, ⟨by omega, ?_⟩, big.1⟩
  have k3 := (cs_few ok.right hk).1
  calc _ ≤ (3 * P) * P := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ M := by rw [Nat.mul_assoc]; omega

/-- The bottom unit; without sources it keeps nothing. -/
def bottomNum (M : ℕ) (s : Bottom.bottom.State) : Prop := ∀ x : Bottom.BSt, s = some x → ∃ B ≤ M, Bottom.bottomIn B x

/-- **Bottom units.** -/
theorem bottom_num (b : ℕ) : ∃ e, ∀ n H, SNum Bottom.bottom ⟨b, n, H⟩ (fun _ _ => True) e bottomNum := by
  obtain ⟨c, c4, hc⟩ := given_poly b
  refine ⟨3 * c + 5, fun n H W r ok dr _ t M hM k hk x e => ?_⟩
  obtain ⟨⟨g1, g2, -⟩, -⟩ := hc _ W r rfl ok dr t _ le_rfl
  have y2 := two_base (W := W) (E := ⟨b, n, H⟩) (r := r)
  refine ⟨_, ?_, Bottom.bottom_in ok.truth ok.right g1 g2 k hk x e⟩
  refine le_trans ?_ hM
  calc _ ≤ base W ⟨b, n, H⟩ r ^ 5 * (base W ⟨b, n, H⟩ r ^ c) ^ 3 := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left y2 5))
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

end RangeLIS.Short
