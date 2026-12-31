import RangeLIS.Machine.CubePrep

/-!
# The parameters and the table of ranks: all numbers fit, and the table as a function on the machine

Everything is proved here from one bound, `Prep σ N q`: `2 ^ 17 (N + 3) (q + 1) ≤ lim` for an array of `N` cells.

* `prep_safe`: the conditions of `prepS`.
* `tape_cert`: if cell `r < R` of the tape holds the number `words r`, then a closure that knows only `T` is a program for the table `ofWords words T M R`,
  `T = side (N + 3)`, `M = T²`, at every scale and every repetition. One entry takes `O(L)` steps of the machine.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine

open Steps V DirectLIS
open DynLIS.CubeOuter (side)
open DynLIS.CubeOuter.O8 (side_five side_cube_le)
open C.RangeLIS.Machine

variable {σ : Setting} {N q : ℕ}

/-- The words are long enough for the parameters. -/
def Prep (σ : Setting) (N q : ℕ) : Prop := 2 ^ 17 * ((N + 3) * (q + 1)) ≤ σ.lim

theorem Prep.nat (h : Prep σ N q) {a : ℕ} (ha : a ≤ 2 ^ 17 * (N + 3)) : a ≤ σ.lim :=
  ha.trans ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))).trans h)

theorem Prep.fits (h : Prep σ N q) {a : ℕ} (ha : a ≤ 2 ^ 17 * (N + 3)) : σ.fits a := σ.lim_fits (h.nat ha)

theorem cube_le {t n : ℕ} (h : t ^ 3 ≤ n) : (t + 1) ^ 3 ≤ 8 * n + 8 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · omega
  · have : (t + 1) ^ 3 ≤ (2 * t) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [mul_pow] at this; omega

theorem sideGo_safe (h : Prep σ N q) : sideGo.Safe σ (N + 3) (N + 3) 0 := by
  refine ⟨fun n _ t => n = N + 3 ∧ t ^ 3 ≤ n, ⟨rfl, by simp⟩, ?_⟩
  rintro n f t ⟨rfl, ht⟩
  have c := cube_le ht
  have e : (t + 1) * (t + 1) * (t + 1) = (t + 1) ^ 3 := by ring
  have h1 : t + 1 ≤ (t + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h2 : (t + 1) * (t + 1) ≤ (t + 1) ^ 3 := by rw [← e]; exact Nat.le_mul_of_pos_right _ (by omega)
  have f1 := h.fits (show t + 1 ≤ _ by omega)
  refine ⟨fun _ _ => f1, fun _ _ => f1, fun _ _ => h.fits (by omega), fun _ _ => f1, fun _ _ => h.fits (by omega), fun _ _ hc => ⟨rfl, e ▸ hc⟩, fun _ _ _ => f1⟩

theorem side_le (N : ℕ) : side (N + 3) ≤ 42 * (N + 3) := (Nat.le_self_pow (by norm_num) _).trans (side_cube_le (by omega))

theorem sideS_safe (h : Prep σ N q) : sideS.Safe σ (N + 3) := by
  refine ⟨sideGo_safe h, ?_⟩
  rintro x rfl
  refine h.fits ?_
  rw [(sideGo_spec (N + 3) (N + 3) 0 (by simp) (by omega)).1]
  have := Nat.findGreatest_le (P := fun t => t ^ 3 ≤ N + 3) (N + 3)
  omega

theorem repOf_safe (h : Prep σ N q) : repOf.Safe σ (N + 3) q := by
  have l : Nat.log 2 (N + 3) + 1 ≤ N + 3 := Nat.log_lt_self 2 (by omega)
  have b : (Nat.log 2 (N + 3) + 1) * q ≤ (N + 3) * (q + 1) := Nat.mul_le_mul l (by omega)
  have h' : 2 ^ 17 * ((N + 3) * (q + 1)) ≤ σ.lim := h
  exact ⟨h.nat (by omega), h.fits (by omega), σ.lim_fits (by omega), σ.lim_fits (by omega)⟩

/-- **All numbers of `prepS` fit.** -/
theorem prep_safe {a : _root_.RangeLIS.Arr} (h : Prep σ a.length q) : prepS.Safe σ q a := by
  have f := h.fits (show a.length + 3 ≤ _ by omega)
  refine ⟨lenL_safe (σ := σ) ((h.nat (show a.length ≤ _ by omega)).trans σ.lim_le), ?_, ?_, ?_, ?_⟩ <;> rintro x rfl <;> rw [val_lenL]
  exacts [f, sideS_safe h, f, repOf_safe h]

/-! ### The table -/

/-- The number in cell `a` of the tape. -/
theorem Rule.tape {n K k a z : ℕ} {ρ c : V} (h : Cert σ n K ρ a c (Ty.nat σ) k) (e : σ.tape a = Option.some (z : ℤ)) (f : σ.fits z) :
    Cert σ n K ρ z (seq c (prim 9)) (Ty.nat σ) (k + 3) := Cert.of_free fun hn => by
  obtain ⟨_, ⟨rfl, _⟩, h1⟩ := h.free hn
  have e1 : op σ 9 (int a) = Option.some (int z) := by change (σ.tape (Int.toNat a)).map _ = _; rw [Int.toNat_natCast, e]; rfl
  exact ⟨_, ⟨rfl, f⟩, (h1.seq (Ev.prim e1)).mono (by tb σ)⟩

/-- `800 T 2^k`, for the scales `k` that occur. -/
theorem scale_le (k : Shared.Scale (side (N + 3) ^ 2)) : 800 * (side (N + 3) * 2 ^ (k : ℕ)) ≤ 33600 * (N + 3) := by
  have h1 : 2 ^ (k : ℕ) ≤ side (N + 3) ^ 2 := (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ k.isLt)).trans
    (Nat.pow_log_le_self 2 (pow_ne_zero _ (by have := side_five (N + 3); omega)))
  have h2 : side (N + 3) * 2 ^ (k : ℕ) ≤ side (N + 3) ^ 3 := (Nat.mul_le_mul_left _ h1).trans (le_of_eq (by ring))
  have := side_cube_le (n := N + 3) (by omega)
  omega

theorem rank_safe (h : Prep σ N q) (k : Shared.Scale (side (N + 3) ^ 2)) (z : ℕ) : rankOf.Safe σ (side (N + 3)) k z := by
  have b := scale_le k
  have five := side_five (N + 3)
  have p := Nat.le_mul_of_pos_left (2 ^ (k : ℕ)) (show 0 < side (N + 3) by omega)
  have b2 := two_le_width (T := side (N + 3)) (by omega) k
  have e : Hand.pow2 (k : ℕ) = 2 ^ (k : ℕ) := rfl
  have c : ceilPow (800 * (side (N + 3) * 2 ^ (k : ℕ))) ≤ 67200 * (N + 3) := by
    have h1 := Nat.pow_log_le_self 2 (show 800 * (side (N + 3) * 2 ^ (k : ℕ)) - 1 ≠ 0 by omega)
    unfold ceilPow Hand.pow2
    rw [pow_succ]; omega
  have pos : 0 < ceilPow (800 * (side (N + 3) * 2 ^ (k : ℕ))) := Nat.pow_pos (by norm_num)
  have m := Nat.mod_lt z pos
  refine ⟨Hand.Tiny.of_lim (h.nat (by omega)), ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩ <;> rw [e]
  · exact h.fits (by omega)
  · exact h.fits (by omega)
  · exact h.nat (by omega)
  · refine h.fits (le_trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le (le_trans c (by omega)))
  · exact Hand.Tiny.of_lim (h.nat (le_trans c (by omega)))
  · exact h.fits (by omega)

/-- The program for one entry, on `((-, ((-, T), scale)), repetition)`, and the table, on `T`. -/
noncomputable def entryC : V := seq (both (path [false, true, false, true]) (both (path [false, true, true]) (seq (path [true]) (prim 9)))) rankOf.code
noncomputable def tableC : V := both (quote (both (quote entryC) ident)) ident

noncomputable def tableK : ℕ := rankOf.k + 60

/-- **The table of ranks is a function on the machine.** -/
theorem tape_cert (slow : σ.Slow 1) (h : Prep σ N q) {R : ℕ} {words : ℕ → ℕ} (tape : ∀ r < R, σ.tape r = Option.some (words r : ℤ)) (fit : ∀ r < R, σ.fits (words r))
    {n K k : ℕ} {ρ c : V} (hT : Cert σ n K ρ (side (N + 3)) c (Ty.nat σ) k) :
    Cert σ n K ρ (ofWords words (side (N + 3)) (side (N + 3) ^ 2) R) (seq c tableC)
      (Ty.fn σ tableK rankOf.req (Ty.fin σ) (fun _ => True) fun _ => Ty.fn σ tableK rankOf.req (Ty.fin σ) (fun _ => True) fun _ => Ty.nat σ) (k + 7) := by
  refine hT.withArg fun u hu => ?_
  refine Cert.lamUp (kb := 5) (fun m hm z x v hx _ => ?_) (by unfold tableK; omega)
  refine Cert.lamUp (kb := 13 + (10 + (4 + 3) + 3) + 3 + rankOf.k + 2) (fun m' hm' z' r w hr _ => ?_) ?_
  · have hu' : (Ty.nat σ).R m' (side (N + 3)) u := hu
    have hx' : (Ty.nat σ).R m' (x : ℕ) v := hx
    have hr' : (Ty.nat σ).R m' (r : ℕ) w := hr
    have h1 : Cert σ m' rankOf.req (V.pair (V.pair z' (V.pair (V.pair z u) v)) w) (side (N + 3)) (path [false, true, false, true]) (Ty.nat σ) 13 :=
      Cert.var (v := u) hu' _ rfl rfl rfl
    have h2 : Cert σ m' rankOf.req (V.pair (V.pair z' (V.pair (V.pair z u) v)) w) (x : ℕ) (path [false, true, true]) (Ty.nat σ) 10 :=
      Cert.var (v := v) hx' _ rfl rfl rfl
    have h3 : Cert σ m' rankOf.req (V.pair (V.pair z' (V.pair (V.pair z u) v)) w) (r : ℕ) (path [true]) (Ty.nat σ) 4 := Cert.var (v := w) hr' _ rfl rfl rfl
    refine Cert.eq (show ofWords words _ _ R x r = rankOf (side (N + 3)) x (words r) from rfl) ?_
    have h4 := Rule.tape h3 (tape r r.isLt) (fit r r.isLt)
    have safe := rank_safe h x (words r)
    have key := rankOf.cert slow (side (N + 3)) x (words r) h1 h2 h4 le_rfl safe
    unfold entryC
    exact key
  · unfold tableK; omega

end RangeLIS.Machine
