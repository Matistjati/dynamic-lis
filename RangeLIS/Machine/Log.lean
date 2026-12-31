import RangeLIS.Machine.ArrRules
import RangeLIS.Charges.Passes

/-!
# Logarithm, remainder, and arrays that are filled by pushes

`Nat.log 2 a` is free in the cost model. On the machine it takes `O(log a)` steps, a constant number of slow ones (`absorb`). `Array.push` is only
used in `Charges.toArrayS`, which is equal to `toArrayL` as a computation, so the array is built at once.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps V Charges

@[cert_eqn] theorem toArrayS_eqn {α : Type} (l : List α) : toArrayS l = toArrayL l := toArrayS_eq l

@[cert_eqn] theorem logS_eqn (n : ℕ) : logS n = (do
    tick
    if n ≤ 1 then return 0
    else
      let r ← logS (n / 2)
      return r + 1) := logS.eq_1 n

end RangeLIS.Machine

translate RangeLIS.Charges.logS RangeLIS.Charges.toArrayS

namespace RangeLIS.Machine

open Steps V Charges C.RangeLIS.Charges

variable {σ : Setting} {n K : ℕ} {ρ : V} {ca cb : V} {ka kb : ℕ}

theorem logS_safe (σ : Setting) {a : ℕ} (h : a ≤ 2 ^ (σ.L - 1)) : logS.Safe σ a := by
  refine ⟨fun a => a ≤ 2 ^ (σ.L - 1), h, fun a h => ⟨?_, ?_⟩⟩
  · intro _; change a / 2 ≤ _; omega
  · rintro h1 x rfl
    have h2 : Nat.log 2 (a / 2) ≤ a / 2 := Nat.log_le_self 2 _
    rw [logS_val]
    exact Setting.nat (by omega)

namespace Rule

@[cert] theorem natLog {a : ℕ} (slow : σ.Slow 1) (h : Cert σ n K ρ a ca (Ty.nat σ) ka) (small : a ≤ σ.lim) :
    Cert σ n K ρ (Nat.log 2 a) (seq ca (seq (seq (path []) logS.code) Machine.fst)) (Ty.nat σ) (ka + (logS.k + logS.req * 3 + 60)) :=
  Cert.of_free fun hn => by
  obtain ⟨v, h1, e1⟩ := h.free hn
  have big : a ≤ 2 ^ (σ.L - 1) := small.trans σ.lim_le
  have hc : (logS a).cost ≤ σ.L - 1 + 1 := by
    rw [logS_cost]; have := Nat.log_mono_right (b := 2) big; rw [Nat.log_pow (by norm_num)] at this; omega
  have cert : Cert σ.fast (2 ^ (σ.L - 1)) logS.req v (logS a) _ (Ty.steps (Ty.nat σ.fast)) _ := logS.cert a (at_ (m := 2 ^ (σ.L - 1)) (A := Ty.nat σ.fast) h1 [] rfl rfl) le_rfl
    (logS_safe σ.fast big)
  have cert' : Cert σ.fast _ _ _ (logS a) _ (Ty.steps ((Ty.nat σ).at n)) _ := fun x y => by
    obtain ⟨_, ⟨w, rfl, h⟩, e⟩ := cert x y
    exact ⟨_, ⟨w, rfl, h⟩, e⟩
  obtain ⟨w, h6, e4⟩ := absorb cert' (hc.trans (pow_big σ)) (b := 3) (s := 0) (by have := σ.pos; have := slow.le; omega) (logS_val a)
  refine ⟨w, h6, (e1.seq e4).mono ?_⟩
  simp only [List.length_nil]
  generalize logS.k = k at *
  generalize logS.req = r at *
  tb σ

/-- `a - a / b * b`. -/
@[cert] theorem natMod {a b : ℕ} (ha : Cert σ n K ρ a ca (Ty.nat σ) ka) (hb : Cert σ n K ρ b cb (Ty.nat σ) kb) :
    Cert σ n K ρ (a % b) (bin 4 ca (bin 5 (bin 6 ca cb) cb)) (Ty.nat σ) (ka + (ka + kb + 6 + kb + 6) + 6) := Cert.of_free fun hn => by
  obtain ⟨_, ⟨rfl, f⟩, e⟩ := ha.free hn
  have le : a / b * b ≤ a := Nat.div_mul_le_self a b
  have f1 : σ.fits ((a / b * b : ℕ) : ℤ) := σ.down _ _ (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact le) f
  have f2 : σ.fits ((a % b : ℕ) : ℤ) := σ.down _ _ (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact Nat.mod_le a b) f
  have e : ((a : ℤ) - ((a / b * b : ℕ) : ℤ)) = ((a % b : ℕ) : ℤ) := by rw [← Nat.cast_sub le]; congr 1; have := Nat.div_add_mod' a b; omega
  exact (binary (E := Ty.nat σ) (e := a % b) 4 ha (natMul (natDiv ha hb) hb f1) fun _ _ ⟨e1, _⟩ ⟨e2, _⟩ => by
    subst e1 e2; exact ⟨_, Setting.put_fits (by rw [e]; exact f2), by rw [e], f2⟩).free hn

end Rule

end RangeLIS.Machine
