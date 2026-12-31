import RangeLIS.Machine.BelowStop
import RangeLIS.BelowHalf.Guard

/-!
# `meterS` and `stopS`, without a condition on the cost of the job

`meter_cert`, `stop_cert`: certificates for `Guard.meterS k m` and `Guard.stopS k m`. The value is the one of the Lean program for every job, so the count that is compared with `k` is the number of counted steps of `m`,
and the count that comes out is `3 min k m.cost + 1` or `min k m.cost + 1`. What is assumed of the job is `Job` (`BelowStop.lean`): nothing about `σ` if it is stopped. New: the limit itself must fit, `k + 1 ≤ lim`.
The result of the job is stored with `Ty.above`: right in every setting above `σ`.
-/

set_option autoImplicit false

noncomputable section

namespace RangeLIS.Machine

open V State LaterRule RangeLIS.BelowHalf.Guard

/-- `(r, c)` to `(r, 3 c + 1)`. -/
def meterOut : V := both (path [false]) (Rule.bin 3 (Rule.bin 5 (quote (int (3 : ℕ))) (path [true])) (quote (int (1 : ℕ))))

/-- The same without the count of the job in the result, and with `c + 1`. -/
def stopOut : V := seq (both (path [false]) ident)
  (branch (both (both (path [false, false, false]) (quote (int 0))) (Rule.bin 3 (path [true]) (quote (int (1 : ℕ)))))
    (both (quote (int 0)) (Rule.bin 3 (path [true]) (quote (int (1 : ℕ))))))

def meterC (Q : ℕ) (p cu ck : V) : V := seq (both cu ck) (seq (stopC Q p) meterOut)
def stopsC (Q : ℕ) (p cu ck : V) : V := seq (both cu ck) (seq (stopC Q p) stopOut)

variable {σ : Setting} {α β : Type} {T : Setting → Ty α} {A : Ty β} [Free A] {m : Steps α} {a : β} {n K k k₁ K₁ Q kk ku : ℕ} {ρ p cu ck : V}

theorem add_ev {x y z : ℕ} {u ca cb : V} {t t' : ℕ} (h1 : Ev σ ca u (int x) t) (h2 : Ev σ cb u (int y) t') (e : x + y = z) (f : σ.fits (z : ℤ) = true) :
    Ev σ (Rule.bin 3 ca cb) u (int z) (t + t' + 6) := by
  subst e
  refine (Ev.arith (h1.both h2) ?_).mono (by omega)
  change σ.put _ = _
  rw [← Nat.cast_add]; exact Setting.put_fits f

theorem mul_ev {x y z : ℕ} {u ca cb : V} {t t' : ℕ} (h1 : Ev σ ca u (int x) t) (h2 : Ev σ cb u (int y) t') (e : x * y = z) (f : σ.fits (z : ℤ) = true) :
    Ev σ (Rule.bin 5 ca cb) u (int z) (t + t' + 6) := by
  subst e
  refine (Ev.arith (h1.both h2) ?_).mono (by omega)
  change σ.put _ = _
  rw [← Nat.cast_mul]; exact Setting.put_fits f

/-- The common part: the arguments, the limit and the stopped job; then any program `f`. -/
theorem guard_ev (tight : Tight σ) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room Q) (hu : Cert σ n K ρ a cu A ku) (hk : Cert σ n K ρ k ck (Ty.nat σ) kk)
    (job : ∀ u, A.R n a u → u.Bdd (2 ^ (σ.L - 1)) ∧ Job T σ k k₁ K₁ p u m) (lim : k + 1 ≤ σ.lim) (h1 : k₁ ≤ Q) (h2 : K₁ ≤ Q) (bp : p.Bdd (2 ^ (σ.L - 1))) (hn : n ≤ σ.lim)
    (hK : stopT Q ≤ K) :
    ∃ r, (if m.cost ≤ k then ∃ w, (Ty.above T σ).R 0 m.val w ∧ r = pair (pair w (int m.cost)) (int 0) else r = int 0) ∧
      ∀ {f v : V} {c d : ℕ}, d ≤ 100 → min k m.cost + 1 ≤ c → Ev σ f (pair r (int (min k m.cost : ℕ))) v d → Ev σ (seq (both cu ck) (seq (stopC Q p) f)) ρ v (σ.W * (ku + kk + 120 + K * c)) := by
  obtain ⟨u, hu1, hu2⟩ := hu.free hn
  obtain ⟨bu, jb⟩ := job u hu1
  obtain ⟨r, e1, e2⟩ := stop_ev tight whole slow room lim h1 h2 bp bu jb
  refine ⟨r, e2, fun {f v c d} hd hc hf => ((hu2.both (LaterRule.out hk hn)).seq (e1.seq hf)).mono ?_⟩
  have W1 := σ.one
  have h3 : σ.W * (stopT Q * (min k m.cost + 1)) ≤ σ.W * (K * c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hK hc)
  simp only [Nat.mul_add, Nat.mul_zero, Nat.add_zero] at h3 ⊢
  omega

theorem meter_cert (tight : Tight σ) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room Q) (hu : Cert σ n K ρ a cu A ku) (hk : Cert σ n K ρ k ck (Ty.nat σ) kk)
    (job : ∀ u, A.R n a u → u.Bdd (2 ^ (σ.L - 1)) ∧ Job T σ k k₁ K₁ p u m) (lim : k + 1 ≤ σ.lim) (h1 : k₁ ≤ Q) (h2 : K₁ ≤ Q) (bp : p.Bdd (2 ^ (σ.L - 1))) (hK : stopT Q ≤ K) :
    Cert σ n K ρ (meterS k m) (meterC Q p cu ck) (Ty.steps ((Ty.above T σ).prod (Ty.nat σ)).opt) (ku + kk + 120) := fun hn _ => by
  obtain ⟨e1, e2⟩ := meterS_spec k m
  have b := (quantum_le room lim).2.2.2
  have mk : min k m.cost ≤ k := min_le_left _ _
  obtain ⟨r, hr, go⟩ := guard_ev tight whole slow room hu hk job lim h1 h2 bp hn hK
  change ∃ v, (∃ w, v = pair w (int (meterS k m).cost) ∧ Ty.optR _ n (meterS k m).val w) ∧ Ev σ _ ρ v (σ.W * (_ + K * (meterS k m).cost))
  rw [e1, e2]
  refine ⟨_, ⟨r, rfl, ?_⟩, go (d := 40) (by norm_num) (by omega)
    (((Ev.part _ rfl rfl).both (add_ev (mul_ev (Ev.quote _ _) (Ev.part [true] rfl rfl) rfl (Setting.nat (by omega))) (Ev.quote _ _) rfl (Setting.nat (by omega)))).mono (by simp))⟩
  by_cases h : m.cost ≤ k
  · rw [ite_eq_left h] at hr ⊢
    obtain ⟨w, hw, rfl⟩ := hr
    exact ⟨_, rfl, w, _, rfl, hw, rfl, Setting.nat (by omega)⟩
  · rw [ite_eq_right h] at hr ⊢
    exact hr

theorem stop_cert (tight : Tight σ) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room Q) (hu : Cert σ n K ρ a cu A ku) (hk : Cert σ n K ρ k ck (Ty.nat σ) kk)
    (job : ∀ u, A.R n a u → u.Bdd (2 ^ (σ.L - 1)) ∧ Job T σ k k₁ K₁ p u m) (lim : k + 1 ≤ σ.lim) (h1 : k₁ ≤ Q) (h2 : K₁ ≤ Q) (bp : p.Bdd (2 ^ (σ.L - 1))) (hK : stopT Q ≤ K) :
    Cert σ n K ρ (stopS k m) (stopsC Q p cu ck) (Ty.steps (Ty.above T σ).opt) (ku + kk + 120) := fun hn _ => by
  have b := (quantum_le room lim).2.2.2
  have mk : min k m.cost ≤ k := min_le_left _ _
  obtain ⟨r, hr, go⟩ := guard_ev tight whole slow room hu hk job lim h1 h2 bp hn hK
  change ∃ v, (∃ w, v = pair w (int (stopS k m).cost) ∧ Ty.optR _ n (stopS k m).val w) ∧ Ev σ _ ρ v (σ.W * (_ + K * (stopS k m).cost))
  rw [stopS_val, stopS_cost]
  have cnt : ∀ x : V, Ev σ (Rule.bin 3 (path [true]) (quote (int (1 : ℕ)))) (pair x (int (min k m.cost : ℕ))) (int (min k m.cost + 1 : ℕ)) 12 := fun x =>
    (add_ev (Ev.part [true] rfl rfl) (Ev.quote _ _) rfl (Setting.nat (by omega))).mono (by simp)
  by_cases h : m.cost ≤ k
  · rw [ite_eq_left h] at hr ⊢
    obtain ⟨w, hw, rfl⟩ := hr
    exact ⟨_, ⟨pair w (int 0), rfl, w, rfl, hw⟩, go (d := 60) (by norm_num) le_rfl
      ((((Ev.part _ rfl rfl).both Ev.ident).seq (Ev.branch_true (fun h => by cases h) (((Ev.part _ rfl rfl).both (Ev.quote _ _)).both (cnt _)))).mono (by simp))⟩
  · rw [ite_eq_right h] at hr ⊢
    subst hr
    exact ⟨_, ⟨int 0, rfl, rfl⟩, go (d := 60) (by norm_num) le_rfl
      ((((Ev.part _ rfl rfl).both Ev.ident).seq (Ev.branch_false ((Ev.quote _ _).both (cnt _)))).mono (by simp))⟩

end RangeLIS.Machine
