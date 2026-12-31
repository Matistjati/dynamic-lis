import RangeLIS.Machine.BelowRun

/-!
# A job that is stopped, however expensive it is and also if it overflows

`Guard.stopS k m` and `Guard.meterS k m` compare the cost of `m` with `k`. The machine counts while it works and stops in the middle. `stop_ev`: the program `stopC Q p`, on `(u, k)`, where `p` on `u` does the job `m`,
returns `m.val` and `m.cost` exactly if `m.cost ≤ k`, in a time of `min k m.cost + 1` packs of `W` steps.

**What is assumed of the job** (`Job`): a certificate in `σ` itself if `m.cost ≤ k`; and one in every setting above `σ` in which all numbers fit and the cost can be counted. So for a job that is stopped nothing is
assumed about `σ`: no bound for its cost and none for its numbers. The first of these is the condition that no theorem gives on a bad tape.

**What is compared**: the exact number of counted steps, which the job returns with its result. The number of steps of the machine is only used to end the work: after `Q W (k + 1)` of them a job with `m.cost ≤ k` has
ended. If the job has ended by then its count is compared with `k`; if it has not ended, or is dead because of an overflow, the count is larger than `k`.

`Ty.above T`: the value is right in `σ` and in every setting above `σ` in which all numbers fit (`Near`), and its numbers are small. So it can be given to the next job.
-/

set_option autoImplicit false

noncomputable section

namespace RangeLIS.Machine

open V State LaterRule

/-- `σ` itself, or above `σ` and all numbers fit. -/
def Near (σ τ : Setting) : Prop := Above σ τ ∧ (τ = σ ∨ Free' τ)

/-- `v` is a code of `a` in `σ` and in every setting above `σ` in which all numbers fit. -/
def Ty.above {α : Type} (T : Setting → Ty α) (σ : Setting) : Ty α :=
  ⟨fun _ a v => (∀ τ, Near σ τ → (T τ).R 0 a v) ∧ v.Bdd (2 ^ (σ.L - 1)), fun _ => id, fun _ => 0⟩

instance {α : Type} {T : Setting → Ty α} {σ : Setting} : Free (Ty.above T σ) := ⟨fun _ => rfl⟩
instance {α : Type} {T : Setting → Ty α} {σ : Setting} : Flat (Ty.above T σ) := ⟨id⟩

/-- The program `p` on `u` does the job `m`; see above. -/
def Job {α : Type} (T : Setting → Ty α) (σ : Setting) (k k₁ K₁ : ℕ) (p u : V) (m : Steps α) : Prop :=
  ∀ τ, Above σ τ → (τ = σ ∧ m.cost ≤ k ∨ Free' τ) → m.cost ≤ τ.lim → ∃ w, (T τ).R 0 m.val w ∧ Ev τ p u (pair w (int m.cost)) (τ.W * (k₁ + K₁ * m.cost))

/-! ### The program -/

/-- `2 ^ (L - 1)`. -/
def topC : V := seq (seq (both (prim 10) (quote (int 1))) (prim 4)) (seq (seq (path []) C.RangeLIS.Charges.pow2S.code) Machine.fst)

/-- `(none, k)`. -/
def overC : V := both (quote (int 0)) (path [true])

/-- On `(q, k)`: the job has ended in the state `q`, or not. -/
def endC : V := tst [false, false] 2 overC <| ifHalt (seq (both (Rule.bin 7 (path [true]) (path [false, true, false, true])) ident)
  (branch overC (both (both (path [false, true, false]) (quote (int 0))) (path [false, true, false, true])))) overC

/-- On `(u, k)`. -/
def stopC (Q : ℕ) (p : V) : V := seq (both (seq (both topC (both (mkRun (quote p) (path [false]) (quote bot)) (quantum Q (Rule.bin 3 (path [true]) (quote (int (1 : ℕ))))))) loopSC) (path [true])) endC

/-- The time. -/
def stopT (Q : ℕ) : ℕ := turnT * Q + C.RangeLIS.Charges.pow2S.k + C.RangeLIS.Charges.pow2S.req * 3 + 1500

variable {σ : Setting}

theorem topC_ev (slow : σ.Slow 1) (word : σ.word = σ.L) (ρ : V) :
    Ev σ topC ρ (int ((2 ^ (σ.L - 1) : ℕ) : ℤ)) (σ.W * (C.RangeLIS.Charges.pow2S.k + C.RangeLIS.Charges.pow2S.req * 3 + 80)) := by
  have hL : σ.L - 1 < 2 ^ (σ.L - 1) := Nat.lt_two_pow_self
  have f1 : σ.fits ((σ.L - 1 : ℕ) : ℤ) = true := Setting.nat hL.le
  have e1 : Ev σ (seq (both (prim 10) (quote (int 1))) (prim 4)) ρ (int ((σ.L - 1 : ℕ) : ℤ)) 8 := by
    refine (Ev.arith ((Ev.prim (o := 10) (x := ρ) (v := int σ.L) (show some (int (σ.word : ℤ)) = _ by rw [word])).both (Ev.quote _ _)) ?_).mono (by omega)
    change σ.put _ = _
    rw [show ((σ.L : ℕ) : ℤ) - 1 = ((σ.L - 1 : ℕ) : ℤ) by have := σ.pos; push_cast [Nat.cast_sub (by omega : 1 ≤ σ.L)]; ring]
    exact Setting.put_fits f1
  have c : Cert σ 0 0 ρ (σ.L - 1) (seq (both (prim 10) (quote (int 1))) (prim 4)) (Ty.nat σ) 8 := Cert.of_free fun _ => ⟨_, ⟨rfl, f1⟩, e1.mono (tm0 σ.one le_rfl)⟩
  obtain ⟨_, ⟨rfl, _⟩, e⟩ := (Hand.pow2Rule slow c (le_refl (2 ^ (σ.L - 1)))).free (Nat.zero_le _)
  refine e.mono (Nat.mul_le_mul_left _ (by omega))

theorem overC_ev (q : V) (k : ℕ) : Ev σ overC (pair q (int k)) (pair (int 0) (int k)) 8 := ((Ev.quote _ _).both (Ev.part _ rfl rfl)).mono (by simp)

theorem endC_dead (k : ℕ) : Ev σ endC (pair (encD trap) (int k)) (pair (int 0) (int k)) 60 := (tst_true rfl rfl (overC_ev _ k)).mono (by simp)

theorem endC_live {q : State} (hq : Good q) (ne : ∀ w, q ≠ ret w bot) (k : ℕ) : Ev σ endC (pair (enc q) (int k)) (pair (int 0) (int k)) 200 := by
  have h := ifHalt_false (σ := σ) (a := seq (both (Rule.bin 7 (path [true]) (path [false, true, false, true])) ident)
    (branch overC (both (both (path [false, true, false]) (quote (int 0))) (path [false, true, false, true])))) hq ne (overC_ev (enc q) k)
  cases q with
  | trap => exact hq.elim
  | run c x s => exact (tst_false (j := 0) rfl rfl (by decide) h).mono (by simp)
  | ret x s => exact (tst_false (j := 1) rfl rfl (by decide) h).mono (by simp)

theorem endC_done (w : V) (c k : ℕ) : Ev σ endC (pair (enc (ret (pair w (int c)) bot)) (int k))
    (pair (if c ≤ k then pair (pair w (int c)) (int 0) else int 0) (int (min k c : ℕ))) 260 := by
  have t : Ev σ (Rule.bin 7 (path [true]) (path [false, true, false, true])) (pair (enc (ret (pair w (int c)) bot)) (int k)) (int (if (k : ℤ) < c then 1 else 0)) 30 :=
    (Ev.arith ((Ev.part (v := int k) [true] rfl rfl).both (Ev.part (v := int c) [false, true, false, true] rfl rfl)) rfl).mono (by simp)
  refine (tst_false (j := 1) (t := 200) rfl rfl (by decide) ((ifHalt_true (t := 110) ?_).mono (by omega))).mono (by simp)
  by_cases h : c ≤ k
  · rw [ite_eq_right (by omega)] at t
    rw [ite_eq_left h, min_eq_right h]
    exact ((t.both Ev.ident).seq (Ev.branch_false (((Ev.part _ rfl rfl).both (Ev.quote _ _)).both (Ev.part _ rfl rfl)))).mono (by simp)
  · rw [ite_eq_left (by omega)] at t
    rw [ite_eq_right h, min_eq_left (by omega)]
    exact ((t.both Ev.ident).seq (Ev.branch_true (by decide) (overC_ev _ k))).mono (by omega)

/-! ### The theorem -/

theorem fine_iter (tight : Tight σ) (word : σ.word = σ.L) {w : V} : ∀ (j : ℕ) {r : ℕ} {q : State}, q.Bdd (2 ^ (σ.L - 1)) → (step σ)^[r] q = ret w bot → (sstep σ)^[j] q = (step σ)^[j] q
  | 0, _, _, _, _ => rfl
  | j + 1, r, q, hb, e => by
    by_cases halt : q = ret w bot
    · subst halt
      rw [halt_iter]; exact Function.iterate_fixed rfl _
    · cases r with
      | zero => exact absurd e halt
      | succ r =>
        rw [iter_succ, iter_succ, sstep_fine tight hb (no_trap e)]
        exact fine_iter tight word j (step_bdd tight word hb) (by rw [← iter_succ]; exact e)

theorem live_iter (tight : Tight σ) (word : σ.word = σ.L) {τ : Setting} (h : Above σ τ) {w : V} : ∀ (j : ℕ) {r : ℕ} {q : State}, Live σ τ w r q →
    (sstep σ)^[j] q = trap ∨ Good ((sstep σ)^[j] q) ∧ ((sstep σ)^[j] q).Bdd (2 ^ (σ.L - 1)) ∧ (sstep σ)^[j] q = (step τ)^[j] q
  | 0, _, _, l => l.imp id fun ⟨a, b, _⟩ => ⟨a, b, rfl⟩
  | j + 1, r, q, l => by
    obtain rfl | ⟨l1, l2, l3⟩ := id l
    · exact Or.inl (dead_iter _)
    by_cases halt : q = ret w bot
    · subst halt
      have e : (sstep σ)^[j + 1] (ret w bot) = ret w bot := Function.iterate_fixed rfl _
      rw [e, halt_iter]; exact Or.inr ⟨l1, l2, rfl⟩
    · cases r with
      | zero => exact absurd l3 halt
      | succ r =>
        rw [iter_succ, iter_succ]
        by_cases ns : sstep σ q = trap
        · rw [ns]; exact Or.inl (dead_iter _)
        · rw [← sstep_eq h (no_trap l3) ns]
          exact live_iter tight word h j (l.next tight word h)

variable {α : Type} {T : Setting → Ty α} {m : Steps α} {k k₁ K₁ Q : ℕ} {p u : V}

theorem stop_ev (tight : Tight σ) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room Q) (hk : k + 1 ≤ σ.lim) (h1 : k₁ ≤ Q) (h2 : K₁ ≤ Q)
    (bp : p.Bdd (2 ^ (σ.L - 1))) (bu : u.Bdd (2 ^ (σ.L - 1))) (job : Job T σ k k₁ K₁ p u m) :
    ∃ r, Ev σ (stopC Q p) (pair u (int k)) (pair r (int (min k m.cost : ℕ))) (σ.W * (stopT Q * (min k m.cost + 1))) ∧
      (if m.cost ≤ k then ∃ w, (Ty.above T σ).R 0 m.val w ∧ r = pair (pair w (int m.cost)) (int 0) else r = int 0) := by
  have word := room.word
  have three : (3 : ℕ) ≤ 2 ^ (σ.L - 1) := (by norm_num : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) (by have := σ.pos; omega))
  have b0 : (run p u bot).Bdd (2 ^ (σ.L - 1)) := ⟨bp, bu, ⟨three, Nat.zero_le _⟩, Nat.zero_le _⟩
  have W1 := σ.one
  obtain ⟨J, hJ⟩ : ∃ J, J = Q * (σ.L * (k + 1)) := ⟨_, rfl⟩
  have fJ : σ.fits (J : ℤ) = true := by rw [hJ]; exact Setting.nat (quantum_le room hk).1
  have eJ : Ev σ (quantum Q (Rule.bin 3 (path [true]) (quote (int (1 : ℕ))))) (pair u (int k)) (int J) (σ.W * 40) := by
    have fk : σ.fits (k : ℤ) = true := σ.lim_fits (by omega)
    have := out (n := 0) (K := 0) (quantum_cert (σ := σ) (ρ := pair u (int k)) room hk (Rule.natAdd (natAt fk [true] rfl rfl) (const (one_fits σ)) (σ.lim_fits hk))) (Nat.zero_le _)
    rw [hJ]
    exact this.mono (Nat.mul_le_mul_left _ (by simp))
  -- the run of the loop, if the job ends in `τ` after `r` steps
  have go : ∀ {τ : Setting} {w : V} {r : ℕ}, Above σ τ → (step τ)^[r] (run p u bot) = ret w bot → ∀ {res : V}, Ev σ endC (pair (encD ((sstep σ)^[J] (run p u bot))) (int k)) res 300 →
      min J r ≤ σ.W * (Q * (min k m.cost + 1)) → Ev σ (stopC Q p) (pair u (int k)) res (σ.W * (stopT Q * (min k m.cost + 1))) := by
    intro τ w r ab e res he hr
    have l : Live σ τ w r (run p u bot) := Or.inr ⟨Stk.bot, b0, e⟩
    have e1 := loopSC_ev tight word ab fJ l
    have e0 : Ev σ (mkRun (quote p) (path [false]) (quote bot)) (pair u (int k)) (encD (run p u bot)) 20 := by
      unfold mkRun; exact ((Ev.quote _ _).both ((Ev.quote _ _).both ((Ev.part _ rfl rfl).both (Ev.quote _ _)))).mono (by simp)
    refine ((((topC_ev (slow.mono rfl) word _).both (e0.both eJ)).seq e1).both (Ev.part _ rfl rfl) |>.seq he).mono ?_
    have h3 : turnT * min J r ≤ σ.W * (turnT * Q * (min k m.cost + 1)) := (Nat.mul_le_mul_left _ hr).trans (le_of_eq (by ring))
    have h4 : ∀ c, σ.W * c ≤ σ.W * (c * (min k m.cost + 1)) := fun c => Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
    have h5 := h4 (C.RangeLIS.Charges.pow2S.k + C.RangeLIS.Charges.pow2S.req * 3 + 1500)
    unfold stopT
    rw [show σ.W * ((turnT * Q + C.RangeLIS.Charges.pow2S.k + C.RangeLIS.Charges.pow2S.req * 3 + 1500) * (min k m.cost + 1)) = σ.W * (turnT * Q * (min k m.cost + 1)) +
      σ.W * ((C.RangeLIS.Charges.pow2S.k + C.RangeLIS.Charges.pow2S.req * 3 + 1500) * (min k m.cost + 1)) by ring]
    simp only [List.length_cons, List.length_nil, Nat.mul_add] at h3 h5 ⊢
    omega
  by_cases hc : m.cost ≤ k
  · -- the job is not stopped: the certificate in `σ`
    have ab := Above.refl whole slow
    obtain ⟨w, hw, ev⟩ := job σ ab (Or.inl ⟨rfl, hc⟩) (by omega)
    obtain ⟨r, hr, e⟩ := ev bot
    have rJ : r ≤ σ.W * (Q * (m.cost + 1)) := hr.trans (Nat.mul_le_mul_left _ (by
      have := Nat.mul_le_mul_right m.cost h2
      rw [Nat.mul_add, Nat.mul_one]; omega))
    have rJ' : r ≤ J := rJ.trans (by rw [hJ, ← whole, show Q * (σ.W * (k + 1)) = σ.W * (Q * (k + 1)) by ring]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    have eJ : (step σ)^[J] (run p u bot) = ret (pair w (int m.cost)) bot := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le rJ'
      rw [Nat.add_comm, Function.iterate_add_apply, e, halt_iter]
    have eS := (fine_iter tight word J b0 e).trans eJ
    refine ⟨pair (pair w (int m.cost)) (int 0), ?_, ?_⟩
    · have h := go ab e (res := pair (pair (pair w (int m.cost)) (int 0)) (int (min k m.cost : ℕ))) (by
        rw [eS]
        have := endC_done (σ := σ) w m.cost k
        rw [ite_eq_left hc] at this
        exact this.mono (by omega)) ((min_le_right _ _).trans (by rw [min_eq_right hc]; exact rJ))
      exact h
    · rw [ite_eq_left hc]
      refine ⟨w, ⟨fun τ hτ => ?_, ?_⟩, rfl⟩
      · obtain ⟨w', hw', ev'⟩ := job τ hτ.1 (hτ.2.imp (⟨·, hc⟩) id) (by have := hτ.1.lim; omega)
        cases ev.above_eq hτ.1 ev'
        exact hw'
      · have l : Live σ σ (pair w (int m.cost)) r (run p u bot) := Or.inr ⟨Stk.bot, b0, e⟩
        rcases live_iter tight word ab J l with h | ⟨_, h, _⟩
        · rw [eS] at h; cases h
        · rw [eS] at h; exact h.1.1
  · -- the job is stopped: the certificate in a setting where all numbers fit
    have ab := big_above σ m.cost
    obtain ⟨w, -, ev⟩ := job _ ab (Or.inr (big_free _ _)) (big_lim _ _)
    obtain ⟨r, -, e⟩ := ev bot
    refine ⟨int 0, ?_, by rw [ite_eq_right hc]⟩
    have mk : min k m.cost = k := min_eq_left (by omega)
    refine go ab e ?_ ((min_le_left _ _).trans (le_of_eq (by rw [mk, hJ, whole]; ring)))
    rw [mk]
    rcases live_iter tight word ab J (Or.inr ⟨Stk.bot, b0, e⟩ : Live σ _ (pair w (int m.cost)) r (run p u bot)) with h | ⟨g, _, h⟩
    · rw [h]; exact (endC_dead k).mono (by omega)
    · have nt : (sstep σ)^[J] (run p u bot) ≠ trap := fun e => by rw [e] at g; exact g
      rw [encD_of nt]
      by_cases halt : ∃ x, (sstep σ)^[J] (run p u bot) = ret x bot
      · obtain ⟨x, hx⟩ := halt
        have : x = pair w (int m.cost) := same_end (h.symm.trans hx) e
        subst this
        rw [hx]
        have := endC_done (σ := σ) w m.cost k
        rw [ite_eq_right hc, mk] at this
        exact this.mono (by omega)
      · exact (endC_live g (fun x hx => halt ⟨x, hx⟩) k).mono (by omega)

end RangeLIS.Machine
