import RangeLIS.PaperText.GFileRun
import RangeLIS.Headline.BelowHalf

/-!
# The file of the text with any index: `serviceT I` against `service I`

* **`play_slower`**: against every policy, on every tape, request by request: the same replies, and at most 5 times the steps.
* **`below_T`**: from the theorem of the library for `service (index O K e a c)`, for any epochs `O`, to the same theorem for `serviceT (index O K e a c)`.  `K` and `e` are the same: the limits are inside of the index, and the steps of the file are not under a limit.  Only the
  constant of the final bounds is 5 times as large.
* `StoresT`: the memory, as in `Stores`, with the file of the text and the steps of `assignT`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.TextFile
open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.Steps
open RangeLIS.Headline (BelowHalfFor Stores Below prob)

/-- One request: the same reply, and at most five times the steps. -/
def Slower (e' e : Event) : Prop := e'.req = e.req ∧ e'.reply = e.reply ∧ e'.steps ≤ 5 * e.steps

variable {τ : Type}

/-! ### One request -/

theorem serve_assign (I : Index τ) {A : List ℤ} {F : File} (h : FileInv A F) (s : I.State) {p : ℕ} (hp : p < A.length) (v : ℤ) :
    ((serviceT I).assign (thin F, s) p v).val = (thin ((service I).assign (F, s) p v).val.1, ((service I).assign (F, s) p v).val.2) ∧
      ((serviceT I).assign (thin F, s) p v).cost ≤ 5 * ((service I).assign (F, s) p v).cost := by
  obtain ⟨a1, a2⟩ := assignT_eq h hp v
  simp only [serviceT, service, val_bind, val_pure, cost_bind, cost_pure, a1]
  exact ⟨trivial, by omega⟩

theorem start_slower (I : Index τ) (ω : τ) (A : List ℤ) :
    ((serviceT I).start ω A).val = (thin ((service I).start ω A).val.1, ((service I).start ω A).val.2) ∧ ((serviceT I).start ω A).cost ≤ 5 * ((service I).start ω A).cost := by
  obtain ⟨a1, a2⟩ := buildT_eq A
  have b : (thin (buildS A).val).keys = (buildS A).val.keys ∧ (thin (buildS A).val).own = (buildS A).val.own := ⟨rfl, rfl⟩
  simp only [serviceT, service, val_bind, val_pure, cost_bind, cost_pure, a1, b.1, b.2]
  exact ⟨trivial, by omega⟩

/-! ### Runs -/

theorem run_slower (I : Index τ) {n : ℕ} {π : Policy} (hπ : π.Valid n) : ∀ (s : ℕ) {A : List ℤ} {F : File} (t : I.State) (seen : List Reply), A.length = n → FileInv A F →
    List.Forall₂ Slower ((serviceT I).run π s (thin F, t) seen) ((service I).run π s (F, t) seen) ∧
      (let r' := (serviceT I).reach π s (thin F, t) seen; let r := (service I).reach π s (F, t) seen; r' = ((thin r.1.1, r.1.2), r.2) ∧ FileInv (arrayRun A r.2) r.1.1)
  | 0, A, F, t, seen, hA, h => ⟨.nil, rfl, h⟩
  | s + 1, A, F, t, seen, hA, h => by
    cases hq : π seen with
    | none => simp only [Service.run, Service.reach, hq]; exact ⟨.nil, rfl, h⟩
    | some q =>
      have hv := hπ seen q hq
      cases q with
      | assign p v =>
        have hp : p < A.length := by rw [hA]; exact hv
        obtain ⟨a1, a2⟩ := serve_assign I h t hp v
        have inv : FileInv (A.set p v) ((service I).assign (F, t) p v).val.1 := (assignS_spec h hp v).1
        obtain ⟨b1, b2, b3⟩ := run_slower I hπ s ((service I).assign (F, t) p v).val.2 (.ack :: seen) ((List.length_set ..).trans hA) inv
        simp only [Service.run, Service.reach, hq, Service.serve, val_bind, val_pure, cost_bind, cost_pure, Nat.add_zero, a1]
        exact ⟨.cons ⟨rfl, rfl, a2⟩ b1, by rw [b2]; rfl, b3⟩
      | ask l r =>
        obtain ⟨b1, b2, b3⟩ := run_slower I hπ s t (.len ((service I).ask (F, t) l r).val :: seen) hA h
        have e : (serviceT I).ask (thin F, t) l r = (service I).ask (F, t) l r := rfl
        simp only [Service.run, Service.reach, hq, Service.serve, val_bind, val_pure, cost_bind, cost_pure, Nat.add_zero, e]
        exact ⟨.cons ⟨rfl, rfl, by dsimp only; omega⟩ b1, by rw [b2]; rfl, b3⟩

/-- **The same run, request by request.** -/
theorem play_slower (I : Index τ) (ω : τ) (A : List ℤ) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) :
    List.Forall₂ Slower ((serviceT I).play ω A π s) ((service I).play ω A π s) := by
  unfold Service.play
  rw [(start_slower I ω A).1]
  exact (run_slower I hπ s _ [] rfl (buildS_spec A).1).1

theorem reach_slower (I : Index τ) (ω : τ) (A : List ℤ) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) :
    let r' := (serviceT I).reach π s ((serviceT I).start ω A).val []
    let r := (service I).reach π s ((service I).start ω A).val []
    r' = ((thin r.1.1, r.1.2), r.2) ∧ FileInv (arrayRun A r.2) r.1.1 := by
  rw [(start_slower I ω A).1]
  exact (run_slower I hπ s _ [] rfl (buildS_spec A).1).2

/-! ### Accounts -/

theorem said_same {L' L : List Event} (h : List.Forall₂ Slower L' L) : L'.map Event.said = L.map Event.said := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, ih, Event.said, Event.said, h.1, h.2.1]

theorem exact_same {L' L : List Event} (h : List.Forall₂ Slower L' L) (A : List ℤ) (π : Policy) (s : ℕ) : Exact A π s L' ↔ Exact A π s L := by
  unfold Exact; rw [said_same h]

theorem steps_slower {L' L : List Event} (h : List.Forall₂ Slower L' L) : updSteps L' ≤ 5 * updSteps L ∧ numUpd L' = numUpd L ∧ ∀ x ∈ askSteps L', ∃ y ∈ askSteps L, x ≤ 5 * y := by
  induction h with
  | nil => exact ⟨Nat.zero_le _, rfl, fun x hx => by cases hx⟩
  | @cons e' e L' L h _ ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨h1, h2, h3⟩ := h
    unfold updSteps numUpd askSteps at *
    cases hq : e.req.isAsk
    · simp only [List.filter_cons, h1, hq, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons, List.length_cons]
      exact ⟨by omega, by omega, i3⟩
    · simp only [List.filter_cons, h1, hq, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, List.map_cons]
      refine ⟨i1, i2, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, List.mem_cons_self, h3⟩
      · obtain ⟨y, hy, le⟩ := i3 x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, le⟩

theorem below_slower {L' L : List Event} (h : List.Forall₂ Slower L' L) {U : ℝ} (b : Below U L) : Below (5 * U) L' := by
  refine ⟨fun i => ?_, fun x hx => ?_⟩
  · obtain ⟨s1, s2, -⟩ := steps_slower (List.forall₂_take i h)
    have := b.1 i
    rw [s2]
    have s1 : (updSteps (L'.take i) : ℝ) ≤ 5 * updSteps (L.take i) := by exact_mod_cast s1
    linarith
  · obtain ⟨y, hy, le⟩ := (steps_slower h).2.2 x hx
    have := b.2 y hy
    have le : (x : ℝ) ≤ 5 * y := by exact_mod_cast le
    linarith

/-! ### Memory -/

/-- **The memory** of `serviceT` after `s` requests: the file without the lists in its leaves, the frame with all that `Remembers` says of it, and at most `M` words now and at every moment of the next request (as in `During`). -/
def StoresT (O : EpochOps) (K e a c : ℕ) (bits : List Bool) (A : List ℤ) (π : Policy) (s M : ℕ) : Prop :=
  let S := serviceT (index O K e a c)
  let r := S.reach π s (S.start bits A).val []
  let words := fun (f : Frame O.State) => r.1.1.cells + f.mirror.size + f.env.ws.length
  ∃ (F : File) (g : Frame O.State × Ledger), r.1.1 = thin F ∧ Remembers O K e a c bits A (F, r.1.2) r.2 (buildS A).val (startF O K e a c bits A.length (buildS A).val.own) g M ∧
    words r.1.2 + (g.2.now + g.2.last) ≤ M ∧ (∀ l m, words r.1.2 + (g.2.now + g.2.last) + (S.ask r.1 l m).cost ≤ M) ∧
    ∀ p v, p < A.length → words r.1.2 + (g.2.now + g.2.last) + (assignT r.1.1 p v).cost ≤ M ∧
      ∀ zs z, zs ++ [z] <+: (assignT r.1.1 p v).val.2 → let h := goF O zs r.1.2 g.2
        words h.1 + (h.2.now + h.2.last) + (assignT r.1.1 p v).cost + (pushF O h.1 z).cost ≤ M

theorem stores_T (O : EpochOps) (K e a c : ℕ) (bits : List Bool) (A : List ℤ) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) {M : ℕ} (h : Stores O K e a c bits A π s M) : StoresT O K e a c bits A π s (5 * M) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨re, inv⟩ := reach_slower (index O K e a c) bits A hπ s
  unfold StoresT
  dsimp only at re inv ⊢
  rw [re]
  set r := (service (index O K e a c)).reach π s ((service (index O K e a c)).start bits A).val [] with hr
  have cl := cells_thin r.1.1
  have size := hg.size
  have during := hg.during
  have up : M ≤ 5 * M := by omega
  have w : ∀ f : Frame O.State, (thin r.1.1).cells + f.mirror.size + f.env.ws.length ≤ arrays r.1.1 f := fun f => by unfold arrays; omega
  refine ⟨r.1.1, g, rfl, { hg with size := size.trans up, during := during.mono up }, ?_, fun l m => ?_, fun p v hp => ?_⟩
  · have := w r.1.2
    dsimp only; omega
  · have h1 := during.ask l m
    have h2 := w r.1.2
    have h3 : (serviceT (index O K e a c)).ask (thin r.1.1, r.1.2) l m = (service (index O K e a c)).ask r.1 l m := rfl
    dsimp only
    rw [h3]; omega
  · have hl : (arrayRun A r.2).length = A.length := length_arrayRun A r.2
    obtain ⟨a1, a2⟩ := assignT_eq inv (by rw [hl]; exact hp) v
    refine ⟨?_, fun zs z hz => ?_⟩
    · have h1 := during.file p v hp
      have h2 := w r.1.2
      dsimp only; omega
    · dsimp only at hz
      rw [a1] at hz
      have h1 := during.phase p v hp zs z hz
      dsimp only at h1 ⊢
      have h2 := w (goF O zs r.1.2 g.2).1
      omega

/-! ### The theorem -/

theorem prob_up_on {Ω : Type*} (space : Finset Ω) {p q : Ω → Prop} (h : ∀ w ∈ space, p w → q w) : prob space p ≤ prob space q := by
  classical
  unfold prob
  gcongr with w hw
  exact h w hw

/-- **From the file of the library to the file of the text**, for any epochs `O`. -/
theorem below_T (O : EpochOps) (K e a c : ℕ) (h : BelowHalfFor a c (service (index O K e a c)) (Stores O K e a c)) : BelowHalfFor a c (serviceT (index O K e a c)) (StoresT O K e a c) := by
  obtain ⟨C, p, main⟩ := h
  refine ⟨5 * C, p, fun n A hn hA => ?_⟩
  obtain ⟨m1, m2, m3, m4⟩ := main n A hn hA
  subst hA
  intro Λ tape
  have eΛ : Λ = 5 * (C * (Nat.log 2 (A.length + 2) + 1) ^ p) := Nat.mul_assoc ..
  refine ⟨by omega, fun bits => ⟨?_, fun π hπ s => ?_⟩, fun π hπ => ?_, fun Γ coins ne π hπ => ?_⟩
  · refine (start_slower _ bits A).2.trans ?_
    rw [eΛ, Nat.mul_assoc]; exact Nat.mul_le_mul_left 5 (m2 bits).1
  · obtain ⟨b1, b2, b3⟩ := (m2 bits).2 π hπ s
    have sl := play_slower (index O K e a c) bits A hπ s
    refine ⟨?_, ?_, ?_⟩
    · have := below_slower sl b1
      rw [← mul_assoc] at this
      rw [eΛ]; push_cast at this ⊢; exact this
    · have := below_slower sl b2
      rw [← mul_assoc] at this
      push_cast; exact this
    · have := stores_T O K e a c bits A hπ s b3
      rw [eΛ, Nat.mul_assoc]; exact this
  · refine (m3 π hπ).trans (prob_up_on _ fun bits _ ok s hs => ?_)
    exact (exact_same (play_slower _ bits A hπ s) A π s).2 (ok s hs)
  · refine (m4 Γ coins ne π hπ).trans (prob_up_on _ fun z hz ok s hs => ?_)
    exact (exact_same (play_slower _ z.2 A (hπ z.1 (Finset.mem_product.1 hz).1) s) A (π z.1) s).2 (ok s hs)

end RangeLIS.PaperText.Below.TextFile
