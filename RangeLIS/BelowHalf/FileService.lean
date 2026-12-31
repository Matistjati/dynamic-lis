module

public import RangeLIS.BelowHalf.Transcript
public import RangeLIS.BelowHalf.FileRun

/-!
# Range LIS with both operations below `√n`: parts 1 and 2 together

What the later parts have to supply is an `Index`: a counted structure for the grid that is built from the slots, is told every phase, and answers
for two rows over the full width. `service I` is the service for the array: the sorted file and the index, which gets the phases of every assignment.

* **`service_exact`**: the index has to be right only at the dates between the assignments of the **ideal** run, for the phases that the file makes
  there. These are fixed before the random words are drawn. Then all replies to the policy are right.
* **`service_within`**: suppose that on the tape `ω`, whatever is asked, a legal phase costs the index at most `u` on average (with a potential) and a query at
  most `q`. Then in every prefix an assignment costs at most `20 lg² n · (u + 1) + 240 lg² n + 1` on average, the file included, and every query at
  most `q + 1`.

No index is given here: the hypotheses about it are those of parts 3 to 10, and **no bound for range LIS is claimed**.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps Gap
open PivotAlg (lg)

/-- A structure for the grid. `build` gets the tape, `n`, and what is in the slots; `ask` gets two rows. -/
structure Index (τ : Type) where
  State : Type
  build : τ → ℕ → Array (Option ℕ) → Steps State
  push : State → Phase → Steps State
  ask : State → ℕ → ℕ → Steps ℕ

variable {τ : Type}

/-- Tell the index all phases, in order. -/
def Index.pushS (I : Index τ) : I.State → List Phase → Steps I.State
  | s, [] => do tick; return s
  | s, z :: zs => do
    tick
    let s' ← I.push s z
    I.pushS s' zs

/-- **The service**: the sorted file and an index. -/
def service (I : Index τ) : Service τ where
  State := File × I.State
  start ω A := do
    let F ← buildS A
    let s ← I.build ω F.keys.size F.own
    return (F, s)
  assign σ p v := do
    let R ← assignS σ.1 p v
    let s ← I.pushS σ.2 R.2
    return (R.1, s)
  ask σ l r := do
    tick
    if r < l then return 0 else I.ask σ.2 (2 * l) (2 * r + 2)

/-- The assignments among the requests. -/
def updates (qs : List Req) : List (ℕ × ℤ) := qs.filterMap fun q => match q with
  | .assign p v => some (p, v)
  | .ask _ _ => none

/-- The state of the service after the assignments `as`. -/
def Index.stateAt (I : Index τ) (ω : τ) (A : List ℤ) (as : List (ℕ × ℤ)) : I.State :=
  (I.pushS (I.build ω A.length (buildS A).val.own).val (filePhases (buildS A).val as)).val

/-- The index is right after each prefix of the assignments `as`. -/
def Index.RightAt (I : Index τ) (ω : τ) (A : List ℤ) (as : List (ℕ × ℤ)) : Prop :=
  ∀ pre, pre <+: as → ∀ l r, l ≤ r → r < A.length → let f := (fileRun (buildS A).val pre).slots
    ((I.ask (I.stateAt ω A pre) (2 * l) (2 * r + 2)).val : ℤ) = WaveLIS.score (gridOf f) (0, 2 * l) (wide f, 2 * r + 2)

/-- The costs of an index on the tape `ω`: `inv f s` is its invariant for the slots `f`, `Φ` its potential. -/
structure Index.Cheap (I : Index τ) (ω : τ) (n u q : ℕ) (inv : Slots → I.State → Prop) (Φ : I.State → ℕ) : Prop where
  build : ∀ M : Array (Option ℕ), Proper n M.toList → M.size = slotN n → inv M.toList (I.build ω n M).val ∧ Φ (I.build ω n M).val = 0
  push : ∀ f s z, inv f s → Proper n f → z.Ok n f → inv (Phase.act f z) (I.push s z).val ∧ (I.push s z).cost + Φ (I.push s z).val ≤ Φ s + u
  ask : ∀ f s l r, inv f s → l ≤ r → r < n → (I.ask s (2 * l) (2 * r + 2)).cost ≤ q

/-! ### Right answers -/

theorem Index.pushS_append (I : Index τ) (zs zs' : List Phase) : ∀ s : I.State, (I.pushS s (zs ++ zs')).val = (I.pushS (I.pushS s zs).val zs').val := by
  induction zs with
  | nil => intro s; rfl
  | cons z zs ih => intro s; exact ih _

theorem filePhases_append (as as' : List (ℕ × ℤ)) : ∀ F : File, filePhases F (as ++ as') = filePhases F as ++ filePhases (fileRun F as) as' := by
  induction as with
  | nil => intro F; rfl
  | cons a as ih => intro F; rw [List.cons_append, filePhases, ih, filePhases, List.append_assoc]; rfl

theorem size_keys (A : List ℤ) : (buildS A).val.keys.size = A.length := by
  obtain ⟨ks, h, -⟩ := (buildS_spec A).1
  rw [h.keys]; exact List.size_toArray ..

theorem service_go (I : Index τ) (ω : τ) (A : List ℤ) : ∀ (qs : List Req) (as : List (ℕ × ℤ)), (∀ a ∈ as, a.1 < A.length) →
    (∀ q ∈ qs, q.Valid A.length) → I.RightAt ω A (as ++ updates qs) →
    ((service I).runOn (fileRun (buildS A).val as, I.stateAt ω A as) qs).map Event.said = idealOn (arrayRun A as) qs
  | [], _, _, _, _ => rfl
  | .assign p v :: qs, as, has, hqs, h => by
    have e1 : ((service I).serve (fileRun (buildS A).val as, I.stateAt ω A as) (.assign p v)).val =
        ((fileRun (buildS A).val (as ++ [(p, v)]), I.stateAt ω A (as ++ [(p, v)])), .ack) := by
      simp only [Service.serve, service, val_bind, val_pure, Index.stateAt, filePhases_append, Index.pushS_append, filePhases, List.append_nil]
      simp only [fileRun, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have e2 : (arrayRun A as).set p v = arrayRun A (as ++ [(p, v)]) := by simp [arrayRun, List.foldl_append]
    have ih := service_go I ω A qs (as ++ [(p, v)])
      (fun a ha => (List.mem_append.1 ha).elim (has a) fun h => by
        rw [List.mem_singleton.1 h]; exact hqs (.assign p v) (by simp))
      (fun q hq => hqs q (by simp [hq])) (by rw [List.append_assoc]; exact h)
    simp only [Service.runOn, List.map_cons, idealOn, Req.after, Req.truth, e1, e2, ih]
    rfl
  | .ask l r :: qs, as, has, hqs, h => by
    have ih := service_go I ω A qs as has (fun q hq => hqs q (by simp [hq])) h
    have hv := hqs (.ask l r) (by simp)
    have hF := (file_run A as has).1
    have e : ((service I).ask (fileRun (buildS A).val as, I.stateAt ω A as) l r).val = rangeLis ((arrayRun A as).map some) l r := by
      simp only [service, val_bind, val_ite, val_pure]
      have ha := file_answer hF l r
      split_ifs with hlr
      · have : rangeLis ((arrayRun A as).map some) l r = 0 := by
          rw [rangeLis, seg, List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]; rfl
        exact this.symm
      · have := h as (List.prefix_append _ _) l r (by omega) hv.2
        exact_mod_cast this.trans ha.symm
    simp only [Service.runOn, List.map_cons, idealOn, Req.after, Req.truth, Service.serve, val_bind, val_pure, ih, e]
    rfl

/-- **Right on fixed requests.** -/
theorem service_right (I : Index τ) (ω : τ) (A : List ℤ) (qs : List Req) (hqs : ∀ q ∈ qs, q.Valid A.length)
    (h : I.RightAt ω A (updates qs)) : RightOn (service I) ω A qs := by
  have := service_go I ω A qs [] (by simp) hqs h
  have e : ((service I).start ω A).val = (fileRun (buildS A).val [], I.stateAt ω A []) := by
    simp only [service, val_bind, val_pure, size_keys]; rfl
  rw [RightOn, e]
  exact this

/-- **Right against a policy**, from the dates of the ideal run alone. -/
theorem service_exact (I : Index τ) (ω : τ) (A : List ℤ) (π : Policy) (hπ : π.Valid A.length) (s : ℕ)
    (h : I.RightAt ω A (updates ((ideal π s A []).map Prod.fst))) : Exact A π s ((service I).play ω A π s) :=
  exact_of_fixed _ ω A π s (service_right I ω A _ (valid_ideal hπ s A []) h)

/-! ### The two accounts -/

theorem Index.Cheap.pushes {I : Index τ} {ω : τ} {n u q : ℕ} {inv : Slots → I.State → Prop} {Φ : I.State → ℕ} (h : I.Cheap ω n u q inv Φ) :
    ∀ (zs : List Phase) {f : Slots} {s : I.State}, inv f s → Proper n f → Legal n f zs →
      inv (after f zs) (I.pushS s zs).val ∧ (I.pushS s zs).cost + Φ (I.pushS s zs).val ≤ Φ s + zs.length * (u + 1) + 1
  | [], f, s, hi, _, _ => ⟨hi, by simp only [Index.pushS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_nil]; omega⟩
  | z :: zs, f, s, hi, hp, hl => by
    obtain ⟨a1, a2⟩ := h.push f s z hi hp hl.1
    obtain ⟨b1, b2⟩ := h.pushes zs a1 (hp.act hl.1) hl.2
    refine ⟨b1, ?_⟩
    simp only [Index.pushS, val_bind, cost_bind, cost_tick, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at b2 ⊢
    omega

/-- **The bounds for the service**, on every tape on which the index is cheap, also if answers are wrong there. -/
theorem service_within (I : Index τ) (ω : τ) {u q : ℕ} (A : List ℤ) {inv : Slots → I.State → Prop} {Φ : I.State → ℕ}
    (h : I.Cheap ω A.length u q inv Φ) (π : Policy) (hπ : π.Valid A.length) (s : ℕ) :
    Within (20 * lg A.length ^ 2 * (u + 1) + 240 * lg A.length ^ 2 + 1) (q + 1) ((service I).play ω A π s) := by
  obtain ⟨b1, b2, -⟩ := buildS_spec A
  have b3 := h.build (buildS A).val.own b1.holds.proper (by rw [← Array.length_toList]; exact b1.length_slots)
  have e : ((service I).start ω A).val = ((buildS A).val, (I.build ω A.length (buildS A).val.own).val) := by
    simp only [service, val_bind, val_pure, size_keys]
  refine within_of_potential (service I) (n := A.length)
    (fun B σ => B.length = A.length ∧ FileInv B σ.1 ∧ inv σ.1.slots σ.2) (fun σ => 2 * σ.1.pot * (u + 1) + 22 * σ.1.pot + Φ σ.2)
    ?_ ?_ hπ (A := A) ?_ ?_ s []
  · rintro B ⟨F, t⟩ p v ⟨h1, h2, h3⟩ hp
    rw [← h1] at hp
    obtain ⟨a1, a2, a3⟩ := assignS_spec h2 hp v
    have a4 := (assignS_phases h2 hp v).2
    have a5 := assignS_cost h2 hp v
    rw [h1] at a2 a4 a5
    obtain ⟨c1, c2⟩ := h.pushes _ h3 (h1 ▸ h2.holds.proper) a2
    rw [a3] at c1
    have m := Nat.mul_le_mul_right (u + 1) a4
    rw [Nat.add_mul, Nat.add_mul] at m
    simp only [service, val_bind, val_pure, cost_bind, cost_pure, Nat.add_zero]
    refine ⟨⟨(List.length_set ..).trans h1, a1, c1⟩, ?_⟩
    dsimp only at a4 a5 c2 m ⊢
    omega
  · rintro B ⟨F, t⟩ l r ⟨h1, h2, h3⟩ hl hr
    simp only [service, cost_bind, cost_tick, cost_ite, cost_pure]
    split_ifs with hlr
    · omega
    · have := h.ask _ t l r h3 (by omega) hr
      omega
  · rw [e]; exact ⟨rfl, b1, b3.1⟩
  · simp only [e, b2, b3.2]; omega

end RangeLIS.BelowHalf
