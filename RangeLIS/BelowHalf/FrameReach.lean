module

public import RangeLIS.BelowHalf.FrameSpace

/-!
# Range LIS with both operations below `√n`: the memory of the service

* `Service.reach`: the state of a run against a policy, and the assignments so far. `reach_spec`: for a file with an index it is the file and the index after just these assignments.
* `file_once`: the file never works more than `328 n (lg n) ^ 2` steps in one assignment; its temporary lists (removed tree nodes, the phases) are no larger.
* **`During`**: a bound for the memory at every moment of the next request, whatever it is.
* **`Remembers`**: all that the service holds between two requests, by equations, its size, and `During`. `remembers_ok`: this holds on every tape.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open scoped Scale
open Steps Gap
open PivotAlg (lg)

variable {τ : Type}

/-- An assignment, as a list. -/
def Req.edits : Req → List (ℕ × ℤ)
  | .assign p v => [(p, v)]
  | .ask _ _ => []

/-- The state after the run `run π s σ seen`, and its assignments, the first one first. -/
def Service.reach (S : Service τ) (π : Policy) : ℕ → S.State → List Reply → S.State × List (ℕ × ℤ)
  | 0, σ, _ => (σ, [])
  | s + 1, σ, seen =>
    match π seen with
    | none => (σ, [])
    | some q =>
      let R := S.serve σ q
      let r := S.reach π s R.val.1 (R.val.2 :: seen)
      (r.1, q.edits ++ r.2)

theorem reach_some (S : Service τ) {π : Policy} {q : Req} {seen : List Reply} (h : π seen = some q) (s : ℕ) (σ : S.State) : S.reach π (s + 1) σ seen =
    ((S.reach π s (S.serve σ q).val.1 ((S.serve σ q).val.2 :: seen)).1, q.edits ++ (S.reach π s (S.serve σ q).val.1 ((S.serve σ q).val.2 :: seen)).2) := by
  rw [Service.reach, h]

theorem reach_spec (I : Index τ) (ω : τ) (A : List ℤ) {π : Policy} (hπ : π.Valid A.length) : ∀ (s : ℕ) (as : List (ℕ × ℤ)) (seen : List Reply) (σ : (service I).State),
    σ = (fileRun (buildS A).val as, I.stateAt ω A as) → (∀ x ∈ as, x.1 < A.length) → ∀ r, (service I).reach π s σ seen = r →
      r.1 = (fileRun (buildS A).val (as ++ r.2), I.stateAt ω A (as ++ r.2)) ∧ ∀ x ∈ as ++ r.2, x.1 < A.length
  | 0, as, seen, σ, e, h, r, hr => by
    subst hr
    rw [Service.reach, List.append_nil]
    exact ⟨e, h⟩
  | s + 1, as, seen, σ, e, h, r, hr => by
    cases hq : π seen with
    | none =>
      have e0 : (service I).reach π (s + 1) σ seen = (σ, []) := by rw [Service.reach, hq]
      rw [← hr, e0, List.append_nil]
      exact ⟨e, h⟩
    | some q =>
      have hv := hπ seen q hq
      rw [reach_some _ hq] at hr
      cases q with
      | assign p v =>
        have e1 : ((service I).serve σ (.assign p v)).val.1 = (fileRun (buildS A).val (as ++ [(p, v)]), I.stateAt ω A (as ++ [(p, v)])) := by
          rw [e]
          simp only [Service.serve, service, val_bind, val_pure, Index.stateAt, filePhases_append, Index.pushS_append, filePhases, List.append_nil]
          simp only [fileRun, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have ih := reach_spec I ω A hπ s (as ++ [(p, v)]) (((service I).serve σ (.assign p v)).val.2 :: seen) _ e1 (fun x hx => (List.mem_append.1 hx).elim (h x) fun h' => by
          rw [List.mem_singleton.1 h']; exact hv) _ rfl
        rw [← hr]
        simp only [List.append_assoc] at ih
        exact ih
      | ask l r' =>
        have ih := reach_spec I ω A hπ s as (((service I).serve σ (.ask l r')).val.2 :: seen) ((service I).serve σ (.ask l r')).val.1 e h _ rfl
        rw [← hr]
        exact ih

/-! ### The file in one assignment -/

theorem pot_le {s : ℕ} : ∀ {j : ℕ} {t : Lay}, Good s j t → Gap.pot s j t ≤ j * t.cnt
  | 0, .leaf m xs, h => by simp [Gap.pot]
  | j + 1, .node m l r, h => by
    have h1 := pot_le h.2.2.1
    have h2 := pot_le h.2.2.2
    have e : (Lay.node m l r).cnt = l.cnt + r.cnt := h.1
    rw [Gap.pot, e, Nat.add_mul, Nat.mul_add, Nat.one_mul]
    omega
  | 0, .node .., h => h.elim
  | j + 1, .leaf .., h => h.elim

theorem file_once {A : List ℤ} {F : File} (h : FileInv A F) {p : ℕ} (hp : p < A.length) (v : ℤ) : (assignS F p v).cost ≤ 328 * A.length * lg A.length ^ 2 := by
  have c := assignS_cost h hp v
  obtain ⟨ks, h1, h2⟩ := h
  have g := pot_le h1.gap.good
  have c2 : F.gap.lay.cnt = A.length := by rw [h1.gap.cnt, List.length_map, h2.length_eq, List.length_range]
  have q : F.pot ≤ 4 * (A.length * lg A.length ^ 2) := by
    unfold File.pot
    rw [h1.gap.s_eq, h1.gap.H_eq]
    calc _ ≤ 2 * (2 * lg A.length) * (lg A.length * A.length) := Nat.mul_le_mul_left _ (g.trans (by rw [c2]; exact Nat.mul_le_mul_right _ (slotH_le _)))
      _ = _ := by ring
  have l : lg A.length ^ 2 ≤ A.length * lg A.length ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_assoc]
  omega

/-! ### The memory of the service -/

namespace Frame

/-- The cells of the file and of the mirror, and the words. -/
def arrays {ε : Type} (F : File) (f : Frame ε) : ℕ := F.cells + f.mirror.size + f.env.ws.length

/-- **At most `M` words at every moment of the next request**, whichever it is, from the state `σ` with the ledger `m`. Everything that an operation makes is counted with its steps, also what
is given back at once: scratch, lists, new nodes, an epoch under construction. The arrays are written in place. -/
structure During (O : EpochOps) (K e a c n : ℕ) (σ : File × Frame O.State) (m : Ledger) (M : ℕ) : Prop where
  /-- a query: what is stored, and the steps of the query -/
  ask : ∀ l r, arrays σ.1 σ.2 + (m.now + m.last) + ((service (index O K e a c)).ask σ l r).cost ≤ M
  /-- an assignment while the file is rewritten: what is stored, and the steps of the file -/
  file : ∀ p v, p < n → arrays σ.1 σ.2 + (m.now + m.last) + (assignS σ.1 p v).cost ≤ M
  /-- then the index gets the phases which the file has made. It has got `zs` and works on `z`: the ledger after `zs`, the steps of `z`, and still all steps of the file. If `z` ends an epoch,
  the old epoch, the one before it and the new one are all in the sum -/
  phase : ∀ p v, p < n → ∀ zs z, zs ++ [z] <+: (assignS σ.1 p v).val.2 → let h := goF O zs σ.2 m
    arrays σ.1 h.1 + (h.2.now + h.2.last) + (assignS σ.1 p v).cost + (pushF O h.1 z).cost ≤ M

theorem During.mono {O : EpochOps} {K e a c n : ℕ} {σ : File × Frame O.State} {m : Ledger} {M M' : ℕ} (h : During O K e a c n σ m M) (le : M ≤ M') : During O K e a c n σ m M' :=
  ⟨fun l r => (h.ask l r).trans le, fun p v hp => (h.file p v hp).trans le, fun p v hp zs z hz => (h.phase p v hp zs z hz).trans le⟩

/-- **All that the service holds** at a moment of a run on the tape `bits`; `as` are the assignments so far, `F₀` and `f₀` are what preprocessing made, and `g` is the frame with its ledger. -/
structure Remembers (O : EpochOps) (K e a c : ℕ) (bits : List Bool) (A : List ℤ) (σ : File × Frame O.State) (as : List (ℕ × ℤ)) (F₀ : File) (f₀ : Steps (Frame O.State)) (g : Frame O.State × Ledger)
    (M : ℕ) : Prop where
  file : σ.1 = fileRun F₀ as
  frame : σ.2 = g.1
  first : F₀ = (buildS A).val ∧ f₀ = startF O K e a c bits A.length F₀.own
  led : g = goF O (filePhases F₀ as) f₀.val ⟨f₀.cost, 0⟩
  /-- the sampled structure comes from the mirror after `past` and from `new`, and the ledger counts it -/
  epoch : ∃ past new, past ++ new = filePhases F₀ as ∧ Stored O f₀.val.env F₀.own past new g.1 g.2
  /-- file, mirror, words and the ledger -/
  size : arrays σ.1 σ.2 + (g.2.now + g.2.last) ≤ M
  /-- and at every moment of the next request -/
  during : During O K e a c A.length σ g.2 M

/-- **The memory on every tape**, with every number that enters. -/
theorem remembers_ok (O : EpochOps) (K e a c : ℕ) (bits : List Bool) (A : List ℤ) (hA : 0 < A.length) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) :
    let S := service (index O K e a c)
    let r := S.reach π s (S.start bits A).val []
    let f₀ := startF O K e a c bits A.length (buildS A).val.own
    ∃ g, Remembers O K e a c bits A r.1 r.2 (buildS A).val f₀ g (87 * A.length + Odds.numDraws a c A.length +
      (2 * f₀.cost + 4 * (E⟮Scale.side A.length⟯ * (3 * cap K e A.length + 4))) + 328 * A.length * lg A.length ^ 2) := by
  intro S r f₀
  have inv := (buildS_spec A).1
  have st : (S.start bits A).val = (fileRun (buildS A).val [], (index O K e a c).stateAt bits A []) := by
    simp only [S, service, val_bind, val_pure, size_keys]; rfl
  obtain ⟨h1, h2⟩ := reach_spec (index O K e a c) bits A hπ s [] [] _ st (by simp) r rfl
  rw [List.nil_append] at h1 h2
  set as := r.2
  set zs := filePhases (buildS A).val as with hzs
  have val0 := start_val O K e a c bits A.length (buildS A).val.own
  set env := Env.std A.length (Scale.side A.length) (2 * (buildS A).val.own.size) (Odds.drawS a c A.length bits).val with henv
  have f1 : f₀.val.env = env := by change (startF O K e a c bits A.length (buildS A).val.own).val.env = _; rw [val0]
  have R2 := Scale.two_le_side A.length
  have E0 : 0 < env.E := by change 0 < E⟮Scale.side A.length⟯; positivity
  let g := goF O zs f₀.val ⟨f₀.cost, 0⟩
  have fr : r.1.2 = g.1 := by rw [h1]; exact (goF_index O K e a c zs _ _).symm
  have fi := (file_run A as h2).1
  have la := length_arrayRun A as
  have sto : Stored O env (buildS A).val.own [] [] f₀.val ⟨f₀.cost, 0⟩ := by
    have key : ∀ x, f₀.val.live = some x → x = (renewS O env (buildS A).val.own).val ∧ (renewS O env (buildS A).val.own).cost ≤ f₀.cost := fun x hx => by
      change (startF O K e a c bits A.length (buildS A).val.own).val.live = some x at hx
      rw [val0, Guard.stopS_val] at hx
      dsimp only at hx
      split_ifs at hx with hc
      refine ⟨(Option.some.inj hx).symm, ?_⟩
      have h3 := (Guard.stopS_enough hc).2
      change _ ≤ (startF O K e a c bits A.length (buildS A).val.own).cost
      simp only [startF, cost_bind, val_bind, cost_tick, cost_pure, (SqrtIndel.digitsS_spec _).1, size_lg, (Scale.sideS_spec A.length).1, (powS_spec _ _).1, (copy_spec _).1, ← pow_two, ← pow_add, Nat.reduceAdd, henv, Env.std] at h3 ⊢
      rw [h3]
      omega
    have age0 : f₀.val.age = 0 := by change (startF O K e a c bits A.length (buildS A).val.own).val.age = _; rw [val0]
    have mir0 : f₀.val.mirror = (buildS A).val.own := by change (startF O K e a c bits A.length (buildS A).val.own).val.mirror = _; rw [val0]
    exact ⟨f1, mir0, age0.symm, by rw [age0]; exact Nat.zero_le _, fun x hx => (key x hx).1, fun x hx => (key x hx).2⟩
  obtain ⟨past, new, e1, sto'⟩ := stored O env (buildS A).val.own zs [] [] _ _ sto
  set D := 3 * cap K e A.length + 4 with hD
  have hold : Holds D (f₀.cost + env.E * D) f₀.val ⟨f₀.cost, 0⟩ := by
    change Holds D _ (startF O K e a c bits A.length (buildS A).val.own).val _
    rw [val0]
    exact ⟨rfl, Nat.zero_le _, by dsimp only; omega, Nat.zero_le _, E0⟩
  have hG : f₀.val.env.E * D ≤ f₀.cost + env.E * D := by rw [f1]; exact Nat.le_add_left _ _
  have q0 : f₀.val.Q = cap K e A.length := by change (startF O K e a c bits A.length (buildS A).val.own).val.Q = _; rw [val0]
  -- the arrays and the ledger after any phases
  have arr : ∀ ys, let h := goF O ys f₀.val ⟨f₀.cost, 0⟩
      arrays r.1.1 h.1 ≤ 87 * A.length + Odds.numDraws a c A.length := by
    intro ys h
    obtain ⟨past, new, -, sto'⟩ := stored O env (buildS A).val.own ys [] [] _ _ sto
    have c1 : r.1.1.cells ≤ 29 * (A.length + 1) := by rw [h1]; have := file_cells fi; rwa [la] at this
    have c2 : h.1.mirror.size ≤ 12 * A.length := by
      have w := Odds.wide_after (buildS A).val.slots (past ++ new)
      have l := inv.length_slots
      have l' := slotN_le' hA
      rw [sto'.mirror, mirrorAt, ← Array.length_toList, mirror_spec]
      change (after (buildS A).val.slots (past ++ new)).length ≤ _
      unfold wide at w
      omega
    have c3 : h.1.env.ws.length = Odds.numDraws a c A.length := by rw [sto'.told]; change (Odds.drawS a c A.length bits).val.length = _; rw [Odds.drawS_val, Odds.length_words]
    unfold arrays
    omega
  have room : ∀ ys, let h := goF O ys f₀.val ⟨f₀.cost, 0⟩
      h.2.now + h.2.last + D ≤ 2 * f₀.cost + 4 * (E⟮Scale.side A.length⟯ * D) ∧ ∀ z, h.2.now + h.2.last + (pushF O h.1 z).cost ≤ 2 * f₀.cost + 4 * (E⟮Scale.side A.length⟯ * D) := by
      intro ys h
      obtain ⟨r1, r2⟩ := ledger_room O ys hold hG
      rw [f1] at r1 r2
      change h.2.now + h.2.last + D ≤ 2 * (f₀.cost + E⟮Scale.side A.length⟯ * D) + 2 * (E⟮Scale.side A.length⟯ * D) at r1
      change ∀ z, h.2.now + h.2.last + (pushF O h.1 z).cost ≤ 2 * (f₀.cost + E⟮Scale.side A.length⟯ * D) + 2 * (E⟮Scale.side A.length⟯ * D) at r2
      exact ⟨by omega, fun z => (r2 z).trans (by omega)⟩
  have once : ∀ p v, p < A.length → (assignS r.1.1 p v).cost ≤ 328 * A.length * lg A.length ^ 2 := fun p v hp => by
    have := file_once fi (p := p) (by rw [la]; exact hp) v
    rw [la] at this
    rw [h1]
    exact this
  have a0 := arr zs
  have r0 := (room zs).1
  change arrays r.1.1 g.1 ≤ _ at a0
  change g.2.now + g.2.last + D ≤ _ at r0
  refine ⟨g, by rw [h1], fr, ⟨rfl, rfl⟩, rfl, ⟨past, new, e1, by rw [f1]; exact sto'⟩, by rw [fr]; omega, fun l m => ?_, fun p v hp => ?_, fun p v hp ys z _ => ?_⟩
  · have q : ((service (index O K e a c)).ask r.1 l m).cost ≤ cap K e A.length + 3 := by
      have k := ask_cheap O r.1.2 (2 * l) (2 * m + 2)
      rw [show r.1.2.Q = cap K e A.length by rw [fr]; exact ((hold.go O zs hG).2.2).trans q0] at k
      simp only [service, cost_bind, cost_tick]
      split_ifs
      · simp only [cost_pure]; omega
      · change 1 + (askF O r.1.2 (2 * l) (2 * m + 2)).cost ≤ _; omega
    rw [fr]
    omega
  · have := once p v hp
    rw [fr]
    omega
  · have e : goF O ys r.1.2 g.2 = goF O (zs ++ ys) f₀.val ⟨f₀.cost, 0⟩ := by rw [fr, goF_append]
    have a1 := arr (zs ++ ys)
    have r1 := (room (zs ++ ys)).2 z
    have := once p v hp
    rw [e]
    dsimp only at a1 r1 ⊢
    omega

end Frame

end RangeLIS.BelowHalf
