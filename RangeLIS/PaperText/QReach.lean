import RangeLIS.PaperText.QStart

/-!
# The memory on every tape, for free sizes

As `FrameReach.lean` of the library, with the index `indexQ`: **`DuringQ`** and **`RemembersQ`** say word by word what `During` and `Remembers` say there, and **`remembersQ_ok`** proves it on every tape, for any epochs `O`.  The ledger is the library's (`goF`, `Stored`), since events are.
-/

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps Gap
open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Frame
open RangeLIS.BelowHalf.Guard (stopS)
open RangeLIS.PivotAlg (lg)

/-- The frame is that of the index. -/
theorem goF_indexQ (O : EpochOps) (K e a c S : ℕ) (zs : List Phase) : ∀ (F : Frame O.State) (m : Ledger), (goF O zs F m).1 = ((indexQ O K e a c S).pushS F zs).val := by
  induction zs with
  | nil => intro F m; rfl
  | cons z zs ih => intro F m; exact ih _ _

/-- **At most `M` words at every moment of the next request**, whichever it is, from the state `σ` with the ledger `m`. Everything that an operation makes is counted with its steps, also what
is given back at once: scratch, lists, new nodes, an epoch under construction. The arrays are written in place. -/
structure DuringQ (O : EpochOps) (K e a c S n : ℕ) (σ : File × Frame O.State) (m : Ledger) (M : ℕ) : Prop where
  /-- a query: what is stored, and the steps of the query -/
  ask : ∀ l r, arrays σ.1 σ.2 + (m.now + m.last) + ((service (indexQ O K e a c S)).ask σ l r).cost ≤ M
  /-- an assignment while the file is rewritten: what is stored, and the steps of the file -/
  file : ∀ p v, p < n → arrays σ.1 σ.2 + (m.now + m.last) + (assignS σ.1 p v).cost ≤ M
  /-- then the index gets the phases which the file has made. It has got `zs` and works on `z`: the ledger after `zs`, the steps of `z`, and still all steps of the file. If `z` ends an epoch,
  the old epoch, the one before it and the new one are all in the sum -/
  phase : ∀ p v, p < n → ∀ zs z, zs ++ [z] <+: (assignS σ.1 p v).val.2 → let h := goF O zs σ.2 m
    arrays σ.1 h.1 + (h.2.now + h.2.last) + (assignS σ.1 p v).cost + (pushF O h.1 z).cost ≤ M

theorem DuringQ.mono {O : EpochOps} {K e a c S n : ℕ} {σ : File × Frame O.State} {m : Ledger} {M M' : ℕ} (h : DuringQ O K e a c S n σ m M) (le : M ≤ M') : DuringQ O K e a c S n σ m M' :=
  ⟨fun l r => (h.ask l r).trans le, fun p v hp => (h.file p v hp).trans le, fun p v hp zs z hz => (h.phase p v hp zs z hz).trans le⟩

/-- **All that the service holds** at a moment of a run on the tape `bits`; `as` are the assignments so far, `F₀` and `f₀` are what preprocessing made, and `g` is the frame with its ledger. -/
structure RemembersQ (O : EpochOps) (K e a c S : ℕ) (bits : List Bool) (A : List ℤ) (σ : File × Frame O.State) (as : List (ℕ × ℤ)) (F₀ : File) (f₀ : Steps (Frame O.State)) (g : Frame O.State × Ledger)
    (M : ℕ) : Prop where
  file : σ.1 = fileRun F₀ as
  frame : σ.2 = g.1
  first : F₀ = (buildS A).val ∧ f₀ = startQ O K e a c S bits A.length F₀.own
  led : g = goF O (filePhases F₀ as) f₀.val ⟨f₀.cost, 0⟩
  /-- the sampled structure comes from the mirror after `past` and from `new`, and the ledger counts it -/
  epoch : ∃ past new, past ++ new = filePhases F₀ as ∧ Frame.Stored O f₀.val.env F₀.own past new g.1 g.2
  /-- file, mirror, words and the ledger -/
  size : arrays σ.1 σ.2 + (g.2.now + g.2.last) ≤ M
  /-- and at every moment of the next request -/
  during : DuringQ O K e a c S A.length σ g.2 M

/-- **The memory on every tape**, with every number that enters. -/
theorem remembersQ_ok (O : EpochOps) (K e a c S : ℕ) (bits : List Bool) (A : List ℤ) (hA : 0 < A.length) (Z : Sized A.length S) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) :
    let V := service (indexQ O K e a c S)
    let r := V.reach π s (V.start bits A).val []
    let f₀ := startQ O K e a c S bits A.length (buildS A).val.own
    ∃ g, RemembersQ O K e a c S bits A r.1 r.2 (buildS A).val f₀ g (87 * A.length + Odds.numDraws a c A.length +
      (2 * f₀.cost + 4 * (sizeE A.length S * (3 * capU K e A.length S + 4))) + capA K e A.length S + 328 * A.length * lg A.length ^ 2) := by
  intro V r f₀
  have inv := (buildS_spec A).1
  have st : (V.start bits A).val = (fileRun (buildS A).val [], (indexQ O K e a c S).stateAt bits A []) := by
    simp only [V, service, val_bind, val_pure, size_keys]; rfl
  obtain ⟨h1, h2⟩ := reach_spec (indexQ O K e a c S) bits A hπ s [] [] _ st (by simp) r rfl
  rw [List.nil_append] at h1 h2
  set as := r.2
  set zs := filePhases (buildS A).val as with hzs
  have val0 := startQ_val O K e a c S bits A.length (buildS A).val.own
  set env := envQ A.length S (2 * (buildS A).val.own.size) (Odds.drawS a c A.length bits).val with henv
  have f1 : f₀.val.env = env := by change (startQ O K e a c S bits A.length (buildS A).val.own).val.env = _; rw [val0]
  have E0 : 0 < env.E := by exact Z.E_one
  let g := goF O zs f₀.val ⟨f₀.cost, 0⟩
  have fr : r.1.2 = g.1 := by rw [h1]; exact (goF_indexQ O K e a c S zs _ _).symm
  have fi := (file_run A as h2).1
  have la := length_arrayRun A as
  have sto : Frame.Stored O env (buildS A).val.own [] [] f₀.val ⟨f₀.cost, 0⟩ := by
    have key : ∀ x, f₀.val.live = some x → x = (renewS O env (buildS A).val.own).val ∧ (renewS O env (buildS A).val.own).cost ≤ f₀.cost := fun x hx => by
      change (startQ O K e a c S bits A.length (buildS A).val.own).val.live = some x at hx
      rw [val0, Guard.stopS_val] at hx
      dsimp only at hx
      split_ifs at hx with hc
      refine ⟨(Option.some.inj hx).symm, ?_⟩
      have h3 := (Guard.stopS_enough hc).2
      change _ ≤ (startQ O K e a c S bits A.length (buildS A).val.own).cost
      simp only [startQ, cost_bind, cost_tick, cost_pure, (SqrtIndel.digitsS_spec _).1, size_lg, (powS_spec _ _).1, (copy_spec _).1]
      change (stopS (K * lg A.length ^ e * (S * sizeE A.length S)) (renewS O env (buildS A).val.own)).cost = _ at h3
      change _ ≤ _ + (_ + (_ + (_ + (_ + (_ + (_ + (_ + ((stopS (K * lg A.length ^ e * (S * sizeE A.length S)) (renewS O env (buildS A).val.own)).cost + 0))))))))
      rw [h3]
      omega
    have age0 : f₀.val.age = 0 := by change (startQ O K e a c S bits A.length (buildS A).val.own).val.age = _; rw [val0]
    have mir0 : f₀.val.mirror = (buildS A).val.own := by change (startQ O K e a c S bits A.length (buildS A).val.own).val.mirror = _; rw [val0]
    exact ⟨f1, mir0, age0.symm, by rw [age0]; exact Nat.zero_le _, fun x hx => (key x hx).1, fun x hx => (key x hx).2⟩
  obtain ⟨past, new, e1, sto'⟩ := stored O env (buildS A).val.own zs [] [] _ _ sto
  set D := 3 * capU K e A.length S + 4 with hD
  have hold : Holds D (f₀.cost + env.E * D) f₀.val ⟨f₀.cost, 0⟩ := by
    change Holds D _ (startQ O K e a c S bits A.length (buildS A).val.own).val _
    rw [val0]
    exact ⟨rfl, Nat.zero_le _, by dsimp only; omega, Nat.zero_le _, E0⟩
  have hG : f₀.val.env.E * D ≤ f₀.cost + env.E * D := by rw [f1]; exact Nat.le_add_left _ _
  have q0 : f₀.val.Q = capA K e A.length S := by change (startQ O K e a c S bits A.length (buildS A).val.own).val.Q = _; rw [val0]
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
      h.2.now + h.2.last + D ≤ 2 * f₀.cost + 4 * (sizeE A.length S * D) ∧ ∀ z, h.2.now + h.2.last + (pushF O h.1 z).cost ≤ 2 * f₀.cost + 4 * (sizeE A.length S * D) := by
      intro ys h
      obtain ⟨r1, r2⟩ := ledger_room O ys hold hG
      rw [f1] at r1 r2
      change h.2.now + h.2.last + D ≤ 2 * (f₀.cost + sizeE A.length S * D) + 2 * (sizeE A.length S * D) at r1
      change ∀ z, h.2.now + h.2.last + (pushF O h.1 z).cost ≤ 2 * (f₀.cost + sizeE A.length S * D) + 2 * (sizeE A.length S * D) at r2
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
  · have q : ((service (indexQ O K e a c S)).ask r.1 l m).cost ≤ capA K e A.length S + 3 := by
      have k := ask_cheap O r.1.2 (2 * l) (2 * m + 2)
      rw [show r.1.2.Q = capA K e A.length S by rw [fr]; exact ((hold.go O zs hG).2.2).trans q0] at k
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

end RangeLIS.PaperText.Below.Trade
