import RangeLIS.Short.TimeEpoch

/-!
# Short proof, the clock: three mutants

**Paper:** `sec:periods`: why a save after `g² R` events, why a unit is suspended at the age `u x`, why with the date of the old save.

1. **A save after every event** (`mutant_saves`): the first crossing is swept at each save, so with `x = ⌈n/S²⌉` all sweeps cost at least `g² x · m S` for `m` events; with the period `g² R` they cost at most `5 (2ℓ + 3) · m S` (`real_saves`), a power of the logarithm.
2. **No suspension** (`mutant_never`): a unit is used longer than its lifetime (`age_bound` is false).
3. **A suspension that nobody pays** (`mutant_unpaid`): if at a save a unit is suspended without looking at its age, there is one without an event since `τ₀` (`suspension_paid` is false), and the units are built anew at every save.
1 is proved here up to the root (`ClockMutantRun.lean` has the theorems); 2 and 3 are small instances there that the kernel computes; `ClockTest.lean` has larger ones.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth rootPlace)
open RangeLIS.Curve.Above (aboveR)

variable {b k ℓ : ℕ} {W : Truth} {r : Life}

/-- The first crossing of the tree is there as long as it is young, and finishes at every save. -/
theorem first_cross (hW : W.Ok b) (hn : Nice W.n r.G.N.S) (hr : r.Right W) (h2 : r.G.I.d + 1 < r.G.I.e) (big : r.G.N.S ^ 2 < r.G.Z.length)
    (young : ∀ k ≤ r.cs.length, 2 * r.events k < quota W.n r.G.N.S * sizeOf r.G.N.S r.G.Z.length) : ∀ {k : ℕ}, k ≤ r.cs.length →
    ∃ U lo hi, (clock (paper (quota W.n r.G.N.S)) r k).tree = .cross U lo hi ∧ U.sus = none ∧ (U.G.x = sizeOf r.G.N.S r.G.Z.length ∧ U.G.Z = r.G.Z) ∧ U.cs.countP (fun c => c.2.isFinish) = r.finishes k := by
  -- a unit with all points of the group is not older than the group
  have calm : ∀ {k : ℕ}, k ≤ r.cs.length → ∀ U lo hi, (clock (paper (quota W.n r.G.N.S)) r k).tree = .cross U lo hi → U.G.x = sizeOf r.G.N.S r.G.Z.length ∧ U.G.Z = r.G.Z → U.sus = none := fun {k} hk U lo hi e h => by
    have ok := clock_ok hW hn.quota.1 hr hk
    have g := (ok.tree.good U (by rw [e]; exact List.mem_cons_self)).1
    have t := (g.told hW).trans ((told_sub g).trans (told_all hr hk).le)
    rw [h.2] at t
    cases hs : U.sus with
    | none => rfl
    | some f => have a := (g.old f hs).2.age.1; rw [h.1] at a; have := young k hk; omega
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨f, hf⟩ : ∃ f, (r.G.I.e - r.G.I.d).toNat = f + 1 := ⟨(r.G.I.e - r.G.I.d).toNat - 1, by omega⟩
    have e : (State.birth r.G).tree = build r.G r.G.I.D₀ (f + 1) r.G.I.d r.G.I.e r.G.Z := by rw [← hf]; rfl
    refine ⟨_, _, _, e.trans (by unfold build; rw [ite_eq_right (by omega)]), rfl, ⟨rfl, rfl⟩, rfl⟩
  | succ k ih =>
    intro hk
    have hc : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨⟨D', c⟩, hc'⟩ : ∃ c, c = r.cs[k] := ⟨_, rfl⟩
    rw [← hc'] at hc
    obtain ⟨U, lo, hi, e, s, x, q⟩ := ih (by omega)
    have calm' := calm hk
    have ok := clock_ok hW hn.quota.1 hr (by omega : k ≤ r.cs.length)
    rw [clock_succ hc] at calm' ⊢
    rw [finishes_succ hc]
    have nr : ∀ (cs : List (ℕ × Cmd)) (c : ℕ × Cmd), (cs ++ [c]).countP (fun c => c.2.isFinish) = cs.countP (fun c => c.2.isFinish) + if c.2.isFinish then 1 else 0 := fun cs c => by rw [List.countP_append]; simp [List.countP_cons]
    generalize hs : clock (paper (quota W.n r.G.N.S)) r k = st at e calm' ok ⊢
    cases c with
    | event v =>
      have t : (State.step (paper (quota W.n r.G.N.S)) r.G st (D', .event v)).tree = st.tree.event (paper (quota W.n r.G.N.S)) st.save D' v := rfl
      rw [t, e] at calm' ⊢
      unfold Tree.event at calm' ⊢
      by_cases h : U.Hears v
      · rw [ite_eq_left h] at calm' ⊢
        have k1 := event_keep (paper (quota W.n r.G.N.S)) st.save D' v U
        have x' : (U.event (paper (quota W.n r.G.N.S)) st.save D' v).G.x = sizeOf r.G.N.S r.G.Z.length ∧ (U.event (paper (quota W.n r.G.N.S)) st.save D' v).G.Z = r.G.Z := by rw [k1.1]; exact x
        have c1 : (U.event (paper (quota W.n r.G.N.S)) st.save D' v).cs = U.cs ++ [(D', .event v)] := by unfold Part.event; rw [s]; dsimp only; split_ifs <;> rfl
        exact ⟨_, _, _, rfl, calm' _ _ _ rfl x', x', by rw [c1, nr, q]⟩
      · rw [ite_eq_right h]; exact ⟨_, _, _, rfl, s, x, q⟩
    | finish =>
      have t : (State.step (paper (quota W.n r.G.N.S)) r.G st (D', .finish)).tree = st.tree.finish (paper (quota W.n r.G.N.S)) st.save D' := rfl
      rw [t, e] at calm' ⊢
      unfold Tree.finish at calm' ⊢
      have k1 := finish_keep (paper (quota W.n r.G.N.S)) st.save D' U
      have x' : (U.finish (paper (quota W.n r.G.N.S)) st.save D').G.x = sizeOf r.G.N.S r.G.Z.length ∧ (U.finish (paper (quota W.n r.G.N.S)) st.save D').G.Z = r.G.Z := by rw [k1.1]; exact x
      have s' := calm' _ _ _ rfl x'
      refine ⟨_, _, _, rfl, s', x', ?_⟩
      -- the save has an event of the group, and the first crossing hears all events
      have f := (ok.tree.good U (by rw [e]; exact List.mem_cons_self)).1
      have pos : U.k ≠ 0 := by
        have hT := ok.tree
        rw [e] at hT
        obtain ⟨⟨rd, re⟩, -⟩ := hT
        have p := (hr.finish k D' hc).1
        have le := date_le hr hc le_rfl
        have none : r.G.I.dated W (r.date k) D' = [] := dated_next hr hc
        have gone : r.G.I.own W (r.date k) D' = [] := (own_flat le.2.1).1 none
        have eI : (U.G.I.own W (r.saved k) (r.date k)) = r.G.I.own W (r.saved k) (r.date k) := by
          unfold Place.own; rw [f.same.2.2.1, f.same.2.2.2.1, f.same.2.2.2.2, rd, re]
        rw [Place.own_split (f.birth.2.2) le.2.1, gone, List.append_nil] at p
        rw [f.k, eI]; omega
      have w : ¬ (U.sus.isNone ∧ (paper (quota W.n r.G.N.S)).tired U.age U.G.x) := fun w => by
        unfold Part.finish at s'; dsimp only at s'; rw [ite_eq_left w] at s'; cases s'
      have c1 : (U.finish (paper (quota W.n r.G.N.S)) st.save D').cs = U.cs ++ [(D', .finish)] := by
        unfold Part.finish; dsimp only; rw [ite_eq_right w, s]; dsimp only; rw [ite_eq_right pos]
      rw [c1, nr, q]
    | renew =>
      have t : (State.step (paper (quota W.n r.G.N.S)) r.G st (D', .renew)).tree = st.tree.renew D' r.G := rfl
      rw [t, e]
      unfold Tree.renew Tree.recross
      rw [s]
      dsimp only
      have c1 : (U.renew D').cs.countP (fun c => c.2.isFinish) = r.finishes k := by
        unfold Part.renew; split_ifs
        · exact q
        · dsimp only; rw [nr, q]; rfl
      exact ⟨_, _, _, rfl, by unfold Part.renew; split_ifs <;> exact s, by rw [U.renew_keep.1]; exact x, c1⟩

/-- So its sweeps are there. -/
theorem sweeps_below (hW : W.Ok b) (hn : Nice W.n r.G.N.S) (hr : r.Right W) (h2 : r.G.I.d + 1 < r.G.I.e) (big : r.G.N.S ^ 2 < r.G.Z.length)
    (young : ∀ k ≤ r.cs.length, 2 * r.events k < quota W.n r.G.N.S * sizeOf r.G.N.S r.G.Z.length) (hk : k ≤ r.cs.length) :
    r.finishes k * sizeOf r.G.N.S r.G.Z.length ≤ (((clock (paper (quota W.n r.G.N.S)) r k).jobs (r.date k)).map Job.sweep).sum := by
  obtain ⟨U, lo, hi, e, s, x, q⟩ := first_cross hW hn hr h2 big young hk
  have ok := clock_ok hW hn.quota.1 hr hk
  have kd : U.kind = .cross := by have t := ok.tree; rw [e] at t; exact t.2.2.1.1
  have mem : (⟨U.kind, ⟨U.G, U.cs, r.date k⟩⟩ : Job) ∈ (clock (paper (quota W.n r.G.N.S)) r k).jobs (r.date k) := by
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨U, List.mem_append_left _ (by rw [e]; exact List.mem_cons_self), ?_⟩)
    unfold Part.jobs; rw [s]; exact List.mem_singleton.2 rfl
  have v : (⟨U.kind, ⟨U.G, U.cs, r.date k⟩⟩ : Job).sweep = r.finishes k * sizeOf r.G.N.S r.G.Z.length := by
    unfold Job.sweep Job.y; dsimp only; rw [kd]
    show (U.cs.take U.cs.length).countP _ * U.G.x = _
    rw [List.take_length, q, x.1]
  rw [← v]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem mem)

end RangeLIS.Short.Clock
