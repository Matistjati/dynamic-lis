import RangeLIS.Curve.CInvJ

/-!
# The invariant, eleventh part: through all commands of a right life

**Paper:** `thm:levels`.

`mkOf`: the generations by the clock reading of their birth, read off the final state.  `track_run`: `Track` after every command.  `upto_clock`: the clock after `k` commands is the clock of the date.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open Place (loc_birth)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {K K₂ S κ₀ k D : ℕ} {r : Script (composeMake T B N A A')} {Y : Spec (composeMake T B N A A')}

/-- **The generations born at the clock reading `t`.** -/
def mkOf (W : Truth) (r : Script (composeMake T B N A A')) (t : ℕ) : List Gen := ((bases (final W r)).map Base.g).filter fun g => decide (g.birth = t)

theorem filter_new {old nb rest : List Base} {t : ℕ} (h1 : ∀ b ∈ old, b.g.birth < t) (h2 : ∀ b ∈ nb, b.g.birth = t) (h3 : ∀ b ∈ rest, t < b.g.birth) :
    ((old ++ nb ++ rest).map Base.g).filter (fun g => decide (g.birth = t)) = nb.map Base.g := by
  have no : ∀ L : List Base, (∀ b ∈ L, b.g.birth ≠ t) → (L.map Base.g).filter (fun g => decide (g.birth = t)) = [] := fun L hL => by
    rw [List.filter_eq_nil_iff]
    intro g hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hg
    simpa using hL b hb
  rw [List.map_append, List.map_append, List.filter_append, List.filter_append, no old fun b hb => (h1 b hb).ne, no rest fun b hb => (h3 b hb).ne', List.nil_append, List.append_nil, List.filter_eq_self]
  intro g hg
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hg
  simpa using h2 b hb

/-- The events among commands, with their dates. -/
def evOf {Cap : Type} (c : ℕ × Cmd Cap) : Option (ℕ × Ev) := c.2.event?.map fun v => (c.1, v)

/-- The clock after `k` commands. -/
def clockAt {M : Maker} (r : Script M) (k : ℕ) : ℕ := ((r.cs.take k).filterMap evOf).length

theorem clock_get {M : Maker} {r : Script M} {Y : Spec M} (hr : r.Right Y W S κ₀) {v : Ev} (hk : r.cs[k]? = some (D, .event v)) : (r.I.dated W r.I.D₀ r.now)[clockAt r k]? = some (D, v) ∧ clockAt r (k + 1) = clockAt r k + 1 := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hk
  have e : r.cs = r.cs.take k ++ (D, .event v) :: r.cs.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k r.cs, List.drop_eq_getElem_cons h1, h2]
  have ev : r.cs.filterMap evOf = r.I.dated W r.I.D₀ r.now := hr.events
  constructor
  · rw [← ev]
    conv_lhs => rw [e]
    rw [List.filterMap_append]
    show (_ ++ _)[((r.cs.take k).filterMap evOf).length]? = _
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  · unfold clockAt
    rw [List.take_add_one, hk, List.filterMap_append, List.length_append]; rfl

theorem clock_stay {M : Maker} {r : Script M} {c : Cmd M.Cap} (hc : c.change = true) (hk : r.cs[k]? = some (D, c)) : clockAt r (k + 1) = clockAt r k := by
  unfold clockAt
  rw [List.take_add_one, hk, List.filterMap_append, List.length_append]
  cases c with
  | event v => simp [Cmd.change] at hc
  | expose L => rfl
  | open_ C V => rfl

/-- **The state after every command.** -/
theorem track_run (hr : r.Right Y W S κ₀) (hF : Fresh T A A' W r.I N r.now K) (hL : Logs T W r.I N r.now r.Z (mkOf W r) K K₂) :
    ∀ k, k ≤ r.cs.length → ∃ H, Track T W r.I N r.now r.Z (mkOf W r) K (clockAt r k) (r.play W.seed k) H
  | 0, _ => by
    have gr := (play_grow (r := r) (sd := W.seed) (Nat.zero_le r.cs.length)).1
    refine track_birth hF hL hr.span.1 ?_
    obtain ⟨nb, ⟨c1, c2⟩, -, -, c5⟩ := (inv_blank (T := T) (A := A) (A' := A') (fxOf W r.I N) (T.log.birth (fxOf W r.I N) r.Z).val.1).born r.I.D₀ (plansX T W r.I N r.now r.Z (mkOf W r) 0)
    have e : r.play W.seed 0 = _ := birthT_val N W.seed r.I r.Z
    dsimp only at e
    obtain ⟨rest, g1, g2⟩ := gr
    have b2 : bases (r.play W.seed 0) = nb := by rw [e]; exact c1.trans (List.nil_append nb)
    have cl : (r.play W.seed 0).clock = 0 := by rw [e]; exact c5.1
    rw [cl] at g2
    have : bases (final W r) = [] ++ nb ++ rest := by rw [List.nil_append, ← b2]; exact g1
    have k1 : mkOf W r 0 = nb.map Base.g := by
      unfold mkOf
      rw [this]; exact filter_new (fun b hb => absurd hb List.not_mem_nil) (fun b hb => (c2.2.2 b hb).2) g2
    exact k1.trans c2.2.1
  | k + 1, hk => by
    obtain ⟨H, h⟩ := track_run hr hF hL k (Nat.le_of_succ_le hk)
    obtain ⟨⟨D, c⟩, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem hk⟩
    have pl : r.play W.seed (k + 1) = (actT (r.Q (k + 1)) (r.play W.seed k) D c).val := by rw [Script.play, hc]; rfl
    by_cases ch : c.change = true
    · obtain ⟨⟨nm, a1⟩, a2, a3, a4, a5⟩ := change_inv (r.Q (k + 1)) D ch (r.play W.seed k) h.inv
      rw [clock_stay (M := composeMake T B N A A') ch hc, pl]
      exact ⟨_, h.names a1 a2 a3 a4 a5⟩
    · obtain ⟨v, rfl⟩ : ∃ v, c = .event v := by
        cases c with
        | event v => exact ⟨v, rfl⟩
        | expose L => exact absurd rfl ch
        | open_ C V => exact absurd rfl ch
      obtain ⟨hv, cs⟩ := clock_get hr hc
      have nm := eventT_named (r.Q (k + 1)) D v (r.play W.seed k)
      obtain ⟨nb, b1, b2, -, b4, -⟩ := h.turn hL hr.span.1 hv
      obtain ⟨rest, g1, g2⟩ := (play_grow (r := r) (sd := W.seed) hk).1
      have pb : bases (r.play W.seed (k + 1)) = bases (turned D v (r.play W.seed k)) := by rw [pl]; exact nm.2.2.2.1
      have pc : (r.play W.seed (k + 1)).clock = clockAt r k + 1 := by rw [pl]; exact nm.2.2.2.2.1.trans b4
      rw [pc] at g2
      have hmk : mkOf W r (clockAt r k + 1) = (closed D v (r.play W.seed k)).1 := by
        have : bases (final W r) = bases (r.play W.seed k) ++ nb ++ rest := by rw [← b2, ← pb]; exact g1
        have k1 : mkOf W r (clockAt r k + 1) = nb.map Base.g := by
          unfold mkOf
          rw [this]; exact filter_new (fun b hb => Nat.lt_succ_of_le (h.src b hb).2.2) (fun b hb => (b1.2.2 b hb).2) g2
        exact k1.trans b1.2.1
      obtain ⟨H', h'⟩ := h.event hF hL hr.span.1 hv hmk
      obtain ⟨ns, a1⟩ := nm.1 _ _ h'.inv
      rw [cs, pl]
      exact ⟨_, h'.names a1 nm.2.2.1 nm.2.2.2.1 nm.2.2.2.2.1 nm.2.2.2.2.2.1⟩

/-! ### Dates -/

theorem dated_mem {I : Place} {u t : ℕ} {x : ℕ × Ev} (hx : x ∈ I.dated W u t) : u < x.1 ∧ x.1 ≤ t := by
  unfold Place.dated at hx
  obtain ⟨D, d1, d2⟩ := List.mem_flatMap.1 hx
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 d2
  rw [List.mem_range'_1] at d1
  dsimp only
  omega

theorem split_unique {L L' R R' : List (ℕ × Ev)} (D : ℕ) (h : L ++ R = L' ++ R') (h1 : ∀ x ∈ L, x.1 ≤ D) (h2 : ∀ x ∈ R, D < x.1) (h3 : ∀ x ∈ L', x.1 ≤ D) (h4 : ∀ x ∈ R', D < x.1) : L.length = L'.length := by
  have c : ∀ (L R : List (ℕ × Ev)), (∀ x ∈ L, x.1 ≤ D) → (∀ x ∈ R, D < x.1) → (L ++ R).countP (fun x => decide (x.1 ≤ D)) = L.length := fun L R a b => by
    rw [List.countP_append, List.countP_eq_length.2 fun x hx => by simpa using a x hx, List.countP_eq_zero.2 fun x hx => by simpa using b x hx, Nat.add_zero]
  rw [← c L R h1 h2, h, c L' R' h3 h4]

/-- **The clock after `k` commands is that of the present date.** -/
theorem upto_clock {M : Maker} {r : Script M} {Y : Spec M} (hr : r.Right Y W S κ₀) (hk : r.Upto k D) : clockAt r k = r.I.loc W D := by
  have ev : r.cs.filterMap evOf = r.I.dated W r.I.D₀ r.now := hr.events
  rw [← dated_len hk.le.2.1]
  refine split_unique D (L := (r.cs.take k).filterMap evOf) (R := (r.cs.drop k).filterMap evOf) (R' := r.I.dated W D r.now) ?_ ?_ ?_ (fun x hx => (dated_mem hx).2) fun x hx => (dated_mem hx).1
  · rw [← List.filterMap_append, List.take_append_drop, ev, dated_append hk.le.2.1 hk.le.2.2]
  · intro x hx
    obtain ⟨c, c1, c2⟩ := List.mem_filterMap.1 hx
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 c2
    exact hk.past c c1
  · intro x hx
    obtain ⟨c, c1, c2⟩ := List.mem_filterMap.1 hx
    obtain ⟨v, v1, rfl⟩ := Option.map_eq_some_iff.1 c2
    refine (hk.future c c1).2 ?_
    rcases hc : c.2 with w | L | ⟨C, V⟩
    · rfl
    · rw [hc] at v1; cases v1
    · rw [hc] at v1; cases v1

end RangeLIS.Curve.Ind.Comp
