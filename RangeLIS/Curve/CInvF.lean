import RangeLIS.Curve.CInvE

/-!
# The invariant, sixth part: the commands, taken apart; generations are only appended

**Paper:** `thm:levels`.

`eventT_split`: an event is the logs, the loop over the generations that see it, the closings with their births, the logs again, and then only searches.  `exposeT_named`, `openT_named`: a change of the family changes only searches.  `Grows`: new generations stand at the end, born after the old clock reading.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits NN)

variable {T : Tools} {A A' : Maker} {fx : Fix} {s s' s'' : GroupSt T A A'} {H : ℕ → Option (Entry T)} {D : ℕ}

/-! ### Growth -/

/-- The new generations stand at the end and are born after the clock reading `c`. -/
def Grows (c : ℕ) (s s' : GroupSt T A A') : Prop := ∃ nb, bases s' = bases s ++ nb ∧ ∀ b ∈ nb, c < b.g.birth

theorem Grows.refl (c : ℕ) (s : GroupSt T A A') : Grows c s s := ⟨[], (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩

theorem Grows.trans {c c' : ℕ} (hc : c ≤ c') (h : Grows c s s') (h' : Grows c' s' s'') : Grows c s s'' := by
  obtain ⟨a, a1, a2⟩ := h; obtain ⟨b, b1, b2⟩ := h'
  exact ⟨a ++ b, by rw [b1, a1, List.append_assoc], fun x hx => (List.mem_append.1 hx).elim (a2 x) fun h => hc.trans_lt (b2 x h)⟩

theorem Grows.of_eq (c : ℕ) (h : bases s' = bases s) : Grows c s s' := ⟨[], by rw [h, List.append_nil], fun _ h => absurd h List.not_mem_nil⟩

theorem bases_set {G : Array (GenRec T)} {i : ℕ} {x y : GenRec T} (hx : G[i]? = some x) (hb : y.b = x.b) : (G.setIfInBounds i y).toList.map GenRec.b = G.toList.map GenRec.b := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map, List.getElem?_map, Array.getElem?_toList, Array.getElem?_toList, set_get _ (Array.getElem?_eq_some_iff.1 hx).1]
  split_ifs with hj
  · subst hj; rw [hx, Option.map_some, Option.map_some, hb]
  · rfl

theorem genEventT_bases (D : ℕ) (v : Ev) (g : Gen) (s : GroupSt T A A') : bases (genEventT D v g s).val = bases s := by
  unfold genEventT
  rcases hx : s.gens[g.name]? with _ | ⟨b, _ | t, n⟩
  · rfl
  · rfl
  · exact bases_set hx rfl

theorem genCloseT_bases (D : ℕ) (g : Gen) (s : GroupSt T A A') : bases (genCloseT D g s).val = bases s := by
  unfold genCloseT
  rcases hx : s.gens[g.name]? with _ | ⟨b, _ | t, n⟩
  · rfl
  · rfl
  · exact bases_set hx rfl

theorem events_grow (D : ℕ) (v : Ev) : ∀ (L : List Gen) (s : GroupSt T A A'), let r := (eachT (genEventT D v) L s).val; bases r = bases s ∧ Rest s r
  | [], s => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | g :: L, s => by
    obtain ⟨h1, h2⟩ := events_grow D v L (genEventT D v g s).val
    exact ⟨h1.trans (genEventT_bases D v g s), Rest.trans (genEventT_size D v g s).2 h2⟩

theorem bornT_grow (D : ℕ) : ∀ (Ps : List Plan) (s : GroupSt T A A'), let r := (bornT D Ps s).val; (∃ nb, bases r.2 = bases s ++ nb ∧ ∀ b ∈ nb, b.g.birth = s.clock) ∧ Rest s r.2
  | [], s => ⟨⟨[], (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩, rfl, rfl, rfl, rfl⟩
  | P :: Ps, s => by
    obtain ⟨C, -, e⟩ := bearT_val P D s
    obtain ⟨⟨nb, h1, h2⟩, h3⟩ := bornT_grow D Ps (bearT P D s).val.2
    have hb : ∃ b, bases (bearT P D s).val.2 = bases s ++ [b] ∧ b.g.birth = s.clock := by rw [e]; exact ⟨_, by unfold bases; simp; rfl, rfl⟩
    have hr : Rest s (bearT P D s).val.2 := by rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨b, b1, b2⟩ := hb
    refine ⟨⟨b :: nb, ?_, fun x hx => ?_⟩, hr.trans h3⟩
    · show bases (bornT D Ps (bearT P D s).val.2).val.2 = _
      rw [h1, b1, List.append_assoc]; rfl
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact b2
      · rw [h2 x hx]; exact hr.1

theorem closesT_grow (D : ℕ) : ∀ (X : List (Gen × List Plan)) (s : GroupSt T A A'), let r := (closesT D X s).val; (∃ nb, bases r.2 = bases s ++ nb ∧ ∀ b ∈ nb, b.g.birth = s.clock) ∧ Rest s r.2
  | [], s => ⟨⟨[], (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩, rfl, rfl, rfl, rfl⟩
  | x :: X, s => by
    have hr : Rest s (genCloseT D x.1 s).val := (genCloseT_size D x.1 s).2
    obtain ⟨⟨a, a1, a2⟩, a3⟩ := bornT_grow D x.2 (genCloseT D x.1 s).val
    obtain ⟨⟨b, b1, b2⟩, b3⟩ := closesT_grow D X (bornT D x.2 (genCloseT D x.1 s).val).val.2
    refine ⟨⟨a ++ b, ?_, fun y hy => ?_⟩, (hr.trans a3).trans b3⟩
    · show bases (closesT D X (bornT D x.2 (genCloseT D x.1 s).val).val.2).val.2 = _
      rw [b1, a1, genCloseT_bases, List.append_assoc]
    · rcases List.mem_append.1 hy with h | h
      · rw [a2 y h]; exact hr.1
      · rw [b2 y h]; exact (hr.trans a3).1

/-! ### The commands -/

/-- The state after the logs have got the event. -/
def told (D : ℕ) (v : Ev) (s : GroupSt T A A') : GroupSt T A A' := { s with logs := (T.log.event s.fx D v s.logs).val.1, clock := s.clock + 1 }
/-- After the closings and the births. -/
def closed (D : ℕ) (v : Ev) (s : GroupSt T A A') : List Gen × GroupSt T A A' := (closesT D (T.log.event s.fx D v s.logs).val.2.2 (eachT (genEventT D v) (T.log.event s.fx D v s.logs).val.2.1 (told D v s)).val).val

/-- **An event but for the searches.** -/
def turned (D : ℕ) (v : Ev) (s : GroupSt T A A') : GroupSt T A A' := { (closed D v s).2 with logs := (T.log.put (closed D v s).1 (closed D v s).2.logs).val }

theorem eventT_named (q : Lent) (D : ℕ) (v : Ev) (s : GroupSt T A A') : Named' (turned D v s) (eventT q D v s).val := by
  have h1 := eachT_named (T := T) (A := A) (A' := A') (fun g s' => changeT (T.name.move (s'.ask q) g D v) g s') (fun g s' => changeT_named _ g s')
    (staysT (T.log.event s.fx D v s.logs).val.2.2 (T.log.event s.fx D v s.logs).val.2.1).val (turned D v s)
  unfold eventT
  simp only [val_bind]
  refine h1.trans ?_
  show Named' _ (match (eachT _ _ (turned D v s)).val.fam with | none => _ | some f => _ : Steps _).val
  rcases (eachT (fun g s' => changeT (T.name.move (s'.ask q) g D v) g s') (staysT (T.log.event s.fx D v s.logs).val.2.2 (T.log.event s.fx D v s.logs).val.2.1).val (turned D v s)).val.fam with _ | f
  · exact .refl _
  · exact eachT_named _ (fun g s' => startT_named q f D g s') _ _

theorem exposeT_named (q : Lent) (D : ℕ) (L : List Shift) (s : GroupSt T A A') : Named' { s with fam := some (true, D) } (exposeT q D L s).val := by
  unfold exposeT
  rcases s.fam with _ | f
  · exact eachT_named _ (fun g s' => startT_named q (true, D) D g s') _ _
  · exact eachT_named (fun (g : Gen) (s' : GroupSt T A A') => do let l ← (dealT s L).val.1.get g.name; changeT (T.name.set (s'.ask q) g D (l.getD [])) g s') (fun g s' => changeT_named _ g s') (dealT s L).val.2 { s with fam := some (true, D) }

theorem Inv.fam (h : Inv fx s H) (f : Option (Bool × ℕ)) : Inv fx { s with fam := f } H := h.other rfl rfl rfl

/-- A change of the family. -/
theorem change_inv (q : Lent) (D : ℕ) {c : Cmd Took} (hc : c.change = true) (s : GroupSt T A A') (h : Inv fx s H) : let r := (actT q s D c).val
    (∃ nm, Inv fx r (setN nm H)) ∧ r.cells = s.cells ∧ bases r = bases s ∧ r.clock = s.clock ∧ r.logs = s.logs := by
  cases c with
  | event v => simp [Cmd.change] at hc
  | open_ C V =>
    refine ⟨⟨fun i => (H i).bind Entry.names, ?_⟩, rfl, rfl, rfl, rfl⟩
    have : setN (fun i => (H i).bind Entry.names) H = H := by funext i; unfold setN; beta_reduce; rcases H i with _ | F <;> rfl
    rw [this]; exact h.other rfl rfl rfl
  | expose L =>
    have h' : Inv fx { s with fam := some (true, D) } H := h.other rfl rfl rfl
    have key : Named' { s with fam := some (true, D) } (actT q s D (.expose L)).val := exposeT_named q D L s
    exact ⟨key.1 fx H h', key.2.2.1, key.2.2.2.1, key.2.2.2.2.1, key.2.2.2.2.2.1⟩

theorem actT_grow (q : Lent) (D : ℕ) (c : Cmd Took) (s : GroupSt T A A') : let r := (actT q s D c).val; Grows s.clock s r ∧ r.clock = s.clock + if c.change then 0 else 1 := by
  cases c with
  | event v =>
    have k := eventT_named q D v s
    obtain ⟨a1, a2⟩ := events_grow D v (T.log.event s.fx D v s.logs).val.2.1 (told D v s)
    obtain ⟨⟨nb, b1, b2⟩, b3⟩ := closesT_grow D (T.log.event s.fx D v s.logs).val.2.2 (eachT (genEventT D v) (T.log.event s.fx D v s.logs).val.2.1 (told D v s)).val
    have c0 : (told D v s).clock = s.clock + 1 := rfl
    refine ⟨⟨nb, k.2.2.2.1.trans ?_, fun b hb => ?_⟩, k.2.2.2.2.1.trans ?_⟩
    · exact b1.trans (by rw [a1]; rfl)
    · rw [b2 b hb, a2.1, c0]; exact Nat.lt_succ_self _
    · exact b3.1.trans (a2.1.trans c0)
  | open_ C V => exact ⟨.of_eq _ rfl, rfl⟩
  | expose L =>
    have key : Named' { s with fam := some (true, D) } (actT q s D (.expose L)).val := exposeT_named q D L s
    exact ⟨.of_eq _ key.2.2.2.1, key.2.2.2.2.1⟩

/-! ### The birth -/

theorem clogT_val (m : ℕ) : ∀ (f k p : ℕ), p = 2 ^ k → (∀ i < k, 2 ^ i < m) → m ≤ 2 ^ (k + f) → (clogT m f k p).val = Nat.clog 2 m
  | 0, k, p, hp, h, h' => by
    show k = _
    refine le_antisymm ?_ (Nat.clog_le_of_le_pow h')
    by_contra c
    have := h _ (Nat.lt_of_not_le c)
    exact absurd (Nat.le_pow_clog (b := 2) (by norm_num) m) (by omega)
  | f + 1, k, p, hp, h, h' => by
    rw [clogT]
    split_ifs with c
    · show k = _
      refine le_antisymm ?_ (Nat.clog_le_of_le_pow (by rw [← hp]; exact c))
      by_contra c'
      have := h _ (Nat.lt_of_not_le c')
      exact absurd (Nat.le_pow_clog (b := 2) (by norm_num) m) (by omega)
    · exact clogT_val m f (k + 1) (2 * p) (by rw [hp, pow_succ]; ring) (fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
        · exact h i h1
        · rw [← hp]; omega) (by rw [show k + 1 + f = k + (f + 1) by omega]; exact h')

/-- The empty group. -/
def blank (fx : Fix) (l : T.log.St) : GroupSt T A A' := ⟨fx, 0, l, #[], #[], none, #[]⟩

theorem inv_blank (fx : Fix) (l : T.log.St) : Inv fx (blank (A := A) (A' := A') fx l) fun _ => none :=
  ⟨rfl, fun i => by show (#[] : Array (GenRec T))[i]? = _; simp, fun i E h => by simp at h, fun i E h => by simp at h, fun i i' E E' _ h => by simp at h⟩

theorem birthT_val (N : Num) (sd : Seed) (I : Place) (Z : List WaveLIS.Point) : let fx : Fix := ⟨N, sd, bits sd.n, I⟩; let r := (T.log.birth fx Z).val
    let u := (bornT I.D₀ r.2 (blank (A := A) (A' := A') fx r.1)).val; (birthT N sd I Z).val = { u.2 with logs := (T.log.put u.1 u.2.logs).val } := by
  have e : (clogT (NN sd.n) (NN sd.n) 0 1).val = bits sd.n := clogT_val _ _ 0 1 rfl (fun i hi => absurd hi (Nat.not_lt_zero _)) (by rw [Nat.zero_add]; exact Nat.lt_two_pow_self.le)
  intro fx r u
  have k : (birthT (T := T) (A := A) (A' := A') N sd I Z).val = (fun b : ℕ => let fx : Fix := ⟨N, sd, b, I⟩; let r := (T.log.birth fx Z).val
    let u := (bornT I.D₀ r.2 (blank (A := A) (A' := A') fx r.1)).val; ({ u.2 with logs := (T.log.put u.1 u.2.logs).val } : GroupSt T A A')) (clogT (NN sd.n) (NN sd.n) 0 1).val := rfl
  rw [k, e]

/-! ### Through the life -/

variable {B : ℕ} {N : Num} {r : Script (composeMake T B N A A')} {sd : Seed}

theorem play_grow : ∀ {k k' : ℕ}, k ≤ k' → Grows (r.play sd k).clock (r.play sd k) (r.play sd k') ∧ (r.play sd k).clock ≤ (r.play sd k').clock := by
  intro k k' h
  induction k', h using Nat.le_induction with
  | base => exact ⟨.refl _ _, le_rfl⟩
  | succ k' h ih =>
    rw [Script.play]
    rcases r.cs[k']? with _ | c
    · exact ih
    · obtain ⟨g1, g2⟩ := actT_grow (r.Q (k' + 1)) c.1 c.2 (r.play sd k')
      exact ⟨ih.1.trans ih.2 g1, ih.2.trans ((Nat.le_add_right _ _).trans g2.ge)⟩

end RangeLIS.Curve.Ind.Comp
