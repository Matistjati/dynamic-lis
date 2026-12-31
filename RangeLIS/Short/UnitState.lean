import RangeLIS.Short.UnitStart

/-!
# Short proof, units, part 18: **the program of the group does what the clock says**

**Paper:** `sec:periods`, procedures *Event* and *Save*.

**`group_act`**: after every command the state of `groupOf` is that of `clock`, with the plays of the lives of its units as states (`groupUp`); the names it returns are those of the new terms.  **`group_play`**: the same for the whole life.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {b h k u t τ D D' ω K : ℕ} {W : Truth} {r : Life} {E : Env} {G : Given} {A : Makers} {P : Part} {fin : Prop} {v : Ev}

/-- The state of the program for a state of the clock. -/
def groupUp (A : Makers) (G : Given) (s : State) : UState A := ⟨G, upT A s.save s.tree, s.start.map fun P => upOf A P s.save, s.save⟩

/-! ### The starting unit -/

theorem startT_val (G : Given) (D : ℕ) (Z : List PaperText.Below.Pt) : (UState.startT (A := A) G D Z).val = upOf A (startOf G D Z) D := by
  unfold UState.startT startOf
  rw [val_bind, show (lenL Z).val = Z.length from val_lenL Z]
  split_ifs <;> rfl

theorem StartOk.dated (h : StartOk u W G τ D fin P) (t t' : ℕ) : P.G.I.dated W t t' = G.I.dated W t t' := by obtain ⟨D₀, Z, x, e⟩ := h.given; rw [e]; rfl

theorem start_event (hW : W.Ok b) (h : StartOk u W G τ D False P) (h1 : D < D') (h2 : D' ≤ W.es.length) (hv : G.I.dated W D D' = [(D', v)]) :
    (UState.startActT (paper u) G τ D' (upOf A P τ) (.event v)).val = upOf A (P.event (paper u) τ D' v) τ := by
  unfold UState.startActT; dsimp only
  rw [val_bind, val_pure]; exact event_val hW h.fit h1 h2 (by rw [h.dated]; exact hv)

theorem start_finish (hW : W.Ok b) (h : StartOk u W G τ D False P) : (UState.startActT (paper u) G τ D (upOf A P τ) .finish).val = upOf A (P.finish (paper u) τ D) τ := by
  unfold UState.startActT; dsimp only
  rw [val_bind, up_k]
  by_cases q : P.k = 0
  · rw [ite_eq_left q, finish_calm h.fit q]; rfl
  · rw [ite_eq_right q, val_bind, val_pure]; exact finish_val hW h.fit q

theorem start_renew (hW : W.Ok b) (h : StartOk u W G τ D True P) : (UState.startActT (paper u) G τ D (upOf A P τ) .renew).val = upOf A (State.restart G D P) D := by
  unfold UState.startActT; dsimp only
  rw [val_bind, up_k]
  unfold State.restart
  by_cases q : P.k = 0
  · rw [ite_eq_left q, calm_none h.fit q]; exact (calm_val h.fit (calm_none h.fit q) q).symm
  · rw [ite_eq_right q, (upOf_same (A := A) (P := P) (τ := τ)).2.2.2.1]
    cases hs : P.sus with
    | none =>
      rw [ite_eq_right (by simp), val_bind, val_pure]; exact renew_val h.fit hs q
    | some f =>
      rw [ite_eq_left (by rfl), val_bind, points_val hW h.fit hs, startT_val]

/-! ### One command -/

/-- What must hold for the group. -/
structure Ready (A : Makers) (W : Truth) (E : Env) (ω K h : ℕ) (r : Life) : Prop where
  good : A.Good E ω K h
  one : 1 ≤ ω ∧ 1 ≤ K
  ok : r.Ok W E
  cap : ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → Cap r.G.N.g r.G.N.S h (r.G.I.pop W D).card

theorem Ready.quota (R : Ready A W E ω K h r) : Nice W.n r.G.N.S ∧ 1 ≤ r.G.N.g ∧ r.G.N.g ≤ r.G.N.S := nice_of (by rw [R.ok.size]; exact R.ok.nums.2)

def Ready.fine (R : Ready A W E ω K h r) (hk : k ≤ r.cs.length) := tree_fine R.good R.one.1 R.one.2 R.ok R.cap hk

theorem ruleOf_eq (hr : r.Right W) : ruleOf r.G = paper (Clock.quota W.n r.G.N.S) := by unfold ruleOf; rw [hr.seed]; rfl

/-- The clock of a group. -/
abbrev clk (W : Truth) (r : Life) (k : ℕ) : State := clock (paper (Clock.quota W.n r.G.N.S)) r k

theorem names_ev {I : Place} {ev ev' : Prop} {Rg : ℕ → Prop} {p p' : ℕ → TermView → Prop} {js : List ℕ} (h : ev ↔ ev') (m : Names (New W I u ev) Rg p p' js) : Names (New W I u ev') Rg p p' js := by rw [← prop_fin h]; exact m

theorem group_act (R : Ready A W E ω K h r) {c : ℕ × Cmd} (hc : r.cs[k]? = some c) :
    ∃ js, ((groupWith ruleOf A).act (groupUp A r.G (clk W r k)) c.1 c.2).val = (groupUp A r.G (clk W r (k + 1)), js) ∧
      Names (New W r.G.I (r.saved (k + 1)) (c.2.event?.isSome)) (Reg W.n r.G.I.d r.G.I.e) (upT A (r.saved k) (clk W r k).tree).look (upT A (r.saved (k + 1)) (clk W r (k + 1)).tree).look js := by
  have hk : k < r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
  have hW := R.ok.truth
  have hr := R.ok.right
  have hu := R.quota.1.quota.1
  have w1 : 1 ≤ 2 * ω := by have := R.one.1; omega
  have w2 : 1 ≤ 2 * K := by have := R.one.2; omega
  have RR := Real.of hr
  have ih := clock_ok hW hu hr hk.le
  have ih' := clock_ok hW hu hr (Nat.succ_le_of_lt hk)
  have F := R.fine (Nat.succ_le_of_lt hk)
  have le := date_le hr hc le_rfl
  have le' : c.1 ≤ W.es.length := (hr.inside _ (List.mem_of_getElem? hc)).2.trans hr.span.2
  have nx := dated_next hr hc
  have fn := fin_next hr hc
  have cs := clock_succ (R := paper (Clock.quota W.n r.G.N.S)) hc
  change clk W r (k + 1) = State.step _ r.G (clk W r k) c at cs
  change ∀ P ∈ (clk W r (k + 1)).tree.parts, _ at F
  change State.Ok _ W r (k + 1) (clk W r (k + 1)) at ih'
  change State.Ok _ W r k (clk W r k) at ih
  generalize clk W r k = s at *
  have sv' := ih'.save
  rw [cs] at F sv' ⊢
  obtain ⟨T, st, sv, old⟩ := s
  have sv0 : sv = r.saved k := ih.save
  subst sv0
  obtain ⟨D', c⟩ := c
  -- the starting unit goes the same way
  have fold : ∀ (t : Steps (UTree A × List ℕ)) (c : Cmd) (T' : Tree) (js : List ℕ) (F : Part → Part) (τ' : ℕ), t.val = (upT A τ' T', js) → (∀ P, st = some P → (UState.startActT (paper (Clock.quota W.n r.G.N.S)) r.G (r.saved k) D' (upOf A P (r.saved k)) c).val = upOf A (F P) τ') →
      (match (st.map fun P => upOf A P (r.saved k)) with
        | none => return (⟨r.G, t.val.1, none, τ'⟩, t.val.2)
        | some U => do
          let U ← UState.startActT (paper (Clock.quota W.n r.G.N.S)) r.G (r.saved k) D' U c
          return (⟨r.G, t.val.1, some U, τ'⟩, t.val.2) : Steps (UState A × List ℕ)).val = (⟨r.G, upT A τ' T', (st.map F).map fun P => upOf A P τ', τ'⟩, js) := by
    intro t c T' js F τ' h1 h2
    cases st with
    | none => rw [h1]; rfl
    | some P =>
      show ((⟨r.G, t.val.1, some (UState.startActT (paper (Clock.quota W.n r.G.N.S)) r.G (r.saved k) D' (upOf A P (r.saved k)) c).val, τ'⟩ : UState A), t.val.2) = _
      rw [h2 P rfl, h1]; rfl
  cases c with
  | event v =>
    have f : r.fin k = False := prop_fin ⟨fun h => (by cases fn.1 h), fun h => h.elim⟩
    have tr := ih.tree; have s0 := ih.start
    rw [f] at tr; simp only [f] at s0
    have e1 : r.saved (k + 1) = r.saved k := saved_succ hc
    have e2 : r.date (k + 1) = D' := date_succ hc
    rw [e1, e2] at F
    rw [e1]
    obtain ⟨js, m1, m2⟩ := event_walk hW RR (le.2.2 rfl) le' nx w1 w2 [] tr F
    refine ⟨js, ?_, ?_⟩
    · show (UState.actT (ruleOf r.G) _ D' (.event v)).val = _
      rw [ruleOf_eq hr]
      rw [List.append_nil] at m1
      exact fold _ (.event v) _ js _ _ m1 fun P hP => start_event hW (s0 P hP) (le.2.2 rfl) le' nx
    · exact names_ev (by simp [Cmd.event?]) m2
  | finish =>
    have f : r.fin k = False := prop_fin ⟨fun h => (by cases fn.1 h), fun h => h.elim⟩
    have tr := ih.tree; have s0 := ih.start
    rw [f] at tr; simp only [f] at s0
    have e1 : r.saved (k + 1) = r.saved k := saved_succ hc
    have e2 : r.date (k + 1) = D' := date_succ hc
    rw [e1, e2] at F
    rw [e1]
    obtain ⟨js, m1, m2⟩ := finish_walk hW RR w1 w2 [] (tr.wait le.2.1 le' le.1 nx) F
    refine ⟨js, ?_, ?_⟩
    · show (UState.actT (ruleOf r.G) _ D' .finish).val = _
      rw [ruleOf_eq hr]
      rw [List.append_nil] at m1
      exact fold _ .finish _ js _ _ m1 fun P hP => start_finish hW ((s0 P hP).wait le.2.1 le' nx)
    · exact names_ev (by simp [Cmd.event?]) m2
  | renew =>
    obtain ⟨g1, g2⟩ := fn.2 rfl
    have f : r.fin k = True := prop_fin ⟨fun _ => trivial, fun _ => g1⟩
    have tr := ih.tree; have s0 := ih.start
    rw [f, show r.date k = D' from g2] at tr; simp only [f, show r.date k = D' from g2] at s0
    have e1 : r.saved (k + 1) = D' := saved_succ hc
    have e2 : r.date (k + 1) = D' := date_succ hc
    rw [e1, e2] at F
    rw [e1]
    obtain ⟨js, m1, m2⟩ := renew_walk hW hu RR le' w1 w2 [] tr F
    refine ⟨js, ?_, ?_⟩
    · show (UState.actT (ruleOf r.G) _ D' .renew).val = _
      rw [ruleOf_eq hr]
      rw [List.append_nil] at m1
      exact fold _ .renew _ js _ _ m1 fun P hP => start_renew hW (s0 P hP)
    · exact names_ev (by simp [Cmd.event?]) m2

/-! ### The birth -/

theorem group_birth (R : Ready A W E ω K h r) : ((groupWith ruleOf A).birth r.G).val = groupUp A r.G (clk W r 0) ∧ ∀ j σ, (upT A r.G.I.D₀ (clk W r 0).tree).look j σ → New W r.G.I r.G.I.D₀ False σ := by
  have hW := R.ok.truth
  have hr := R.ok.right
  have hu := R.quota.1.quota.1
  have RR := Real.of hr
  have w1 : 1 ≤ 2 * ω := by have := R.one.1; omega
  have w2 : 1 ≤ 2 * K := by have := R.one.2; omega
  have F := R.fine (Nat.zero_le _)
  have lab := hr.place.labels
  obtain ⟨js, m1, m2, -⟩ := build_walk (A := A) hW hu RR le_rfl hr.place.birth w1 w2 (r.G.I.e - r.G.I.d).toNat [] le_rfl lab.2.1 le_rfl (by omega) hr.list F
  refine ⟨?_, fun j σ w => ?_⟩
  · show (UState.birthT A r.G).val.1 = _
    unfold UState.birthT groupUp
    have e0 : (clk W r 0).start = if r.G.src = [] then none else some (startOf r.G r.G.I.D₀ r.G.Z) := rfl
    have e1 : (clk W r 0).save = r.G.I.D₀ := rfl
    have e2 : (clk W r 0).tree = build r.G r.G.I.D₀ (r.G.I.e - r.G.I.d).toNat r.G.I.d r.G.I.e r.G.Z := rfl
    rw [e0, e1, e2]
    by_cases q : r.G.src = []
    · have q' : r.G.src.isEmpty = true := by rw [q]; rfl
      rw [if_pos q]
      simp only [q', if_true]
      show (⟨r.G, _, none, _⟩ : UState A) = _
      rw [m1]; rfl
    · have q' : r.G.src.isEmpty = false := by simpa using q
      rw [if_neg q]
      simp only [q', Bool.false_eq_true, if_false]
      show (⟨r.G, _, some (UState.startT r.G r.G.I.D₀ r.G.Z).val, _⟩ : UState A) = _
      rw [m1, startT_val]; rfl
  · have := m2.new j σ w
    split_ifs at this
    · exact this.1
    · obtain ⟨_, q, -⟩ := this; exact q.elim

/-- **The state after `k` commands.** -/
theorem group_play (R : Ready A W E ω K h r) : ∀ k ≤ r.cs.length, r.gplay (groupWith ruleOf A) k = groupUp A r.G (clk W r k)
  | 0, _ => (group_birth R).1
  | k + 1, hk => by
    have hc : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨js, m, -⟩ := group_act R hc
    show (match r.cs[k]? with | some c => _ | none => _) = _
    rw [hc]; dsimp only
    rw [group_play R k (by omega), m]

end RangeLIS.Short.Clock
