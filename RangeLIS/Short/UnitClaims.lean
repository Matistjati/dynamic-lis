import RangeLIS.Short.UnitSums

/-!
# Short proof, units, part 20: **the group offers what `GroupClaims` says**, without the times

**Paper:** `lem:units`, `lem:suspend`, `sec:periods`.

`ready_view`, `ready_first`, `ready_fresh` (with `plain`), `ready_narrow`, `ready_size`: the fields of `ViewClaims` for the program `groupWith ruleOf A`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)
open RangeLIS.Curve.Text (L)

variable {b h k u t τ D ω Ω K K' : ℕ} {W : Truth} {r : Life} {E : Env} {G : Given} {A : Makers} {P : Part} {fin : Prop}

/-- The state after `k` commands, from the clock. -/
theorem clk_ok (R : Ready A W E ω K h r) (hk : k ≤ r.cs.length) : (clk W r k).Ok (Clock.quota W.n r.G.N.S) W r k := clock_ok R.ok.truth R.quota.1.quota.1 R.ok.right hk

open Classical in
theorem offers_of (hW : W.Ok b) {T : Tree} (hT : ∀ P ∈ T.parts, Fit u W G τ D fin P ∧ P.Good G.N) (F : ∀ P ∈ T.parts, Fine A W P τ D ω K) (h1 : 1 ≤ ω) (h2 : 1 ≤ K) :
    Offers A W τ τ D ω (if fin then ω else K) (if fin then ω else K * G.N.g) (if fin then ω else K * K * G.N.g ^ 2) fin T := fun P hP => by
  have f := (hT P hP).1
  have V := unit_view hW f (F P hP).served h1 h2
  have i : (P.work D).G.i₀ = P.G.i₀ := by
    unfold Part.work
    cases hs : P.sus with
    | none => rfl
    | some q => dsimp only; rw [(f.old q hs).2.made]; rfl
  rw [(F P hP).src, i, f.same.1] at V
  exact V

open Classical in
/-- **The view of the group.** -/
theorem ready_view (R : Ready A W E ω K h r) (hk : k ≤ r.cs.length) (hΩ : (L W.n + 1) * (2 * ω * (2 * ω) + 2 * (2 * ω) + 3) + 2 * ω ≤ Ω) (hK : 2 * K ≤ K') :
    ((groupWith ruleOf A).view (r.gplay (groupWith ruleOf A) k)).Good W r.G.I (r.saved k) (r.date k) Ω (if r.fin k then Ω else K') (if r.fin k then Ω else K' * r.G.N.g) (if r.fin k then Ω else K' * K' * r.G.N.g ^ 2) (r.fin k) (Pairs r.G.I) r.G.src r.G.i₀ := by
  have hW := R.ok.truth
  have hr := R.ok.right
  have ok := clk_ok R hk
  have F := R.fine hk
  have RR := Real.of hr
  have w1 : 1 ≤ 2 * ω := by have := R.one.1; omega
  have w2 : 1 ≤ 2 * K := by have := R.one.2; omega
  have ωΩ : 2 * ω ≤ Ω := (Nat.le_add_left _ _).trans hΩ
  rw [group_play R k hk]
  have sv := ok.save
  have O := offers_of hW (fun P hP => ok.tree.good P hP) F w1 w2
  have L' : (groupUp A r.G (clk W r k)).view.legs.Good (legShape r.G.I r.G.src r.G.i₀) (legsAt W r.G.I r.G.src r.G.i₀ (r.saved k)) (legsAt W r.G.I r.G.src r.G.i₀ (r.date k)) (r.G.I.own W (r.saved k) (r.date k)).length (2 * ω) (if r.fin k then 2 * ω else 2 * K)
      ((if r.fin k then 2 * ω else 2 * K * r.G.N.g) * (r.G.I.own W (r.saved k) (r.date k)).length) ((if r.fin k then 2 * ω else 2 * K * (2 * K) * r.G.N.g ^ 2) * (r.G.I.own W (r.saved k) (r.date k)).length) (r.fin k) := by
    show (match (clk W r k).start.map fun P => upOf A P (clk W r k).save with | some U => U.view.legs | none => idleSide).Good _ _ _ _ _ _ _ _ _
    cases hs : (clk W r k).start with
    | none =>
      rw [ok.some.1 hs, legs_none]
      exact idle_good (by split_ifs <;> assumption)
    | some P =>
      obtain ⟨o, ok', -, inner⟩ := job_ready R.ok R.cap hk _ (present (s := clk W r k) (List.mem_append_right _ (by rw [hs]; exact List.mem_singleton_self _)) (r.date k))
      have S := start_legs (t := (clk W r k).save) hW R.good R.one.1 R.one.2 (ok.start P hs) o ok' inner R.quota.2.1
      refine S.larger (by omega) ?_ (Nat.mul_le_mul_right _ ?_) (Nat.mul_le_mul_right _ ?_)
      · split_ifs <;> omega
      · split_ifs
        · omega
        · exact Nat.mul_le_mul_right _ (by omega)
      · split_ifs
        · omega
        · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have V := group_view (s := groupUp A r.G (clk W r k)) hW RR ok.tree (clock_flat _ r k hk) O (heights R.ok) (saved_date hr hk).2 w1 hΩ rfl (by show upT A (clk W r k).save _ = _; rw [sv]) L'
  refine V.larger le_rfl ?_ ?_ ?_
  · split_ifs <;> assumption
  · split_ifs
    · exact ωΩ
    · exact Nat.mul_le_mul_right _ hK
  · split_ifs
    · exact ωΩ
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hK hK)

/-- The terms of the group. -/
theorem ready_term (R : Ready A W E ω K h r) (hk : k ≤ r.cs.length) (j : ℕ) (σ : TermView) : (((groupWith ruleOf A).view (r.gplay (groupWith ruleOf A) k)).term j).val = some σ ↔ (upT A (r.saved k) (clk W r k).tree).look j σ := by
  have ok := clk_ok R hk
  rw [group_play R k hk]
  show ((upT A (clk W r k).save (clk W r k).tree).termT r.G.sd.n j).val = _ ↔ _
  rw [show r.G.sd.n = W.n by rw [R.ok.right.seed]; rfl, ok.save]
  exact term_look (Real.of R.ok.right) ok.tree j σ

theorem ready_first (R : Ready A W E ω K h r) (j : ℕ) (σ : TermView) (q : (((groupWith ruleOf A).view (r.gplay (groupWith ruleOf A) 0)).term j).val = some σ) : Fresh W r.G.I r.G.I.D₀ σ :=
  ((group_birth R).2 j σ ((ready_term R (Nat.zero_le _) j σ).1 q)).1

/-- **New and old terms.** -/
theorem ready_fresh (R : Ready A W E ω K h r) {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : let M := groupWith ruleOf A; let new := (M.act (r.gplay M k) c.1 c.2).val.2
    new.Nodup ∧ ∀ j τ, ((M.view (r.gplay M (k + 1))).term j).val = some τ →
      if j ∈ new then New W r.G.I (r.saved (k + 1)) (c.2.event?.isSome) τ ∧ ((M.view (r.gplay M k)).term j).val = none
      else ∃ τ₀, ((M.view (r.gplay M k)).term j).val = some τ₀ ∧ Stays τ₀ τ := by
  intro M new
  have hk : k < r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
  obtain ⟨js, m1, m2⟩ := group_act R hc
  have e : new = js := by show (M.act (r.gplay M k) c.1 c.2).val.2 = _; rw [group_play R k hk.le, m1]
  rw [e]
  refine ⟨m2.nodup, fun j σ q => ?_⟩
  have := m2.new j σ ((ready_term R hk j σ).1 q)
  split_ifs at this ⊢
  · refine ⟨this.1, ?_⟩
    by_contra n
    obtain ⟨σ₀, w⟩ := Option.ne_none_iff_exists'.1 n
    exact this.2 σ₀ ((ready_term R hk.le j σ₀).1 w)
  · obtain ⟨σ₀, w, s⟩ := this
    exact ⟨σ₀, (ready_term R hk.le j σ₀).2 w, s⟩

theorem still_size (σ : TermView) : σ.still.size = σ.size := rfl

theorem still_high {σ : TermView} {ls : List LayerView} (h : σ.still.body = .high ls) : ∃ ls', σ.body = .high ls' ∧ ∀ l ∈ ls, ∃ l' ∈ ls', l.ps = l'.ps := by
  obtain ⟨x1, x2, body, x3, x4, x5⟩ := σ
  cases body with
  | ord s => cases h
  | high ls' =>
    refine ⟨ls', rfl, ?_⟩
    have e : ls'.map _ = ls := Body.high.inj h
    intro l hl
    rw [← e] at hl
    obtain ⟨l', m, rfl⟩ := List.mem_map.1 hl
    exact ⟨l', m, rfl⟩

theorem ready_narrow (R : Ready A W E ω K h r) (hk : k ≤ r.cs.length) (hΩ : 2 * ω ≤ Ω) (j : ℕ) (σ : TermView) (ls : List LayerView) (q : (((groupWith ruleOf A).view (r.gplay (groupWith ruleOf A) k)).term j).val = some σ) (e : σ.body = .high ls) : ∀ l ∈ ls, l.ps.size ≤ Ω * r.G.N.S := by
  intro l hl
  have ok := clk_ok R hk
  obtain ⟨P, hP, i, -, w⟩ := look_mem ((ready_term R hk j σ).1 q)
  obtain ⟨σ₀, w0, w1⟩ := (up_still (D := r.date k)).term w
  have F := R.fine hk P hP
  have eN : (P.work (r.date k)).G.N = r.G.N := by
    have f := (ok.tree.good P hP).1
    rw [← f.same.1]; unfold Part.work
    cases hs : P.sus with
    | none => rfl
    | some q => dsimp only; rw [(f.old q hs).2.made]; rfl
  have key : ∀ ls₀, σ₀.body = .high ls₀ → ∀ l ∈ ls₀, l.ps.size ≤ 2 * ω * r.G.N.S := fun ls₀ e₀ l hl => by
    have := F.served.narrow _ le_rfl i σ₀ ls₀ w0 e₀ l hl
    rwa [eN] at this
  refine le_trans ?_ (Nat.mul_le_mul_right _ hΩ)
  rcases w1 with rfl | rfl
  · exact key ls e l hl
  · obtain ⟨ls', a1, a2⟩ := still_high e
    obtain ⟨l', m, a3⟩ := a2 l hl
    rw [a3]; exact key ls' a1 l' m

/-- The size of a term. -/
def sizeAt (o : Option TermView) : ℕ := (o.map TermView.size).getD 0

/-- The unit's own number of terms and pivots. -/
theorem unit_size (hW : W.Ok b) (hG : 1 ≤ G.N.S) (f : Fit u W G τ D fin P) (F : Fine A W P τ D ω K) : ((upOf A P t).view.all.val.map fun i => sizeAt ((upOf A P t).view.term i).val).sum ≤ K * (1 + told' W G.I D P.G.I.d P.G.I.e / G.N.S) := by
  have eN : (P.work D).G.N = G.N := by
    rw [← f.same.1]; unfold Part.work
    cases hs : P.sus with
    | none => rfl
    | some q => dsimp only; rw [(f.old q hs).2.made]; rfl
  have s := F.served.size _ le_rfl
  rw [eN] at s
  have e : ((upOf A P t).view.all.val.map fun i => sizeAt ((upOf A P t).view.term i).val) = (P.shows A D).all.val.map fun i => sizeAt ((P.shows A D).term i).val := by
    rw [(up_still (D := D)).all]
    refine List.map_congr_left fun i _ => ?_
    rw [upOf_view (D := D)]
    split_ifs
    · show sizeAt (((P.shows A D).term i).val.map TermView.still) = _
      cases ((P.shows A D).term i).val <;> rfl
    · rfl
  rw [e]
  refine le_trans s (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.div_le_div_right (work_told hW f)) _))

/-- **lem:units (c).** -/
theorem ready_size (R : Ready A W E ω K h r) (hk : k ≤ r.cs.length) (hK : 2 * K * (4 * (L W.n + 1)) ≤ K') :
    let V := (groupWith ruleOf A).view (r.gplay (groupWith ruleOf A) k); (V.all.val.map fun j => ((V.term j).val.map TermView.size).getD 0).sum ≤ K' * (1 + (r.G.Z.length + r.events k) / r.G.N.S) := by
  intro V
  have hW := R.ok.truth
  have ok := clk_ok R hk
  have RR := Real.of R.ok.right
  have S1 : 1 ≤ r.G.N.S := by have := R.quota.1.two; omega
  have e1 : V.all.val = ((upT A (r.saved k) (clk W r k).tree).gatherT (fun _ => true) GView.all []).val := by
    show ((groupWith ruleOf A).view (r.gplay (groupWith ruleOf A) k)).all.val = _
    rw [group_play R k hk]; show ((upT A (clk W r k).save _).gatherT _ _ _).val = _; rw [ok.save]
  have e2 : ∀ j, (V.term j).val = ((upT A (r.saved k) (clk W r k).tree).termT W.n j).val := fun j => Option.ext fun σ => by
    rw [term_look RR ok.tree]; exact ready_term R hk j σ
  rw [e1]
  simp only [e2]
  refine (gather_sum (A := A) (t := r.saved k) (fun j => sizeAt ((upT A (r.saved k) (clk W r k).tree).termT W.n j).val) GView.all (fun P => 2 * K * (1 + told' W r.G.I (r.date k) P.G.I.d P.G.I.e / r.G.N.S)) (clk W r k).tree [] fun P hP => ?_).trans ?_
  · simp only [group_term RR ok.tree hP]
    exact unit_size hW S1 (ok.tree.good P hP).1 (R.fine hk P hP)
  · rw [sum_mul, List.map_nil, List.sum_nil, Nat.add_zero]
    have U := units_sum hW S1 (L W.n) ok.tree (heights R.ok)
    rw [told_all R.ok.right hk] at U
    generalize (r.G.Z.length + r.events k) / r.G.N.S = q at U ⊢
    calc _ ≤ 2 * K * (1 + 4 * (L W.n + 1) * q) := Nat.mul_le_mul_left _ U
      _ ≤ 2 * K * (4 * (L W.n + 1) * (1 + q)) := Nat.mul_le_mul_left _ (by rw [Nat.mul_add (4 * (L W.n + 1))]; omega)
      _ = 2 * K * (4 * (L W.n + 1)) * (1 + q) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hK

end RangeLIS.Short.Clock
