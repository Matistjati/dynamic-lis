import RangeLIS.Short.ClockRun

/-!
# Short proof, the clock: everything that was ever built

**Paper:** `sec:sizes` (*Lifetimes*), `lem:units` (a), `lem:suspend`.

**`jobs_ok`**: each unit and each structure of lem:fixed that the clock of a group has ever made had a right life with the numbers that the contracts of `ClaimsUnits.lean` ask for.  `Job.inUnit`: the groups inside have the next smaller capacity.
A crossing may have fewer than `S²` points after a replacement: the contract `CrossClaims` excludes this (`S² < |Z|`), but "nodes are never joined".  Here is the condition that is true.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.Curve.Ind (Place Truth)

/-- `u = ⌊S/M⌋`. -/
def quota (n S : ℕ) : ℕ := S / Curve.Sample.bins n

/-- **What is true of everything that was built.** -/
def Job.Ok (W : Truth) (N : Nums) (J : Job) : Prop := J.life.Right W ∧ J.life.G.N = N ∧ match J.kind with
  | .leaf => J.life.G.src = [] ∧ (J.life.G.Z.length ≤ N.S ^ 2 ∨ J.life.G.I.e ≤ J.life.G.I.d + 1) ∧ J.life.G.x = 1 ∧ J.life.Quota W
  | .cross => J.life.G.src = [] ∧ (J.life.G.I.d < J.life.G.mid ∧ J.life.G.mid ≤ J.life.G.I.e) ∧ J.life.G.x = sizeOf N.S J.life.G.Z.length ∧ J.life.Quota W
  | .leg => 2 * N.S < J.life.G.Z.length ∧ J.life.G.x = sizeOf N.S J.life.G.Z.length ∧ J.life.Quota W
  | .bottom => J.life.G.Z.length ≤ 2 * N.S ∧ J.life.G.x = 1 ∧ J.life.Quota W
  | .fixTrans => Once J.life ∧ J.life.G.src = [] ∧ J.life.finishes J.len ≤ 1
  | .fixLeg => Once J.life ∧ J.life.finishes J.len ≤ 1

variable {b : ℕ} {W : Truth} {G : Given} {τ D : ℕ} {fin : Prop} {U : Part} {r : Life} {k : ℕ}

/-- The numbers of the unit, by its kind. -/
def Part.Good (N : Nums) (U : Part) : Prop := match U.kind with
  | .leaf => U.G.src = [] ∧ (U.G.Z.length ≤ N.S ^ 2 ∨ U.G.I.e ≤ U.G.I.d + 1) ∧ U.G.x = 1
  | .cross => U.G.src = [] ∧ (U.G.I.d < U.G.mid ∧ U.G.mid ≤ U.G.I.e) ∧ U.G.x = sizeOf N.S U.G.Z.length
  | .leg => 2 * N.S < U.G.Z.length ∧ U.G.x = sizeOf N.S U.G.Z.length
  | .bottom => U.G.Z.length ≤ 2 * N.S ∧ U.G.x = 1
  | _ => False

/-- A present unit and its structure of lem:fixed. -/
theorem Fit.jobs (h : Fit (quota W.n G.N.S) W G τ D fin U) (g : U.Good G.N) : ∀ J ∈ U.jobs D, J.Ok W G.N := by
  have q : (⟨U.G, U.cs, U.stop D⟩ : Life).Quota W := by
    have r := h.right
    have a : U.age ≤ quota W.n G.N.S * U.G.x := by
      cases hs : U.sus with
      | none => exact (h.young hs).1.le
      | some f => exact (h.old f hs).2.age.2
    unfold Part.age at a
    rw [Right.evs r, Place.dated_len r.span.1] at a
    unfold Life.Quota lifetime
    show _ ≤ U.G.N.S / _ * _
    rw [h.same.1]; exact a
  have main : (⟨U.kind, ⟨U.G, U.cs, U.stop D⟩⟩ : Job).Ok W G.N := by
    refine ⟨h.right, h.same.1, ?_⟩
    unfold Part.Good at g
    cases hk : U.kind <;> simp only [hk] at g ⊢
    · exact ⟨g.1, g.2.1, g.2.2, q⟩
    · exact ⟨g.1, g.2.1, g.2.2, q⟩
    · exact ⟨g.1, g.2, q⟩
    · exact ⟨g.1, g.2, q⟩
  intro J hJ
  unfold Part.jobs at hJ
  unfold Part.stop at main
  cases hs : U.sus with
  | none => rw [hs] at hJ main; rw [List.mem_singleton.1 hJ]; exact main
  | some f =>
    rw [hs] at hJ main
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact main
    rw [List.mem_singleton.1 hJ]
    have o := (h.old f hs).2
    have e : f.G.N = G.N := by rw [o.made]; exact h.same.1
    refine ⟨o.right, e, ?_⟩
    have c : (⟨f.G, f.cs, D⟩ : Life).finishes f.cs.length ≤ 1 := by unfold Life.finishes; rw [List.take_length]; exact o.once.2.1
    have s : f.G.src = U.G.src := by rw [o.made]; rfl
    unfold Part.Good at g
    unfold Part.fixKind
    cases hk : U.kind <;> simp only [hk] at g ⊢
    · exact ⟨o.once.1, s.trans g.1, c⟩
    · exact ⟨o.once.1, s.trans g.1, c⟩
    · exact ⟨o.once.1, c⟩
    · exact ⟨o.once.1, c⟩

variable {u : ℕ}

theorem Tree.Ok.good : ∀ {t : Tree} {d e : ℤ}, t.Ok u W G τ D fin d e → ∀ U ∈ t.parts, Fit u W G τ D fin U ∧ U.Good G.N := by
  intro t
  induction t with
  | leaf U =>
    rintro d e ⟨r, f, x, y⟩ V hV
    rw [List.mem_singleton.1 hV]
    refine ⟨f, ?_⟩
    unfold Part.Good; rw [x.1]
    exact ⟨x.2.1, by rw [r.1, r.2, ← f.same.1]; exact y, x.2.2⟩
  | cross U lo hi ih ih' =>
    rintro d e ⟨r, f, x, y, a, a'⟩ V hV
    rcases List.mem_cons.1 hV with rfl | hV
    · refine ⟨f, ?_⟩
      unfold Part.Good; rw [x.1]
      exact ⟨x.2.1, by rw [r.1, r.2, x.2.2.2]; omega, by rw [← f.same.1]; exact x.2.2.1⟩
    · rcases List.mem_append.1 hV with hV | hV
      · exact ih a V hV
      · exact ih' a' V hV

theorem StartOk.good (h : StartOk u W G τ D fin U) : U.Good G.N := by
  unfold Part.Good
  rcases h.kind with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a] <;> exact ⟨by rw [← h.fit.same.1]; exact b, by first | exact c | (rw [← h.fit.same.1]; exact c)⟩

theorem State.Ok.good {s : State} (h : s.Ok u W r k) : ∀ U ∈ s.parts, Fit u W r.G (r.saved k) (r.date k) (r.fin k) U ∧ U.Good r.G.N := by
  intro U hU
  rcases List.mem_append.1 hU with hU | hU
  · exact h.tree.good U hU
  · have := h.start U (Option.mem_toList.1 hU); exact ⟨this.fit, this.good⟩

/-- What is true of everything that the present units have built, at each date, and does not become false later, is true of all that was ever built. -/
theorem jobs_all (R : Rule) (hr : r.Right W) (P : ℕ → Job → Prop) (mono : ∀ k J, k < r.cs.length → P k J → P (k + 1) J)
    (now : ∀ k ≤ r.cs.length, ∀ U ∈ (clock R r k).parts, ∀ J ∈ U.jobs (r.date k), P k J) : ∀ {k : ℕ}, k ≤ r.cs.length → ∀ J ∈ (clock R r k).jobs (r.date k), P k J := by
  have old : ∀ {k : ℕ}, k ≤ r.cs.length → ∀ J ∈ (clock R r k).old, P k J := by
    intro k
    induction k with
    | zero => intro _ J hJ; exact (List.not_mem_nil hJ).elim
    | succ k ih =>
      intro hk J hJ
      refine mono k J hk ?_
      have hc : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
      obtain ⟨⟨D', c⟩, hc'⟩ : ∃ c, c = r.cs[k] := ⟨_, rfl⟩
      rw [← hc'] at hc
      rw [clock_succ hc] at hJ
      cases c with
      | event v => exact ih (by omega) J hJ
      | finish => exact ih (by omega) J hJ
      | renew =>
        rcases List.mem_append.1 hJ with hJ | hJ
        · exact ih (by omega) J hJ
        · obtain ⟨U, hU, hJ⟩ := List.mem_flatMap.1 hJ
          refine now k (by omega) U (List.mem_of_mem_filter hU) J ?_
          rw [((fin_next hr hc).2 rfl).2]; exact hJ
  intro k hk J hJ
  rcases List.mem_append.1 hJ with hJ | hJ
  · exact old hk J hJ
  · obtain ⟨U, hU, hJ⟩ := List.mem_flatMap.1 hJ
    exact now k hk U hU J hJ

/-- **All that was ever built had a right life.** -/
theorem jobs_ok (hW : W.Ok b) (hu : 1 ≤ quota W.n r.G.N.S) (hr : r.Right W) (hk : k ≤ r.cs.length) : ∀ J ∈ (clock (paper (quota W.n r.G.N.S)) r k).jobs (r.date k), J.Ok W r.G.N :=
  jobs_all _ hr (fun _ J => J.Ok W r.G.N) (fun _ _ _ h => h) (fun k hk U hU J hJ => by
    obtain ⟨f, g⟩ := (clock_ok hW hu hr hk).good U hU
    exact f.jobs g J hJ) hk

/-! ### Points that were ever there -/

/-- A unit has at most the points that were ever there in its heights: those at the birth of the group and one for each event. -/
theorem Fit.told (hW : W.Ok b) (h : Fit u W G τ D fin U) : U.G.Z.length + U.age ≤ told' W G.I D U.G.I.d U.G.I.e := by
  have r := h.right
  have e : part G.I U.G.I.d U.G.I.e = { U.G.I with D₀ := G.I.D₀ } := by unfold part; rw [← h.same.2.2.1, ← h.same.2.2.2.1, ← h.same.2.2.2.2]
  have s : U.G.I.D₀ ≤ U.stop D ∧ U.stop D ≤ D := by
    refine ⟨r.span.1, ?_⟩
    unfold Part.stop
    cases hs : U.sus with
    | none => exact le_rfl
    | some f => exact (h.old f hs).2.stop.2
  have a : U.age = (U.G.I.own W U.G.I.D₀ (U.stop D)).length := age_eq (D := U.stop D) r
  have p : U.G.Z.length = (U.G.I.pop W U.G.I.D₀).card := by rw [show U.G.Z = _ from r.list, pts_len]
  have q := Curve.Ind.Tall.pop_count (I := { U.G.I with D₀ := G.I.D₀ }) hW h.birth.1
  have o1 := Place.own_split (W := W) (I := { U.G.I with D₀ := G.I.D₀ }) h.birth.1 (s.1.trans s.2)
  have o2 := Place.own_split (W := W) (I := { U.G.I with D₀ := G.I.D₀ }) s.1 s.2
  unfold told'
  rw [e, a, p]
  have o1' := congrArg List.length o1
  have o2' := congrArg List.length o2
  rw [List.length_append] at o1' o2'
  change _ = _ + (U.G.I.own W U.G.I.D₀ D).length at o1'
  change (U.G.I.own W U.G.I.D₀ D).length = (U.G.I.own W U.G.I.D₀ (U.stop D)).length + _ at o2'
  change (U.G.I.pop W U.G.I.D₀).card ≤ _ at q
  show _ ≤ _ + (Place.own W { U.G.I with D₀ := G.I.D₀ } G.I.D₀ D).length
  omega

/-- Two disjoint parts of the heights. -/
theorem told_split {d m m' e : ℤ} (h1 : d ≤ m) (h2 : m ≤ m') (h3 : m' ≤ e) : told' W G.I D d m + told' W G.I D m' e ≤ told' W G.I D d e := by
  have a : ((part G.I d m).pop W G.I.D₀).card + ((part G.I m' e).pop W G.I.D₀).card ≤ ((part G.I d e).pop W G.I.D₀).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun c hc hc' => by
      have x := (Curve.Ind.Logs.mem_pop.1 hc).2.2.2; have y := (Curve.Ind.Logs.mem_pop.1 hc').2.2.1
      have x : c.2 ≤ m := x
      have y : m' < c.2 := y
      omega)]
    refine Finset.card_le_card fun c hc => ?_
    rcases Finset.mem_union.1 hc with hc | hc <;> obtain ⟨x, y, z, w⟩ := Curve.Ind.Logs.mem_pop.1 hc
    · exact Curve.Ind.Logs.mem_pop.2 ⟨x, y, z, le_trans w (h2.trans h3)⟩
    · exact Curve.Ind.Logs.mem_pop.2 ⟨x, y, lt_of_le_of_lt (h1.trans h2) z, w⟩
  have b' : ∀ l : List RangeLIS.PaperText.Below.Ev, (l.filter fun v => decide (v.InBox G.I.a G.I.b d m)).length + (l.filter fun v => decide (v.InBox G.I.a G.I.b m' e)).length ≤ (l.filter fun v => decide (v.InBox G.I.a G.I.b d e)).length := by
    intro l
    induction l with
    | nil => exact le_rfl
    | cons v l ih =>
      simp only [List.filter_cons, decide_eq_true_eq]
      by_cases p : v.InBox G.I.a G.I.b d m <;> by_cases q : v.InBox G.I.a G.I.b m' e <;> by_cases w : v.InBox G.I.a G.I.b d e <;> simp only [p, q, w, if_true, if_false, List.length_cons] <;> first | omega | (exfalso; unfold RangeLIS.PaperText.Below.Ev.InBox at p q w; omega)
  have := b' (RangeLIS.PaperText.Below.evsAt W.X W.n W.es G.I.g G.I.D₀ D)
  unfold told'
  have x1 : ∀ d e : ℤ, ((part G.I d e).own W G.I.D₀ D).length = ((RangeLIS.PaperText.Below.evsAt W.X W.n W.es G.I.g G.I.D₀ D).filter fun v => decide (v.InBox G.I.a G.I.b d e)).length := fun _ _ => rfl
  rw [x1, x1, x1]; omega

/-- The points that were ever in the group. -/
theorem told_all (hr : r.Right W) (hk : k ≤ r.cs.length) : told' W r.G.I (r.date k) r.G.I.d r.G.I.e = r.G.Z.length + r.events k := by
  have h := evs_take hr hk
  have h1 := congrArg List.length h
  rw [Place.dated_len (date_now hr hk).1, evs_count] at h1
  unfold told' Life.events
  rw [h1, show r.G.Z = _ from hr.list, pts_len]; rfl

end RangeLIS.Short.Clock
