import RangeLIS.Short.ShortSizeGroup

/-!
# Short proof, sizes 21: every unit of a group, after every command

**Paper:** `sec:limits`, with `sec:periods`.

`kind_in`: the state of the programs that work now.  `part_in`: the whole unit, also a suspended one.  **`group_num`**: the group, with the exponent of the units.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.Steps
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.PaperText.Below (Ev)
open DynLIS.CubeOuter.O2 (byKey)

variable {A : Makers} {N : Parts A} {b : ℕ} {W : Truth} {E : Env} {r L : Life} {P : Part} {τ D k h e c M : ℕ}

/-- The rows of a term. -/
theorem sole_rows {X₁ : ℤ} {Z : List PaperText.Below.Pt} (hX : |X₁| ≤ (M : ℤ)) (hZ : ∀ p ∈ Z, 1 ≤ p.2 ∧ p.2 ≤ (M : ℤ)) (len : Z.length + 1 ≤ M) : (rowsT X₁ Z).val.length ≤ M ∧ ∀ y ∈ (rowsT X₁ Z).val, |y| ≤ (M : ℤ) := by
  have perm := RangeLIS.msort_perm byKey Z.length Z
  rw [rowsT_val]
  constructor
  · rw [List.length_append, List.length_map, List.length_singleton]
    exact (Nat.succ_le_succ ((List.length_filter_le _ _).trans perm.length_eq.le)).trans len
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      have := hZ q (perm.mem_iff.1 (List.mem_filter.1 hq).1)
      show |q.2 - 1| ≤ _
      rw [abs_le]; omega
    · rw [List.mem_singleton.1 hy]; exact hX

/-- **The programs that work now.** -/
theorem kind_in (S : Sound A N E h e) (dr : Drawn W) (κ : Kind) (o : (⟨κ, L⟩ : Job).Ok W L.G.N) (ok : L.Ok W E) (T : Tame W L.G) (hM : base W E L ^ e ≤ M) (big : 12 * W.n + 5 ≤ M)
    (inner : κ = .leg ∨ κ = .cross → L.G.x = sizeOf L.G.N.S L.G.Z.length → L.Quota W → ∃ h', h = h' + 1 ∧ InUnit h' W L) : kindN N κ M (L.gplay (A.maker κ) L.cs.length) := by
  cases κ with
  | leaf => exact S.leaf W L ok dr trivial T M hM _ le_rfl
  | cross =>
    obtain ⟨h', q, i⟩ := inner (Or.inr rfl) o.2.2.2.2.1 o.2.2.2.2.2
    exact (S.inner h' q).1 W L ok dr ⟨o.2.2.1, o.2.2.2.1, o.2.2.2.2.1, i⟩ T M hM _ le_rfl
  | leg =>
    obtain ⟨h', q, i⟩ := inner (Or.inl rfl) o.2.2.2.1 o.2.2.2.2
    show N.leg M (L.gplay (plainG A.leg) _)
    rw [plain_play]
    exact (S.inner h' q).2 W L ok dr i T M hM _ le_rfl
  | bottom =>
    show N.bottom M (L.gplay (plainG A.bottom) _)
    rw [plain_play]
    exact S.bottom W L ok dr trivial T M hM _ le_rfl
  | fixLeg =>
    show N.fixLeg M (L.gplay (plainG A.fixLeg) _)
    rw [plain_play]
    exact S.fixLeg W L ok dr o.2.2.1 T M hM _ le_rfl
  | fixTrans =>
    show soleN N.fixTrans M (L.gplay (soleG A.fixTrans) _)
    rw [sole_play _ _ _ le_rfl]
    have l := ok.right.place.labels
    have m := T.mid
    have len : L.G.Z.length ≤ W.n := by rw [ok.right.list]; exact Fixed.pts_le ok.truth ok.right.place _
    have bx : Query.boxIn M (soleBox L.G) := by
      unfold soleBox
      split_ifs
      · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> (dsimp only; rw [abs_le]; omega)
      · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> (dsimp only; rw [abs_le]; omega)
    refine ⟨S.fixTrans W L ok dr ⟨o.2.2.1, o.2.2.2.1⟩ T M hM _ le_rfl, bx, sole_rows bx.1.2 (fun p hp => ?_) (by omega), by show L.G.Z.length ≤ M; omega⟩
    rw [ok.right.list, mem_pts] at hp
    have q := (Curve.Ind.Logs.mem_pop.1 hp).2.2
    omega

section
variable (hc : ∀ (E : Env) W r, E.b = b → r.Ok W E → Drawn W → Tame W r.G → ∀ C, base W E r ^ c ≤ C →
    (givenIn C r.G ∧ 12 * W.n + 5 ≤ C ∧ r.now ≤ C) ∧ (Curve.Size.siteIn (C : ℤ) (Leaf.siteOf r.G) ∧ r.G.sd.χ.size ≤ C))
include hc

/-- **One unit of the group.** -/
theorem part_in (eb : E.b = b) (S : Sound A N E h e) (ce : c ≤ e) (dr : Drawn W) (ok : r.Ok W E) (T : Tame W r.G) (cap : InCap h W r) (hM : base W E r ^ e ≤ M) (hk : k ≤ r.cs.length) :
    ∀ P ∈ (clk W r k).parts, partN N M (upOf A P (r.saved k)) := by
  intro P hP
  have z : Sizes r.G.N.g E.H W.n r.G.N.S := by rw [ok.size]; exact ok.nums.2
  obtain ⟨nice, -, -⟩ := nice_of z
  obtain ⟨f, -⟩ := (clock_ok ok.truth nice.quota.1 ok.right hk).good P hP
  have tp := part_tame ok T hk nice.quota.1 P hP
  obtain ⟨o, ok', -, inner⟩ := job_ready ok cap hk _ (present hP (r.date k))
  have dn := (Clock.date_now ok.right hk).2
  obtain ⟨⟨g0, big, now⟩, -⟩ := hc E W r eb ok dr T M (base_up ce hM)
  -- the life that the unit itself was told
  have stop : P.stop (r.date k) ≤ r.date k := by
    unfold Part.stop
    cases q : P.sus with
    | none => exact le_rfl
    | some f' => exact (f.old f' q).2.stop.2
  have ok0 : (⟨P.G, P.cs, P.stop (r.date k)⟩ : Life).Ok W E := ⟨ok.truth, ok.size, by show P.G.N.h = _ ∧ Sizes P.G.N.g _ _ P.G.N.S; rw [f.same.1]; exact ok.nums, f.right⟩
  have g : givenIn M P.G := (hc E W _ eb ok0 dr tp M (base_up ce (base_child (r := r) (stop.trans dn) hM))).1.1
  have t0 := told_in f.right ok.truth big (show P.stop (r.date k) ≤ M by omega)
  have age : P.age ≤ M := t0.1
  have kk : P.k ≤ M := by rw [f.k]; exact (own_few _ _ _).trans (by omega)
  have now' : (P.work (r.date k)).now ≤ r.now := by unfold Part.work; split <;> exact dn
  have st := kind_in (N := N) S dr P.does o ok' (by
    unfold Part.work
    cases q : P.sus with
    | none => exact tp
    | some f' =>
      show Tame W f'.G
      rw [(f.old f' q).2.made]
      exact ⟨tp.first, tp.last, tp.size, tp.mid⟩) (base_child (r := r) now' hM) big inner
  rw [show (P.work (r.date k)).gplay (A.maker P.does) (P.work (r.date k)).cs.length = run (A.maker P.does) (P.work (r.date k)).G (P.work (r.date k)).cs from run_play _ _ _ _] at st
  cases q : P.sus with
  | none =>
    rw [upOf_none q]
    unfold Part.does Part.work at st
    rw [q] at st
    exact ⟨g, g.2.2.2.1, ⟨t0.part (by rw [List.length_reverse]; exact List.length_filter_le _ _) fun v hv => (List.mem_filter.1 (List.mem_reverse.1 hv)).1,
      t0.part (by rw [List.length_reverse]; exact List.length_filter_le _ _) fun v hv => (List.mem_filter.1 (List.mem_reverse.1 hv)).1⟩, ⟨age, kk⟩, st⟩
  | some f' =>
    rw [upOf_some q]
    have ol := (f.old f' q).2
    unfold Part.does at st o
    unfold Part.work at st ok' o
    rw [q] at st ok' o
    have tf : Tame W f'.G := by rw [ol.made]; exact ⟨tp.first, tp.last, tp.size, tp.mid⟩
    have gf : givenIn M f'.G := (hc E W _ eb ok' dr tf M (base_up ce (base_child (r := r) (show r.date k ≤ r.now from dn) hM))).1.1
    have t1 := told_in ol.right ok.truth big (show r.date k ≤ M by omega)
    exact ⟨g, gf.2.2.2.1, ⟨⟨Nat.zero_le _, fun v hv => absurd hv List.not_mem_nil⟩, t1.part (by rw [List.length_reverse]) fun v hv => List.mem_reverse.1 hv⟩, ⟨age, kk⟩, st⟩

theorem tree_in : ∀ T : Tree, (∀ P ∈ T.parts, partN N M (upOf A P τ)) → treeN N M (upT A τ T)
  | .leaf P, h => h P (List.mem_singleton_self _)
  | .cross P lo hi, h => ⟨h P List.mem_cons_self, tree_in lo fun Q hQ => h Q (List.mem_cons_of_mem _ (List.mem_append_left _ hQ)), tree_in hi fun Q hQ => h Q (List.mem_cons_of_mem _ (List.mem_append_right _ hQ))⟩

/-- **The state of a group**, from `group_play`. -/
theorem group_num {ω K : ℕ} (eb : E.b = b) (H : A.Good E ω K h) (one : 1 ≤ ω ∧ 1 ≤ K) (S : Sound A N E h e) (ce : c ≤ e) : GNum (groupWith ruleOf A) E (InCap h) e (groupN N) := by
  intro W r ok dr cap T M hM k hk
  rw [group_play ⟨H, one, ok, cap⟩ k hk]
  have all := part_in hc eb S ce dr ok T cap hM hk
  obtain ⟨⟨g0, -, now⟩, -⟩ := hc E W r eb ok dr T M (base_up ce hM)
  obtain ⟨-, s2, s3⟩ := since_small ok.right hk
  have z : Sizes r.G.N.g E.H W.n r.G.N.S := by rw [ok.size]; exact ok.nums.2
  have sv := (clock_ok ok.truth (nice_of z).1.quota.1 ok.right hk).save
  have sv : (clk W r k).save = r.saved k := sv
  unfold groupUp
  rw [sv]
  refine ⟨g0, tree_in hc _ fun P hP => all P (List.mem_append_left _ hP), fun U hU => ?_, by show r.saved k ≤ M; omega⟩
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.1 hU
  exact all P (List.mem_append_right _ (Option.mem_toList.2 hP))
end

end RangeLIS.Short.Clock
