import RangeLIS.Curve.USFacts

/-!
# What a state says at each command: the hypotheses of the three programs

**Paper:** `lem:joint`, `lem:layer-solvers`.

At an earlier date `D'` (or this one) a state `k'` tells the tale of a late state `k` at the date `D`, for a generation in use at `D'`.

| theorem | hypothesis of `start_spec`, `move_spec`, `set_spec` |
|---|---|
| `lab_desk` | `Desk` |
| `lab_finds` | `Finds`: at most `K` terms see a height |
| `lab_lends` | `Lends` for every period that has begun |
| `lab_turns` | `Turns`, at an event that the term sees |
| `lab_row`, `lab_sees`, `lab_low` | consecutive names; the events in the span at the date of an event; `r₂ ≤ c₂` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open RangeLIS.PaperText.Below (Ev bits NN)
open RangeLIS.Curve.Ind
open DynLIS.CubeOuter (Price)

variable {Φ : Step} {Ψ : Sense Φ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (Φ.make N A A')} {B κ₀ K : ℕ} {P : Price} {k k' D D' s t : ℕ} {g : Gen}

theorem lt_bits (n : ℕ) : n < 2 ^ bits n := by
  have h : NN n ≤ 2 ^ bits n := Nat.le_pow_clog (by norm_num) _
  unfold NN at h; omega

/-- **The state at the date `D'` tells the tale** until `D'`. -/
theorem lab_desk (h : Body Ψ N K Z Z' W r) (hr : r.Right (Ψ.of N Z Z') W N.S κ₀) (hW : W.Ok B) (hk : k' ≤ k) (hD : D' ≤ D) (h' : r.Upto k' D') (h₀ : r.Upto k D) (hg : g ∈ (Ψ.m N Z Z' W r).G.V (r.I.loc W D')) {x : Desk₀} (hx : x.kit = r.kit W k') :
    (labOf Ψ Z Z' W r B κ₀ K P k D g).Desk g x D' := by
  have F := h.frame
  have G := F.good
  have h0 := h'.le.2.1
  have hs : r.I.loc W D' ≤ r.I.loc W D := Ind.Place.loc_mono h0 hD
  obtain ⟨y1, -, y2, -⟩ := F.slopes k' D' h'
  obtain ⟨-, -, x1, -⟩ := F.slopes k D h₀
  have eD : r.I.until_ W (Ψ.m N Z Z' W r).G g D' = D' := by classical unfold Ind.Place.until_; exact if_pos hg
  have le : D' ≤ r.I.until_ W (Ψ.m N Z Z' W r).G g D := (le_useOf G h0 hD hg).trans useOf_le
  refine ⟨?_, ?_, fun C hC hh => ?_, fun C hC hh => ?_⟩
  · rw [hx]; exact y2
  · rw [hx, y1]; exact lt_bits W.n
  · have Al := alike_of F hk h' h₀ le_rfl hg hC
    have hh : (r.kit W k).high C = true := hh
    have H := h.term h' le_rfl hg hC
    have H' := h.term h₀ hs hg hC
    rw [← Al.high, hh, if_pos rfl] at H
    rw [hh, if_pos rfl] at H'
    have := high_tells hW hr.place H H' (Al.high ▸ hh) Al (by rw [eD]; exact ⟨le_rfl, le⟩) (x1.trans y2.symm)
    rw [eD] at this
    rw [hx]; exact this
  · have Al := alike_of F hk h' h₀ le_rfl hg hC
    have hh : (r.kit W k).high C = false := hh
    have H := h.term h' le_rfl hg hC
    rw [← Al.high, hh, if_neg (by simp)] at H
    obtain ⟨-, -, -, l⟩ := F.same k' k D' D hk h' h₀ _ le_rfl g hg C hC
    have := flat_tells (T' := r.kit W k) hW hr.place H (Al.high ▸ hh) (fun c => by by_contra q; exact c (large_cross G hg hC q)) (l (Al.high ▸ hh))
    rw [eD] at this
    rw [hx]; exact this

/-- **The logs find the terms** that see a height, and there are at most `K`. -/
theorem lab_finds (h : Body Ψ N K Z Z' W r) (h' : r.Upto k' D') (hs : s ≤ r.I.loc W D') (hg : g ∈ (Ψ.m N Z Z' W r).G.V s) {x : Desk₀} (hx : x.log = Φ.log (r.play W.seed k')) : Finds x g K := fun y => by
  have F := h.frame
  obtain ⟨Q, ⟨-, -, q, -⟩, -, -, L, -⟩ := (F.log k' D' h').log
  rw [hx, ← q]
  have hg' : g ∈ ((Ψ.m N Z Z' W r).G.stop (r.I.loc W D')).V s := by show g ∈ (Ψ.m N Z Z' W r).G.V (min s _); rwa [min_eq_left hs]
  obtain ⟨l1, l2⟩ := L s g y hg'
  refine ⟨l1, l2, ?_⟩
  rw [← List.countP_eq_length_filter]
  exact (F.good.cut s g hg).few y

/-- **The parent lends rightly**, for every period that has begun. -/
theorem lab_lends (h : Body Ψ N K Z Z' W r) (hr : r.Right (Ψ.of N Z Z') W N.S κ₀) (h' : r.Upto k' D') {π : ℕ} (hπ : π ∈ r.starts k') {x : Desk₀} (hx : x.kit = r.kit W k') (hq : x.q = r.Q k') : (labOf Ψ Z Z' W r B κ₀ K P k D g).Lends x π := by
  obtain ⟨i, -, c, e, ch⟩ := mem_starts.1 hπ
  exact ⟨by rw [hq]; exact hr.lent k' π hπ, hr.fam _ (List.mem_of_getElem? e) ch, by rw [hx]; exact (h.frame.slopes k' D' h').2.2.2⟩

theorem fam_ok (hr : r.Right (Ψ.of N Z Z') W N.S κ₀) {π : ℕ} (hπ : π ∈ r.starts k') : r.φ.Ok r.I W.n N.S π := by
  obtain ⟨i, -, c, e, ch⟩ := mem_starts.1 hπ
  exact hr.fam _ (List.mem_of_getElem? e) ch

/-- **At an event the state has the changes of the legs.** -/
theorem lab_turns (h : Body Ψ N K Z Z' W r) (hr : r.Right (Ψ.of N Z Z') W N.S κ₀) (hW : W.Ok B) (hk : k' ≤ k) (hD : D' ≤ D) (h' : r.Upto k' D') (h₀ : r.Upto k D) (hg : g ∈ (Ψ.m N Z Z' W r).G.V (r.I.loc W D')) {x : Desk₀} (hx : x.kit = r.kit W k') {C : Term} (hC : C ∈ g.terms)
    (hh : (labOf Ψ Z Z' W r B κ₀ K P k D g).hi C = true) (hs : ∃ s, s + 1 = D' ∧ 1 ≤ r.I.seen W C.dom s) :
    Turns x.kit C ((labOf Ψ Z Z' W r B κ₀ K P k D g).tale C) ((labOf Ψ Z Z' W r B κ₀ K P k D g).ev C) K D' := by
  have F := h.frame
  have G := F.good
  have h0 := h'.le.2.1
  obtain ⟨-, -, y2, -⟩ := F.slopes k' D' h'
  obtain ⟨-, -, x1, -⟩ := F.slopes k D h₀
  have Al := alike_of F hk h' h₀ le_rfl hg hC
  have hh : (r.kit W k).high C = true := hh
  have H := h.term h' le_rfl hg hC
  have H' := h.term h₀ (Ind.Place.loc_mono h0 hD) hg hC
  rw [← Al.high, hh, if_pos rfl] at H
  rw [hh, if_pos rfl] at H'
  rw [hx]
  exact high_turns hW hr.place H H' Al hg ((le_useOf G h0 hD hg).trans useOf_le) (x1.trans y2.symm) hs

theorem lab_row (h : Body Ψ N K Z Z' W r) (h' : r.Upto k' D') (hg : g ∈ (Ψ.m N Z Z' W r).G.V s) : ∃ o, g.terms.map Term.name = List.range' o g.terms.length := (h.frame.kinds k' D' h').row s g hg

theorem lab_low (h : Body Ψ N K Z Z' W r) (hg : g ∈ (Ψ.m N Z Z' W r).G.V s) {C : Term} (hC : C ∈ g.terms) : C.dom.r₂ ≤ C.dom.c₂ := (in_group h.frame.good hg hC).1.2.2

/-- **The events in a span at the date of an event.** -/
theorem lab_sees (hr : r.Right (Ψ.of N Z Z') W N.S κ₀) {m v : ℕ} {e : Ev} (hm : r.cs[m]? = some (v + 1, .event e)) (b : Box) : (b.Sees e.c.2 → 1 ≤ r.I.seen W b v) ∧ (¬ b.Sees e.c.2 → r.I.seen W b v = 0) := by
  obtain ⟨v', e1, -, -, h⟩ := event_file hr hm
  obtain rfl : v' = v := by omega
  rw [seen_event h]
  exact ⟨fun c => by rw [if_pos c], fun c => if_neg c⟩

end RangeLIS.Curve.Quest
