import RangeLIS.Curve.UFCalls
import RangeLIS.Curve.UFPower

/-!
# `NameCalls` for the composition

**Paper:** `lem:regions`.

`name_calls`: from the prices of the three loops (`CallCosts`, cm), the invariant of the state (`Lived`, ch) and `Frame`.  `name_dues_of`: `NameDues` for the numbers of a step.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {Z : Spec A} {Z' : Spec A'} {S κ₀ K w : ℕ}

/-- The number of an event command among the first `k`. -/
theorem event_mem {k m : ℕ} (h : m ∈ (Finset.range k).filter fun m => ∃ c ∈ r.cs[m]?, c.2.change = false) : m < k ∧ ∃ d e, r.cs[m]? = some (d, .event e) := by
  obtain ⟨h1, ⟨d, c⟩, h2, h3⟩ := Finset.mem_filter.1 h
  refine ⟨Finset.mem_range.1 h1, d, ?_⟩
  cases c with
  | event e => exact ⟨e, h2⟩
  | expose _ => cases h3
  | open_ _ _ => cases h3

theorem kit_eq (m : ℕ) (n D : ℕ) : startP W r.I (deskAt W r m).kit n D = startP W r.I (Script.kit (Φ := compose T B) (N := N) (A := A) (A' := A') r W (m + 1)) n D := rfl

open Classical in
/-- **The price of each call**: R2, R5, B5, O4, from the prices of the three loops. -/
theorem name_calls (hr : r.Right ((sense T B).of N Z Z') W S κ₀) (hG : (meaning W r).G.Good w) (hl : Lived W r) (hc : CallCosts W r K) : NameCalls (Φ := compose T B) W (sense T B) N (2 * K + 8) Z Z' r := by
  have up : ∀ x, K * x ≤ (2 * K + 8) * x := fun x => Nat.mul_le_mul_right _ (by omega)
  have bill : ∀ k g, (billOf W r).names k g = ∑ m ∈ (Finset.range k).filter (fun m => ∃ c ∈ r.cs[m]?, c.2.change = false), nameCost W r m g := fun k g => by
    unfold billOf; congr
  refine ⟨fun k g h => ?_, fun k D hk g hg => ?_, fun k D L hL g hg => ?_, fun k D C V hC g => ?_⟩
  · refine (bill k g).trans (Finset.sum_eq_zero fun m hm => ?_)
    obtain ⟨hmk, d, e, hm⟩ := event_mem hm
    refine event_none hr hm ?_ g
    have : (r.starts (m + 1)).Sublist (r.starts k) := (((List.take_sublist_take_left (by omega)).filter _).map _)
    exact List.sublist_nil.1 ((show Script.starts (A := composeMake T B N A A') r k = [] from h) ▸ this)
  · set f : ℕ → ℕ := fun m => if ∃ c ∈ r.cs[m]?, c.2.change = false then nameCost W r m g else 0 with hf
    have sum : (billOf W r).names k g = ∑ m ∈ Finset.range k, f m := (bill k g).trans (Finset.sum_filter ..)
    -- a move
    have mv : ∀ m < k, (∀ d e, r.cs[m]? = some (d, .event e) → r.I.date W g.birth ≠ d) → f m = 0 ∨ ∃ v e, r.cs[m]? = some (v + 1, .event e) ∧ g.dom.Sees e.c.2 ∧ g ∈ (meaning W r).G.V (r.I.loc W (v + 1)) ∧ r.I.date W g.birth ≤ v ∧
        f m ≤ (2 * K + 8) * (1 + g.terms.length + ((g.terms.filter fun C => decide (C.dom.Sees e.c.2)).map (moveP W r.I (depthAt W r (m + 1)) (Script.kit (Φ := compose T B) (N := N) (A := A) (A' := A') r W (m + 1)) r.φ.count (r.I.date W g.birth) v)).sum) := fun m hm no => by
      by_cases c : ∃ c ∈ r.cs[m]?, c.2.change = false
      · obtain ⟨-, d, e, hd⟩ := event_mem (r := r) (k := k) (m := m) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, c⟩)
        have ef : f m = nameCost W r m g := if_pos c
        rcases (event_call hr hG hl hc hk hg hm hd).2 (no d e hd) with z | ⟨v, rfl, a1, a2, a3, a4⟩
        · exact .inl (ef.trans z)
        · exact .inr ⟨v, e, hd, a1, a2, a3, by rw [ef]; exact a4.trans (up _)⟩
      · exact .inl (if_neg c)
    by_cases b : ∃ m < k, ∃ e, r.cs[m]? = some (r.I.date W g.birth, .event e)
    · obtain ⟨m₀, h0, e₀, hm₀⟩ := b
      have uniq : ∀ m, m ≠ m₀ → ∀ d e, r.cs[m]? = some (d, .event e) → r.I.date W g.birth ≠ d := fun m hne d e hd => by
        rcases Nat.lt_or_gt_of_ne hne with q | q
        · exact (event_dates hr hd hm₀ q).ne'
        · exact (event_dates hr hm₀ hd q).ne
      refine ⟨f m₀, fun m => if m = m₀ then 0 else f m, ?_, .inr ⟨m₀ + 1, h0, ?_, ?_⟩, fun m hm => ?_⟩
      · refine le_of_eq (sum.trans ?_)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 h0)]
        congr 1
        rw [← Finset.sum_erase (s := Finset.range k) (a := m₀) (f := fun m => if m = m₀ then 0 else f m) (if_pos rfl)]
        exact Finset.sum_congr rfl fun m hm => (if_neg (Finset.ne_of_mem_erase hm)).symm
      · have pos : ∃ v, r.I.date W g.birth = v + 1 := by
          have dt : (r.I.date W g.birth, e₀) ∈ r.I.dated W r.I.D₀ r.now := by
            rw [← hr.events]; exact List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hm₀, rfl⟩
          unfold Place.dated at dt
          obtain ⟨D', d1, d2⟩ := List.mem_flatMap.1 dt
          obtain ⟨_, _, d4⟩ := List.mem_map.1 d2
          rw [List.mem_range'_1] at d1
          have : D' = r.I.date W g.birth := (Prod.mk.inj d4).1
          exact ⟨r.I.date W g.birth - 1, by omega⟩
        obtain ⟨v, hv⟩ := pos
        rw [hv] at hm₀ ⊢
        exact (event_at hr hk h0 hm₀).1
      · have ef : f m₀ = nameCost W r m₀ g := if_pos ⟨_, hm₀, rfl⟩
        rw [ef]
        exact ((event_call hr hG hl hc hk hg h0 hm₀).1 rfl).trans (up _)
      · by_cases q : m = m₀
        · exact .inl (if_pos q)
        · simp only [if_neg q]; exact mv m hm (uniq m q)
    · refine ⟨0, f, by rw [zero_add]; exact sum.le, .inl rfl, fun m hm => mv m hm fun d e hd hb => b ⟨m, hm, e, by rw [hb]; exact hd⟩⟩
  · replace hL : (r.cs[k]? : Option (ℕ × Cmd (composeMake T B N A A').Cap)) = some (D, .expose L) := hL
    have hb : (billOf W r).fed k g = if r.starts k ≠ [] ∧ cutting L g = [] then 0 else nameCost W r k g + 8 := by
      unfold billOf; simp only [hL]
    refine (show _ = _ from hb).trans_le ?_
    show _ ≤ _ + if Script.starts (A := composeMake T B N A A') r k = [] then _ else _
    by_cases c0 : Script.starts (A := composeMake T B N A A') r k = []
    · have z : nameCost W r k g = (T.name.start (deskAt W r k) r.φ.real D g D).cost := by
        unfold nameCost; simp only [hL]; rw [if_pos c0, (hr.exposed k D L hL).1]
      have st := hc.start k D _ hL D (by rw [starts_succ r hL, c0]; rfl) g hg (.inr ⟨⟨L, rfl⟩, c0, rfl⟩)
      rw [if_neg (fun h => h.1 c0), if_pos c0, z]
      refine le_trans ?_ (Nat.le_add_left _ _)
      refine (Nat.add_le_add_right st 8).trans ?_
      generalize hx : (g.terms.map (startP W r.I (deskAt W r k).kit r.φ.count D)).sum = x
      have hx' : (g.terms.map (startP W r.I (Script.kit (Φ := compose T B) (N := N) (A := A) (A' := A') r W (k + 1)) r.φ.count D)).sum = x := hx
      rw [hx']
      nlinarith [Nat.zero_le (K * (g.terms.length + x)), Nat.zero_le (K * x), Nat.zero_le (K * g.terms.length)]
    · rw [if_neg c0, add_zero]
      by_cases c1 : cutting L g = []
      · rw [if_pos ⟨c0, c1⟩]; exact Nat.zero_le _
      rw [if_neg fun h => c1 h.2]
      have l1 : (cutting L g).length ≤ touch L g.dom := (length_le_units _).trans (cutting_eq L g).le
      have l2 : 1 ≤ (cutting L g).length := List.length_pos_iff.2 c1
      have l3 : (g.terms.map fun C => touch (cutting L g) C.dom).sum ≤ (g.terms.map fun C => touch L C.dom).sum := List.sum_le_sum fun C _ => touch_cutting L g C.dom
      have z : nameCost W r k g ≤ K * (1 + (cutting L g).length + (g.terms.map fun C => touch (cutting L g) C.dom).sum) := by
        have e : nameCost W r k g = (((r.play W.seed k).searches g.name).map fun n => (T.name.set (deskAt W r k) g D (cutting L g) n).cost).getD 0 := by
          unfold nameCost; simp only [hL]; rw [if_neg c0, if_neg c1]
        rcases hn : (r.play W.seed k).searches g.name with _ | n
        · rw [e, hn]; exact Nat.zero_le _
        · rw [e, hn]; exact hc.set k D L hL c0 g hg n hn c1
      generalize (g.terms.map fun C => touch (cutting L g) C.dom).sum = a at l3 z
      generalize (g.terms.map fun C => touch L C.dom).sum = b at l3 ⊢
      generalize touch L g.dom = t at l1 ⊢
      have z' : nameCost W r k g ≤ K * (2 * t + b) := z.trans (Nat.mul_le_mul_left _ (by omega))
      nlinarith [Nat.zero_le (K * b), Nat.zero_le b]
  · replace hC : (r.cs[k]? : Option (ℕ × Cmd (composeMake T B N A A').Cap)) = some (D, .open_ C V) := hC
    have : (billOf W r).fed k g = 0 := by unfold billOf; simp only [hC]
    exact (show _ = _ from this).trans_le (Nat.zero_le _)

/-! ### The numbers of a step -/

/-- **`NameDues` for the composition**: if the calls cost at most `f n K`, and `f` is below one power, then one `b` is enough for all steps. -/
theorem name_dues_of {f : ℕ → ℕ → ℕ} (hf : Mild f) : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (composeMake T B st.N A A')),
    Big B b p st κ₀ K K' → Setting B p st κ₀ ((sense T B).of st.N Z Z') W r → Body (sense T B) st.N K Z Z' W r → Lived W r → CallCosts W r (f p.n K) → NameDues (sense T B) st.N K' Z Z' W r := by
  obtain ⟨a, ha⟩ := ((Mild.const 2).mul hf).add (Mild.const 8)
  refine ⟨a + 5, fun b hb p st κ₀ K K' A A' Z Z' W r hB hs h hl hc => ?_⟩
  have hK : 1 ≤ K := (Nat.one_le_pow _ _ (two_bits p.n)).trans (hB.read.1.trans hB.read.2)
  exact name_dues_big hB hs h (ha p.n K hK) hb (name_calls hs.right h.frame.good hl hc)

end RangeLIS.Curve.Ind.Comp
