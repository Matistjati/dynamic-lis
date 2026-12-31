import RangeLIS.Short.PlanRootLife
import RangeLIS.Short.PlanCaps

/-!
# Short proof, composition 8: lem:structure-time

**Paper:** `lem:structure-time`: "for every `k` the first `k` events of an epoch, with all saves, cost `≤ K k S` time"; `lem:units` (d): "the outermost group in `≤ K n` time".

| words of the text | here |
|---|---|
| the program after `i` events is the group, and the queries, after `pos i` commands | `run_eq` |
| "all sweeps of one save cost `≤ K g² S R = K S D`, and they are paid by the `D` events of the period that has just ended" | `runB_le`: `N S + ⌊N/D⌋ g² S (2n+S²)/S² ≤ 5 N S` |
| the lemma | **`root_ok`**: from the claims of a group (`GroupClaims`) and lem:query (`QueryOk`) |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place Seed rootPlace)
open RangeLIS.Curve.Above (aboveR aboveQ)
open RangeLIS.Curve.Text (L one_le_pow pow_mono six_le)
open Steps

theorem aboveR_eq {n S : ℕ} (hS : 1 ≤ S) : aboveR n S = (n + S ^ 2 - 1) / S ^ 2 := by
  have h0 : 0 < S ^ 2 := by positivity
  have h1 : (0 : ℝ) < (S : ℝ) ^ 2 := by exact_mod_cast h0
  refine eq_of_forall_ge_iff fun c => ?_
  rw [show aboveR n S = ⌈(n : ℝ) / (S : ℝ) ^ 2⌉₊ from rfl, Nat.ceil_le, div_le_iff₀ h1, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h0, Nat.succ_mul]
  constructor
  · intro h; have : n ≤ c * S ^ 2 := by exact_mod_cast h
    omega
  · intro h; have : n ≤ c * S ^ 2 := by omega
    exact_mod_cast this

theorem mod_step {D i : ℕ} : i % D + 1 = D ↔ (i + 1) % D = 0 := by
  rcases Nat.eq_zero_or_pos D with rfl | h
  · simp
  have h1 := Nat.mod_lt i h
  have h2 := Nat.div_add_mod i D
  constructor
  · intro e
    have : i + 1 = D * (i / D + 1) := by rw [Nat.mul_succ]; omega
    rw [this]; exact Nat.mul_mod_right _ _
  · intro e
    by_contra h3
    have : i + 1 = D * (i / D) + (i % D + 1) := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at e
    omega

variable {A : GMaker} {Q : Asker A} {W : Truth} {N : Nums}

/-- One command: the state after it, and its price. -/
theorem both_at (r : Life) {k d : ℕ} {c : Cmd} (h : r.cs[k]? = some (d, c)) :
    (bothT A Q (r.gplay A k, r.qplay Q k) d c).val = (r.gplay A (k + 1), r.qplay Q (k + 1)) ∧ (bothT A Q (r.gplay A k, r.qplay Q k) d c).cost ≤ r.gprice A k + r.qprice Q k := by
  have e1 : r.gplay A (k + 1) = (A.act (r.gplay A k) d c).val.1 := by rw [Life.gplay, h]
  have e2 : r.qplay Q (k + 1) = (Q.act (r.qplay Q k) (r.gplay A k) (r.gplay A (k + 1)) d c).val := by rw [Life.qplay, h]
  have e3 : r.gprice A k = (A.act (r.gplay A k) d c).cost + ((A.act (r.gplay A k) d c).val.2.map (Life.weight (A.view (r.gplay A (k + 1))))).sum := by rw [Life.gprice, h]
  have e4 : r.qprice Q k = (Q.act (r.qplay Q k) (r.gplay A k) (r.gplay A (k + 1)) d c).cost := by rw [Life.qprice, h]
  refine ⟨?_, ?_⟩
  · rw [e2, e1]; rfl
  · rw [e3, e4, e1]
    show (A.act (r.gplay A k) d c).cost + ((Q.act (r.qplay Q k) (r.gplay A k) (A.act (r.gplay A k) d c).val.1 d c).cost + 0) ≤ _
    omega

theorem event_save {s : A.State × Q.State} {D c d : ℕ} (v : Ev) (h : c + 1 = D) :
    ((rootOf A Q N).event (s, D, c) d v).val = ((bothT A Q (bothT A Q (bothT A Q s d (.event v)).val d .finish).val d .renew).val, D, 0) ∧
    ((rootOf A Q N).event (s, D, c) d v).cost = 1 + ((bothT A Q s d (.event v)).cost + ((bothT A Q (bothT A Q s d (.event v)).val d .finish).cost + ((bothT A Q (bothT A Q (bothT A Q s d (.event v)).val d .finish).val d .renew).cost + 0))) := by
  constructor <;> (simp only [rootOf, val_bind, cost_bind]; rw [ite_eq_left h]; rfl)

theorem event_plain {s : A.State × Q.State} {D c d : ℕ} (v : Ev) (h : ¬ c + 1 = D) :
    ((rootOf A Q N).event (s, D, c) d v).val = ((bothT A Q s d (.event v)).val, D, c + 1) ∧ ((rootOf A Q N).event (s, D, c) d v).cost = 1 + ((bothT A Q s d (.event v)).cost + 0) := by
  constructor <;> (simp only [rootOf, val_bind, cost_bind]; rw [ite_eq_right h]; rfl)

/-- **The outermost program follows the life of the group.** -/
theorem run_eq {E k m : ℕ} (h : k * E + m ≤ W.es.length) (D : ℕ) (hD : D = periodOf N.g N.S W.n) : let r := rootLife N W D (k * E) m
    ∀ i ≤ m, (rootOf A Q N).run W E k i = ((r.gplay A (rootCmds W.es D (k * E) i).length, r.qplay Q (rootCmds W.es D (k * E) i).length), D, i % D) ∧
      ∑ j ∈ Finset.range i, (rootOf A Q N).price W E k j ≤ ∑ j ∈ Finset.range (rootCmds W.es D (k * E) i).length, (r.gprice A j + r.qprice Q j) + i := by
  intro r i
  induction i with
  | zero => exact fun _ => ⟨by subst hD; rw [Nat.zero_mod]; rfl, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨a, b⟩ := ih (by omega)
    have h1 : k * E + i < W.es.length := by omega
    obtain ⟨p, hp⟩ : ∃ p, p = (rootCmds W.es D (k * E) i).length := ⟨_, rfl⟩
    have cmd := rootCmds_at (D := D) (Nat.lt_of_succ_le hi) h1
    rw [← hp] at a b cmd
    have e1 : (rootOf A Q N).run W E k (i + 1) = ((rootOf A Q N).event ((rootOf A Q N).run W E k i) (k * E + i + 1) W.es[k * E + i]).val := by
      rw [Outer.run, List.getElem?_eq_getElem h1]
    have e2 : (rootOf A Q N).price W E k i = ((rootOf A Q N).event ((rootOf A Q N).run W E k i) (k * E + i + 1) W.es[k * E + i]).cost := by
      rw [Outer.price, List.getElem?_eq_getElem h1]
    rw [Finset.sum_range_succ, e1, e2, a, rootCmds_succ h1, List.length_append, ← hp]
    unfold rootStep at cmd ⊢
    obtain ⟨u1, w1⟩ := both_at (A := A) (Q := Q) r (cmd 0 (Nat.succ_pos _))
    simp only [Nat.add_zero] at u1 w1
    by_cases hd : (i + 1) % D = 0
    · simp only [ite_eq_left hd] at cmd ⊢
      obtain ⟨u2, w2⟩ := both_at (A := A) (Q := Q) r (cmd 1 (by simp))
      obtain ⟨u3, w3⟩ := both_at (A := A) (Q := Q) r (cmd 2 (by simp))
      rw [show p + 1 + 1 = p + 2 from rfl] at u2
      have go : i % D + 1 = D := mod_step.2 hd
      obtain ⟨x1, x2⟩ := event_save (A := A) (Q := Q) (N := N) (s := (r.gplay A p, r.qplay Q p)) (d := k * E + i + 1) W.es[k * E + i] go
      rw [u1, u2, u3] at x1
      rw [u1, u2] at x2
      refine ⟨by rw [x1, hd]; rfl, ?_⟩
      rw [x2]
      show _ ≤ ∑ j ∈ Finset.range (p + 3), _ + _
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      omega
    · simp only [ite_eq_right hd] at cmd ⊢
      have go : ¬ i % D + 1 = D := fun h => hd (mod_step.1 h)
      have e3 : (i + 1) % D = i % D + 1 := by
        rcases Nat.eq_zero_or_pos D with rfl | h
        · simp
        have h3 := Nat.mod_lt i h
        conv_lhs => rw [← Nat.div_add_mod i D, Nat.add_assoc, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨x1, x2⟩ := event_plain (A := A) (Q := Q) (N := N) (s := (r.gplay A p, r.qplay Q p)) (d := k * E + i + 1) W.es[k * E + i] go
      rw [u1] at x1
      refine ⟨by rw [x1, e3]; rfl, ?_⟩
      rw [x2]
      show _ ≤ ∑ j ∈ Finset.range (p + 1), _ + _
      rw [Finset.sum_range_succ]
      omega

/-- "All sweeps of one save cost `≤ K g² S R`, and they are paid by the `D` events." -/
theorem runB_le {n S g m z : ℕ} (hS : 1 ≤ S) (h : S ^ 2 ≤ n) (hz : z ≤ n) (hm : m ≤ S * aboveR n S) : m * S + m / periodOf g S n * (g ^ 2 * S * ((z + m) / S ^ 2)) ≤ 5 * (m * S) := by
  have h0 : 0 < S ^ 2 := by positivity
  obtain ⟨R, hR⟩ : ∃ R, R = (n + S ^ 2 - 1) / S ^ 2 := ⟨_, rfl⟩
  rw [aboveR_eq hS, ← hR] at hm
  have r1 : n ≤ R * S ^ 2 := by
    have := Nat.lt_div_mul_add (a := n + S ^ 2 - 1) h0
    rw [← hR] at this; omega
  have r0 : 1 ≤ R := by rw [hR]; exact (Nat.one_le_div_iff h0).2 (by omega)
  have y : (z + m) / S ^ 2 ≤ 2 * R := by
    refine Nat.div_le_of_le_mul ?_
    have : S * R ≤ S ^ 2 * R := Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hS)
    calc z + m ≤ R * S ^ 2 + S ^ 2 * R := Nat.add_le_add (hz.trans r1) (hm.trans this)
      _ = _ := by ring
  have : m / periodOf g S n * (g ^ 2 * S * ((z + m) / S ^ 2)) ≤ 2 * (m * S) := by
    calc _ ≤ m / periodOf g S n * (g ^ 2 * S * (2 * R)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ y)
      _ = m / periodOf g S n * periodOf g S n * (2 * S) := by unfold periodOf; rw [← hR]; ring
      _ ≤ m * (2 * S) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  omega

theorem two_le_L (n : ℕ) : 6 ≤ L n := six_le n

/-- **lem:structure-time and lem:units (d), from the claims of the group and lem:query.** -/
theorem root_ok {Q : (A : GMaker) → Asker A} (H : QueryOk Q) : RootOk fun A N => rootOf A (Q A) N := by
  intro b a
  obtain ⟨κ, h⟩ := H b a
  refine ⟨κ + 4, fun n T K K' hn hK hK' A G S g z => ?_⟩
  have S1 : 1 ≤ S := le_trans (Nat.mul_pos (Curve.Sample.bins_pos n) (pow_pos (by have := z.g16; omega) 2)) z.bins
  obtain ⟨X, hX⟩ : ∃ X, X = K * K * L n ^ κ := ⟨_, rfl⟩
  have X1 : K ≤ X := by rw [hX, Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hK (one_le_pow _ _))
  have X2 : 16 * X ≤ K' := by
    refine le_trans ?_ hK'
    rw [pow_add, ← Nat.mul_assoc, ← hX, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ ((by norm_num : 16 ≤ 6 ^ 4).trans (Nat.pow_le_pow_left (two_le_L n) 4))
  have use := h n T K X hn hK (le_of_eq hX.symm) A G S g z
  have ok : ∀ (W : Truth), W.Ok b → W.n = n → ∀ e m, e + m ≤ W.es.length →
      (rootLife ⟨S, g, T⟩ W (periodOf g S n) e m).Ok W ⟨b, n, T⟩ ∧ ∀ D, Cap g S T ((rootPlace W e).pop W D).card := fun W hW en e m he =>
    ⟨⟨hW, en, ⟨rfl, z⟩, rootLife_right hW he⟩, fun D => cap_root z (by rw [← en]; exact root_pop' hW D)⟩
  have len : ∀ (W : Truth), W.Ok b → W.n = n → ∀ e, (ptsOf W (rootPlace W e) e).length ≤ n := fun W hW en e => by
    unfold ptsOf; rw [List.length_mergeSort, Finset.length_toList, ← en]; exact root_pop' hW e
  constructor
  · intro W hW en k hk
    obtain ⟨E, hE⟩ : ∃ E, E = S * aboveR n S := ⟨_, rfl⟩
    rw [Nat.succ_mul, ← hE] at hk
    rw [← hE]
    obtain ⟨o, c⟩ := ok W hW en (k * E) 0 (by omega)
    have h1 := (use W hW en (k * E) (by omega) 0 (Nat.zero_le _)).1
    have h2 := G.birth W _ o fun D _ _ => c D
    have h3 : K * (1 + (ptsOf W (rootPlace W (k * E)) (k * E)).length + g * 0) ≤ K * (2 * n) := Nat.mul_le_mul_left _ (by have := len W hW en (k * E); omega)
    have h4 : (A.birth (rootGiven ⟨S, g, T⟩ W.seed (rootPlace W (k * E)) (ptsOf W (rootPlace W (k * E)) (k * E)))).cost ≤ K * (2 * n) := (Nat.le_add_right _ _).trans (h2.trans h3)
    calc _ = 1 + ((A.birth (rootGiven ⟨S, g, T⟩ W.seed (rootPlace W (k * E)) (ptsOf W (rootPlace W (k * E)) (k * E)))).cost + (((Q A).birth _ _).cost + 0)) := rfl
      _ ≤ 1 + (K * (2 * n) + (X * n + 0)) := Nat.add_le_add_left (Nat.add_le_add h4 (Nat.add_le_add_right h1 0)) 1
      _ ≤ X * n + (X * (2 * n) + (X * n + 0)) := Nat.add_le_add (Nat.mul_pos (hK.trans X1) (by omega)) (Nat.add_le_add_right (Nat.mul_le_mul_right _ X1) _)
      _ = 4 * X * n := by ring
      _ ≤ K' * n := Nat.mul_le_mul_right _ (by omega)
  · intro W hW en k hk m hm
    obtain ⟨E, hE⟩ : ∃ E, E = S * aboveR n S := ⟨_, rfl⟩
    rw [Nat.succ_mul, ← hE] at hk
    rw [← hE] at hm ⊢
    obtain ⟨o, c⟩ := ok W hW en (k * E) m (by omega)
    obtain ⟨-, h1, -⟩ := use W hW en (k * E) (by omega) m (by omega)
    have h2 := G.run W _ o (fun D _ _ => c D) _ le_rfl
    have h3 := (run_eq (A := A) (Q := Q A) (N := ⟨S, g, T⟩) (W := W) (E := E) (k := k) (m := m) (by omega) (periodOf g S n) (by rw [en]) m le_rfl).2
    rw [Finset.sum_add_distrib] at h3
    have h4 : runB (rootLife ⟨S, g, T⟩ W (periodOf g S n) (k * E) m) (rootCmds W.es (periodOf g S n) (k * E) m).length (mass (rootLife ⟨S, g, T⟩ W (periodOf g S n) (k * E) m) (rootCmds W.es (periodOf g S n) (k * E) m).length) ≤ 5 * (m * S) := by
      have e1 : (rootLife ⟨S, g, T⟩ W (periodOf g S n) (k * E) m).events (rootCmds W.es (periodOf g S n) (k * E) m).length = m := by
        unfold Life.events; exact (congrArg _ (List.take_length)).trans (rootCmds_events (by omega))
      have e2 : (rootLife ⟨S, g, T⟩ W (periodOf g S n) (k * E) m).finishes (rootCmds W.es (periodOf g S n) (k * E) m).length = m / periodOf g S n := by
        unfold Life.finishes; exact (congrArg _ (List.take_length)).trans (rootCmds_finishes (by omega))
      unfold runB mass
      rw [e1, e2]
      have hm' : m ≤ S * aboveR n S := by rw [← hE]; exact hm
      exact runB_le S1 z.root (len W hW en (k * E)) hm'
    calc _ ≤ _ := h3
      _ ≤ K * (5 * (m * S)) + X * (m * S) + X * (m * S) := by
        refine Nat.add_le_add (Nat.add_le_add (h2.trans (Nat.mul_le_mul_left _ h4)) h1) ?_
        calc m ≤ m * S := Nat.le_mul_of_pos_right _ S1
          _ ≤ _ := Nat.le_mul_of_pos_left _ (hK.trans X1)
      _ ≤ X * (5 * (m * S)) + X * (m * S) + X * (m * S) := by gcongr
      _ = 7 * X * (m * S) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · intro W hW en k hk i hi x y h1 h2 h3
    obtain ⟨E, hE⟩ : ∃ E, E = S * aboveR n S := ⟨_, rfl⟩
    rw [Nat.succ_mul, ← hE] at hk
    rw [← hE] at hi ⊢
    obtain ⟨-, -, h4⟩ := use W hW en (k * E) (by omega) i (by omega)
    have h5 := (run_eq (A := A) (Q := Q A) (N := ⟨S, g, T⟩) (W := W) (E := E) (k := k) (m := i) (by omega) (periodOf g S n) (by rw [en]) i le_rfl).1
    obtain ⟨h6, h7⟩ := h4 x y h1 h2 h3
    rw [h5]
    exact ⟨h6, h7.trans (Nat.mul_le_mul_right _ (by omega))⟩

end RangeLIS.Short
