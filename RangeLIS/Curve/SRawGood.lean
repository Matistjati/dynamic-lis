import RangeLIS.Curve.SRaw
import RangeLIS.Curve.SPatchGood

/-!
# S4: the tests of one raw factor, the main theorems

**Paper:** `lem:flags`, `lem:term-tests`.

**`rawT_spec`**: `b` places and `T` listed terms cost `b + 1 + T`, the bisections `T log b`, and the allowance of every **listed** term a constant number of times for each layer.  At most the number of `raw_count` fails.  Terms that are not listed do not occur in the price.
**`rawT_good`**: the same as a service of the product screen (`Walker.Good.test`), for lists of any length.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps

/-- The price for each place and each listed term, on at most `q` layers. -/
def rawκ (q κ : ℕ) : ℕ := (q + 1) * (4 * κ + 4 * q + 160)

theorem markT_spec : ∀ (F : List ℕ) (O : Array Bool), (markT F O).val.size = O.size ∧ (∀ i, i < O.size → (markT F O).val.getD i true = if i ∈ F then false else O.getD i true) ∧ (markT F O).cost = F.length + 1
  | [], O => by simp [markT]
  | k :: F, O => by
    obtain ⟨a, b, c⟩ := markT_spec F (O.setIfInBounds k false)
    simp only [markT, val_bind, val_writeA, cost_bind, cost_writeA, List.length_cons]
    rw [Array.size_setIfInBounds] at a b
    refine ⟨a, fun i hi => ?_, by omega⟩
    rw [b i hi]
    by_cases h : i ∈ F
    · rw [if_pos h, if_pos (List.mem_cons_of_mem _ h)]
    · rw [if_neg h]
      by_cases e : i = k
      · subst e; rw [getD_set _ _ _ _ _ hi, if_pos rfl, if_pos List.mem_cons_self]
      · have : i ∉ k :: F := by simp [e, h]
        rw [if_neg this]
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, if_neg (Ne.symm e)]

theorem listT_spec (O : Array Bool) : ∀ m i : ℕ, (listT O i m).val = (List.range' i m).map (fun k => O.getD k true) ∧ (listT O i m).cost = m + 1
  | 0, i => by simp [listT]
  | m + 1, i => by
    obtain ⟨a, b⟩ := listT_spec O m (i + 1)
    simp only [listT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a, b, List.range'_succ, List.map_cons]
    exact ⟨trivial, by omega⟩

variable {ι : Type} [DecidableEq ι] {R : RawS ι} {lay : ι → Layer} {κ q : ℕ} {φ P : UsualS → ℕ} {ψ e P' : HighS ι → ℕ}

/-- The bits, from the numbers of the places that fail. -/
theorem rawT_val (R : RawS ι) (L : List (Case (Notes ι))) : (rawT R L).val = (List.range' 0 L.length).map (fun i => if i ∈ (failsT R L.toArray).val then false else true) ∧ (rawT R L).cost = (failsT R L.toArray).cost + (failsT R L.toArray).val.length + 4 * L.length + 5 := by
  simp only [rawT, val_bind, val_toArrayL, val_mapL, cost_bind, cost_toArrayL, cost_mapL, List.length_map, List.size_toArray]
  generalize failsT R L.toArray = F
  obtain ⟨-, b, c⟩ := markT_spec F.val (L.map fun _ => true).toArray
  obtain ⟨d, h⟩ := listT_spec (markT F.val (L.map fun _ => true).toArray).val L.length 0
  rw [d, h, c]
  refine ⟨List.map_congr_left fun i hi => ?_, by omega⟩
  have hi' : i < L.length := by have := List.mem_range'_1.1 hi; omega
  rw [b i (by simpa using hi')]
  have : (L.map fun _ => true).toArray.getD i true = true := by
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]
  rw [this]

/-- **The tests of one raw factor**, with the rectangles of the high cells. -/
theorem rawT_at {f : ℕ → Factor} {k : ℕ} (h : R.Good (f k) lay κ q φ P ψ e P') {L : List (Case (Notes ι))} (ok : ∀ x ∈ L, x.Ok f (fun _ => NoteOk R (f k) lay q) k) (ord : L.Pairwise Case.Before) :
    List.Forall₂ (fun x t => t = true → TestAt R.Lists (f k) x.box) L (rawT R L).val ∧ (rawT R L).val.countP (fun t => !t) ≤ R.fails φ ψ e ∧
      (rawT R L).cost ≤ rawκ q κ * (L.length + 1 + R.terms) + 60 * R.terms * (Nat.log 2 (L.length + 1) + 1) + 20 * (q + 1) * R.allow P P' := by
  have snd : ∀ x ∈ L, Sound R (f k) lay q x := fun x hx => ⟨(ok x hx).ends, fun d e => by
    cases e
    · exact (ok x hx).low d
    · exact (ok x hx).high d⟩
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := failsT_spec h snd ord
  obtain ⟨v, c⟩ := rawT_val R L
  rw [v, c]
  generalize failsT R L.toArray = F at a1 a2 a3 a4 ⊢
  refine ⟨List.forall₂_iff_get.2 ⟨by simp, fun i hi hi' ht => ?_⟩, ?_, ?_⟩
  · rw [List.get_eq_getElem, List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul] at ht
    refine a4 i hi fun g => ?_
    rw [if_pos g] at ht
    exact absurd ht Bool.false_ne_true
  · refine le_trans ?_ a1
    have e0 : ((fun t : Bool => !t) ∘ fun i => if i ∈ F.val then false else true) = fun i => decide (i ∈ F.val) := funext fun i => by
      by_cases g : i ∈ F.val <;> simp [g]
    rw [List.countP_map, e0, ← List.range_eq_range']
    refine (Nat.count_eq_card_filter_range (fun i => i ∈ F.val) L.length).trans_le ((Finset.card_le_card (t := F.val.toFinset) fun i hi => ?_).trans (List.toFinset_card_le _))
    exact List.mem_toFinset.2 (Finset.mem_filter.1 hi).2
  · generalize Nat.log 2 (L.length + 1) = g at a3 ⊢
    generalize L.length = n at a2 a3 ⊢
    generalize R.terms = T at a2 a3 ⊢
    generalize R.allow P P' = p at a3 ⊢
    have e1 : rawκ q κ * (n + 1 + T) = (2 * κ + 62 + q * (4 * q + 4 * κ + 24)) * n + (10 + 4 * q) * n + 4 * n + (2 * κ + 119 + q * (4 * κ + 14)) * T + 8 * T + (4 * κ + 4 * q + 160 + q * (4 * κ + 4 * q + 160)) +
        ((2 * κ + 84 + 136 * q) * n + (2 * κ + 33 + q * (4 * q + 150)) * T) := by unfold rawκ; ring
    have e2 : 60 * T * (g + 1) = 24 * T * (g + 2) + (36 * (T * g) + 12 * T) := by ring
    have e3 : 20 * (q + 1) * p = (16 + 4 * q) * p + (4 + 16 * q) * p := by ring
    omega

/-- **The tests of one raw factor.** -/
theorem rawT_spec {f : ℕ → Factor} {k : ℕ} (h : R.Good (f k) lay κ q φ P ψ e P') {L : List (Case (Notes ι))} (ok : ∀ x ∈ L, x.Ok f (fun _ => NoteOk R (f k) lay q) k) (ord : L.Pairwise Case.Before) :
    List.Forall₂ (fun x t => t = true → Test (f k) x.box) L (rawT R L).val ∧ (rawT R L).val.countP (fun t => !t) ≤ R.fails φ ψ e ∧
      (rawT R L).cost ≤ rawκ q κ * (L.length + 1 + R.terms) + 60 * R.terms * (Nat.log 2 (L.length + 1) + 1) + 20 * (q + 1) * R.allow P P' :=
  have g := rawT_at h ok ord
  ⟨g.1.imp fun _ _ h t => (h t).test, g.2⟩

/-- **As a service of the product screen**, for lists of any length: with at most `2 ^ g` listed terms. -/
theorem rawT_good {f : ℕ → Factor} {k g : ℕ} (h : R.Good (f k) lay κ q φ P ψ e P') (hg : R.terms ≤ 2 ^ g) :
    TestGood f (fun _ => NoteOk R (f k) lay q) k (rawT R) (R.fails φ ψ e) (rawκ q κ + 60) (R.terms * (rawκ q κ + 60 * (g + 2)) + 20 * (q + 1) * R.allow P P') := fun L ok ord => by
  obtain ⟨a, b, c⟩ := rawT_spec h ok ord
  refine ⟨a, b, c.trans ?_⟩
  have m := mul_log_le hg (Nat.succ_ne_zero L.length)
  rw [Nat.succ_eq_add_one] at m
  generalize Nat.log 2 (L.length + 1) = x at m ⊢
  generalize R.terms = T at m ⊢
  generalize rawκ q κ = K
  have e1 : (K + 60) * (L.length + 1) + (T * (K + 60 * (g + 2)) + 20 * (q + 1) * R.allow P P') = K * (L.length + 1 + T) + 60 * (T * g + (L.length + 1)) + 120 * T + 20 * (q + 1) * R.allow P P' := by ring
  have e2 : 60 * T * (x + 1) = 60 * (T * x) + 60 * T := by ring
  rw [e1, e2]
  omega

end RangeLIS.Curve
