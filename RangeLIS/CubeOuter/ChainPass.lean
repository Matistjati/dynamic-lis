module

public import RangeLIS.CubeOuter.ChainInv

/-!
# The chain of blocks: one event in the whole structure

Proofs. `Mixed a a' k ts ss`: the boundaries and blocks with numbers below `k` are right for the new array `a'`, the others for the old one `a`.
`passS_ok` moves `k` to the end: while the profile at boundary `k` changes, one tail is moved and block `k` is told; as soon as it does not change,
all later profiles are the same for both arrays (`front_strip`). `eventS_ok`: after an event the state is right for the new array, and only the count
of events of one block grew, by one. The steps: one call of `event`, and at most one call of `external` for each later block.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O7

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open RangeLIS.SqrtAlg (getD_set_eq' getD_set_ne')

variable {β : Type} {M R : ℕ}

section
variable (inv : ℕ → ℤ → ℤ → BlockInv β M R) (T N B : ℕ) (ω : Tape (Shared.Scale M) R) (A : Finset Arr)

structure Mixed (a a' : Arr) (k : ℕ) (ts : Array (Ordnode ℤ)) (ss : Array (Option (Slot β))) : Prop where
  tsize : ts.size = N / M + 2
  ssize : ss.size = N / M + 1
  tails : ∀ j ≤ N / M + 1, TailOk (if j < k then a' else a) (bd N M j) (ts.getD j .nil)
  slots : ∀ j ≤ N / M, ∃ s, ss.getD j none = some s ∧ SlotOk inv T N B ω A (if j < k then a' else a) j s

/-- The state is right for the array. -/
structure Good (a : Arr) (g : Chain β) : Prop where
  bound : g.B = B
  cells : g.cells = a.toArray
  all : Mixed inv T N B ω A a a 0 g.tails g.slots

end

/-- The number of events of block `j` since it was built. -/
def usedOf (ss : Array (Option (Slot β))) (j : ℕ) : ℕ := ((ss.getD j none).map Slot.used).getD 0

variable {O : Blocks β M R} {inv : ℕ → ℤ → ℤ → BlockInv β M R} {P₁ P₂ : Price} {T c N B : ℕ}
  {ω : Tape (Shared.Scale M) R} {A : Finset Arr} {a a' : Arr} {ts : Array (Ordnode ℤ)} {ss : Array (Option (Slot β))}

theorem usedOf_set {k : ℕ} (h : k < ss.size) (s : Slot β) (j : ℕ) :
    usedOf (ss.setIfInBounds k (some s)) j = if j = k then s.used else usedOf ss j := by
  unfold usedOf
  split_ifs with e
  · subst e; rw [getD_set_eq' _ h]; rfl
  · rw [getD_set_ne' _ (Ne.symm e)]

/-- Everything is new. -/
theorem Mixed.last {k : ℕ} (h : Mixed inv T N B ω A a a' k ts ss) (hk : N / M + 2 ≤ k) : Mixed inv T N B ω A a' a' 0 ts ss :=
  ⟨h.tsize, h.ssize, fun j hj => by simpa [show j < k by omega] using h.tails j hj,
    fun j hj => by simpa [show j < k by omega] using h.slots j hj⟩

/-- Write the new tails of boundary `k` and, if there is one, the new block `k`. -/
theorem Mixed.next {k : ℕ} (h : Mixed inv T N B ω A a a' k ts ss) (hk : k ≤ N / M + 1) {t : Ordnode ℤ} (ht : TailOk a' (bd N M k) t)
    {ss' : Array (Option (Slot β))} (hs : ss'.size = ss.size) (h1 : ∀ j ≠ k, ss'.getD j none = ss.getD j none)
    (h2 : k ≤ N / M → ∃ s, ss'.getD k none = some s ∧ SlotOk inv T N B ω A a' k s) :
    Mixed inv T N B ω A a a' (k + 1) (ts.setIfInBounds k t) ss' := by
  refine ⟨by rw [Array.size_setIfInBounds]; exact h.tsize, hs.trans h.ssize, fun j hj => ?_, fun j hj => ?_⟩
  · by_cases e : j = k
    · subst e
      rw [getD_set_eq' _ (by rw [h.tsize]; omega), ite_eq_left (Nat.lt_succ_self _)]; exact ht
    · rw [getD_set_ne' _ (Ne.symm e)]
      have := h.tails j hj
      simpa only [show j < k + 1 ↔ j < k by omega] using this
  · by_cases e : j = k
    · subst e
      rw [ite_eq_left (Nat.lt_succ_self _)]; exact h2 hj
    · rw [h1 j e]
      have := h.slots j hj
      simpa only [show j < k + 1 ↔ j < k by omega] using this

namespace Setting

variable (S : Setting O inv P₁ P₂ T c N B ω A)
include S

/-- If the profile at boundary `k` did not change, nothing changes after it. -/
theorem stop {k x : ℕ} (h : Mixed inv T N B ω A a a' k ts ss) (off : Off x a a') (hx : (x : ℤ) ≤ bd N M k)
    (e : front a (bd N M k) = front a' (bd N M k)) : Mixed inv T N B ω A a' a' 0 ts ss := by
  have strips : ∀ j, k ≤ j → ∀ z : Point, bd N M j < z.1 → z.1 ≤ bd N M (j + 1) → (z ∈ points a' ↔ z ∈ points a) := fun j hj z q _ =>
    off z (by have := bd_mono (N := N) (M := M) hj; omega)
  have all : ∀ j, k ≤ j → front a (bd N M j) = front a' (bd N M j) := by
    intro j hj
    induction hj with
    | refl => exact e
    | step hj ih => exact front_strip (width _).1 ih (strips _ hj)
  refine ⟨h.tsize, h.ssize, fun j hj => ?_, fun j hj => ?_⟩
  · have := h.tails j hj
    split_ifs at this with q
    · simpa using this
    · simpa using this.congr (all j (by omega))
  · obtain ⟨s, h1, h2⟩ := h.slots j hj
    refine ⟨s, h1, ?_⟩
    split_ifs at h2 with q
    · simpa using h2
    · simpa using S.slot_same h2 (all j (by omega)) (strips j (by omega))

/-- The steps for one later block. -/
def passE (P₁ : Price) (n R : ℕ) : ℕ := P₁.unit n (kap n) * (kap n + 1) * (R + 1) + 54 * lg n + 3

theorem passS_ok (ha : Known A N B a) (ha' : Known A N B a') {x : ℕ} (off : Off x a a') {add : Bool} :
    ∀ (fuel k : ℕ) (o : Option Jump) (ts : Array (Ordnode ℤ)) (ss : Array (Option (Slot β))), k + fuel = N / M + 2 → (x : ℤ) ≤ bd N M k →
      Mixed inv T N B ω A a a' k ts ss → (k ≤ N / M + 1 → Change add (front a (bd N M k)) (front a' (bd N M k)) o) →
      let r := passS O N B add fuel k o ts ss
      Mixed inv T N B ω A a' a' 0 r.val.1 r.val.2 ∧ (∀ j, usedOf r.val.2 j = usedOf ss j) ∧ r.cost ≤ fuel * passE P₁ (big N M B) R + 1
  | 0, k, o, ts, ss, hk, _, h, _ => ⟨h.last (by omega), fun _ => rfl, by simp [passS]⟩
  | fuel + 1, k, o, ts, ss, hk, hx, h, hc => by
    have hc := hc (by omega)
    rw [add_one_mul]
    cases o with
    | none => exact ⟨S.stop h off hx (hc.same (by simp)), fun _ => rfl, by simp [passS]⟩
    | some I =>
      cases hr : Jump.real I with
      | false =>
        simp only [passS, hr, Bool.false_eq_true, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
        exact ⟨S.stop h off hx (hc.same (by simpa using hr)), fun _ => trivial, by omega⟩
      | true =>
        have ht : TailOk a (bd N M k) (ts.getD k .nil) := by simpa using h.tails k (by omega)
        obtain ⟨m1, m2⟩ := moveS_ok (n := big N M B) ht hr hc (by rw [ha.len]; unfold big; omega)
        have hsize := h.ssize
        by_cases hk' : k ≤ N / M
        · obtain ⟨s, hs, hs'⟩ := h.slots k hk'
          rw [ite_eq_right (lt_irrefl _)] at hs'
          obtain ⟨e1, e2, e3⟩ := S.external_ok ha ha' hs' off hx hc ht m1
          have hn := h.next (by omega) m1 (ss' := ss.setIfInBounds k (some
            ⟨((blockOf O N B k).external s.st (findS B) (readS (if add then (moveS add I (ts.getD k .nil)).val else ts.getD k .nil))
              (readS (moveS add I (ts.getD k .nil)).val) I).val.1, s.used⟩))
            (Array.size_setIfInBounds ..) (fun j hj => getD_set_ne' _ (Ne.symm hj) _ _) fun _ => ⟨_, getD_set_eq' _ (by omega) _ _, e1⟩
          obtain ⟨r1, r2, r3⟩ := passS_ok ha ha' off fuel (k + 1) _ _ _ (by omega) (hx.trans (bd_mono (Nat.le_succ k))) hn fun _ => e2
          simp only [passS, hr, ↓reduceIte, hs, val_bind, cost_bind, cost_tick, val_writeA, cost_writeA]
          refine ⟨r1, fun j => (r2 j).trans ?_, ?_⟩
          · rw [usedOf_set (by omega)]
            by_cases q : j = k
            · rw [ite_eq_left q, q]; unfold usedOf; rw [hs]; rfl
            · rw [ite_eq_right q]
          · unfold passE at r3 ⊢; omega
        · have hs : ss.getD k none = none := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
          have hn := h.next (by omega) m1 rfl (fun _ _ => rfl) fun q => absurd q hk'
          simp only [passS, hr, ↓reduceIte, hs, val_bind, cost_bind, cost_tick, val_writeA, cost_writeA, val_pure, cost_pure]
          exact ⟨hn.last (by omega), fun _ => trivial, by unfold passE; omega⟩

/-- The steps of one event. -/
def eventE (P₁ P₂ : Price) (n T N M R c : ℕ) : ℕ :=
  P₂.unit n (kap n) * (kap n + 1) * (R + 1) ^ 2 * (c + 1) * (T + M / T) + (N / M + 1) * passE P₁ n R + 4

theorem eventS_ok (ha : Known A N B a) (ha' : Known A N B a') {g : Chain β} (h : Good inv T N B ω A a g) {x : ℕ} {v : ℤ} (hx : x < N)
    (hv : |v| ≤ B) {add : Bool} (hu : 2 * usedOf g.slots (x / M) + 2 ≤ T) (ea : a' = a.set x (if add then some v else none))
    (hz : ((x : ℤ), v) ∈ points (if add then a' else a) ∧
      (points (if add then a' else a)).erase ((x : ℤ), v) = points (if add then a else a')) :
    let r := eventS O g add x v
    Good inv T N B ω A a' r.val ∧ (∀ j, usedOf r.val.slots j = usedOf g.slots j + if j = x / M then 1 else 0) ∧
      r.cost ≤ eventE P₁ P₂ (big N M B) T N M R c := by
  have hsz : g.cells.size = N := by rw [h.cells]; simpa using ha.len
  have hk : x / M ≤ N / M := Nat.div_le_div_right hx.le
  have off : Off x a a' := ea ▸ off_set a x _
  obtain ⟨b1, b2⟩ := bd_cell S.one_le hx
  obtain ⟨s, hs, hs'⟩ := h.all.slots _ hk
  rw [ite_self] at hs'
  have us : usedOf g.slots (x / M) = s.used := by unfold usedOf; rw [hs]; rfl
  have ht : TailOk a (bd N M (x / M)) (g.tails.getD (x / M) .nil) := by simpa using h.all.tails (x / M) (by omega)
  obtain ⟨e1, e2, e3⟩ := S.event_ok ha ha' hs' (by omega) off ⟨b1, b2⟩ hv hz ht
  have hsize := h.all.ssize
  -- the boundaries up to the cell, and the blocks before it
  have low : ∀ j ≤ x / M, front a (bd N M j) = front a' (bd N M j) := fun j hj => front_low off ((bd_mono hj).trans_lt b1)
  obtain ⟨e, he⟩ : ∃ e, e = (blockOf O N B (x / M)).event s.st (findS B) (readS (g.tails.getD (x / M) .nil)) ((x : ℤ), v) add := ⟨_, rfl⟩
  rw [← he] at e1 e2 e3
  have hm : Mixed inv T N B ω A a a' (x / M + 1) g.tails (g.slots.setIfInBounds (x / M) (some ⟨e.val.1, s.used + 1⟩)) := by
    refine ⟨h.all.tsize, (Array.size_setIfInBounds ..).trans hsize, fun j hj => ?_, fun j hj => ?_⟩
    · have := h.all.tails j hj
      rw [ite_self] at this
      split_ifs with q
      · exact this.congr (low j (by omega))
      · exact this
    · by_cases q : j = x / M
      · subst q
        exact ⟨_, getD_set_eq' _ (by omega) _ _, by rw [ite_eq_left (Nat.lt_succ_self _)]; exact e1⟩
      · rw [getD_set_ne' _ (Ne.symm q)]
        obtain ⟨u, hu, hu'⟩ := h.all.slots j hj
        rw [ite_self] at hu'
        refine ⟨u, hu, ?_⟩
        split_ifs with q'
        · refine S.slot_same hu' (low j (by omega)) fun z _ z2 => off z ?_
          have := bd_mono (N := N) (M := M) (show j + 1 ≤ x / M by omega)
          omega
        · exact hu'
  obtain ⟨r1, r2, r3⟩ := S.passS_ok ha ha' off (add := add) (N / M + 1 - x / M) (x / M + 1) e.val.2 _ _ (by omega) b2 hm fun _ => e2
  have hB := h.bound
  simp only [eventS, hsz, hs, hB, ← he, val_bind, cost_bind, cost_tick, val_writeA, cost_writeA, val_pure, cost_pure]
  refine ⟨⟨rfl, ?_, r1⟩, fun j => ?_, ?_⟩
  · rw [h.cells, ea]; simp
  · rw [r2, usedOf_set (by omega)]
    split_ifs with q
    · subst q; rw [us]
    · rfl
  · have : (N / M + 1 - x / M) * passE P₁ (big N M B) R ≤ (N / M + 1) * passE P₁ (big N M B) R := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    unfold eventE
    omega

end Setting

end DynLIS.CubeOuter.O7
