module

public import RangeLIS.CubeOuter.SlowInv

/-!
# One event in the whole structure

Proofs, as in `ChainPass.lean`, for the blocks of `SlowInv.lean`. `Mixed a a' k ts ss`: the boundaries and blocks with numbers below `k` are right
for the new array `a'`, the others for the old one `a`. `passS_ok` moves `k` to the end; `eventS_ok`: after an event the state is right for the
new array. Every bound is for one event; no block saves steps for later.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Slow

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open O7 (bd readS findS moveS moveS_ok Blocks blockOf Jump.real Known TailOk Change big kap Off off_set front_low front_strip bd_mono bd_cell width)
open RangeLIS.SqrtAlg (getD_set_eq' getD_set_ne')

variable {β : Type} {M R : ℕ}

section
variable (O : Blocks β M R) (inv : ℕ → ℤ → ℤ → BlockInv β M R) (T N B : ℕ) (ω : Tape (Shared.Scale M) R) (A : Finset Arr) (E F d : ℕ)

structure Mixed (a a' : Arr) (k : ℕ) (ts : Array (Ordnode ℤ)) (ss : Array (Option (Slot β))) : Prop where
  tsize : ts.size = N / M + 2
  ssize : ss.size = N / M + 1
  tails : ∀ j ≤ N / M + 1, TailOk (if j < k then a' else a) (bd N M j) (ts.getD j .nil)
  slots : ∀ j ≤ N / M, ∃ s, ss.getD j none = some s ∧ SlotOk O inv T N B ω A E F d (if j < k then a' else a) j s

/-- The state is right for the array. -/
structure Good (a : Arr) (g : Chain β) : Prop where
  bound : g.B = B
  budget : g.E = E
  cells : g.cells = a.toArray
  all : Mixed O inv T N B ω A E F d a a 0 g.tails g.slots

end

variable {O : Blocks β M R} {inv : ℕ → ℤ → ℤ → BlockInv β M R} {P₁ P₂ : Price} {T c N B E F d : ℕ}
  {ω : Tape (Shared.Scale M) R} {A : Finset Arr} {a a' : Arr} {ts : Array (Ordnode ℤ)} {ss : Array (Option (Slot β))}

/-- Everything is new. -/
theorem Mixed.last {k : ℕ} (h : Mixed O inv T N B ω A E F d a a' k ts ss) (hk : N / M + 2 ≤ k) : Mixed O inv T N B ω A E F d a' a' 0 ts ss :=
  ⟨h.tsize, h.ssize, fun j hj => by simpa [show j < k by omega] using h.tails j hj,
    fun j hj => by simpa [show j < k by omega] using h.slots j hj⟩

/-- Write the new tails of boundary `k` and, if there is one, the new block `k`. -/
theorem Mixed.next {k : ℕ} (h : Mixed O inv T N B ω A E F d a a' k ts ss) (hk : k ≤ N / M + 1) {t : Ordnode ℤ} (ht : TailOk a' (bd N M k) t)
    {ss' : Array (Option (Slot β))} (hs : ss'.size = ss.size) (h1 : ∀ j ≠ k, ss'.getD j none = ss.getD j none)
    (h2 : k ≤ N / M → ∃ s, ss'.getD k none = some s ∧ SlotOk O inv T N B ω A E F d a' k s) :
    Mixed O inv T N B ω A E F d a a' (k + 1) (ts.setIfInBounds k t) ss' := by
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

/-- The cells of the blocks that do not contain `x`. -/
theorem same_cells {x k : ℕ} (ea : ∃ o, a' = a.set x o) (h : x < k * M ∨ (k + 1) * M ≤ x) (i : ℕ) (h1 : k * M ≤ i) (h2 : i < (k + 1) * M) :
    a.toArray.getD i none = a'.toArray.getD i none := by
  obtain ⟨o, rfl⟩ := ea
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_toArray, List.getElem?_set_ne (by omega)]

/-- A later block starts after the cell. -/
theorem cell_before {x k : ℕ} (hx : (x : ℤ) ≤ bd N M k) : x < k * M := by
  unfold bd at hx
  have : (x : ℤ) < ((k * M : ℕ) : ℤ) := by push_cast; omega
  exact_mod_cast this

namespace Rig

variable (S : Rig O inv P₁ P₂ T c N B ω A F d)
include S

/-- If the profile at boundary `k` did not change, nothing changes after it. -/
theorem stop {k x : ℕ} (h : Mixed O inv T N B ω A E F d a a' k ts ss) (off : Off x a a') (ea : ∃ o, a' = a.set x o) (hx : (x : ℤ) ≤ bd N M k)
    (e : front a (bd N M k) = front a' (bd N M k)) : Mixed O inv T N B ω A E F d a' a' 0 ts ss := by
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
        (same_cells ea (Or.inl (cell_before (hx.trans (bd_mono (by omega))))))

/-- The steps for one later block. -/
def passE (E F n : ℕ) : ℕ := outerE E F + 54 * lg n + 3

theorem passS_ok (ha : Known A N B a) (ha' : Known A N B a') {x : ℕ} (off : Off x a a') (ea : ∃ o, a' = a.set x o) {add : Bool} :
    ∀ (fuel k : ℕ) (o : Option Jump) (ts : Array (Ordnode ℤ)) (ss : Array (Option (Slot β))), k + fuel = N / M + 2 → (x : ℤ) ≤ bd N M k →
      Mixed O inv T N B ω A E F d a a' k ts ss → (k ≤ N / M + 1 → Change add (front a (bd N M k)) (front a' (bd N M k)) o) →
      let r := passS O N B E add fuel k o ts ss
      Mixed O inv T N B ω A E F d a' a' 0 r.val.1 r.val.2 ∧ r.cost ≤ fuel * passE E F (big N M B) + 1
  | 0, k, o, ts, ss, hk, _, h, _ => ⟨h.last (by omega), by simp [passS]⟩
  | fuel + 1, k, o, ts, ss, hk, hx, h, hc => by
    have hc := hc (by omega)
    rw [add_one_mul]
    cases o with
    | none => exact ⟨S.stop h off ea hx (hc.same (by simp)), by simp [passS]⟩
    | some I =>
      cases hr : Jump.real I with
      | false =>
        simp only [passS, hr, Bool.false_eq_true, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
        exact ⟨S.stop h off ea hx (hc.same (by simpa using hr)), by omega⟩
      | true =>
        have ht : TailOk a (bd N M k) (ts.getD k .nil) := by simpa using h.tails k (by omega)
        obtain ⟨m1, m2⟩ := moveS_ok (n := big N M B) ht hr hc (by rw [ha.len]; unfold big; omega)
        have hsize := h.ssize
        by_cases hk' : k ≤ N / M
        · obtain ⟨s, hs, hs'⟩ := h.slots k hk'
          rw [ite_eq_right (lt_irrefl _)] at hs'
          obtain ⟨e1, e2, e3⟩ := S.outer_ok ha ha' hs' off hx (same_cells ea (Or.inl (cell_before hx))) hc ht m1
          have hn := h.next (by omega) m1 (ss' := ss.setIfInBounds k (some
            (outerS O N B k E (ts.getD k .nil) (moveS add I (ts.getD k .nil)).val I add s).val.1))
            (Array.size_setIfInBounds ..) (fun j hj => getD_set_ne' _ (Ne.symm hj) _ _) fun _ => ⟨_, getD_set_eq' _ (by omega) _ _, e1⟩
          obtain ⟨r1, r3⟩ := passS_ok ha ha' off ea fuel (k + 1) _ _ _ (by omega) (hx.trans (bd_mono (Nat.le_succ k))) hn fun _ => e2
          simp only [passS, hr, ↓reduceIte, hs, val_bind, cost_bind, cost_tick, val_writeA, cost_writeA]
          exact ⟨r1, by unfold passE at r3 ⊢; omega⟩
        · have hs : ss.getD k none = none := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
          have hn := h.next (by omega) m1 rfl (fun _ _ => rfl) fun q => absurd q hk'
          simp only [passS, hr, ↓reduceIte, hs, val_bind, cost_bind, cost_tick, val_writeA, cost_writeA, val_pure, cost_pure]
          exact ⟨hn.last (by omega), by unfold passE; omega⟩

/-- The steps of one event. -/
def eventE (n T N M E F : ℕ) : ℕ := innerE T M E F n + late M E F + (N / M + 1) * passE E F n + 4

theorem eventS_ok (ha : Known A N B a) (ha' : Known A N B a') {g : Chain β} (h : Good O inv T N B ω A E F d a g) {x : ℕ} {v : ℤ} (hx : x < N)
    (hv : |v| ≤ B) {add : Bool} (ea : a' = a.set x (if add then some v else none))
    (hz : ((x : ℤ), v) ∈ points (if add then a' else a) ∧
      (points (if add then a' else a)).erase ((x : ℤ), v) = points (if add then a else a')) :
    let r := eventS O T ω g add x v
    Good O inv T N B ω A E F d a' r.val ∧ r.cost ≤ eventE (big N M B) T N M E F := by
  have hsz : g.cells.size = N := by rw [h.cells]; simpa using ha.len
  have hk : x / M ≤ N / M := Nat.div_le_div_right hx.le
  have off : Off x a a' := ea ▸ off_set a x _
  obtain ⟨b1, b2⟩ := bd_cell S.set.one_le hx
  obtain ⟨s, hs, hs'⟩ := h.all.slots _ hk
  rw [ite_self] at hs'
  have ht : TailOk a (bd N M (x / M)) (g.tails.getD (x / M) .nil) := by simpa using h.all.tails (x / M) (by omega)
  obtain ⟨e1, e2, e3⟩ := S.inner_ok ha ha' hs' off ⟨b1, b2⟩ hv ea hx rfl hz ht
  have hsize := h.all.ssize
  -- the boundaries up to the cell, and the blocks before it
  have low : ∀ j ≤ x / M, front a (bd N M j) = front a' (bd N M j) := fun j hj => front_low off ((bd_mono hj).trans_lt b1)
  obtain ⟨e, he⟩ : ∃ e, e = innerS O T ω N B (x / M) E (g.tails.getD (x / M) .nil) x v add s := ⟨_, rfl⟩
  rw [← he] at e1 e2 e3
  have hm : Mixed O inv T N B ω A E F d a a' (x / M + 1) g.tails (g.slots.setIfInBounds (x / M) (some e.val.1)) := by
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
        · refine S.slot_same hu' (low j (by omega)) (fun z _ z2 => off z ?_) (same_cells ⟨_, ea⟩ (Or.inr ?_))
          · have := bd_mono (N := N) (M := M) (show j + 1 ≤ x / M by omega)
            omega
          · exact (Nat.mul_le_mul_right M (show j + 1 ≤ x / M by omega)).trans (Nat.div_mul_le_self x M)
        · exact hu'
  obtain ⟨r1, r3⟩ := S.passS_ok ha ha' off ⟨_, ea⟩ (add := add) (N / M + 1 - x / M) (x / M + 1) e.val.2 _ _ (by omega) b2 hm fun _ => e2
  have hB := h.bound
  have hE := h.budget
  simp only [eventS, hsz, hs, hB, hE, ← he, val_bind, cost_bind, cost_tick, val_writeA, cost_writeA, val_pure, cost_pure]
  refine ⟨⟨rfl, rfl, ?_, r1⟩, ?_⟩
  · simp only [h.cells, ea]; simp
  · have : (N / M + 1 - x / M) * passE E F (big N M B) ≤ (N / M + 1) * passE E F (big N M B) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    unfold eventE
    omega

end Rig

end DynLIS.CubeOuter.Slow
