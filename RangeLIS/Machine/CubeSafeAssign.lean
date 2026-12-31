import RangeLIS.Machine.CubeSafeWalk

/-!
# The conditions of the outer layers, 7: an assignment of `Slow`

**`assign_safe`**: the condition of `Slow.assignS`, for abstract blocks, on a state that has the invariant of the sizes (`ChainFine`, for every tape) and is right (`Slow.Good`, on a good tape). The second one is used only for the
cost of the jobs. `event_safe`: one event, a value disappears or appears.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps DynLIS.CubeOuter WaveLIS DirectLIS
open DynLIS.CubeOuter.O7 (bd readS findS TailOk strip Known Change Off front_low bd_mono off_set bd_cell)
open DynLIS.CubeOuter.Words (Clocked Okay Tails SlotFine SlotsFine TailsFine ChainFine)
open DynLIS.CubeOuter.Slow (Row cellsOf Job Item Stage JobOk Slot Rig Mixed Chain)
open C.DynLIS.CubeOuter C.RangeLIS

variable {σ : Setting} {X : ℕ} {β : Type} {M R : ℕ} {O : O7.Blocks β M R} {ω : Tape (Shared.Scale M) R} {a a' a₁ : DynLIS.Arr} {T N b d k : ℕ} {t t' : Ordnode ℤ} {F : ℕ → Grid → ℕ → β → Prop}
  {D₀ Dω : Shared.Scale M → Fin R → Prop} {D₁ : ℤ → Prop} {D₂ : ℕ → ℤ → ℤ → Tape (Shared.Scale M) R → (ℤ → Run ℤ) → List Point → Prop} {D₃ : ℤ → Prop} {D₄ : ℕ → ℤ → ℤ → β → (ℤ → Run ℤ) → ℤ → Prop}
  {D₅ : ℕ → ℤ → ℤ → β → ℤ → Prop} {D₆ : (ℤ → Run Bool) → Prop} {D₇ D₈ : ℤ → Prop} {D₉ : ℕ → ℤ → ℤ → β → Finder → (ℤ → Run ℤ) → (ℤ → Run ℤ) → Jump → Prop} {E₀ : ℕ → ℤ → ℤ → β → ℤ → Prop}
  {E₁ : (ℤ → Run Bool) → Prop} {E₂ : ℤ → Prop} {E₃ : ℕ → ℤ → ℤ → β → Finder → (ℤ → Run ℤ) → Point → Bool → Prop}
  {inv : ℕ → ℤ → ℤ → BlockInv β M R} {P₁ P₂ : Price} {A : Finset DynLIS.Arr} {c U E x : ℕ} {v : ℤ} {add : Bool} {g : Chain β}

namespace ChainStep

theorem okay (h : Known A N b a) : Okay N b a := ⟨h.len, h.val⟩

/-- The event for the old value of a cell keeps the sizes. -/
theorem leave_fine (S : ChainStep σ X a N M b d T) (C : Clocked O T N b F) (ha : Okay N b a) (h : ChainFine F T M N b d E a g) (hx : x < N) : ChainFine F T M N b d E (clear a x) (Slow.leaveS O T ω g x).val := by
  have cell : g.cells.getD x none = present a x := by
    rw [h.cells, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
    unfold present
    cases a[x]? <;> rfl
  cases hp : present a x with
  | none =>
    simp only [Slow.leaveS, cell, hp, val_pure]
    rw [absent hp]; exact h
  | some u =>
    obtain ⟨p1, p2⟩ := point_before hp
    simp only [Slow.leaveS, cell, hp]
    exact Words.event_chain C S.deep S.pos S.ht (ha.set x (by simp)) ha.len h hx (ha.vals u (O7.value_mem p1)) (add := false) rfl ⟨p1, p2⟩

variable (S : ChainStep σ X a N M b d T) (C : BlocksSafe.Chain σ O ω T N b F D₂ D₅ D₉ E₀ E₃) (Q : Rig O inv P₁ P₂ T c N b ω A U d) (G : ChainCheap σ T M U E)
include S

theorem last_safe (h : g.cells.size = N) : Slow.lastS.Safe σ β M g := by
  have := S.room; have := S.upto; have : N / M ≤ N := Nat.div_le_self _ _
  exact S.upto.nat (by rw [h]; omega)

include C Q G

/-- **One event.** -/
theorem event_safe (hD : ∀ x y, D₀ x y → Dω x y) (ha : Known A N b a) (ha' : Known A N b a') (w : ChainFine F T M N b d E a g) (h : Slow.Good O inv T N b ω A E U d a g) (hx : x < N) (hv : |v| ≤ b)
    (ea : a' = a.set x (if add then some v else none)) (hz : ((x : ℤ), v) ∈ points (if add then a' else a) ∧ (points (if add then a' else a)).erase ((x : ℤ), v) = points (if add then a else a')) :
    Slow.eventS.Safe σ β M R O T ω g add x v D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ E₀ E₁ E₂ E₃ Dω := by
  have hsz : g.cells.size = N := by rw [h.cells]; simpa using ha.len
  have hk : x / M ≤ N / M := Nat.div_le_div_right hx.le
  have room := S.room; have up := S.upto
  have size : N / M ≤ N := Nat.div_le_self _ _
  have off : Off x a a' := ea ▸ off_set a x _
  obtain ⟨b1, b2⟩ := bd_cell S.pos hx
  obtain ⟨s, hs, hs'⟩ := h.all.slots _ hk
  rw [ite_self] at hs'
  have ht : TailOk a (bd N M (x / M)) (g.tails.getD (x / M) .nil) := by simpa using h.all.tails (x / M) (by omega)
  have ws := w.slots _ s hs
  obtain ⟨e1, e2, -⟩ := Q.inner_ok ha ha' hs' off ⟨b1, b2⟩ hv ea hx rfl hz ht
  have hsize := h.all.ssize
  have low : ∀ j ≤ x / M, front a (bd N M j) = front a' (bd N M j) := fun j hj => front_low off ((bd_mono hj).trans_lt b1)
  -- the cells of the block, for the sizes
  have hM : 0 < M := S.pos
  have hx1 : x / M * M ≤ x := Nat.div_mul_le_self x M
  have hx2 : x < (x / M + 1) * M := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ x hM
  have hx3 : x - x / M * M < 2 ^ d := by have := S.deep; rw [Nat.add_one_mul] at hx2; omega
  have hr : Row.Is d (Slow.putS (if add then some v else none) s.row (x - x / M * M)).val (x / M * M) (cellsOf a' ((x / M + 1) * M)) := by
    have := (Slow.putS_ok (if add then some v else none) d s.row (x / M * M) (x - x / M * M) ws.row hx3).1
    rwa [show x / M * M + (x - x / M * M) = x by omega, ← Slow.cellsOf_set (by rw [ha.len]; exact hx) hx2, ← ea] at this
  obtain ⟨f1, f2⟩ := Words.inner_fine (O := O) (E := E) (ω := ω) C.clocked S.deep S.ht (okay ha') ws (w.tails (x / M)) hx hv (Words.edit_strip hz b1 b2) hr
  obtain ⟨e, he⟩ : ∃ e, e = Slow.innerS O T ω N b (x / M) E (g.tails.getD (x / M) .nil) x v add s := ⟨_, rfl⟩
  rw [← he] at e1 e2 f1 f2
  have hm : Mixed O inv T N b ω A E U d a a' (x / M + 1) g.tails (g.slots.setIfInBounds (x / M) (some e.val.1)) := by
    refine ⟨h.all.tsize, (Array.size_setIfInBounds ..).trans hsize, fun j hj => ?_, fun j hj => ?_⟩
    · have := h.all.tails j hj
      rw [ite_self] at this
      split_ifs with q
      · exact this.congr (low j (by omega))
      · exact this
    · by_cases q : j = x / M
      · subst q
        exact ⟨_, SqrtAlg.getD_set_eq' _ (by omega) _ _, by rw [ite_eq_left (Nat.lt_succ_self _)]; exact e1⟩
      · rw [SqrtAlg.getD_set_ne' _ (Ne.symm q)]
        obtain ⟨u, hu, hu'⟩ := h.all.slots j hj
        rw [ite_self] at hu'
        refine ⟨u, hu, ?_⟩
        split_ifs with q'
        · refine Q.slot_same hu' (low j (by omega)) (fun z _ z2 => off z ?_) (Slow.same_cells ⟨_, ea⟩ (Or.inr ?_))
          · have := bd_mono (N := N) (M := M) (show j + 1 ≤ x / M by omega)
            omega
          · exact (Nat.mul_le_mul_right M (show j + 1 ≤ x / M by omega)).trans (Nat.div_mul_le_self x M)
        · exact hu'
  have far : ∀ j s, j ≠ x / M → g.slots.getD j none = some s → SlotFine F T M N b d a' j s := fun j s hj hs => by rw [ea]; exact Words.slot_far S.pos hx hj (w.slots j s hs)
  have uniq : ∀ {s' : Slot β}, g.slots.getD (x / M) none = some s' → s' = s := fun h' => (Option.some.inj (hs.symm.trans h')).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ rfl _ rfl s' hs1
    obtain rfl := uniq hs1
    rw [hsz, h.bound, h.budget]
    exact S.inner_safe C Q G hD ws hs' ha ha' off ⟨b1, b2⟩ hv ea hx rfl hz ht (w.tails _)
  · rintro _ rfl _ _ _ _; rw [hsz]; exact up.nat (by omega)
  · rintro _ rfl _ _; exact up.nat (by omega)
  · rintro _ rfl _ rfl s' hs1 _ rfl _ rfl
    obtain rfl := uniq hs1
    rw [hsz, h.bound, h.budget, ← he]
    exact S.pass_safe C Q G ha ha' off ⟨_, ea⟩ (by omega) b2 hm (fun _ => e2) f2 w.tails (SlotsFine.set far f1)

/-- **One assignment.** -/
theorem assign_safe (hD : ∀ x y, D₀ x y → Dω x y) (ha : Known A N b a) (w : ChainFine F T M N b d E a g) (h : Slow.Good O inv T N b ω A E U d a g) {op : Op} (h1 : clear a op.1 ∈ A) (h2 : DirectLIS.apply a op ∈ A) (hv : |op.2| ≤ b) :
    Slow.assignS.Safe σ β M R O T ω g op D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ E₀ E₁ E₂ E₃ Dω := by
  obtain ⟨x, v⟩ := op
  simp only at h1 h2 hv
  have hsz : g.cells.size = N := by rw [h.cells]; simpa using ha.len
  have k1 : Known A N b (clear a x) := ha.set h1 (by simp)
  have k2 : Known A N b (DirectLIS.apply a (x, v)) := ha.set h2 (by simpa using hv)
  have e : DirectLIS.apply a (x, v) = (clear a x).set x (some v) := by simp [DirectLIS.apply, DynLIS.assign, clear]
  have new : x < N → ((x : ℤ), v) ∈ points (DirectLIS.apply a (x, v)) ∧ (points (DirectLIS.apply a (x, v))).erase ((x : ℤ), v) = points (clear a x) := fun hx => by
    have hz := point_after (a := clear a x) (i := x) (by rw [k1.len]; exact hx) v
    rw [show clear (clear a x) x = clear a x by simp [clear]] at hz
    rw [e]; exact hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hx u hu
    rw [hsz] at hx
    have hp : present a x = some u := by
      rw [← hu, h.cells, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
      unfold present
      cases a[x]? <;> rfl
    obtain ⟨p1, p2⟩ := point_before hp
    exact S.event_safe C Q G hD ha k1 w h hx (ha.val u (O7.value_mem p1)) (add := false) rfl ⟨p1, p2⟩
  · rintro hx _ rfl
    rw [hsz] at hx
    exact (S.move k1.len).event_safe C Q G hD k1 k2 (S.leave_fine C.clocked (okay ha) w hx) (Q.leaveS_ok ha h hx h1).1 hx hv (add := true) e (new hx)
  · rintro hx _ rfl _ rfl
    rw [hsz] at hx
    have := (Q.eventS_ok k1 k2 (Q.leaveS_ok ha h hx h1).1 hx hv (add := true) e (new hx)).1
    exact S.last_safe (by rw [this.cells]; simpa using k2.len)
  · intro _; exact S.last_safe hsz

end ChainStep

end RangeLIS.Machine
