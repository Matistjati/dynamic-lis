import RangeLIS.Machine.CubeSafeSlow

/-!
# The conditions of the outer layers, 6: one event at the blocks of `Slow`

`outer_safe`, `inner_safe`: an event before a block, and in it. `pass_safe`: the change passes all later blocks.

Two invariants are used together. `SlotFine`, `TailsFine` (from the size theorems) hold for every tape and say that the numbers are small. `Slow.SlotOk`, `Mixed` (from the correctness proof) hold on a good tape only; they give the
cost of the jobs that are ordered, which has to be at most `lim`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps DynLIS.CubeOuter WaveLIS DirectLIS
open DynLIS.CubeOuter.O7 (bd readS findS TailOk strip Known Change Off front_low bd_mono)
open DynLIS.CubeOuter.Words (Clocked Okay Tails SlotFine SlotsFine TailsFine)
open DynLIS.CubeOuter.Slow (Row cellsOf Job Item Stage JobOk Slot Rig Mixed left units share)
open C.DynLIS.CubeOuter C.RangeLIS

variable {σ : Setting} {X : ℕ} {β : Type} {M R : ℕ} {O : O7.Blocks β M R} {ω : Tape (Shared.Scale M) R} {a a' a₁ : DynLIS.Arr} {T N b d k : ℕ} {t t' : Ordnode ℤ} {F : ℕ → Grid → ℕ → β → Prop}
  {D₀ Dω : Shared.Scale M → Fin R → Prop} {D₁ : ℤ → Prop} {D₂ : ℕ → ℤ → ℤ → Tape (Shared.Scale M) R → (ℤ → Run ℤ) → List Point → Prop} {D₃ : ℤ → Prop} {D₄ : ℕ → ℤ → ℤ → β → (ℤ → Run ℤ) → ℤ → Prop}
  {D₅ : ℕ → ℤ → ℤ → β → ℤ → Prop} {D₆ : (ℤ → Run Bool) → Prop} {D₇ D₈ : ℤ → Prop} {D₉ : ℕ → ℤ → ℤ → β → Finder → (ℤ → Run ℤ) → (ℤ → Run ℤ) → Jump → Prop} {E₀ : ℕ → ℤ → ℤ → β → ℤ → Prop}
  {E₁ : (ℤ → Run Bool) → Prop} {E₂ : ℤ → Prop} {E₃ : ℕ → ℤ → ℤ → β → Finder → (ℤ → Run ℤ) → Point → Bool → Prop}
  {inv : ℕ → ℤ → ℤ → BlockInv β M R} {P₁ P₂ : Price} {A : Finset DynLIS.Arr} {c U E x : ℕ} {v : ℤ} {add : Bool} {s : Slot β}

/-- **The jobs fit the counters**, on a good tape. `U` is the price of a unit of work, `E` the budget of a round. A job needs at most `2 M + T + 3` units. -/
structure ChainCheap (σ : Setting) (T M U E : ℕ) : Prop where
  paid : U ≤ E
  budget : E ≤ σ.lim
  jobs : (2 * M + T + 3) * U ≤ σ.lim

theorem ChainCheap.le (G : ChainCheap σ T M U E) {u : ℕ} (hu : u ≤ 2 * M + T + 3) : u * U ≤ σ.lim := (Nat.mul_le_mul_right U hu).trans G.jobs

namespace ChainStep

theorem slot_left (T M seen : ℕ) : left T M seen ≤ M + 1 := Nat.sub_le _ _

theorem move_safe (S : ChainStep σ X a N M b d T) (ht : Tails b t) (I : Jump) (add : Bool) : O7.moveS.Safe σ add I t := by
  have more := S.more; have pos := S.pos; have four := S.ht
  have h : 4 * (2 * b + 2) + 4 ≤ 2 ^ (σ.L - 1) := (show 4 * (2 * b + 2) + 4 ≤ X by omega).trans S.upto
  have size := ht.size
  have hin : TreeSafe.In (2 * b + 2) t := ⟨⊥, ⊤, ht.valid, by omega⟩
  have put : ∀ y z, C.RangeLIS.SqrtAlg.insertS.Safe σ y (RangeLIS.SqrtAlg.eraseS z t).val := fun y z =>
    TreeSafe.insertS_safe h (TreeSafe.Valid.ok (TreeSafe.eraseS_valid ht.valid z) y (by have := (TreeSafe.eraseS_low z hin).2; omega))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact TreeSafe.eraseS_safe h _ hin
  · rintro _ _ rfl y _; exact put _ _
  · rintro _ _ _ rfl; exact TreeSafe.insertS_safe h (TreeSafe.Valid.ok ht.valid _ (by omega))
  · intro _ y _; exact TreeSafe.eraseS_safe h _ hin
  · rintro _ y _ _ rfl; exact put _ _

variable (S : ChainStep σ X a N M b d T) (C : BlocksSafe.Chain σ O ω T N b F D₂ D₅ D₉ E₀ E₃) (Q : Rig O inv P₁ P₂ T c N b ω A U d) (G : ChainCheap σ T M U E)
include S C Q G

/-- An event before block `k`. -/
theorem outer_safe (hk : k ≤ N / M) (hs : SlotFine F T M N b d a₁ k s) (h : Slow.SlotOk O inv T N b ω A E U d a k s) (ha : Known A N b a) (ha' : Known A N b a') (off : Off x a a') (hx : (x : ℤ) ≤ bd N M k)
    {I : Jump} (hc : Change add (front a (bd N M k)) (front a' (bd N M k)) (some I)) (ht : TailOk a (bd N M k) t) (ht' : TailOk a' (bd N M k) t') (wt : Tails b t) (wt' : Tails b t') (hI : Words.jump b I) :
    Slow.outerS.Safe σ β M R O N b k E t t' I add s D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ E₀ E₁ E₂ E₃ := by
  have seen := hs.seen
  obtain ⟨m, h5, h6⟩ := h.job
  have h7 := (h6 G.paid).trans (slot_left _ _ _)
  have cheap := Q.outer
  have j1 := h5.push (P' := fun st => O7.SlotOk inv T N b ω A a' k ⟨st, s.seen⟩) (e := .outer t t' I add) fun st hw => by
    obtain ⟨e1, e2, e3⟩ := Q.set.external_ok ha ha' hw off hx hc ht ht'
    dsimp only at e3
    simp only [Slow.applyS, val_bind, cost_bind, cost_tick, units]
    exact ⟨by omega, e1⟩
  exact ⟨S.apply_outer C hk hs.serve (by omega) wt wt' hI, S.rounds_safe C hk (by omega) (hs.job.outer wt wt' hI) j1 Q.two (G.le (by simp only [units]; omega)) G.budget 2⟩

/-- An event in block `k`. -/
theorem inner_safe (hD : ∀ x y, D₀ x y → Dω x y) (hs : SlotFine F T M N b d a k s) (h : Slow.SlotOk O inv T N b ω A E U d a k s) (ha : Known A N b a) (ha' : Known A N b a') (off : Off x a a')
    (hx : bd N M k < x ∧ (x : ℤ) ≤ bd N M (k + 1)) (hv : |v| ≤ b) (ea : a' = a.set x (if add then some v else none)) (hN : x < N) (hk : k = x / M)
    (hz : ((x : ℤ), v) ∈ points (if add then a' else a) ∧ (points (if add then a' else a)).erase ((x : ℤ), v) = points (if add then a else a')) (ht : TailOk a (bd N M k) t) (wt : Tails b t) :
    Slow.innerS.Safe σ β M R O T ω N b k E t x v add s D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ E₀ E₁ E₂ E₃ Dω := by
  have seen := hs.seen
  have more := S.more; have room := S.room; have up := S.upto
  have kN : k ≤ N / M := by rw [hk]; exact Nat.div_le_div_right hN.le
  have cell := ChainRoom.cell kN
  have q1 : M / T ≤ M := Nat.div_le_self _ _
  have q2 : M / (T / 4) ≤ M := Nat.div_le_self _ _
  obtain ⟨m, h5, h6⟩ := h.job
  have h7 := (h6 G.paid).trans (slot_left _ _ _)
  have cheap := Q.inner
  have st : Edit add (strip a (bd N M k) (bd N M (k + 1))) (strip a' (bd N M k) (bd N M (k + 1))) ((x : ℤ), v) (bd N M k) (bd N M (k + 1)) := Words.edit_strip hz hx.1 hx.2
  have j1 := h5.push (P' := fun st => O7.SlotOk inv T N b ω A a' k ⟨st, s.seen + 1⟩) (e := .inner t x v add) fun st hw => by
    obtain ⟨e1, e2, e3⟩ := Q.set.event_ok ha ha' hw (by simp only; omega) off hx hv hz ht
    simp only [Slow.applyS, val_bind, cost_bind, cost_tick, units]
    refine ⟨?_, e1⟩
    have h7 := Nat.mul_le_mul_left (T + M / T) cheap
    have h8 : 1 ≤ T + M / T := (show 1 ≤ T by omega).trans (Nat.le_add_right _ _)
    dsimp only at e3
    rw [Nat.mul_comm] at e3
    rw [Nat.mul_add, Nat.mul_one] at h7
    omega
  -- the cells of the block
  have hM : 0 < M := S.pos
  have hx1 : k * M ≤ x := by rw [hk]; exact Nat.div_mul_le_self x M
  have hx2 : x < (k + 1) * M := by rw [hk, Nat.mul_comm]; exact Nat.lt_mul_div_succ x hM
  have hx3 : x - k * M < 2 ^ d := by have := S.deep; rw [Nat.add_one_mul] at hx2; omega
  obtain ⟨r1, -⟩ := Slow.putS_ok (if add then some v else none) d s.row (k * M) (x - k * M) hs.row hx3
  rw [show k * M + (x - k * M) = x by omega, ← Slow.cellsOf_set (by rw [ha.len]; exact hN) hx2, ← ea] at r1
  have ht' := ht.congr (front_low off hx.1)
  have job := (S.move ha'.len).order (O := O) (ω := ω) (D₁ := D₁) (D₂ := D₂) (D₃ := D₃) (D₄ := D₄) (D₅ := D₅) (D₆ := D₆) (D₇ := D₇) (D₈ := D₈) (D₉ := D₉) (E₀ := E₀) (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) hD kN ht'
    ⟨C.build k a' t ⟨ha'.len, ha'.val⟩ wt, fun row hr => (Q.make_ok ha' ht' hr).2.2.trans (G.le (by omega))⟩ r1
  refine ⟨S.apply_inner C kN hs.serve (by omega) wt hv st, up.nat (by omega), ⟨up.nat (by omega), up.nat (by omega), up.nat (by omega), up.nat (by omega)⟩, ?_, up.nat (by omega), fun _ => up.nat (by omega), ?_, ?_, ?_⟩
  · exact S.rounds_safe C kN (by omega) (hs.job.inner wt hN hv st) j1 Q.two (G.le (by simp only [units]; omega)) G.budget _
  · rintro _ rfl _ _ _ _; exact job.1
  · rintro _ rfl _ _ _ _; exact job
  · rintro _ rfl _ _ _ _ _; exact job

/-- **The change passes the later blocks.** The sizes are those of the new array for all blocks; what is right belongs to the old array from block `k` on. -/
theorem pass_safe (ha : Known A N b a) (ha' : Known A N b a') (off : Off x a a') (ea : ∃ o, a' = a.set x o) {fuel : ℕ} {o : Option Jump} {ts : Array (Ordnode ℤ)} {ss : Array (Option (Slot β))}
    (hk : k + fuel = N / M + 2) (hx : (x : ℤ) ≤ bd N M k) (h : Mixed O inv T N b ω A E U d a a' k ts ss) (hc : k ≤ N / M + 1 → Change add (front a (bd N M k)) (front a' (bd N M k)) o)
    (ho : ∀ J, o = some J → Words.jump b J) (wt : TailsFine b ts) (ws : SlotsFine F T M N b d a₁ ss) :
    Slow.passS.Safe σ β M R O N b E add fuel k o ts ss D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ E₀ E₁ E₂ E₃ := by
  refine ⟨fun N' b' E' add' fuel k o ts ss => N = N' ∧ b = b' ∧ E = E' ∧ add = add' ∧ k + fuel = N / M + 2 ∧ (x : ℤ) ≤ bd N M k ∧ Mixed O inv T N b ω A E U d a a' k ts ss ∧
    (k ≤ N / M + 1 → Change add (front a (bd N M k)) (front a' (bd N M k)) o) ∧ (∀ J, o = some J → Words.jump b J) ∧ TailsFine b ts ∧ SlotsFine F T M N b d a₁ ss, ⟨rfl, rfl, rfl, rfl, hk, hx, h, hc, ho, wt, ws⟩, ?_⟩
  rintro _ _ _ _ fuel k o ts ss ⟨rfl, rfl, rfl, rfl, hk, hx, h, hc, ho, wt, ws⟩
  have room := S.room; have up := S.upto; have more := S.more
  have size : N / M ≤ N := Nat.div_le_self _ _
  -- what holds at a block that the change enters
  have at_block : ∀ {f : ℕ} {I : Jump} {s : Slot β}, fuel = f + 1 → o = some I → O7.Jump.real I = true → ss.getD k none = some s →
      k ≤ N / M ∧ TailOk a (bd N M k) (ts.getD k .nil) ∧ TailOk a' (bd N M k) (O7.moveS add I (ts.getD k .nil)).val ∧ Slow.SlotOk O inv T N b ω A E U d a k s ∧
        Change add (front a (bd N M k)) (front a' (bd N M k)) (some I) ∧ Tails b (O7.moveS add I (ts.getD k .nil)).val := by
    rintro f I s rfl rfl hr hs
    have hk' : k ≤ N / M := by
      by_contra q
      have := h.ssize
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at hs
      exact absurd hs (by simp)
    have ht : TailOk a (bd N M k) (ts.getD k .nil) := by simpa using h.tails k (by omega)
    obtain ⟨s', hs1, hs2⟩ := h.slots k hk'
    rw [hs] at hs1
    obtain rfl := Option.some.inj hs1
    rw [ite_eq_right (lt_irrefl _)] at hs2
    have hc' := hc (by omega)
    exact ⟨hk', ht, (O7.moveS_ok (n := O7.big N M b) ht hr hc' (by rw [ha.len]; unfold O7.big; omega)).1, hs2, hc', Words.move_tails (wt k) (ho I rfl) add⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ I _ _ _ rfl; exact S.move_safe (wt k) I add
  · rintro f e I e' hr _ rfl _ rfl s hs
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := at_block e e' hr hs
    exact S.outer_safe C Q G k1 (ws k s hs) k4 ha ha' off hx k5 k2 k3 (wt k) k6 (ho I e')
  · rintro f e I e' hr _ rfl _ rfl _ rfl s hs _ rfl _ rfl
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := at_block e e' hr hs
    obtain ⟨e1, e2, -⟩ := Q.outer_ok ha ha' k4 off hx (Slow.same_cells ea (Or.inl (Slow.cell_before hx))) k5 k2 k3
    obtain ⟨f1, f2⟩ := Words.outer_fine (E := E) C.clocked (ws k s hs) (wt k) k6 (ho I e') add
    have hsize := h.ssize
    have hn := h.next (by omega) k3 (ss' := ss.setIfInBounds k (some (Slow.outerS O N b k E (ts.getD k .nil) (O7.moveS add I (ts.getD k .nil)).val I add s).val.1))
      (Array.size_setIfInBounds ..) (fun j hj => SqrtAlg.getD_set_ne' _ (Ne.symm hj) _ _) fun _ => ⟨_, SqrtAlg.getD_set_eq' _ (by omega) _ _, e1⟩
    exact ⟨rfl, rfl, rfl, rfl, by omega, hx.trans (bd_mono (Nat.le_succ k)), hn, fun _ => e2, f2, wt.set k6 k, SlotsFine.set (fun j s _ => ws j s) f1⟩
  · intro _ _ _ _ _ _ _; exact up.nat (by omega)

end ChainStep

end RangeLIS.Machine
