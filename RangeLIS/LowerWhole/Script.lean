module

public import RangeLIS.LowerWhole.Defs
public import RangeLIS.LowerWhole.Small

/-!
# Whole-array lower bound: one tile as a sequence of operations

* `lengths_append`, `after_append`, `nAssign_append`, …: sequences of operations.
* `Prog.Good P arr`: what is used of a program for a tile. `arr b v` is the array after the
  vector `v`; the operations for `v` lead from `arr b v₀` to `arr b v` for every `v₀`, the bits read
  are the product, all values lie in `{1, …, 2N}`, and the bounds `sz`, `nA`, `nR` hold for blocks
  with `A = C`, `C² ≤ B`.
* `lenProg_good`: this holds for `lenProg`.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final

/-! ### Sequences of operations -/

theorem after_append : ∀ (o₁ o₂ : List WOp) (a : List ℤ), after a (o₁ ++ o₂) = after (after a o₁) o₂
  | [], _, _ => rfl
  | WOp.assign _ _ :: o₁, o₂, _ => after_append o₁ o₂ _
  | WOp.report :: o₁, o₂, _ => after_append o₁ o₂ _

theorem lengths_append : ∀ (o₁ o₂ : List WOp) (a : List ℤ),
    lengths a (o₁ ++ o₂) = lengths a o₁ ++ lengths (after a o₁) o₂
  | [], _, _ => rfl
  | WOp.assign _ _ :: o₁, o₂, _ => lengths_append o₁ o₂ _
  | WOp.report :: o₁, o₂, a => congrArg (lis a :: ·) (lengths_append o₁ o₂ a)

theorem after_length : ∀ (ops : List WOp) (a : List ℤ), (after a ops).length = a.length
  | [], _ => rfl
  | WOp.assign p y :: ops, a => by
    rw [after, after_length ops, List.length_set]
  | WOp.report :: ops, a => after_length ops a

theorem nAssign_append : ∀ o₁ o₂ : List WOp, nAssign (o₁ ++ o₂) = nAssign o₁ + nAssign o₂
  | [], _ => by simp [nAssign]
  | WOp.assign _ _ :: o₁, o₂ => by
    simp only [List.cons_append, nAssign, nAssign_append o₁ o₂]; omega
  | WOp.report :: o₁, o₂ => nAssign_append o₁ o₂

theorem nReport_append : ∀ o₁ o₂ : List WOp, nReport (o₁ ++ o₂) = nReport o₁ + nReport o₂
  | [], _ => by simp [nReport]
  | WOp.assign _ _ :: o₁, o₂ => nReport_append o₁ o₂
  | WOp.report :: o₁, o₂ => by
    simp only [List.cons_append, nReport, nReport_append o₁ o₂]; omega

theorem length_eq_nums : ∀ ops : List WOp, ops.length = nAssign ops + nReport ops
  | [] => rfl
  | WOp.assign _ _ :: ops => by
    simp only [List.length_cons, nAssign, nReport, length_eq_nums ops]; omega
  | WOp.report :: ops => by
    simp only [List.length_cons, nAssign, nReport, length_eq_nums ops]; omega

theorem lengths_length : ∀ (ops : List WOp) (a : List ℤ), (lengths a ops).length = nReport ops
  | [], _ => rfl
  | WOp.assign _ _ :: ops, _ => lengths_length ops _
  | WOp.report :: ops, a => by
    simp only [lengths, List.length_cons, nReport, lengths_length ops a]

theorem wholeOps_append {N : ℕ} {o₁ o₂ : List WOp} :
    WholeOps N (o₁ ++ o₂) ↔ WholeOps N o₁ ∧ WholeOps N o₂ := by
  simp only [WholeOps, List.mem_append]
  exact ⟨fun h => ⟨fun p y hp => h p y (.inl hp), fun p y hp => h p y (.inr hp)⟩,
    fun h p y hp => hp.elim (h.1 p y) (h.2 p y)⟩

/-! ### What a program for a tile has to satisfy -/

/-- The operations for a sequence of vectors. -/
def Prog.all (P : Prog) (b : Block) (vs : List Vector) : List WOp := vs.flatMap (P.ops b)

/-- What is used of a program (header). -/
structure Prog.Good (P : Prog) (arr : Block → Vector → List ℤ) : Prop where
  init : ∀ b, P.init b = arr b Block.zeros
  ne : ∀ b, P.init b ≠ []
  small : ∀ b, SmallArr (P.init b)
  len : ∀ b v, (arr b v).length = (P.init b).length
  ops_small : ∀ b v, WholeOps (P.init b).length (P.ops b v)
  final : ∀ b v₀ v, after (arr b v₀) (P.ops b v) = arr b v
  bits : ∀ b v₀ v, P.read b ((lengths (arr b v₀) (P.ops b v)).map P.mod) = b.answers v b.C.toNat
  size : ∀ b : Block, b.A = b.C → b.C * b.C ≤ b.B →
    (P.init b).length ≤ P.sz b.C.toNat b.B.toNat
  assigns : ∀ (b : Block) v, b.A = b.C → b.C * b.C ≤ b.B →
    nAssign (P.ops b v) ≤ P.nA b.C.toNat b.B.toNat
  reports : ∀ (b : Block) v, b.A = b.C → b.C * b.C ≤ b.B →
    nReport (P.ops b v) ≤ P.nR b.C.toNat b.B.toNat

/-! ### Assignments and frames -/

theorem after_writes : ∀ (ws : Writes) (a : List ℤ), after a (writeOps ws) = fill a ws
  | [], _ => rfl
  | (_, _) :: ws, _ => after_writes ws _

theorem lengths_writes : ∀ (ws : Writes) (a : List ℤ), lengths a (writeOps ws) = []
  | [], _ => rfl
  | (_, _) :: ws, _ => lengths_writes ws _

theorem nAssign_writes : ∀ ws : Writes, nAssign (writeOps ws) = ws.length
  | [] => rfl
  | (_, _) :: ws => congrArg (· + 1) (nAssign_writes ws)

theorem nReport_writes : ∀ ws : Writes, nReport (writeOps ws) = 0
  | [] => rfl
  | (_, _) :: ws => nReport_writes ws

theorem mem_writes {ws : Writes} {p : ℕ} {y : ℤ} :
    WOp.assign p y ∈ writeOps ws ↔ (p, y) ∈ ws := by
  simp only [writeOps, List.mem_map, WOp.assign.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl, rfl⟩; exact h
  · intro h; exact ⟨_, h, rfl, rfl⟩

/-- The frames as operations: the array and, with the thresholds, the bits of `execute`. -/
theorem frames_run : ∀ (rs : List Frame) (a : List ℤ),
    after a (rs.flatMap Frame.ops) = (execute a rs).1 ∧
      List.zipWith (fun (r : Frame) (l : ℕ) => decide (r.threshold ≤ (l : ℤ))) rs
        (lengths a (rs.flatMap Frame.ops)) = (execute a rs).2
  | [], _ => ⟨rfl, rfl⟩
  | r :: rs, a => by
    have ih := frames_run rs (fill a r.script)
    have ha : after a r.ops = fill a r.script := by
      rw [Frame.ops, after_append, after_writes]; rfl
    have hl : lengths a r.ops = [lis (fill a r.script)] := by
      rw [Frame.ops, lengths_append, lengths_writes, after_writes]; rfl
    rw [List.flatMap_cons, after_append, lengths_append, ha, hl]
    exact ⟨ih.1, congrArg (_ :: ·) ih.2⟩

theorem frames_assigns : ∀ rs : List Frame, (nAssign (rs.flatMap Frame.ops) : ℤ) = work rs
  | [] => rfl
  | r :: rs => by
    have ih := frames_assigns rs
    have e : work (r :: rs) = (r.script.length : ℤ) + work rs := by
      simp only [work, List.map_cons, List.sum_cons]
    rw [List.flatMap_cons, nAssign_append, e, ← ih, Frame.ops, nAssign_append, nAssign_writes]
    push_cast
    simp only [nAssign, Nat.cast_zero, add_zero]

theorem frames_reports : ∀ rs : List Frame, nReport (rs.flatMap Frame.ops) = rs.length
  | [] => rfl
  | r :: rs => by
    rw [List.flatMap_cons, nReport_append, frames_reports rs, Frame.ops, nReport_append,
      nReport_writes, List.length_cons]
    simp only [nReport]; omega

/-! ### The program without a marker -/

namespace Block

variable (b : Block) (v : Vector) {j k : ℤ}

theorem w_ge : 2 ≤ b.w := by
  have h := Int.mul_pos (show 0 < b.A by have := b.ap; omega) (show 0 < b.C by have := b.cp; omega)
  have := b.bp
  unfold w; omega

theorem len_query (hj : b.row j) :
    (b.queryArray v hj).length = (b.state zeros).length := by
  rw [state, b.size_same, b.size_same]

/-- Every entry of the array lies in `{1, …, 2N}`. -/
theorem query_small (hj : b.row j) {y : ℤ} (h : y ∈ b.queryArray v hj) :
    SmallVal (b.state zeros).length y := by
  have h1 := (b.paid v hj b.first_group).paid_range h
  have h2 := (b.paid v hj b.first_group).cap_le b.w_ge
  have h3 := b.len_query v hj
  change _ ≤ 2 * ((b.queryArray v hj).length : ℤ) at h2
  rw [h3] at h2
  exact ⟨h1.1, h1.2.trans h2⟩

theorem mem_select {α : Type} {p : α → Bool} : ∀ {xs : List α} {u : ℕ × α},
    u ∈ select p xs → u.2 ∈ xs
  | [], _, h => by cases h
  | a :: xs, u, h => by
    rw [select] at h
    rcases List.mem_append.mp h with h | h
    · by_cases hp : p a
      · rw [ite_eq_left hp, List.mem_singleton] at h
        rw [h]; exact List.mem_cons_self
      · rw [ite_eq_right hp] at h; cases h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact List.mem_cons_of_mem _ (mem_select (u := w) hw)

theorem cell_small (hj : b.row j) {s : CellSpec} (hs : s ∈ b.template) :
    SmallVal (b.state zeros).length (b.value v j s) := by
  apply b.query_small v hj
  rw [← materialize]
  exact List.mem_map_of_mem hs

theorem state_len : (b.state zeros).length = b.template.length := by
  rw [state, b.size_same]

theorem vec_small : WholeOps (b.state zeros).length (writeOps (b.updateVec v)) := by
  intro p y h
  have h := mem_writes.mp h
  refine ⟨by rw [b.state_len]; exact b.legal_vec v _ h, ?_⟩
  obtain ⟨u, hu, he⟩ := List.mem_map.mp h
  rw [← (Prod.mk.injEq _ _ _ _ ▸ he : u.1 = p ∧ b.value v 1 u.2 = y).2]
  exact b.cell_small v b.first (mem_select hu)

theorem move_small (hk : b.row k) :
    WholeOps (b.state zeros).length (writeOps (b.move j k)) := by
  intro p y h
  have h := mem_writes.mp h
  refine ⟨by rw [b.state_len]; exact b.legal_move _ h, ?_⟩
  obtain ⟨u, hu, he⟩ := List.mem_map.mp h
  rw [← (Prod.mk.injEq _ _ _ _ ▸ he : u.1 = p ∧ b.value zeros k u.2 = y).2]
  exact b.cell_small zeros hk (mem_select hu)

theorem step_small (hk : b.row k) :
    WholeOps (b.state zeros).length (Frame.ops (b.step j k)) := by
  have hc := (b.paid zeros b.first b.first_group).cap_le b.w_ge
  have hl := b.len_query zeros b.first
  change _ ≤ 2 * ((b.queryArray zeros b.first).length : ℤ) at hc
  rw [hl] at hc
  have hcp : 2 ≤ b.config.cap := by
    have h1 := b.config.cpos
    have h2 := b.config.zp
    have := Int.mul_pos (show 0 < b.config.C by omega) (show 0 < b.config.Z by omega)
    have e : b.config.cap = 80 * (b.config.C * b.config.Z) + 80 * b.config.C +
        80 * b.config.Z + 80 := by unfold Data.cap Data.num width; ring
    omega
  have hs := (b.step_valid j k).2
  rw [← b.state_len] at hs
  rw [Frame.ops, wholeOps_append]
  refine ⟨?_, by intro p y h; simp at h⟩
  intro p y h
  have h := mem_writes.mp h
  rw [Frame.script] at h
  rcases List.mem_append.mp h with h | h
  · exact b.move_small (j := j) hk p y (mem_writes.mpr h)
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    change b.config.cap ≤ _ at hc
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hs, by change 1 ≤ b.config.cap - 1; omega, by change b.config.cap - 1 ≤ _; omega⟩
    · exact ⟨hs, by change 1 ≤ b.config.cap; omega, hc⟩

theorem sweep_small : ∀ n : ℕ, (n : ℤ) ≤ b.C →
    WholeOps (b.state zeros).length ((b.sweep n).flatMap Frame.ops)
  | 0, _ => by intro p y h; simp [sweep] at h
  | n + 1, hn => by
    rw [sweep, List.flatMap_append, wholeOps_append]
    refine ⟨sweep_small n (by omega), ?_⟩
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact b.step_small ⟨by omega, by push_cast at hn; omega⟩

theorem toNat_le : (b.C.toNat : ℤ) ≤ b.C := by have := b.cp; omega

theorem plan_small : WholeOps (b.state zeros).length (Request.ops (b.plan v)) := by
  have e : Request.ops (b.plan v) = writeOps (b.updateVec v) ++ writeOps (b.move b.C 1) ++
      (b.sweep b.C.toNat).flatMap Frame.ops := by
    rw [Request.ops]; simp only [plan, writeOps, List.map_append]
  rw [e, wholeOps_append, wholeOps_append]
  exact ⟨⟨b.vec_small v, b.move_small b.first⟩, b.sweep_small _ b.toNat_le⟩

end Block

theorem lenProg_good : lenProg.Good Block.state where
  init _ := rfl
  ne b := by
    intro h
    have := b.state_len
    change b.state Block.zeros = [] at h
    rw [h] at this
    simp [Block.template] at this
  small b := by
    intro y hy
    exact b.query_small Block.zeros b.last hy
  len b v := by
    change (b.state v).length = (b.state Block.zeros).length
    rw [Block.state, Block.state, b.size_same, b.size_same]
  ops_small b v := b.plan_small v
  final b v₀ v := by
    change after (b.state v₀) (Request.ops (b.plan v)) = _
    rw [Request.ops, after_append, after_writes, (frames_run _ _).1]
    exact congrArg Prod.fst (b.run_plan v v₀)
  bits b v₀ v := by
    change List.zipWith _ _ ((lengths (b.state v₀) (Request.ops (b.plan v))).map id) = _
    rw [List.map_id, Request.ops, lengths_append, lengths_writes, after_writes, List.nil_append]
    exact ((frames_run _ _).2).trans (congrArg Prod.snd (b.run_plan v v₀))
  size b h1 h2 := by
    have h := b.length_bound h1 h2
    have hc := b.cp
    have hb := b.bp
    change (b.state Block.zeros).length ≤ 2200 * b.C.toNat ^ 3 * b.B.toNat
    zify
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    exact h
  assigns b v h1 h2 := by
    have h := b.writes_bound [v] h1 h2
    have hc := b.cp
    have hb := b.bp
    change nAssign (Request.ops (b.plan v)) ≤ 332 * b.C.toNat * b.B.toNat
    rw [Request.ops, nAssign_append, nAssign_writes]
    zify
    rw [frames_assigns, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    simpa [Request.writes, Request.cost, Block.plans] using h
  reports b v _ _ := by
    change nReport (Request.ops (b.plan v)) ≤ b.C.toNat
    rw [Request.ops, nReport_append, nReport_writes, frames_reports]
    simp only [Block.plan, b.sweep_count, zero_add, le_refl]

end RangeLIS.Lower.Whole
