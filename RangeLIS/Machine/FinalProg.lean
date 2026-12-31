import RangeLIS.Machine.RecFinal
import RangeLIS.Machine.HeapRun

/-!
# The two programs of the final theorem

`initV`: gets `(array, (B, E))`, makes the structure `Worst.build corridor` with the period `E`, and returns its code. `B` is not used.
`progV`: gets `(state, operation)`, looks at the tag of the operation, runs `Worst.assign corridor` or `Worst.query corridor`, and returns `(new state, answer)`; the
answer to an assignment is `0`, the state after a query is the state before.

`programs_ok`: one constant `κ` such that, on every machine setting with `W = L`, `Slow 1`, `Room κ`, both do this in `L κ (c + 1)` steps, where `c` is the number of
counted steps of the Lean program, **if** the conditions `BuildSafe`, `AssignSafe`, `QuerySafe` hold and `c ≤ lim`. (Nothing about heaps, bounds for `c`, or space.)

The size of the constants: `κ ≤ 10 ^ 34`, and all numbers in the two programs are at most `2 ^ 200` (`init_fits`, `prog_fits`). The kernel computes both. So a word size of about a thousand bits has
room for them.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

namespace RangeLIS.Machine.Top

open V RangeLIS.Corridor
open Final (Op cell listOf)

/-! ### The programs -/

noncomputable def buildV : V := seq (both (path [false]) (path [true])) (C.RangeLIS.Machine.buildT.code (lK := stateK))
noncomputable def assignV : V := seq (both (path [false]) (both (path [true, false]) (path [true, true]))) (C.RangeLIS.Machine.assignT.code (lK := stateK))
noncomputable def queryV : V := seq (both (path [false]) (both (path [true, false]) (path [true, true]))) (C.RangeLIS.Machine.queryT.code)

/-- `(array, (B, E))` to the state. -/
noncomputable def initV : V := seq (seq (both (both (path [true, true]) (quote (int 0))) (path [false])) buildV) fst
/-- `(state, (0, (x, v)))` to `(new state, 0)`. -/
noncomputable def assignPart : V := seq (seq (both (path [false]) (path [true, true])) assignV) (both fst (quote (int 0)))
/-- `(state, (1, (l, r)))` to `(state, answer)`. -/
noncomputable def queryPart : V := both (path [false]) (seq (seq (both (path [false]) (path [true, true])) queryV) fst)
noncomputable def progV : V := seq (both (path [true, false]) ident) (branch queryPart assignPart)

/-! ### Trees -/

/-- The value as a tree of `Statement.lean`. -/
def tree : V → Final.Tree
  | int z => .num z
  | pair a b => .pair (tree a) (tree b)

@[simp] theorem tree_val : ∀ v : V, (tree v).val = v
  | int _ => rfl
  | pair a b => congrArg₂ pair (tree_val a) (tree_val b)

/-- All numbers in the tree are at most `2 ^ 200`. By the recursor, so that the kernel can compute it for the programs: their trees have 25 million pairs, but only some thousand different ones. -/
noncomputable def numsOk (v : V) : Bool := V.rec (fun z => Nat.ble z.natAbs (2 ^ 200)) (fun _ _ x y => Bool.rec false y x) v

theorem tree_fits {L : ℕ} (hL : 201 ≤ L) : ∀ v : V, numsOk v = true → (tree v).Fits L
  | int z, h => (Nat.le_of_ble_eq_true h).trans_lt (Nat.pow_lt_pow_right (by norm_num) hL)
  | pair a b, h => by
    change (Bool.rec false (numsOk b) (numsOk a) : Bool) = true at h
    cases ha : numsOk a <;> rw [ha] at h
    · cases h
    · exact ⟨tree_fits hL a ha, tree_fits hL b h⟩

noncomputable def init : Final.Tree := tree initV
noncomputable def prog : Final.Tree := tree progV

/-- **The programs fit into words of 201 bits.** -/
theorem init_fits {L : ℕ} (hL : 201 ≤ L) : init.Fits L := tree_fits hL initV (by decide +kernel)
theorem prog_fits {L : ℕ} (hL : 201 ≤ L) : prog.Fits L := tree_fits hL progV (by decide +kernel)

/-! ### The input -/

theorem cell_code {σ : Setting} {v : Option ℤ} (h : ∀ y, v = some y → σ.fits y) : (Ty.opt (Ty.int σ)).R 0 v (cell v).val := by
  cases v with
  | none => rfl
  | some y => exact ⟨_, rfl, rfl, h y rfl⟩

theorem arr_code {σ : Setting} : ∀ {a : _root_.RangeLIS.Arr}, (∀ y, some y ∈ a → σ.fits y) → ArrR σ a (listOf (a.map cell)).val
  | [], _ => rfl
  | v :: a, h => ⟨_, _, rfl, cell_code fun y e => h y (by simp [e]), arr_code fun y hy => h y (by simp [hy])⟩

/-! ### Time -/

theorem time_le {L κ k K d c t : ℕ} (hL : 1 ≤ L) (h : k + K + d ≤ κ) (ht : t ≤ L * (k + K * c) + d) : t ≤ L * (κ * (c + 1)) := by
  have h1 : d ≤ L * d := Nat.le_mul_of_pos_left d hL
  have h2 : k + K * c + d ≤ κ * (c + 1) := by nlinarith [Nat.mul_le_mul_right (c + 1) h, Nat.zero_le ((k + d) * c)]
  have h3 := Nat.mul_le_mul_left L h2
  rw [Nat.mul_add] at h3
  omega

/-- What the two programs `I` (preprocessing) and `P` (one operation) do, with the constant `κ`. Everything after this file uses only this, so other programs can be put in. -/
structure Right (I P : V) (κ : ℕ) (σ : Setting) : Prop where
  build : ∀ (E B : ℕ) (a : _root_.RangeLIS.Arr), σ.fits E → (∀ y, some y ∈ a → σ.fits y) → BuildSafe σ (some E) a →
    let r := Worst.build corridor (Wrap.fixed E) (Worst.phiS 149) a
    r.cost ≤ σ.lim → ∃ w, StateR σ r.val w ∧ Ev σ I (pair (listOf (a.map cell)).val (pair (int B) (int E))) w (σ.L * (κ * (r.cost + 1)))
  assign : ∀ (W : Worst.State corridor) (x : ℕ) (v : Option ℤ) (w : V), StateR σ W w → σ.fits x → (∀ y, v = some y → σ.fits y) → AssignSafe σ W x v →
    let r := Worst.assign corridor W x v
    r.cost ≤ σ.lim → ∃ w', StateR σ r.val w' ∧ Ev σ P (pair w (Op.assign x v).tree.val) (pair w' (int 0)) (σ.L * (κ * (r.cost + 1)))
  query : ∀ (W : Worst.State corridor) (l r : ℕ) (w : V), StateR σ W w → σ.fits l → σ.fits r → QuerySafe σ W l r →
    let q := Worst.query corridor W l r
    q.cost ≤ σ.lim → Ev σ P (pair w (Op.query l r).tree.val) (pair w (int q.val)) (σ.L * (κ * (q.cost + 1)))

theorem build_ok : ∃ k K Q : ℕ, k + K + Q ≤ 10 ^ 33 ∧ ∀ σ : Setting, σ.W = σ.L → σ.Slow 1 → σ.Room Q → ∀ (o : Option ℕ) (a : _root_.RangeLIS.Arr) (uo ua : V), (Ty.opt (Ty.nat σ)).R 0 o uo →
    ArrR σ a ua → BuildSafe σ o a → let r := Worst.build corridor (perOf o) (Worst.phiS 149) a
    r.cost ≤ σ.lim → ∃ v, StateR σ r.val v ∧ Ev σ buildV (pair uo ua) (pair v (int r.cost)) (σ.L * (k + K * r.cost)) := by
  refine ⟨6 + 6 + 3 + C.RangeLIS.Machine.buildT.k + 2, C.RangeLIS.Machine.buildT.req (lK := stateK), C.RangeLIS.Machine.buildT.room (lK := stateK), by decide +kernel, ?_⟩
  intro σ whole slow room o a uo ua ho ha safe r le
  have h := C.RangeLIS.Machine.buildT.cert whole slow o a (lK := stateK) room (n := (buildT o a).cost)
    (Cert.input (u := pair uo ua) [false] rfl ho) (Cert.input [true] rfl ha) le_rfl (le_max_left _ _) safe
  rw [← whole]
  exact h.run le

theorem assign_ok : ∃ k K Q : ℕ, k + K + Q ≤ 10 ^ 33 ∧ ∀ σ : Setting, σ.W = σ.L → σ.Slow 1 → σ.Room Q → ∀ (W : Worst.State corridor) (x : ℕ) (v : Option ℤ) (w uv : V),
    StateR σ W w → σ.fits x → (Ty.opt (Ty.int σ)).R 0 v uv → AssignSafe σ W x v → let r := Worst.assign corridor W x v
    r.cost ≤ σ.lim → ∃ w', StateR σ r.val w' ∧ Ev σ assignV (pair w (pair (int x) uv)) (pair w' (int r.cost)) (σ.L * (k + K * r.cost)) := by
  refine ⟨6 + (9 + 9 + 3) + 3 + C.RangeLIS.Machine.assignT.k + 2, C.RangeLIS.Machine.assignT.req (lK := stateK), C.RangeLIS.Machine.assignT.room (lK := stateK), by decide +kernel, ?_⟩
  intro σ whole slow room W x v w uv hw hx hv safe r le
  have h := C.RangeLIS.Machine.assignT.cert whole slow (WState.of W) x v (lK := stateK) room (n := (assignT (WState.of W) x v).cost)
    (Cert.input (u := pair w (pair (int x) uv)) [false] rfl hw) (Cert.input [true, false] rfl ⟨rfl, hx⟩) (Cert.input [true, true] rfl hv)
    le_rfl ((le_max_left _ _).trans (le_max_right _ _)) safe
  have e : r = ⟨(assignT (WState.of W) x v).val.to, (assignT (WState.of W) x v).cost⟩ := assign_eq (WState.of W) x v
  rw [e] at le ⊢
  rw [← whole]
  exact h.run le

theorem query_ok : ∃ k K : ℕ, k + K ≤ 10 ^ 33 ∧ ∀ σ : Setting, σ.W = σ.L → σ.Slow 1 → ∀ (W : Worst.State corridor) (l r : ℕ) (w : V), StateR σ W w → σ.fits l → σ.fits r →
    QuerySafe σ W l r → let q := Worst.query corridor W l r
    q.cost ≤ σ.lim → Ev σ queryV (pair w (pair (int l) (int r))) (pair (int q.val) (int q.cost)) (σ.L * (k + K * q.cost)) := by
  refine ⟨6 + (9 + 9 + 3) + 3 + C.RangeLIS.Machine.queryT.k + 2, C.RangeLIS.Machine.queryT.req, by decide +kernel, ?_⟩
  intro σ whole slow W l r w hw hl hr safe q le
  have h := C.RangeLIS.Machine.queryT.cert slow (WState.of W) l r (lK := stateK) (n := (queryT (WState.of W) l r).cost)
    (Cert.input (u := pair w (pair (int l) (int r))) [false] rfl hw) (Cert.input [true, false] rfl ⟨rfl, hl⟩) (Cert.input [true, true] rfl ⟨rfl, hr⟩)
    le_rfl ((le_max_right _ _).trans (le_max_right _ _)) safe
  rw [← whole]
  obtain ⟨_, ⟨rfl, _⟩, ev⟩ := h.run le
  exact ev

/-- The constant of the state is small, too. -/
theorem stateK_le : stateK ≤ 10 ^ 33 := by decide +kernel

/-- **The two programs are right.** -/
theorem programs_ok : ∃ κ : ℕ, κ ≤ 10 ^ 34 ∧ ∀ σ : Setting, σ.W = σ.L → σ.Slow 1 → σ.Room κ → Right initV progV κ σ := by
  obtain ⟨k₁, K₁, Q₁, b₁, h₁⟩ := build_ok
  obtain ⟨k₂, K₂, Q₂, b₂, h₂⟩ := assign_ok
  obtain ⟨k₃, K₃, b₃, h₃⟩ := query_ok
  refine ⟨k₁ + K₁ + Q₁ + (k₂ + K₂ + Q₂) + (k₃ + K₃) + 100, by omega, fun σ whole slow room => ?_⟩
  have L1 : 1 ≤ σ.L := by have := σ.pos; omega
  constructor
  · intro E B a hE ha safe r le
    obtain ⟨w, hw, ev⟩ := h₁ σ whole slow (room.mono (by omega)) (some E) a (pair (int E) (int 0)) _ ⟨_, rfl, rfl, hE⟩ (arr_code ha) safe le
    change Ev σ buildV _ _ (σ.L * (k₁ + K₁ * r.cost)) at ev
    refine ⟨w, hw, ((((((Ev.path [true, true] _ rfl).both (Ev.quote (int 0) _)).both (Ev.path [false] _ rfl)).seq ev).seq Ev.fst)).mono ?_⟩
    exact time_le (k := k₁) (K := K₁) (d := 60) L1 (by omega) (by simp only [List.length_cons, List.length_nil]; omega)
  · intro W x v w hw hx hv safe r le
    obtain ⟨w', hw', ev⟩ := h₂ σ whole slow (room.mono (by omega)) W x v w _ hw hx (cell_code hv) safe le
    change Ev σ assignV _ _ (σ.L * (k₂ + K₂ * r.cost)) at ev
    refine ⟨w', hw', (((Ev.path [true, false] (pair w (Op.assign x v).tree.val) rfl).both Ev.ident).seq (Ev.branch_false
      ((((Ev.path [false] _ rfl).both (Ev.path [true, true] _ rfl)).seq ev).seq (Ev.fst.both (Ev.quote (int 0) _))))).mono ?_⟩
    exact time_le (k := k₂) (K := K₂) (d := 80) L1 (by omega) (by simp only [List.length_cons, List.length_nil]; omega)
  · intro W l r w hw hl hr safe q le
    have ev := h₃ σ whole slow W l r w hw hl hr safe le
    change Ev σ queryV _ _ (σ.L * (k₃ + K₃ * q.cost)) at ev
    refine (((Ev.path [true, false] (pair w (Op.query l r).tree.val) rfl).both Ev.ident).seq (Ev.branch_true (by rintro ⟨⟩)
      ((Ev.path [false] _ rfl).both ((((Ev.path [false] _ rfl).both (Ev.path [true, true] _ rfl)).seq ev).seq Ev.fst)))).mono ?_
    exact time_le (k := k₃) (K := K₃) (d := 80) L1 (by omega) (by simp only [List.length_cons, List.length_nil]; omega)

end RangeLIS.Machine.Top
