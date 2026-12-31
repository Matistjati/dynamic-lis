import RangeLIS.Machine.SpaceAssign
import RangeLIS.Machine.FinalParts
import RangeLIS.Corridor.CellsMain

/-!
# The parts of a state whose trees are small

Arrays, lists and numbers are stored without sharing, so the number of pairs in the tree of their code is a good bound for what they reach: at most a constant for each entry (`pairs_array`, `pairs_list`).
`state_words`: the code of a state is a list of eight words; those that are not the snapshot and not the job reach together at most `10 n + 3 E + 7` pairs. The snapshot is not bounded in this way: its tree is
quadratic , because the versions of the switch trees share.
-/

set_option autoImplicit false

unseal RangeLIS.Machine.C.RangeLIS.Machine.Tr.ty RangeLIS.Machine.C.RangeLIS.Machine.Tr.R
unseal RangeLIS.Machine.C.RangeLIS.Machine.WState.ty RangeLIS.Machine.C.RangeLIS.Machine.WState.R
unseal RangeLIS.Machine.C.RangeLIS.Corridor.Worst.Lists.ty RangeLIS.Machine.C.RangeLIS.Corridor.Worst.Lists.R

namespace RangeLIS.Machine.Space

open V RangeLIS.Corridor
open Final (Heap)
open Sim

variable {σ : Setting} {α : Type} {A : Ty α} {m c : ℕ}

theorem pairs_nat {a : ℕ} {v : V} (h : (Ty.nat σ).R m a v) : v.pairs ≤ 0 := by rw [h.1]; exact le_rfl

theorem pairs_opt : ∀ {o : Option ℤ} {v : V}, (Ty.opt (Ty.int σ)).R m o v → v.pairs ≤ 1
  | none, v, h => by rw [show v = int 0 from h]; exact Nat.zero_le _
  | some _, _, ⟨_, rfl, h⟩ => by rw [h.1]; exact le_rfl

theorem pairs_list (hA : ∀ a v, A.R m a v → v.pairs ≤ c) : ∀ (l : List α) (v : V), (Ty.list A).R m l v → v.pairs ≤ (c + 1) * l.length
  | [], v, h => by rw [show v = int 0 from h]; exact Nat.zero_le _
  | x :: l, _, ⟨a, b, rfl, h1, h2⟩ => by
    have := hA x a h1
    have := pairs_list hA l b h2
    simp only [V.pairs, List.length_cons, Nat.mul_add] at *
    omega

theorem pairs_tr (hA : ∀ a v, A.R m a v → v.pairs ≤ c) : ∀ (t : Machine.Tr α) (v : V), C.RangeLIS.Machine.Tr.R σ A m t v → v.pairs + 2 ≤ (c + 3) * t.list.length
  | .leaf a, v, h => by
    simp only [C.RangeLIS.Machine.Tr.R] at h
    obtain ⟨w, rfl, h⟩ := h
    have := hA a w h
    simp only [V.pairs, Machine.Tr.list, List.length_cons, List.length_nil]
    omega
  | .node l r, v, h => by
    simp only [C.RangeLIS.Machine.Tr.R] at h
    obtain ⟨w, w', rfl, h1, h2⟩ := h
    have := pairs_tr hA l w h1
    have := pairs_tr hA r w' h2
    simp only [V.pairs, Machine.Tr.list, List.length_append, Nat.mul_add] at *
    omega

theorem pairs_array (hA : ∀ a v, A.R m a v → v.pairs ≤ c) (a : Array α) (v : V) (h : (Ty.array σ A).R m a v) : v.pairs ≤ (c + 3) * a.size + 2 := by
  obtain ⟨_, ⟨k, t⟩, ⟨_, h1⟩, u, w, rfl, h2, h3⟩ := h
  have := pairs_nat h2
  cases t with
  | none => rw [show w = int 0 from h3]; simp only [V.pairs]; omega
  | some t =>
    obtain ⟨w, rfl, h3⟩ := h3
    have h4 := pairs_tr hA t w h3
    rw [show t.list = a.toList from h1.2, Array.length_toList] at h4
    simp only [V.pairs]
    omega

theorem pairs_log : ∀ (o : ℕ × Option ℤ) (v : V), (Ty.prod (Ty.nat σ) (Ty.opt (Ty.int σ))).R m o v → v.pairs ≤ 2 := by
  rintro o _ ⟨a, b, rfl, h1, h2⟩
  have := pairs_nat h1
  have := pairs_opt h2
  simp only [V.pairs]
  omega

theorem pairs_lists {n : ℕ} {ro rn : List (ℕ × Option ℤ)} {L : Worst.Lists} (h : L.Inv n ro rn) {v : V} (r : (C.RangeLIS.Corridor.Worst.Lists.ty σ).R m L v) : v.pairs ≤ 5 * n + 5 := by
  have e1 := Cells.changed_le h.nodupOld h.memOld
  have e2 := Cells.changed_le h.nodupNew h.memNew
  have e3 := h.size
  obtain ⟨old, new, stamp, gen⟩ := L
  obtain ⟨a, b, c, d, rfl, h1, h2, h3, h4⟩ := r
  have k1 := pairs_list (c := 0) (fun _ _ => pairs_nat) _ _ h1
  have k2 := pairs_list (c := 0) (fun _ _ => pairs_nat) _ _ h2
  have k3 := pairs_array (c := 0) (fun _ _ => pairs_nat) _ _ h3
  have k4 := pairs_nat h4
  simp only [V.pairs] at *
  omega

/-- What is known about the numbers in a state after `ops`. -/
theorem state_inv (a₀ : _root_.RangeLIS.Arr) {n E : ℕ} (hn : a₀.length = n) (hE : 1 ≤ E) (ops : List (ℕ × Option ℤ)) :
    Worst.Inv (S := corridor) (Phi 149) E (Worst.share a₀.length E (Phi 149 a₀.length)) a₀ ops (Top.stateOf E a₀ ops) :=
  Worst.run_inv corridor_good a₀ hE (Wrap.fixed_val E _) (Worst.phiS_val 149 _) ops

/-- **The code of a state**: the trees of the snapshot and of the job, and six small trees. -/
theorem state_words {a₀ : _root_.RangeLIS.Arr} {n E : ℕ} (hn : a₀.length = n) (hE : 1 ≤ E) {ops : List (ℕ × Option ℤ)} {w : V} (h : StateR σ (Top.stateOf E a₀ ops) w) :
    ∃ vI vA vL vl vJ vP : V, w = pair vI (pair vA (pair vL (pair vl (pair vJ (pair vP (pair (int (Worst.share n E (Phi 149 n) : ℕ)) (int (ops.length % E : ℕ)))))))) ∧
      vA.pairs + vL.pairs + vP.pairs ≤ 9 * n + 7 ∧ vl.pairs ≤ 3 * E ∧
      (Ty.later σ stateK ((Snap.ty σ).prod (Ty.list (Ty.opt (Ty.int σ))))).R 0 (Top.stateOf E a₀ ops).job vJ := by
  have I := state_inv a₀ hn hE ops
  subst hn
  unfold StateR at h
  generalize Top.stateOf E a₀ ops = W at I h ⊢
  obtain ⟨inst, arr, L, log, job, period, budget, age⟩ := W
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := I
  simp only at i2 i3 i4 i6 i7 i8
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have k1 := pairs_array (c := 1) (fun _ _ => pairs_opt) _ _ h1
  have k2 := pairs_lists i3 h2
  have k3 := pairs_list (fun _ _ => pairs_log _ _) _ _ h3
  have k5 := pairs_nat h5
  have e1 : arr.size = a₀.length := by rw [i2]; simp [Wrap.length_ops]
  have e2 : log.length ≤ E := by
    have h := congrArg List.length i4
    rw [List.length_reverse, Wrap.length_drop_snapAt] at h
    exact h.le.trans (Nat.mod_lt _ hE).le
  rw [h6.1, h7.1, i7, i8]
  dsimp only at k1 k2 k3 k5
  exact ⟨v0, v1, v2, v3, v4, v5, rfl, by omega, by omega, h4⟩

end RangeLIS.Machine.Space
