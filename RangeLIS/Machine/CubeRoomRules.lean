import RangeLIS.Machine.SpaceLogic
import RangeLIS.Machine.ArrRules
import RangeLIS.Machine.HeapRun

/-!
# More rules for what words reach

For a program part whose code does not matter: `HT.on`, `HT.app` (a closure is called), `HT.pr`; for a way into a word of which only the reach is known: `HT.path_reach`; `HT.eq` for a comparison of two known numbers.
`pairs_list`, `pairs_array`: lists and arrays are stored without sharing, so their trees have at most a constant number of pairs for each entry.

`rep_pair`, `open_pair`, `steps_det`, `HT.runs` and `pairs_…` are also in `SpaceTree.lean` and `SpaceOp.lean`. They are repeated here, because those files import the program of the first theorem.
-/

set_option autoImplicit false

unseal RangeLIS.Machine.C.RangeLIS.Machine.Tr.ty RangeLIS.Machine.C.RangeLIS.Machine.Tr.R

namespace RangeLIS.Machine.CubeRoom

open V State Space
open Final (Heap)
open Final.Word
open Sim

variable {σ : Setting} {M : Final.Machine} {T : ℕ} {h h' : Heap} {w d : Final.Word} {x y : V} {a b c f : V} {P Q A B : Pr} {S S' S₁ S₂ : ℕ}

namespace HT

theorem up (h : HT M T c P (.reach S)) (le : S ≤ S') : HT M T c P (.reach S') := h.weaken (fun _ _ => id) fun _ _ i => i.le le

theorem fst_reach : HT M T Machine.fst (.reach S) (.reach S) := fun h cw x k f d rc hx fin => by
  obtain ⟨r, e, fin'⟩ := HT.prim_step d rc fin
  cases x with
  | num z => simp [Final.prim, Final.State.get, Final.Heap.at] at e
  | ptr a =>
    obtain ⟨F, y, h1, h2, h3, h4⟩ := id hx
    obtain ⟨u, v, h5, _⟩ := h2 a (h3 a rfl)
    have : some u = some r := by rw [← e]; simp [Final.prim, Final.State.get, Final.Heap.at, h5]
    cases this
    exact ⟨h, _, r, Ext.refl _, (Rch.parts h5 hx).1, fin'⟩

theorem snd_reach : HT M T Machine.snd (.reach S) (.reach S) := fun h cw x k f d rc hx fin => by
  obtain ⟨r, e, fin'⟩ := HT.prim_step d rc fin
  cases x with
  | num z => simp [Final.prim, Final.State.get, Final.Heap.at] at e
  | ptr a =>
    obtain ⟨F, y, h1, h2, h3, h4⟩ := id hx
    obtain ⟨u, v, h5, _⟩ := h2 a (h3 a rfl)
    have : some v = some r := by rw [← e]; simp [Final.prim, Final.State.get, Final.Heap.at, h5]
    cases this
    exact ⟨h, _, r, Ext.refl _, (Rch.parts h5 hx).2, fin'⟩

/-- A part of a word reaches at most what the word reaches. -/
theorem path_reach : ∀ p : List Bool, HT M T (path p) (.reach S) (.reach S)
  | [] => HT.ident
  | [false] => fst_reach
  | [true] => snd_reach
  | false :: q :: p => fst_reach.seq (path_reach (q :: p))
  | true :: q :: p => snd_reach.seq (path_reach (q :: p))

/-- A program that is not looked into, on a word of which the reach is known. -/
theorem on (h : HT M T a P (.reach S)) : HT M T (Machine.seq a c) P (.reach (S + c.pairs + 3 * T)) := h.seq (HT.box_pr fun _ _ => id)

theorem pr (ha : HT M T a P (.reach S₁)) (hb : HT M T b P (.reach S₂)) : HT M T (Machine.both a b) P (.reach (S₁ + S₂ + 1)) :=
  (ha.both hb).weaken (fun _ _ => id) fun _ _ i => let ⟨_, _, _, k1, k2, k3, k4⟩ := i; show Rch _ _ _ from k1 ▸ Rch.pair k2 k3 k4

/-- A closure is called: what comes back reaches at most what the closure and the argument reach, and three pairs for each step. The environment of the caller is not in it. -/
theorem app (hf : HT M T f P (.reach S₁)) (ha : HT M T a P (.reach S₂)) : HT M T (Machine.seq (Machine.both f a) call) P (.reach (S₁ + S₂ + 2 + 3 * T)) :=
  up (on (pr hf ha)) (by simp only [call, V.pairs]; omega)

/-- Arithmetic with known numbers. If the result does not fit into a word, the run does not end, and nothing is claimed. -/
theorem bin {o : ℕ} {p q r : ℤ} (ho : 3 ≤ o ∧ o ≤ 8) (e : Final.arith o p q = some r) (ha : HT M T a P (.num p)) (hb : HT M T b P (.num q)) : HT M T (Rule.bin o a b) P (.num r) :=
  (ha.both hb).seq fun h cw x k f d rc hx fin => by
    obtain ⟨v, e', fin'⟩ := HT.prim_step d rc fin
    obtain ⟨p', _, _, rfl, h1, rfl, rfl⟩ := hx
    have o0 : o ≠ 0 := by omega
    have o1 : (o : ℤ) ≠ 1 := by omega
    have o2 : (o : ℤ) ≠ 2 := by omega
    have o3 : (o : ℤ) ≠ 9 := by omega
    have o4 : (o : ℤ) ≠ 10 := by omega
    have : num r = v := by
      by_cases hz : r.natAbs < 2 ^ M.L
      · simpa [Final.prim, Final.State.get, Final.Heap.at, h1, e, o0, o1, o2, o3, o4, hz] using e'
      · simp [Final.prim, Final.State.get, Final.Heap.at, h1, e, o0, o1, o2, o3, o4, hz] at e'
    exact ⟨h, _, v, Ext.refl _, this.symm, fin'⟩

theorem eq {p q : ℤ} (ha : HT M T a P (.num p)) (hb : HT M T b P (.num q)) : HT M T (Machine.seq (Machine.both a b) (prim 8)) P (.num (if p = q then 1 else 0)) :=
  bin (o := 8) (by omega) rfl ha hb

theorem branch_ne {z : ℤ} (hz : z ≠ 0) (ha : HT M T a B Q) : HT M T (Machine.branch a b) (.pair (.num z) B) Q := fun h cw x k f d rc hx fin => by
  obtain ⟨p, _, _, rfl, h1, rfl, q, u, v, rfl, h2, h3, h4⟩ := rc
  obtain ⟨p', _, y, rfl, h5, rfl, h7⟩ := hx
  exact ha d h3 h7 (fin.step d.busy (by simp [Final.step, Final.State.get, Final.Heap.at, h1, h2, h5, hz]))

variable {F : Pr}

/-- Of two cases, the first. -/
theorem sw_zero (ha : HT M T a (.pair (.pair (.num 0) F) B) Q) : HT M T (sw 0 [a, b]) (.pair (.pair (.num 0) F) B) Q :=
  HT.seq (HT.both (eq (p := 0) (q := 0) (HT.path_false HT.path_fst) HT.const) HT.ident) (branch_ne one_ne_zero ha)

/-- Of two cases, the second. -/
theorem sw_one (hb : HT M T b (.pair (.pair (.num 1) F) B) Q) : HT M T (sw 0 [a, b]) (.pair (.pair (.num 1) F) B) Q :=
  HT.seq (HT.both (eq (p := 1) (q := 0) (HT.path_false HT.path_fst) HT.const) HT.ident) (HT.branch_zero hb)

/-- Of two cases, any. -/
theorem sw_any (ha : HT M T a P Q) (hb : HT M T b P Q) : HT M T (sw 0 [a, b]) P Q := HT.seq (HT.both HT.any HT.ident) (HT.branch ha hb)

/-- A case distinction, if of the value only the reach is known. -/
theorem cases_reach {cc : V} (hc : HT M T cc P (.reach S)) (ha : HT M T a (.pair (.reach S) P) Q) (hb : HT M T b (.pair (.reach S) P) Q) : HT M T (Rule.cases cc a b) P Q :=
  (hc.both HT.ident).seq ((HT.fst.both HT.ident).seq (HT.branch ha hb))

/-- The program of `m >>= f`: `a` for `m`, then `b` for `f` in an environment with the result of `m` in front. The count is not looked at. -/
theorem bind (ha : HT M T a P A) (hb : HT M T b (.pair A P) (.pair B .any)) : HT M T (Machine.seq (Machine.both a ident) (Machine.seq (Machine.both b c) Rule.addCost)) P (.pair B .any) :=
  (ha.both HT.ident).seq ((hb.both HT.any).seq HT.addCost)

/-- The program of `tick`, and of a result with a count. -/
theorem tick (hb : HT M T b P (.pair B .any)) : HT M T (Machine.seq (Machine.both b c) Rule.addCost) P (.pair B .any) := (hb.both HT.any).seq HT.addCost

/-- A rule for the whole run. -/
theorem runs (hc : HT M T c P Q) {p v : Final.Word} {t : ℕ} (rp : Rep h p c) (hx : P.P h w) (r : RunsT M t h p w h' v) (ht : t ≤ T) : Q.P h' v ∧ Ext h h' := by
  obtain ⟨c', z, e⟩ := r
  obtain ⟨h'', c'', u, ex, q, m, _, e'⟩ := hc (k := num 0) (f := ⟨h', false, c', v, num z⟩) ⟨rfl, z, rfl⟩ rp hx ⟨t, ht, e⟩
  rw [steps_stay] at e'
  cases e'
  exact ⟨q, ex⟩

end HT

/-! ### Trees and words -/

/-- If `seq a b` returns `z`, and `a` returns `y`, then `b` returns `z` on `y`. -/
theorem ev_of_seq {z : V} {t t' : ℕ} (h : Ev σ a x y t) (h' : Ev σ (seq a b) x z t') : ∃ j, (step σ)^[j] (run b y (int 0)) = ret z (int 0) := by
  obtain ⟨m, _, e⟩ := h (pair (pair (int 0) b) (int 0))
  obtain ⟨m', _, e'⟩ := h' (int 0)
  have e1 : (step σ)^[m + 1 + 1] (run (seq a b) x (int 0)) = run b y (int 0) := by
    rw [iter_succ]
    exact iter_add _ (r := ret y (pair (pair (int 0) b) (int 0))) e rfl
  refine ⟨m', ?_⟩
  rw [← e1, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, e', iter_fix rfl]

theorem join (i : (Pr.pair (.tree x S) (.tree y S')).P h w) : (Pr.tree (V.pair x y) (S + S' + 1)).P h w := by
  obtain ⟨a, u, v, rfl, h1, ⟨h2, h3⟩, h4, h5⟩ := i
  exact ⟨⟨a, u, v, rfl, h1, h2, h4⟩, Rch.pair h1 h3 h5⟩

theorem split (i : (Pr.tree (V.pair x y) S).P h w) : (Pr.pair (.tree x S) (.tree y S)).P h w := by
  obtain ⟨⟨a, u, v, rfl, h1, h2, h4⟩, r⟩ := i
  exact ⟨a, u, v, rfl, h1, ⟨h2, (Rch.parts h1 r).1⟩, h4, (Rch.parts h1 r).2⟩

theorem to_any (i : A.P h w) : Pr.any.P h w := A.rch i

theorem of_num {z : ℤ} (i : (Pr.num z).P h w) : (Pr.tree (int z) 0).P h w := ⟨i, i ▸ Rch.num z⟩

theorem pair_mono {B C D E : Pr} (h1 : ∀ h w, B.P h w → D.P h w) (h2 : ∀ h w, C.P h w → E.P h w) (i : (Pr.pair B C).P h w) : (Pr.pair D E).P h w :=
  let ⟨a, u, v, k1, k2, k3, k4⟩ := i; ⟨a, u, v, k1, k2, h1 _ _ k3, h2 _ _ k4⟩

theorem rep_pair {B C : Pr} (r : Rep h w (pair x y)) (hB : ∀ u, Rep h u x → B.P h u) (hC : ∀ u, Rep h u y → C.P h u) : (Pr.pair B C).P h w :=
  let ⟨a, u, v, h1, h2, h3, h4⟩ := r; ⟨a, u, v, h1, h2, hB u h3, hC v h4⟩

theorem open_pair {B C : Pr} (i : (Pr.pair B C).P h w) (r : Rep h w (pair x y)) : ∃ a u v, w = ptr a ∧ h[a]? = some (u, v) ∧ (B.P h u ∧ Rep h u x) ∧ C.P h v ∧ Rep h v y := by
  obtain ⟨a, u, v, rfl, h1, h2, h3⟩ := i
  obtain ⟨_, _, _, e, k1, k2, k3⟩ := r
  cases e
  cases h1.symm.trans k1
  exact ⟨a, u, v, rfl, h1, ⟨h2, k2⟩, h3, k3⟩

theorem steps_det {t t' : ℕ} {s : Final.State} {h₁ h₂ : Heap} {c₁ c₂ v₁ v₂ : Final.Word} {z₁ z₂ : ℤ} (e₁ : Final.steps M t s = some ⟨h₁, false, c₁, v₁, num z₁⟩)
    (e₂ : Final.steps M t' s = some ⟨h₂, false, c₂, v₂, num z₂⟩) : (⟨h₁, false, c₁, v₁, num z₁⟩ : Final.State) = ⟨h₂, false, c₂, v₂, num z₂⟩ := by
  rcases Nat.le_total t t' with le | le
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [steps_add, e₁] at e₂
    exact Option.some.inj ((steps_stay j).symm.trans e₂)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [steps_add, e₂] at e₁
    exact (Option.some.inj ((steps_stay j).symm.trans e₁)).symm

/-! ### The size of a tree -/

variable {α : Type} {E : Ty α} {m k : ℕ}

theorem pairs_nat {a : ℕ} {v : V} (h : (Ty.nat σ).R m a v) : v.pairs ≤ 0 := by rw [h.1]; exact le_rfl

theorem pairs_opt : ∀ {o : Option ℤ} {v : V}, (Ty.opt (Ty.int σ)).R m o v → v.pairs ≤ 1
  | none, v, h => by rw [show v = int 0 from h]; exact Nat.zero_le _
  | some _, _, ⟨_, rfl, h⟩ => by rw [h.1]; exact le_rfl

theorem pairs_list (hA : ∀ a v, E.R m a v → v.pairs ≤ k) : ∀ (l : List α) (v : V), (Ty.list E).R m l v → v.pairs ≤ (k + 1) * l.length
  | [], v, h => by rw [show v = int 0 from h]; exact Nat.zero_le _
  | x :: l, _, ⟨a, b, rfl, h1, h2⟩ => by
    have := hA x a h1
    have := pairs_list hA l b h2
    simp only [V.pairs, List.length_cons, Nat.mul_add] at *
    omega

theorem pairs_tr (hA : ∀ a v, E.R m a v → v.pairs ≤ k) : ∀ (t : Machine.Tr α) (v : V), C.RangeLIS.Machine.Tr.R σ E m t v → v.pairs + 2 ≤ (k + 3) * t.list.length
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

theorem pairs_array (hA : ∀ a v, E.R m a v → v.pairs ≤ k) (a : Array α) (v : V) (h : (Ty.array σ E).R m a v) : v.pairs ≤ (k + 3) * a.size + 2 := by
  obtain ⟨_, ⟨j, t⟩, ⟨_, h1⟩, u, w, rfl, h2, h3⟩ := h
  have := pairs_nat h2
  cases t with
  | none => rw [show w = int 0 from h3]; simp only [V.pairs]; omega
  | some t =>
    obtain ⟨w, rfl, h3⟩ := h3
    have h4 := pairs_tr hA t w h3
    rw [show t.list = a.toList from h1.2, Array.length_toList] at h4
    simp only [V.pairs]
    omega

/-- An entry of the log. -/
theorem pairs_op : ∀ (o : ℕ × ℤ) (v : V), (Ty.prod (Ty.nat σ) (Ty.int σ)).R m o v → v.pairs ≤ 1 := by
  rintro o _ ⟨a, b, rfl, h1, h2⟩
  have := pairs_nat h1
  rw [h2.1]
  simp only [V.pairs]
  omega

end RangeLIS.Machine.CubeRoom
