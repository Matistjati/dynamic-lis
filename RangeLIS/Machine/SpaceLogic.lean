import RangeLIS.Machine.SpaceBox
import RangeLIS.Machine.Later

/-!
# Rules for what the words of a value reach

`Pr`: a property of a word in a heap that stays true when the heap grows. `Pr.is w S`: it is the word `w` itself; `Pr.reach S`: it reaches at most `S` pairs; `Pr.pair`: a pair of words with such properties.
`HT M T c P Q`: in a run that ends within `T` steps, the program `c` on an argument with `P` returns a value with `Q`. There is one rule for each way to put programs together. For a part of the program whose code
we do not want to look at there are three: `HT.any` (nothing is claimed), `HT.reach` (at most: the argument, the code, three pairs for each step), and `HT.ev`, if a certificate says which tree it returns.

All this speaks only of runs that end: that they end, and in time, is known from the certificates of the whole program.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Space

open V State
open Final (Word Heap)
open Final.Word
open Sim

structure Pr where
  P : Heap → Word → Prop
  mono : ∀ {h h' : Heap} {w : Word}, Ext h h' → P h w → P h' w
  rch : ∀ {h : Heap} {w : Word}, P h w → ∃ S, Rch h w S

namespace Pr

def num (z : ℤ) : Pr := ⟨fun _ w => w = .num z, fun _ h => h, fun h => ⟨0, h ▸ Rch.num z⟩⟩
def any : Pr := ⟨fun h w => ∃ S, Rch h w S, fun e ⟨S, h⟩ => ⟨S, h.mono e⟩, id⟩
def reach (S : ℕ) : Pr := ⟨fun h w => Rch h w S, fun e h => h.mono e, fun h => ⟨S, h⟩⟩
def is (u : Word) (S : ℕ) : Pr := ⟨fun h w => w = u ∧ Rch h w S, fun e h => ⟨h.1, h.2.mono e⟩, fun h => ⟨S, h.2⟩⟩
def tree (y : V) (S : ℕ) : Pr := ⟨fun h w => Rep h w y ∧ Rch h w S, fun e h => ⟨h.1.mono e, h.2.mono e⟩, fun h => ⟨S, h.2⟩⟩
def pair (A B : Pr) : Pr := ⟨fun h w => ∃ a u v, w = ptr a ∧ h[a]? = some (u, v) ∧ A.P h u ∧ B.P h v,
  fun e ⟨a, u, v, h1, h2, h3, h4⟩ => ⟨a, u, v, h1, e _ _ h2, A.mono e h3, B.mono e h4⟩,
  fun ⟨a, u, v, h1, h2, h3, h4⟩ => let ⟨S, k⟩ := A.rch h3; let ⟨S', k'⟩ := B.rch h4; ⟨_, h1 ▸ Rch.pair h2 k k'⟩⟩
def or (A B : Pr) : Pr := ⟨fun h w => A.P h w ∨ B.P h w, fun e h => h.imp (A.mono e) (B.mono e), fun h => h.elim A.rch B.rch⟩

end Pr

/-- The run goes on to `f` within `T` steps. -/
def Fin (M : Final.Machine) (T : ℕ) (s f : Final.State) : Prop := ∃ m ≤ T, Final.steps M m s = some f

structure Done (f : Final.State) : Prop where
  ret : f.busy = false
  nil : ∃ z, f.stack = num z

variable {M : Final.Machine} {T : ℕ} {s s' f : Final.State} {a b c : V} {P Q R A B C D : Pr} {S : ℕ}

theorem Fin.step (h : Fin M T s f) (ne : s ≠ f) (e : Final.step M s = some s') : Fin M T s' f := by
  obtain ⟨m, hm, h⟩ := h
  cases m with
  | zero => exact absurd (Option.some.inj h) ne
  | succ m =>
    obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.1 (show (Final.step M s).bind _ = some f from h)
    cases h1.symm.trans e
    exact ⟨m, by omega, h2⟩

/-- There is a next step. -/
theorem Fin.next (h : Fin M T s f) (ne : s ≠ f) : ∃ s', Final.step M s = some s' ∧ Fin M T s' f := by
  obtain ⟨m, hm, h⟩ := h
  cases m with
  | zero => exact absurd (Option.some.inj h) ne
  | succ m =>
    obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.1 (show (Final.step M s).bind _ = some f from h)
    exact ⟨s₁, h1, m, by omega, h2⟩

theorem Done.busy (d : Done f) {h : Heap} {c x k : Word} : (⟨h, true, c, x, k⟩ : Final.State) ≠ f := fun e => by have := d.ret; subst e; cases this
theorem Done.frame (d : Done f) {h : Heap} {c x : Word} {a : ℕ} : (⟨h, false, c, x, ptr a⟩ : Final.State) ≠ f := fun e => by
  obtain ⟨z, hz⟩ := d.nil; subst e; cases hz

section
variable {h : Heap} {p q : ℕ} {c x k u v r : Word}

theorem step_seq (h1 : h[p]? = some (num 1, ptr q)) (h2 : h[q]? = some (u, v)) :
    Final.step M ⟨h, true, ptr p, x, k⟩ = some ⟨(push2 h (num 0) v k).1, true, u, x, (push2 h (num 0) v k).2⟩ := by
  simp [Final.step, Final.State.get, Final.Heap.at, h1, h2, push2]

theorem step_both (h1 : h[p]? = some (num 2, ptr q)) (h2 : h[q]? = some (u, v)) :
    Final.step M ⟨h, true, ptr p, x, k⟩ = some ⟨(push2 (Final.cons h v x).1 (num 1) (ptr h.size) k).1, true, u, x, (push2 (Final.cons h v x).1 (num 1) (ptr h.size) k).2⟩ := by
  simp [Final.step, Final.State.get, Final.Heap.at, h1, h2, push2, Final.cons]

theorem step_ret0 (h1 : h[p]? = some (ptr q, r)) (h2 : h[q]? = some (num 0, u)) : Final.step M ⟨h, false, c, x, ptr p⟩ = some ⟨h, true, u, x, r⟩ := by
  simp [Final.step, Final.State.get, Final.Heap.at, h1, h2]

theorem step_ret1 {q' : ℕ} (h1 : h[p]? = some (ptr q, r)) (h2 : h[q]? = some (num 1, ptr q')) (h3 : h[q']? = some (u, v)) :
    Final.step M ⟨h, false, c, x, ptr p⟩ = some ⟨(push2 h (num 2) x r).1, true, u, v, (push2 h (num 2) x r).2⟩ := by
  simp [Final.step, Final.State.get, Final.Heap.at, h1, h2, h3, push2]

theorem step_ret2 (h1 : h[p]? = some (ptr q, r)) (h2 : h[q]? = some (num 2, u)) :
    Final.step M ⟨h, false, c, x, ptr p⟩ = some ⟨(Final.cons h u x).1, false, c, (Final.cons h u x).2, r⟩ := by
  simp [Final.step, Final.State.get, Final.Heap.at, h1, h2]

end

/-- The program `c`, on an argument with `P`, returns a value with `Q`. -/
def HT (M : Final.Machine) (T : ℕ) (c : V) (P Q : Pr) : Prop := ∀ ⦃h : Heap⦄ ⦃cw x k : Word⦄ ⦃f : Final.State⦄, Done f → Rep h cw c → P.P h x → Fin M T ⟨h, true, cw, x, k⟩ f →
  ∃ h' c' v, Ext h h' ∧ Q.P h' v ∧ Fin M T ⟨h', false, c', v, k⟩ f

namespace HT

theorem weaken (h : HT M T c P Q) (h1 : ∀ h w, A.P h w → P.P h w) (h2 : ∀ h w, Q.P h w → B.P h w) : HT M T c A B := fun _ _ _ _ _ d rc hx fin =>
  let ⟨h', c', v, e, q, f⟩ := h d rc (h1 _ _ hx) fin
  ⟨h', c', v, e, h2 _ _ q, f⟩

theorem quote {v : V} : HT M T (quote v) P (.tree v v.pairs) := fun h cw x k f d rc _ fin => by
  obtain ⟨p, _, w, rfl, h1, rfl, h3⟩ := rc
  exact ⟨h, _, w, Ext.refl _, ⟨h3, Rch.tree h3⟩, fin.step d.busy (by simp [Final.step, Final.State.get, Final.Heap.at, h1]; rfl)⟩

theorem const {z : ℤ} : HT M T (Machine.quote (int z)) P (.num z) := quote.weaken (fun _ _ h => h) fun _ _ h => h.1

theorem seq (ha : HT M T a P Q) (hb : HT M T b Q R) : HT M T (Machine.seq a b) P R := fun h cw x k f d rc hx fin => by
  obtain ⟨p, _, _, rfl, h1, rfl, q, u, v, rfl, h2, h3, h4⟩ := rc
  have e0 : Ext h (push2 h (num 0) v k).1 := (Ext.cons _ _ _).trans (Ext.cons _ _ _)
  obtain ⟨h', c', y, e1, q1, fin⟩ := ha d (h3.mono e0) (P.mono e0 hx) (fin.step d.busy (step_seq h1 h2))
  have g1 := e1 _ _ (get_cons (Final.cons h (num 0) v).1 (Final.cons h (num 0) v).2 k)
  have g2 := e1 _ _ (Ext.cons _ _ k _ _ (get_cons h (num 0) v))
  obtain ⟨h'', c'', z, e2, q2, fin⟩ := hb (k := k) d (h4.mono (e0.trans e1)) q1 (fin.step d.frame (step_ret0 g1 g2))
  exact ⟨h'', c'', z, (e0.trans e1).trans e2, q2, fin⟩

theorem both (ha : HT M T a P A) (hb : HT M T b P B) : HT M T (Machine.both a b) P (.pair A B) := fun h cw x k f d rc hx fin => by
  obtain ⟨p, _, _, rfl, h1, rfl, q, u, v, rfl, h2, h3, h4⟩ := rc
  have g0 := get_cons h v x
  have st := step_both (M := M) (x := x) (k := k) h1 h2
  have e00 := Ext.cons h v x
  generalize (Final.cons h v x).1 = h₀ at g0 st e00
  have e' : Ext h₀ (push2 h₀ (num 1) (ptr h.size) k).1 := (Ext.cons _ _ _).trans (Ext.cons _ _ _)
  have e0 : Ext h (push2 h₀ (num 1) (ptr h.size) k).1 := e00.trans e'
  obtain ⟨h', c', y, e1, q1, fin⟩ := ha d (h3.mono e0) (P.mono e0 hx) (fin.step d.busy st)
  have g1 := e1 _ _ (get_cons (Final.cons h₀ (num 1) (ptr h.size)).1 (Final.cons h₀ (num 1) (ptr h.size)).2 k)
  have g2 := e1 _ _ (Ext.cons _ _ k _ _ (get_cons h₀ (num 1) (ptr h.size)))
  have g3 := e1 _ _ (e' _ _ g0)
  have e2 : Ext h' (push2 h' (num 2) y k).1 := (Ext.cons _ _ _).trans (Ext.cons _ _ _)
  obtain ⟨h'', c'', z, e3, q2, fin⟩ := hb (x := x) (k := (push2 h' (num 2) y k).2) d (h4.mono ((e0.trans e1).trans e2)) (P.mono ((e0.trans e1).trans e2) hx) (fin.step d.frame (step_ret1 g1 g2 g3))
  have g4 := e3 _ _ (get_cons (Final.cons h' (num 2) y).1 (Final.cons h' (num 2) y).2 k)
  have g5 := e3 _ _ (Ext.cons _ _ k _ _ (get_cons h' (num 2) y))
  have e4 := Ext.cons h'' y z
  exact ⟨(Final.cons h'' y z).1, c'', (Final.cons h'' y z).2, (((e0.trans e1).trans e2).trans e3).trans e4,
    ⟨h''.size, y, z, rfl, get_cons _ _ _, A.mono ((e2.trans e3).trans e4) q1, B.mono e4 q2⟩, fin.step d.frame (step_ret2 g4 g5)⟩

/-- Both ways are possible. -/
theorem branch (ha : HT M T a B Q) (hb : HT M T b B Q) : HT M T (Machine.branch a b) (.pair A B) Q := fun h cw x k f d rc hx fin => by
  obtain ⟨p, _, _, rfl, h1, rfl, q, u, v, rfl, h2, h3, h4⟩ := rc
  obtain ⟨p', t, y, rfl, h5, _, h7⟩ := hx
  have st : Final.step M ⟨h, true, ptr p, ptr p', k⟩ = some ⟨h, true, if t = num 0 then v else u, y, k⟩ := by simp [Final.step, Final.State.get, Final.Heap.at, h1, h2, h5]
  have fin := fin.step d.busy st
  by_cases ht : t = num 0
  · rw [ite_eq_left ht] at fin; exact hb d h4 h7 fin
  · rw [ite_eq_right ht] at fin; exact ha d h3 h7 fin

/-- The first component is a pair: the first way. -/
theorem branch_pair (ha : HT M T a B Q) : HT M T (Machine.branch a b) (.pair (.pair C D) B) Q := fun h cw x k f d rc hx fin => by
  obtain ⟨p, _, _, rfl, h1, rfl, q, u, v, rfl, h2, h3, h4⟩ := rc
  obtain ⟨p', _, y, rfl, h5, ⟨t, _, _, rfl, _⟩, h7⟩ := hx
  exact ha d h3 h7 (fin.step d.busy (by simp [Final.step, Final.State.get, Final.Heap.at, h1, h2, h5]))

theorem branch_zero (hb : HT M T b B Q) : HT M T (Machine.branch a b) (.pair (.num 0) B) Q := fun h cw x k f d rc hx fin => by
  obtain ⟨p, _, _, rfl, h1, rfl, q, u, v, rfl, h2, h3, h4⟩ := rc
  obtain ⟨p', _, y, rfl, h5, rfl, h7⟩ := hx
  exact hb d h4 h7 (fin.step d.busy (by simp [Final.step, Final.State.get, Final.Heap.at, h1, h2, h5]))

theorem or (h : HT M T c P Q) (h' : HT M T c A Q) : HT M T c (.or P A) Q := fun _ _ _ _ _ d rc hx fin => hx.elim (fun hx => h d rc hx fin) (fun hx => h' d rc hx fin)

/-! ### Instructions -/

theorem prim_step {h : Heap} {p x k : Word} {o : ℕ} (d : Done f) (rc : Rep h p (Machine.prim o)) (fin : Fin M T ⟨h, true, p, x, k⟩ f) :
    ∃ r, Final.prim M ⟨h, true, p, x, k⟩ o x = some r ∧ Fin M T ⟨h, false, p, r, k⟩ f := by
  obtain ⟨p, _, _, rfl, h1, rfl, rfl⟩ := rc
  obtain ⟨s', e, fin⟩ := fin.next d.busy
  cases e' : Final.prim M ⟨h, true, ptr p, x, k⟩ o x with
  | none => simp [Final.step, Final.State.get, Final.Heap.at, h1, e'] at e
  | some r =>
    simp [Final.step, Final.State.get, Final.Heap.at, h1, e'] at e
    exact ⟨r, rfl, e ▸ fin⟩

theorem ident : HT M T Machine.ident P P := fun h cw x k f d rc hx fin => by
  obtain ⟨r, e, fin'⟩ := prim_step d rc fin
  cases (show some x = some r from e)
  exact ⟨h, _, x, Ext.refl _, hx, fin'⟩

theorem fst : HT M T Machine.fst (.pair A B) A := fun h cw x k f d rc hx fin => by
  obtain ⟨r, e, fin'⟩ := prim_step d rc fin
  obtain ⟨p, u, v, rfl, h1, h2, h3⟩ := hx
  have : some u = some r := by rw [← e]; simp [Final.prim, Final.State.get, Final.Heap.at, h1]
  cases this
  exact ⟨h, _, r, Ext.refl _, h2, fin'⟩

theorem snd : HT M T Machine.snd (.pair A B) B := fun h cw x k f d rc hx fin => by
  obtain ⟨r, e, fin'⟩ := prim_step d rc fin
  obtain ⟨p, u, v, rfl, h1, h2, h3⟩ := hx
  have : some v = some r := by rw [← e]; simp [Final.prim, Final.State.get, Final.Heap.at, h1]
  cases this
  exact ⟨h, _, r, Ext.refl _, h3, fin'⟩

theorem add {p q : ℤ} (ha : HT M T a P (.num p)) (hb : HT M T b P (.num q)) : HT M T (Rule.bin 3 a b) P (.num (p + q)) := (ha.both hb).seq fun h cw x k f d rc hx fin => by
  obtain ⟨r, e, fin'⟩ := prim_step d rc fin
  obtain ⟨p', _, _, rfl, h1, rfl, rfl⟩ := hx
  by_cases hz : (p + q).natAbs < 2 ^ M.L
  · have : some (num (p + q)) = some r := by rw [← e]; simp [Final.prim, Final.State.get, Final.Heap.at, h1, Final.arith, hz]
    cases this
    exact ⟨h, _, _, Ext.refl _, rfl, fin'⟩
  · simp [Final.prim, Final.State.get, Final.Heap.at, h1, Final.arith, hz] at e

/-! ### The way to a part of the argument -/

theorem path_nil : HT M T (path []) P P := ident
theorem path_fst : HT M T (path [false]) (.pair A B) A := fst
theorem path_snd : HT M T (path [true]) (.pair A B) B := snd
theorem path_false {q : Bool} {p : List Bool} (h : HT M T (path (q :: p)) A Q) : HT M T (path (false :: q :: p)) (.pair A B) Q := fst.seq h
theorem path_true {q : Bool} {p : List Bool} (h : HT M T (path (q :: p)) B Q) : HT M T (path (true :: q :: p)) (.pair A B) Q := snd.seq h

/-! ### Parts that are not looked into -/

theorem box_pr {S : ℕ} (hS : ∀ h w, P.P h w → Rch h w S) : HT M T c P (.reach (S + c.pairs + 3 * T)) := fun h cw x k f d rc hx fin => by
  obtain ⟨m, hm, e⟩ := fin
  obtain ⟨z, hz⟩ := d.nil
  obtain ⟨F, y, f1, f2, f3, f4⟩ := hS h x hx
  obtain ⟨G, _, g1, g2, g3, _⟩ := Rch.tree rc
  obtain ⟨m', k0, ⟨h', b, c', v, k'⟩, H, u, k1, k2, k3, k4, k5, ⟨k6, k7, k8, _, k9⟩, _⟩ := box (k := k) d.ret hz m (F := F ∪ G) (q := run c y (int 0))
    ⟨rfl, rc, g3.mono Finset.subset_union_right, f4, f3.mono Finset.subset_union_left, .base, f2.union g2⟩ e
  cases show b = false from k6
  cases show k' = k from k5
  refine ⟨h', c', v, k4, ⟨H, u, ?_, k9, k8, k7⟩, m', k0.trans hm, k1⟩
  have := Finset.card_union_le F G
  omega

theorem any : HT M T c P .any := fun h cw x k f d rc hx fin => by
  obtain ⟨S, hS⟩ := P.rch hx
  obtain ⟨h', c', v, h1, h2, h3⟩ := box_pr (P := .reach S) (fun _ _ => id) d rc hS fin
  exact ⟨h', c', v, h1, ⟨_, h2⟩, h3⟩

/-- A certificate says which tree is returned. -/
theorem ev {σ : Setting} {x v : V} {j : ℕ} (ag : Matches σ M) (e : (step σ)^[j] (run c x (int 0)) = ret v (int 0)) : HT M T c (.tree x S) (.tree v (S + c.pairs + 3 * T)) :=
  fun h cw w k f d rc hx fin => by
  obtain ⟨m, hm, e'⟩ := fin
  obtain ⟨z, hz⟩ := d.nil
  obtain ⟨rx, F, y, f1, f2, f3, f4⟩ := hx
  cases rep_unique f4 rx
  obtain ⟨G, _, g1, g2, g3, _⟩ := Rch.tree rc
  obtain ⟨m', k0, ⟨h', b, c', u, k'⟩, H, v', k1, k2, k3, k4, k5, ⟨k6, k7, k8, _, k9⟩, k10⟩ := box (k := k) d.ret hz m (F := F ∪ G) (q := run c x (int 0))
    ⟨rfl, rc, g3.mono Finset.subset_union_right, rx, f3.mono Finset.subset_union_left, .base, f2.union g2⟩ e'
  cases show b = false from k6
  cases show k' = k from k5
  cases k10 σ v j ag e
  refine ⟨h', c', u, k4, ⟨k7, H, v, ?_, k9, k8, k7⟩, m', k0.trans hm, k1⟩
  have := Finset.card_union_le F G
  omega

/-! ### `cases` and the count of steps -/

theorem cases {cc : V} (hc : HT M T cc P (.or (.num 0) (.pair A B))) (ha : HT M T a (.pair (.pair A B) P) Q) (hb : HT M T b (.pair (.num 0) P) Q) :
    HT M T (Rule.cases cc a b) P Q := by
  refine (hc.both ident).seq (((fst.both ident).seq (branch_zero hb)).or ((fst.both ident).seq (branch_pair ha)) |>.weaken ?_ fun _ _ => id)
  rintro h _ ⟨p, u, v, rfl, h1, h2 | h2, h3⟩
  exacts [.inl ⟨p, u, v, rfl, h1, h2, h3⟩, .inr ⟨p, u, v, rfl, h1, h2, h3⟩]

theorem addCost : HT M T Rule.addCost (.pair (.pair A B) C) (.pair A .any) := (path_false path_fst).both any

end HT

end RangeLIS.Machine.Space
