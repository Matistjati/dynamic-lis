import RangeLIS.Machine.HandLoopMain
import RangeLIS.Machine.CubeRoomRules

/-!
# Rules for the memory at every moment

`HS M c P Q E`: if the program `c` runs on an argument with `P` as a part of a longer run that ends, then it comes back with a value with `Q`, and at every moment until then at most `E` pairs more are in use than
could be reached at the start (from the program, the argument, the stack and the words `ds` that somebody else keeps). `P`, `Q` are properties of words (`Pr`, `SpaceLogic.lean`), so one can say that a word of the
result is a word of the argument. The rules add the `E` of the parts. For a part whose code does not matter there is `HS.ev`: from its time on trees it gets `E = 3 t`. For the loop over the phases, whose time is
no bound for its memory, there is `HS.loop`. `HS.runs`: the result for a whole run, as in `Statement.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowRoom

open V Space Sim
open RangeLIS.Machine.Under hiding get_cons
open Final (Word Heap Within)
open Final.Word

variable {M : Final.Machine} {σ : Setting} {h h' : Heap} {w x k cw p : Word} {ds : List Word} {s s' f : Final.State} {N W m t T E E' Ea Eb S : ℕ} {a b c v y : V} {P Q R A B C : Pr}

/-- At most `N` pairs are reached from the registers and from `ds`. -/
def Has (ds : List Word) (N : ℕ) (s : Final.State) : Prop := Reaches s.heap (s.code :: s.val :: s.stack :: ds) N

theorem Has.go (r : Has ds N s) (e : Final.steps M m s = some s') : Lead M ds (N + 3 * m) m s s' ∧ Has ds (N + 3 * m) s' := by
  refine ⟨Reaches.lead r e, ?_⟩
  obtain ⟨G, h1, h2, h3⟩ := r
  obtain ⟨F, l, n, i⟩ := sinv_steps m ⟨h2, h3 _ (by simp), h3 _ (by simp), h3 _ (by simp)⟩ e
  refine ⟨F, by omega, i.solid, fun d hd => ?_⟩
  simp only [List.mem_cons] at hd
  obtain rfl | rfl | rfl | hd := hd
  exacts [i.code, i.val, i.stack, (h3 d (by simp [hd])).mono (Finset.coe_subset.2 l)]

/-- The bound of a part of the run holds at its end, too. -/
theorem _root_.RangeLIS.Machine.Under.Lead.has (l : Lead M ds W t s s') (r : Has ds N s) : Has ds W s' := reaches_of (l.2 t le_rfl _ l.1) fun _ hd => (r.go l.1).2.keeps hd

theorem Has.le (r : Has ds N s) (l : N ≤ W) : Has ds W s := Reaches.sub r (fun _ h => h) l

theorem one_step (e : Final.step M s = some s') : Final.steps M 1 s = some s' := by simp [Final.steps, e]

/-- A state on the way to the end. -/
theorem Fin.go (fin : Fin M T s f) (d : Done f) (e : Final.steps M m s = some s') : Fin M T s' f := by
  obtain ⟨n, hn, e'⟩ := fin
  obtain ⟨_, b, c, v, _⟩ := f
  obtain ⟨rfl, z, rfl⟩ := d
  obtain l | l := Nat.le_total m n
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [steps_add, e] at e'
    exact ⟨j, by omega, e'⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [steps_add, e'] at e
    cases (steps_stay j).symm.trans e
    exact ⟨0, Nat.zero_le _, rfl⟩

theorem reaches_of_rch (r : Rch h w S) : Reaches h [w] S := by
  obtain ⟨F, y, h1, h2, h3, -⟩ := r
  exact ⟨F, h1, fun a ha => h2 a ha, fun d hd a e => h3 a (List.mem_singleton.1 hd ▸ e)⟩

theorem rch_of_reaches (r : Reaches h ds S) (i : w ∈ ds) (e : Rep h w y) : Rch h w S := Rch.of_within r.within i e

def HS (M : Final.Machine) (c : V) (P Q : Pr) (E : ℕ) : Prop := ∀ ⦃h : Heap⦄ ⦃cw x k : Word⦄ ⦃f : Final.State⦄ ⦃ds : List Word⦄ ⦃N T : ℕ⦄, Done f → Rep h cw c → P.P h x → Has ds N ⟨h, true, cw, x, k⟩ →
  Fin M T ⟨h, true, cw, x, k⟩ f → ∃ t h' c' v, Lead M ds (N + E) t ⟨h, true, cw, x, k⟩ ⟨h', false, c', v, k⟩ ∧ Q.P h' v

namespace HS

theorem weaken (i : HS M c P Q E) (h1 : ∀ h w, A.P h w → P.P h w) (h2 : ∀ h w, Q.P h w → B.P h w) (l : E ≤ E') : HS M c A B E' := fun _ _ _ _ _ _ _ _ d rc hx hs fin =>
  let ⟨t, h', c', v, k1, k2⟩ := i d rc (h1 _ _ hx) hs fin
  ⟨t, h', c', v, k1.mono (by omega), h2 _ _ k2⟩

theorem le (i : HS M c P Q E) (l : E ≤ E') : HS M c P Q E' := i.weaken (fun _ _ => id) (fun _ _ => id) l

/-! ### Instructions -/

theorem prim {o : ℕ} (hq : ∀ (s : Final.State) (x r : Word), P.P s.heap x → Final.prim M s o x = some r → Q.P s.heap r) : HS M (Machine.prim o) P Q 3 := fun h cw x k f ds N T d rc hx hs fin => by
  obtain ⟨p, _, _, rfl, h1, rfl, rfl⟩ := rc
  obtain ⟨s', e, -⟩ := fin.next d.busy
  cases e' : Final.prim M ⟨h, true, ptr p, x, k⟩ o x with
  | none => simp [Final.step, Final.State.get, Final.Heap.at, h1, e'] at e
  | some r =>
    simp [Final.step, Final.State.get, Final.Heap.at, h1, e'] at e
    subst e
    exact ⟨1, h, ptr p, r, (hs.go (m := 1) (by simp [Final.steps, Final.step, Final.State.get, Final.Heap.at, h1, e'])).1, hq ⟨h, true, ptr p, x, k⟩ x r hx e'⟩

theorem quote : HS M (Machine.quote v) P (.tree v v.pairs) 3 := fun h cw x k f ds N T d rc _ hs fin => by
  obtain ⟨p, _, w, rfl, h1, rfl, h3⟩ := rc
  exact ⟨1, h, ptr p, w, (hs.go (m := 1) (by simp [Final.steps, Final.step, Final.State.get, Final.Heap.at, h1])).1, h3, Rch.tree h3⟩

theorem const {z : ℤ} : HS M (Machine.quote (int z)) P (.num z) 3 := quote.weaken (fun _ _ h => h) (fun _ _ h => h.1) le_rfl

theorem ident : HS M Machine.ident P P 3 := prim fun s x r hx e => by cases (show some x = some r from e); exact hx

theorem fst : HS M Machine.fst (.pair A B) A 3 := prim fun s x r hx e => by
  obtain ⟨p, u, v, rfl, h1, h2, h3⟩ := hx
  have : some u = some r := by rw [← e]; simp [Final.prim, Final.State.get, Final.Heap.at, h1]
  cases this; exact h2

theorem snd : HS M Machine.snd (.pair A B) B 3 := prim fun s x r hx e => by
  obtain ⟨p, u, v, rfl, h1, h2, h3⟩ := hx
  have : some v = some r := by rw [← e]; simp [Final.prim, Final.State.get, Final.Heap.at, h1]
  cases this; exact h3

theorem prim_any {o : ℕ} : HS M (Machine.prim o) P .any 3 := prim fun s x r hx e => by
  obtain ⟨_, _, _, _, _, _, j⟩ := P.rch hx
  obtain ⟨y, i⟩ := prim_rep (s := s) j e
  exact ⟨_, Rch.tree i⟩

/-! ### Programs put together -/

theorem seq (ha : HS M a P Q Ea) (hb : HS M b Q R Eb) : HS M (Machine.seq a b) P R (Ea + Eb + 6) := fun h cw x k f ds N T d rc hx hs fin => by
  obtain ⟨p, _, _, rfl, h1, rfl, q, u, v, rfl, h2, h3, h4⟩ := rc
  have e0 : Ext h (push2 h (num 0) v k).1 := (Ext.cons _ _ _).trans (Ext.cons _ _ _)
  have s1 : Final.steps M 1 ⟨h, true, ptr p, x, k⟩ = some ⟨(push2 h (num 0) v k).1, true, u, x, (push2 h (num 0) v k).2⟩ := by simp [Final.steps, step_seq h1 h2]
  obtain ⟨l1, g1⟩ := hs.go s1
  have fin := Fin.go fin d s1
  obtain ⟨t, h', c', y, l2, q2⟩ := ha d (h3.mono e0) (P.mono e0 hx) g1 fin
  have e1 : Ext (push2 h (num 0) v k).1 h' := steps_ext t l2.1
  have r1 := e1 _ _ (get_cons (Final.cons h (num 0) v).1 (Final.cons h (num 0) v).2 k)
  have r2 := e1 _ _ (Ext.cons _ _ k _ _ (get_cons h (num 0) v))
  have s2 : Final.steps M 1 ⟨h', false, c', y, (push2 h (num 0) v k).2⟩ = some ⟨h', true, v, y, k⟩ := one_step (step_ret0 r1 r2)
  have g2 := l2.has g1
  obtain ⟨l3, g3⟩ := g2.go s2
  obtain ⟨t', h'', c'', z, l4, q4⟩ := hb d (h4.mono (e0.trans e1)) q2 g3 (Fin.go (Fin.go fin d l2.1) d s2)
  exact ⟨1 + t + 1 + t', h'', c'', z, (((l1.mono (by omega)).trans (l2.mono (by omega))).trans (l3.mono (by omega))).trans (l4.mono (by omega)), q4⟩

theorem both (ha : HS M a P A Ea) (hb : HS M b P B Eb) : HS M (Machine.both a b) P (.pair A B) (Ea + Eb + 9) := fun h cw x k f ds N T d rc hx hs fin => by
  obtain ⟨p, _, _, rfl, h1, rfl, q, u, v, rfl, h2, h3, h4⟩ := rc
  have g0 := get_cons h v x
  have st := step_both (M := M) (x := x) (k := k) h1 h2
  have e00 := Ext.cons h v x
  generalize (Final.cons h v x).1 = h₀ at g0 st e00
  have e' : Ext h₀ (push2 h₀ (num 1) (ptr h.size) k).1 := (Ext.cons _ _ _).trans (Ext.cons _ _ _)
  have e0 : Ext h (push2 h₀ (num 1) (ptr h.size) k).1 := e00.trans e'
  have s1 : Final.steps M 1 ⟨h, true, ptr p, x, k⟩ = some ⟨(push2 h₀ (num 1) (ptr h.size) k).1, true, u, x, (push2 h₀ (num 1) (ptr h.size) k).2⟩ := by simp only [Final.steps]; rw [st]; rfl
  obtain ⟨l1, i1⟩ := hs.go s1
  have fin := Fin.go fin d s1
  obtain ⟨t, h', c', y, l2, q1⟩ := ha d (h3.mono e0) (P.mono e0 hx) i1 fin
  have e1 : Ext (push2 h₀ (num 1) (ptr h.size) k).1 h' := steps_ext t l2.1
  have g1 := e1 _ _ (get_cons (Final.cons h₀ (num 1) (ptr h.size)).1 (Final.cons h₀ (num 1) (ptr h.size)).2 k)
  have g2 := e1 _ _ (Ext.cons _ _ k _ _ (get_cons h₀ (num 1) (ptr h.size)))
  have g3 := e1 _ _ (e' _ _ g0)
  have e2 : Ext h' (push2 h' (num 2) y k).1 := (Ext.cons _ _ _).trans (Ext.cons _ _ _)
  have s2 : Final.steps M 1 ⟨h', false, c', y, (push2 h₀ (num 1) (ptr h.size) k).2⟩ = some ⟨(push2 h' (num 2) y k).1, true, v, x, (push2 h' (num 2) y k).2⟩ := one_step (step_ret1 g1 g2 g3)
  obtain ⟨l3, i3⟩ := (l2.has i1).go s2
  have fin := Fin.go (Fin.go fin d l2.1) d s2
  obtain ⟨t', h'', c'', z, l4, q2⟩ := hb d (h4.mono ((e0.trans e1).trans e2)) (P.mono ((e0.trans e1).trans e2) hx) i3 fin
  have e3 : Ext (push2 h' (num 2) y k).1 h'' := steps_ext t' l4.1
  have g4 := e3 _ _ (get_cons (Final.cons h' (num 2) y).1 (Final.cons h' (num 2) y).2 k)
  have g5 := e3 _ _ (Ext.cons _ _ k _ _ (get_cons h' (num 2) y))
  have e4 := Ext.cons h'' y z
  have s3 : Final.steps M 1 ⟨h'', false, c'', z, (push2 h' (num 2) y k).2⟩ = some ⟨(Final.cons h'' y z).1, false, c'', (Final.cons h'' y z).2, k⟩ := one_step (step_ret2 g4 g5)
  obtain ⟨l5, -⟩ := (l4.has i3).go s3
  exact ⟨1 + t + 1 + t' + 1, _, c'', _, ((((l1.mono (by omega)).trans (l2.mono (by omega))).trans (l3.mono (by omega))).trans (l4.mono (by omega))).trans (l5.mono (by omega)),
    ⟨h''.size, y, z, rfl, get_cons _ _ _, A.mono ((e2.trans e3).trans e4) q1, B.mono e4 q2⟩⟩

theorem branch_zero (hb : HS M b B Q E) : HS M (Machine.branch a b) (.pair (.num 0) B) Q (E + 3) := fun h cw x k f ds N T d rc hx hs fin => by
  obtain ⟨p, _, _, rfl, h1, rfl, q, u, v, rfl, h2, h3, h4⟩ := rc
  obtain ⟨p', _, y, rfl, h5, rfl, h7⟩ := hx
  have s1 : Final.steps M 1 ⟨h, true, ptr p, ptr p', k⟩ = some ⟨h, true, v, y, k⟩ := by simp [Final.steps, Final.step, Final.State.get, Final.Heap.at, h1, h2, h5]
  obtain ⟨l1, g1⟩ := hs.go s1
  obtain ⟨t, h', c', z, l2, q2⟩ := hb d h4 h7 g1 (Fin.go fin d s1)
  exact ⟨1 + t, h', c', z, (l1.mono (by omega)).trans (l2.mono (by omega)), q2⟩

theorem branch_ne {z : ℤ} (hz : z ≠ 0) (ha : HS M a B Q E) : HS M (Machine.branch a b) (.pair (.num z) B) Q (E + 3) := fun h cw x k f ds N T d rc hx hs fin => by
  obtain ⟨p, _, _, rfl, h1, rfl, q, u, v, rfl, h2, h3, h4⟩ := rc
  obtain ⟨p', _, y, rfl, h5, rfl, h7⟩ := hx
  have s1 : Final.steps M 1 ⟨h, true, ptr p, ptr p', k⟩ = some ⟨h, true, u, y, k⟩ := by simp [Final.steps, Final.step, Final.State.get, Final.Heap.at, h1, h2, h5, hz]
  obtain ⟨l1, g1⟩ := hs.go s1
  obtain ⟨t, h', c', z, l2, q2⟩ := ha d h3 h7 g1 (Fin.go fin d s1)
  exact ⟨1 + t, h', c', z, (l1.mono (by omega)).trans (l2.mono (by omega)), q2⟩

/-! ### The way to a part of the argument -/

theorem path_fst : HS M (path [false]) (.pair A B) A 3 := fst
theorem path_snd : HS M (path [true]) (.pair A B) B 3 := snd
theorem path_false {q : Bool} {p : List Bool} (h : HS M (path (q :: p)) A Q E) : HS M (path (false :: q :: p)) (.pair A B) Q (E + 9) := (fst.seq h).le (by omega)
theorem path_true {q : Bool} {p : List Bool} (h : HS M (path (q :: p)) B Q E) : HS M (path (true :: q :: p)) (.pair A B) Q (E + 9) := (snd.seq h).le (by omega)

/-- The count is not looked at. -/
theorem addCost : HS M Rule.addCost (.pair (.pair A B) C) (.pair A .any) 60 :=
  ((path_false path_fst).both (((path_false path_snd).both snd).seq prim_any)).le (by omega)

/-- `m >>= f`: `a` for `m`, then `b` for `f` in an environment with the result of `m` in front. -/
theorem bind {D : Pr} (ha : HS M a P (.pair A C) Ea) (hb : HS M b (.pair (.pair A C) P) (.pair B D) Eb) :
    HS M (Machine.seq (Machine.both a Machine.ident) (Machine.seq (Machine.both b (path [false, true])) Rule.addCost)) P (.pair B .any) (Ea + Eb + 120) :=
  ((ha.both ident).seq ((hb.both (path_false path_snd)).seq addCost)).le (by omega)

/-- `tick >>= f`, and `return`. -/
theorem tick {z : ℤ} (hb : HS M b P (.pair B .any) E) : HS M (Machine.seq (Machine.both b (Machine.quote (int z))) Rule.addCost) P (.pair B .any) (E + 90) :=
  ((hb.both (quote.weaken (B := .any) (fun _ _ h => h) (fun _ _ h => ⟨_, h.2⟩) le_rfl)).seq addCost).le (by omega)

/-! ### Parts that are not looked into -/

theorem within₂ {S S' : ℕ} (rc : Rch h p S) (rx : Rch h w S') : Within h [p, w] (S + S') := rc.within rx

/-- **A part of which the trees and the time are known.** -/
theorem ev (ag : Matches σ M) (e : Ev σ c y v t) : HS M c (.tree y S) (.tree v (c.pairs + S + 3 * t)) (3 * t) := fun h cw x k f ds N T _ rc hx hs _ => by
  obtain ⟨h₁, u, run, r1, -, -⟩ := e.heap ag rc hx.1
  obtain ⟨r2, -⟩ := run.within ((Rch.tree rc).within hx.2)
  obtain ⟨t', le, h₂, c', L, ke, re⟩ := under r2 (Reaches.keeps hs (by simp)) (Reaches.keeps hs (by simp)) (Reaches.sub (es := k :: ds) hs (by simp +contextual) le_rfl)
  have r3 := ke.rep _ r1
  exact ⟨t', h₂, c', u, (hs.go L.1).1.mono (by omega), r3, rch_of_reaches re (by simp) r3⟩

theorem rep_at : ∀ (p : List Bool) {w : Word} {v : V}, Rep h w v → v.has p = true → ∃ u, Rep h u (v.at p)
  | [], w, _, r, _ => ⟨w, r⟩
  | false :: p, _, .pair _ _, ⟨_, _, _, _, _, r, _⟩, hp => rep_at p r hp
  | true :: p, _, .pair _ _, ⟨_, _, _, _, _, _, r⟩, hp => rep_at p r hp
  | false :: _, _, .int _, _, hp => absurd hp (by simp [V.has])
  | true :: _, _, .int _, _, hp => absurd hp (by simp [V.has])

/-- The program `call` is a part of the loop. -/
theorem call_in (r : Rep h p Loop.prog) : ∃ cw, Rep h cw call := rep_at [true, true] r (by decide)

/-- **The loop over the phases**, if one turn needs at most `S` pairs (`Loop.Push`). -/
theorem loop {F S₀ Z : Pr} {Sf Sz : ℕ} (hF : ∀ h w, F.P h w → Rch h w Sf) (hZ : ∀ h w, Z.P h w → Rch h w Sz)
    (step : ∀ (h : Heap) (fw sw zw cw : Word), Rep h cw call → F.P h fw → S₀.P h sw → Z.P h zw → ∃ (zs : List V) (Inv Mid : ℕ → Heap → Word → Prop) (cost T₁ T₂ : ℕ → ℕ),
      Rep h zw (Loop.codes zs) ∧ Loop.Push M h cw fw zs Inv Mid cost T₁ T₂ S ∧ Inv 0 h sw ∧ Rch h sw S ∧ zs.length + 1 + ∑ k ∈ Finset.range zs.length, cost k < 2 ^ M.L ∧
      ∀ h' w', Inv zs.length h' w' → Q.P h' w') :
    HS M Loop.prog (.pair F (.pair S₀ Z)) (.pair Q .any) (S + Sf + Sz + Loop.own) := fun h pw x k f ds N T d rp hx hs fin => by
  obtain ⟨cw, rc⟩ := call_in rp
  obtain ⟨a, fw, _, rfl, e1, i1, b, sw, zw, rfl, e2, i2, i3⟩ := hx
  obtain ⟨zs, Inv, Mid, cost, T₁, T₂, hz, P, i0, rs, le, out⟩ := step h fw sw zw cw rc i1 i2 i3
  obtain ⟨t, -, h', c', r, w', L, r1, iv⟩ := Loop.loop_under P rp rc (x := ptr a) (y := ptr b) e1 e2 hz (reaches_of_rch (hF _ _ i1)) (reaches_of_rch (hZ _ _ i3)) (reaches_of_rch rs)
    (Reaches.sub (es := k :: ds) hs (by simp +contextual) le_rfl) (List.mem_cons_self ..) i0 le
  refine ⟨t, h', c', r, ⟨L.1, fun i hi u hu => (L.2 i hi u hu).mono (by simp +contextual) (by omega)⟩, ?_⟩
  cases r with
  | num z => cases r1
  | ptr q => exact ⟨q, w', _, rfl, r1, out _ _ iv, ⟨0, Rch.num _⟩⟩

/-- **A whole run.** -/
theorem runs (i : HS M c P Q E) (rp : Rep h p c) (hx : P.P h w) (hN : Within h [p, w] N) {v : Word} (r : RunsT M t h p w h' v) : Final.Runs M (N + E) t h p w h' v ∧ Q.P h' v ∧ Ext h h' := by
  obtain ⟨c', z, e⟩ := r
  obtain ⟨S, -, y, -, -, -, rx⟩ := P.rch hx
  have hs : Has [p] N ⟨h, true, p, w, num 0⟩ := by
    have : Reaches h [p, w] N := reaches_of hN (by simpa using ⟨Keeps.of_ext rp (Ext.refl h), Keeps.of_ext rx (Ext.refl h)⟩)
    obtain ⟨G, h1, h2, h3⟩ := this
    refine ⟨G, h1, h2, fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    obtain rfl | rfl | rfl | rfl := hd
    exacts [h3 _ (by simp), h3 _ (by simp), InS.num 0, h3 _ (by simp)]
  obtain ⟨m, h'', c'', u, L, q⟩ := i (f := ⟨h', false, c', v, num z⟩) ⟨rfl, z, rfl⟩ rp hx hs ⟨t, le_rfl, e⟩
  have same := CubeRoom.steps_det e L.1
  cases same
  refine ⟨⟨⟨_, _, e⟩, fun j hj s hs => ?_⟩, q, steps_ext t e⟩
  have : Within s.heap (s.code :: s.val :: s.stack :: [p]) (N + E) := by
    obtain l | l := Nat.le_total j m
    · exact L.2 j l s hs
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
      rw [steps_add, L.1] at hs
      cases (steps_stay d).symm.trans hs
      exact L.2 m le_rfl _ L.1
  exact this.mono (by simp +contextual) le_rfl

end HS

end RangeLIS.Machine.BelowRoom
