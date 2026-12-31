import RangeLIS.Machine.HeapSpace

/-!
# From certificates to a whole adaptive run

`EvRun`, `EvPlay`: a run of `s` operations of the tree machine, each given by a certificate. They speak of trees and times only; there is no heap in them.
`RunT`, `PlayT`: the run of the heap machine, as `Final.Run`, `Final.Play` without the clause about space.

* `EvPlay.heap`: `EvPlay → PlayT`, **with the same list of events**, so with the same answers and the same times.
* `EvPlay.play`: `EvPlay → Final.Play` with `S` = pairs of the programs and the input + 3 · all steps + 4 · operations. This is the form of the space clause that is free.
* `RunB.run`: the full `Final.Run` with `S = S₁ + 3 T + 4`, if at most `S₁` pairs can be reached from the program and the state before each operation, and each takes at most
  `T` steps. The bound `S₁` is not free.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Sim

open Final (Word Heap Tree Op Event Within)
open Final.Word

variable {σ σ₀ : Setting} {M : Final.Machine} {policy : List ℤ → Op}

/-- `es` is what happens at the next `s` operations from the state `d`, by certificates. -/
def EvRun (σ : Setting) (p : V) (policy : List ℤ → Op) : ℕ → V → List ℤ → List Event → Prop
  | 0, _, _, es => es = []
  | s + 1, d, seen, es => ∃ t d' z es', Ev σ p (.pair d (policy seen).tree.val) (.pair d' (.int z)) t ∧ es = ⟨policy seen, z, t⟩ :: es' ∧
      EvRun σ p policy s d' (z :: seen) es'

/-- A run from the start, by certificates: `σ₀` for `init`, `σ` for `prog` (they may read different tapes). -/
def EvPlay (L : ℕ) (σ₀ σ : Setting) (init prog i : Tree) (A : List (Option ℤ)) (policy : List ℤ → Op) (t₀ s : ℕ) (es : List Event) : Prop :=
  init.Fits L ∧ prog.Fits L ∧ i.Fits L ∧
  ∃ d, Ev σ₀ init.val (Tree.pair (Final.listOf (A.map Final.cell)) i).val d t₀ ∧ EvRun σ prog.val policy s d [] es

/-- `Final.Run` without space. -/
def RunT (M : Final.Machine) (p : Word) (policy : List ℤ → Op) : ℕ → Heap → Word → List ℤ → List Event → Prop
  | 0, _, _, _, es => es = []
  | s + 1, h, d, seen, es =>
    let (h₁, w) := (policy seen).tree.load h
    let (h₂, x) := Final.cons h₁ d w
    ∃ t h' v d' z es', RunsT M t h₂ p x h' v ∧ h'.at v = some (d', num z) ∧ es = ⟨policy seen, z, t⟩ :: es' ∧ RunT M p policy s h' d' (z :: seen) es'

/-- `Final.Play` without space. -/
def PlayT (L : ℕ) (tape₀ tape : List ℕ) (init prog i : Tree) (A : List (Option ℤ)) (policy : List ℤ → Op) (t₀ s : ℕ) (es : List Event) : Prop :=
  init.Fits L ∧ prog.Fits L ∧ i.Fits L ∧
  let (h, c) := init.load #[]
  let (h, p) := prog.load h
  let (h, x) := (Tree.pair (Final.listOf (A.map Final.cell)) i).load h
  ∃ h' d, RunsT ⟨L, tape₀⟩ t₀ h c x h' d ∧ RunT ⟨L, tape⟩ p policy s h' d [] es

/-- **Goal A for all operations.** -/
theorem EvRun.heap (ag : Matches σ M) {c : V} {p : Word} : ∀ (s : ℕ) {d : V} {seen : List ℤ} {es : List Event} {h : Heap} {w : Word},
    EvRun σ c policy s d seen es → Rep h p c → Rep h w d → RunT M p policy s h w seen es
  | 0, _, _, _, _, _, e, _, _ => e
  | s + 1, d, seen, es, h, w, ⟨t, d', z, es', e, h1, h2⟩, hp, hw => by
    obtain ⟨r1, e1, _⟩ := load_spec (policy seen).tree h
    obtain ⟨h', v, r, ⟨a, u, u', rfl, h3, h4, h5⟩, e3, _⟩ := e.heap ag (hp.mono (e1.trans (Ext.cons _ w _))) (Rep.cons (hw.mono e1) r1)
    cases show u' = num z from h5
    exact ⟨t, h', _, u, z, es', r, h3, h1, h2.heap ag s (hp.mono ((e1.trans (Ext.cons _ w _)).trans e3)) h4⟩

theorem EvPlay.heap {L : ℕ} {tape₀ tape : List ℕ} (ag₀ : Matches σ₀ ⟨L, tape₀⟩) (ag : Matches σ ⟨L, tape⟩) {init prog i : Tree} {A : List (Option ℤ)} {t₀ s : ℕ}
    {es : List Event} (e : EvPlay L σ₀ σ init prog i A policy t₀ s es) : PlayT L tape₀ tape init prog i A policy t₀ s es := by
  obtain ⟨f1, f2, f3, d, h1, h2⟩ := e
  obtain ⟨r1, e1, _⟩ := load_spec init #[]
  obtain ⟨r2, e2, _⟩ := load_spec prog (init.load #[]).1
  obtain ⟨r3, e3, _⟩ := load_spec (Tree.pair (Final.listOf (A.map Final.cell)) i) (prog.load (init.load #[]).1).1
  obtain ⟨h', v, r, h4, e4, _⟩ := h1.heap ag₀ (r1.mono (e2.trans e3)) r3
  exact ⟨f1, f2, f3, h', v, r, h2.heap ag s (r2.mono (e3.trans e4)) h4⟩

/-! ### Space -/

/-- As `RunT`; and before each operation at most `S₁` pairs can be reached from the program and the state, and each operation takes at most `T` steps. -/
def RunB (M : Final.Machine) (p : Word) (policy : List ℤ → Op) (S₁ T : ℕ) : ℕ → Heap → Word → List ℤ → List Event → Prop
  | 0, _, _, _, es => es = []
  | s + 1, h, d, seen, es => Within h [p, d] S₁ ∧
    let (h₁, w) := (policy seen).tree.load h
    let (h₂, x) := Final.cons h₁ d w
    ∃ t h' v d' z es', t ≤ T ∧ RunsT M t h₂ p x h' v ∧ h'.at v = some (d', num z) ∧ es = ⟨policy seen, z, t⟩ :: es' ∧ RunB M p policy S₁ T s h' d' (z :: seen) es'

theorem within_load {ds : List Word} : ∀ (t : Tree) {h : Heap} {S : ℕ}, Within h ds S → Within (t.load h).1 ((t.load h).2 :: ds) (S + t.pairs)
  | .num z, h, S, w => by
    obtain ⟨F, h1, h2, h3⟩ := within_iff.1 w
    exact within_iff.2 ⟨F, h1, fun w hw => (List.mem_cons.1 hw).elim (fun e => e ▸ In.num z) (h2 w), h3⟩
  | .pair a b, h, S, w => by
    have w1 := within_load b (within_load a w)
    obtain ⟨F, h1, h2, h3⟩ := within_iff.1 w1
    obtain ⟨h4, h5⟩ := h3.cons (h2 (a.load h).2 (by simp)) (h2 (b.load (a.load h).1).2 (by simp))
    refine within_iff.2 ⟨_, (Finset.card_insert_le _ _).trans (by simp only [Tree.pairs]; omega), fun w hw => ?_, h4⟩
    exact (List.mem_cons.1 hw).elim (fun e => e ▸ h5) fun hw => (h2 w (by simp [hw])).mono (Finset.subset_insert _ _)

theorem op_pairs (q : Op) : q.tree.pairs ≤ 3 := by
  cases q with
  | assign x v => cases v <;> simp [Op.tree, Tree.pairs, Final.cell]
  | query l r => simp [Op.tree, Tree.pairs]

/-- An operation is put in front of the program: at most four pairs. -/
theorem within_op {h : Heap} {p d : Word} {S : ℕ} (q : Op) (w : Within h [p, d] S) :
    let (h₁, w) := q.tree.load h
    let (h₂, x) := Final.cons h₁ d w
    Within h₂ [p, x] (S + 4) := by
  obtain ⟨F, h1, h2, h3⟩ := within_iff.1 (within_load q.tree w)
  obtain ⟨h4, h5⟩ := h3.cons (h2 d (by simp)) (h2 (q.tree.load h).2 (by simp))
  refine within_iff.2 ⟨_, (Finset.card_insert_le _ _).trans (by have := op_pairs q; omega), fun w hw => ?_, h4⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  obtain rfl | rfl := hw
  exacts [(h2 _ (by simp)).mono (Finset.subset_insert _ _), h5]

theorem RunB.run {p : Word} {S₁ T : ℕ} : ∀ (s : ℕ) {h : Heap} {d : Word} {seen : List ℤ} {es : List Event},
    RunB M p policy S₁ T s h d seen es → Final.Run M p policy (S₁ + 3 * T + 4) s h d seen es
  | 0, _, _, _, _, e => e
  | s + 1, h, d, seen, es, ⟨w, t, h', v, d', z, es', ht, r, h1, h2, h3⟩ => by
    have := (r.within (within_op (policy seen) w)).1
    exact ⟨t, h', v, d', z, es', ⟨this.1, fun i hi s e => (this.2 i hi s e).mono (fun _ => id) (by omega)⟩, h1, h2, h3.run s⟩

/-- What is free for a whole run: everything that could be reached at the start, and all pairs made since. -/
theorem RunT.free {p : Word} : ∀ (s : ℕ) {h : Heap} {d : Word} {seen : List ℤ} {es : List Event} {N S : ℕ}, RunT M p policy s h d seen es → Within h [p, d] N →
    N + (es.map fun e => 3 * e.time + 4).sum ≤ S → Final.Run M p policy S s h d seen es
  | 0, _, _, _, _, _, _, e, _, _ => e
  | s + 1, h, d, seen, es, N, S, ⟨t, h', v, d', z, es', r, h1, h2, h3⟩, w, le => by
    subst h2
    simp only [List.map_cons, List.sum_cons] at le
    obtain ⟨g1, g2⟩ := r.within (within_op (policy seen) w)
    obtain ⟨F, f1, f2, f3⟩ := within_iff.1 g2
    refine ⟨t, h', v, d', z, es', ⟨g1.1, fun i hi s e => (g1.2 i hi s e).mono (fun _ => id) (by omega)⟩, h1, rfl, h3.free s (within_iff.2 ⟨F, f1, fun w hw => ?_, f3⟩) (by omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain rfl | rfl := hw
    exacts [f2 _ (by simp), (f3.parts (f2 v (by simp)) h1).1]

/-- **Certificates give `Final.Play`**, with the form of the space clause that is free: programs, input, three pairs for each step and four for each operation. -/
theorem EvPlay.play {L : ℕ} {tape₀ tape : List ℕ} (ag₀ : Matches σ₀ ⟨L, tape₀⟩) (ag : Matches σ ⟨L, tape⟩) {init prog i : Tree} {A : List (Option ℤ)} {t₀ s S : ℕ}
    {es : List Event} (e : EvPlay L σ₀ σ init prog i A policy t₀ s es)
    (hS : init.pairs + prog.pairs + (Tree.pair (Final.listOf (A.map Final.cell)) i).pairs + 3 * t₀ + (es.map fun e => 3 * e.time + 4).sum ≤ S) :
    Final.Play L tape₀ tape init prog i A policy t₀ S s es := by
  obtain ⟨f1, f2, f3, h', v, r, r'⟩ := e.heap ag₀ ag
  have w0 : Within #[] [] 0 := within_iff.2 ⟨∅, by simp, by simp, fun a ha => by simp at ha⟩
  obtain ⟨F, g1, g2, g3⟩ := within_iff.1 (within_load (Tree.pair (Final.listOf (A.map Final.cell)) i) (within_load prog (within_load init w0)))
  -- the program for the operations is kept while `init` runs
  obtain ⟨c', z, e⟩ := r
  have i0 : Inv F ⟨_, true, (init.load #[]).2, _, num 0⟩ := ⟨g3, g2 _ (by simp), g2 _ (List.mem_cons_self ..), In.num 0⟩
  refine ⟨f1, f2, f3, h', v, ⟨⟨c', z, e⟩, fun j hj s' e' => ?_⟩, ?_⟩
  · obtain ⟨G, k1, k2, k3⟩ := inv_steps j _ _ i0 e'
    refine within_iff.2 ⟨G, by omega, fun w hw => ?_, k3.closed⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain rfl | rfl | rfl | rfl := hw
    exacts [i0.code.mono k1, k3.code, k3.val, k3.stack]
  · obtain ⟨G, k1, k2, k3⟩ := inv_steps t₀ _ _ i0 e
    refine r'.free s (N := G.card) (within_iff.2 ⟨G, le_rfl, fun w hw => ?_, k3.closed⟩) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain rfl | rfl := hw
    exacts [(g2 _ (by simp)).mono k1, k3.val]

/-- How to make an `EvRun`: a property `I` of the state (and of the answers so far) that every operation keeps. `P` is what is known about the events, the first one first. -/
theorem EvRun.of_inv {p : V} (I : List ℤ → V → Prop) (P : List ℤ → List Event → Prop) (nil : ∀ seen, P seen [])
    (next : ∀ seen d, I seen d → ∃ t d' z, Ev σ p (.pair d (policy seen).tree.val) (.pair d' (.int z)) t ∧ I (z :: seen) d' ∧
      ∀ es, P (z :: seen) es → P seen (⟨policy seen, z, t⟩ :: es)) :
    ∀ (s : ℕ) (seen : List ℤ) (d : V), I seen d → ∃ es, EvRun σ p policy s d seen es ∧ P seen es
  | 0, seen, _, _ => ⟨[], rfl, nil seen⟩
  | s + 1, seen, d, i => by
    obtain ⟨t, d', z, e, i', h⟩ := next seen d i
    obtain ⟨es, h1, h2⟩ := EvRun.of_inv I P nil next s (z :: seen) d' i'
    exact ⟨_, ⟨t, d', z, es, e, rfl, h1⟩, h es h2⟩

end RangeLIS.Machine.Sim
