import RangeLIS.Machine.SpaceNum
import RangeLIS.Machine.SpaceKeep

/-!
# The space of the deterministic range-LIS program between two operations

`spacePart : Top.SpaceStmt`: before every operation, for every number of operations, at most `c · L (n + E + 1) Φ` pairs can be reached from the program and the state (`n` cells, period `E`, words of `L` bits, `Φ = Phi 153 n`).
Inside an operation, and in preprocessing, three pairs for each step come on top (`Sim.RunB.run`, `Sim.RunsT.within`); this is put together in `FinalSpace.lean`, and without open parts in `SpaceFinal.lean`.
The constant `c` is at most `10 ^ 36`: `SpaceNum.lean` counts the pairs of the programs.

The proof: after preprocessing everything is bounded by the time (`keep_init`). A query returns the same state (`keep_query`), an assignment keeps the bounds (`keep_assign`).

What it does NOT say: that the reachable pairs are the memory of a word RAM (this is in `RamMain.lean`); anything without the bound `s` for the
number of operations in `Big`, which makes the words long enough. The bound for the pairs itself does not contain `s`, but it contains `L`, and
`L` grows with `log s`. In the final theorem `s ≤ n ^ a`, so this is inside the constant `1000 + 2 a` of the word size.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.Space

open V State RangeLIS.Corridor
open Final (Heap Op Event Within cell listOf)
open Final.Word
open Sim

variable {σ : Setting} {M : Final.Machine} {h h' : Heap} {d d' : Final.Word} {a₀ : _root_.RangeLIS.Arr} {n B E s SI SJ G T κ : ℕ} {ops : List (ℕ × Option ℤ)}

theorem init_val : Top.init.val = Top.initV := by rw [Top.init, Top.tree_val]
theorem prog_val : Top.prog.val = Top.progV := by rw [Top.prog, Top.tree_val]

-- the programs are large terms, and nothing here looks into them
attribute [local irreducible] Top.init Top.prog Top.initV Top.progV LaterRule.goC takeC C.RangeLIS.Machine.orderT.code

/-- A query returns the state that it got. -/
theorem keep_query (hn : a₀.length = n) (hE : 1 ≤ E) {l r : ℕ} {p u : Final.Word} {t : ℕ} {z : ℤ} (rp : Rep h p Top.progV) (k : Keep σ E a₀ SI SJ G ops h d) :
    let (h₁, w) := (Op.query l r).tree.load h
    let (h₂, y) := Final.cons h₁ d w
    RunsT M t h₂ p y h' u → h'.at u = some (d', num z) → Keep σ E a₀ SI SJ G ops h' d' ∧ Ext h h' := by
  intro run hu
  obtain ⟨r1, e1, _⟩ := load_spec (Op.query l r).tree h
  have e2 := Ext.cons ((Op.query l r).tree.load h).1 d ((Op.query l r).tree.load h).2
  obtain ⟨⟨_, _, _, rfl, l1, l2, _⟩, e3⟩ := (prog_query (T := t) (S := SI + (SJ + E * G) + 9 * n + 3 * E + 14)).runs (rp.mono (e1.trans e2))
    ⟨_, d, _, rfl, get_cons _ _ _, ⟨rfl, (k.rch hn hE).mono (e1.trans e2)⟩, rep_pair (r1.mono e2) (fun _ r => r) fun _ r => ⟨_, Rch.tree r⟩⟩ run run le_rfl
  cases l1.symm.trans hu
  cases l2.1
  exact ⟨k.mono ((e1.trans e2).trans e3), (e1.trans e2).trans e3⟩

/-- **Any number of operations.** `T'` is only passed on. -/
theorem keep_run (ag : Matches σ M) (R : Top.Right Top.initV Top.progV κ σ) (room : σ.Room stateK) (b : Top.Big σ n B E s) (hn : a₀.length = n) (hB : ∀ y, some y ∈ a₀ → |y| ≤ B)
    (hT : ∀ ops x v, σ.L * (κ * ((Worst.assign corridor (Top.stateOf E a₀ ops) x v).cost + 1)) ≤ T) (en : Enough n E T SI SJ G) {policy : List ℤ → Op}
    (ok : ∀ seen, (policy seen).Ok n B) {p : Final.Word} {T' : ℕ} :
    ∀ (m : ℕ) {seen : List ℤ} {ops : List (ℕ × Option ℤ)} {h : Heap} {d : Final.Word} {es : List Event}, ops.length + m ≤ s → Top.OpsOk n B ops → Keep σ E a₀ SI SJ G ops h d →
      Rep h p Top.progV → RunT M p policy m h d seen es → (∀ e ∈ es, e.time ≤ T') →
      RunB M p policy (Top.progV.pairs + (SI + (SJ + E * G) + 9 * n + 3 * E + 14)) T' m h d seen es
  | 0, _, _, _, _, _, _, _, _, _, r, _ => r
  | m + 1, seen, ops, h, d, es, hm, ho, k, rp, ⟨t, h', v, d', z, es', r, h1, h2, h3⟩, ht => by
    subst h2
    refine ⟨(Rch.tree rp).within (k.rch hn b.pos), t, h', v, d', z, es', ht _ (List.mem_cons_self ..), r, h1, rfl, ?_⟩
    have ht' : ∀ e ∈ es', e.time ≤ T' := fun e he => ht e (List.mem_cons_of_mem _ he)
    have hk := ok seen
    generalize policy seen = q at hk r
    cases q with
    | assign x v =>
      obtain ⟨k1, e1⟩ := keep_assign ag R room b hn hB hT en ho (by omega) hk rp k r h1
      exact keep_run ag R room b hn hB hT en ok m (by simp; omega) (ho.snoc hk) k1 (rp.mono e1) h3 ht'
    | query l r' =>
      obtain ⟨k1, e1⟩ := keep_query hn b.pos rp k r h1
      exact keep_run ag R room b hn hB hT en ok m (by omega) ho k1 (rp.mono e1) h3 ht'

theorem RunB.more {p : Final.Word} {policy : List ℤ → Op} {S S' T : ℕ} (le : S ≤ S') : ∀ {m : ℕ} {h : Heap} {d : Final.Word} {seen : List ℤ} {es : List Event},
    RunB M p policy S T m h d seen es → RunB M p policy S' T m h d seen es
  | 0, _, _, _, _, r => r
  | _ + 1, _, _, _, _, ⟨w, t, h', v, d', z, es', h1, h2, h3, h4, h5⟩ => ⟨w.mono (fun _ => id) le, t, h', v, d', z, es', h1, h2, h3, h4, RunB.more le h5⟩

theorem input_pairs : ∀ A : List (Option ℤ), (listOf (A.map cell)).pairs ≤ 2 * A.length
  | [] => le_rfl
  | v :: A => by
    have h := input_pairs A
    have h' : (cell v).pairs ≤ 1 := by cases v <;> simp [cell, Final.Tree.pairs]
    simp only [List.map_cons, listOf, Final.Tree.pairs, List.length_cons]
    omega

/-- **After preprocessing.** The two programs are variables here, so that nobody computes with the large terms. `I.pairs + P.pairs + (2 n + 2)`: the programs and the input. -/
theorem keep_init {I P : Final.Tree} {iV pV : V} (hI : I.val = iV) (hP : P.val = pV) (ag : Matches σ M) (R : Top.Right iV pV κ σ) (b : Top.Big σ n B E s) (hn : a₀.length = n) (hB : ∀ y, some y ∈ a₀ → |y| ≤ B)
    (hT : σ.L * (κ * ((Worst.build corridor (Wrap.fixed E) (Worst.phiS 149) a₀).cost + 1)) ≤ T) (h1 : I.pairs + P.pairs + (2 * n + 2) + 3 * T ≤ SI) (h2 : I.pairs + P.pairs + (2 * n + 2) + 3 * T ≤ SJ) :
    let (h, i) := I.load #[]
    let (h, p) := P.load h
    let (h, x) := (Final.Tree.pair (listOf (a₀.map cell)) (.pair (.num B) (.num E))).load h
    ∀ {t : ℕ}, RunsT M t h i x h' d → Keep σ E a₀ SI SJ G [] h' d ∧ Rep h' p pV := by
  intro t r
  obtain ⟨r1, e1, _⟩ := load_spec I #[]
  obtain ⟨r2, e2, _⟩ := load_spec P (I.load #[]).1
  obtain ⟨r3, e3, _⟩ := load_spec (Final.Tree.pair (listOf (a₀.map cell)) (.pair (.num B) (.num E))) (P.load (I.load #[]).1).1
  rw [hI] at r1
  rw [hP] at r2
  obtain ⟨w, k1, k2⟩ := R.build E B a₀ (b.fits_pos b.le) (fun y hy => b.fits_value (hB y hy)) (Top.buildSafe σ n B E s a₀ b hn hB) ((Top.costs hn b.pos b.le).1.trans b.steps)
  obtain ⟨h'', u, r', k3, e4, _⟩ := k2.heap ag (r1.mono (e2.trans e3)) r3
  have r₂ := r'
  obtain ⟨c₁, z₁, q₁⟩ := r
  obtain ⟨c₂, z₂, q₂⟩ := r'
  cases steps_det q₁ q₂
  have w0 : Within #[] [] 0 := within_iff.2 ⟨∅, by simp, by simp, fun a ha => by simp at ha⟩
  have w1 := within_load (Final.Tree.pair (listOf (a₀.map cell)) (.pair (.num B) (.num E))) (within_load P (within_load I w0))
  have w2 := (r₂.within (w1.mono (ds' := [_, _]) (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto) le_rfl)).2
  have rd : Rch h' d (I.pairs + P.pairs + (2 * n + 2) + 3 * T) := (Rch.of_within w2 (by simp) k3).le (by
    have := input_pairs a₀
    simp only [Final.Tree.pairs]
    omega)
  refine ⟨⟨w, k3, k1, ?_⟩, r2.mono (e3.trans e4)⟩
  obtain ⟨_, _, _, _, _, _, rfl, -, -, -⟩ := state_words (ops := []) hn b.pos k1
  refine Pr.pair_mono (fun _ _ i => (Pr.to_reach i).le h1) (fun _ _ i => ?_) (Pr.split ⟨k3, rd⟩)
  refine Pr.pair_mono (fun _ _ => Pr.to_any) (fun _ _ i => ?_) (Pr.split i)
  refine Pr.pair_mono (fun _ _ => Pr.to_any) (fun _ _ i => ?_) (Pr.split i)
  refine Pr.pair_mono (fun _ _ => Pr.to_any) (fun _ _ i => ?_) (Pr.split i)
  refine Pr.pair_mono (fun _ _ i => (Pr.to_reach i).le (h2.trans (Nat.le_add_right _ _))) (fun _ _ i => ?_) (Pr.split i)
  refine Pr.pair_mono (fun _ _ => Pr.to_any) (fun _ _ i => ?_) (Pr.split i)
  exact Pr.pair_mono (fun _ _ => Pr.to_any) (fun _ _ => Pr.to_any) (Pr.split i)

/-! ### The bound -/

/-- The sum, with `X = L (n + E + 1) Φ`: `T` steps for an assignment, `T₀` for preprocessing. `P`, `P₀`, `g`, `o`, `k` are sizes of programs. -/
theorem sum_le {n E X κ T T₀ P P₀ g o k : ℕ} (hE : 1 ≤ E) (h1 : n + E + 1 ≤ X) (h2 : E * T ≤ 2 * (κ * X)) (h3 : T₀ ≤ 2 * (κ * X)) :
    let G := 1 + g + 3 * T
    let SJ := (P₀ + P + (2 * n + 2) + 3 * T₀) + (2 * n + (3 * E + 3) + 1 + o + 3 * T)
    let SI := SJ + E * G + k + 3 * T
    P + (SI + (SJ + E * G) + 9 * n + 3 * E + 14) ≤ (3 * P + 2 * P₀ + 2 * o + k + 2 * (1 + g) + 60 + 60 * κ) * X := by
  intro G SJ SI
  have X1 : 1 ≤ X := by omega
  have e1 : E * G = E * (1 + g) + 3 * (E * T) := by simp only [G]; ring
  have e2 : T ≤ E * T := Nat.le_mul_of_pos_left _ hE
  have e3 : E * (1 + g) ≤ (1 + g) * X := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have e4 := Nat.le_mul_of_pos_right (3 * P + 2 * P₀ + 2 * o + k) X1
  have e5 : (3 * P + 2 * P₀ + 2 * o + k + 2 * (1 + g) + 60 + 60 * κ) * X = (3 * P + 2 * P₀ + 2 * o + k) * X + 2 * ((1 + g) * X) + 60 * X + 60 * (κ * X) := by ring
  rw [e5]
  simp only [SI, SJ, e1]
  omega

/-- The steps of `E` assignments, and of preprocessing. -/
theorem times_le {L κ n E Φ : ℕ} (hE : 1 ≤ E) (hΦ : 1 ≤ Φ) :
    E * (L * (κ * ((n / E + 1) * Φ + 1))) ≤ 2 * (κ * (L * ((n + E + 1) * Φ))) ∧ L * (κ * ((n + 1) * Φ + 1)) ≤ 2 * (κ * (L * ((n + E + 1) * Φ))) := by
  have h1 : E * (n / E) * Φ ≤ n * Φ := Nat.mul_le_mul_right _ (Nat.mul_div_le n E)
  have h2 : E ≤ E * Φ := Nat.le_mul_of_pos_right _ hΦ
  have h3 : E * ((n / E + 1) * Φ + 1) ≤ 2 * ((n + E + 1) * Φ) := by
    have e1 : E * ((n / E + 1) * Φ + 1) = E * (n / E) * Φ + E * Φ + E := by ring
    have e2 : 2 * ((n + E + 1) * Φ) = 2 * (n * Φ) + 2 * (E * Φ) + 2 * Φ := by ring
    omega
  have h4 : (n + 1) * Φ + 1 ≤ 2 * ((n + E + 1) * Φ) := by
    have e1 : (n + 1) * Φ = n * Φ + Φ := by ring
    have e2 : 2 * ((n + E + 1) * Φ) = 2 * (n * Φ) + 2 * (E * Φ) + 2 * Φ := by ring
    omega
  constructor
  · calc _ = L * κ * (E * ((n / E + 1) * Φ + 1)) := by ring
      _ ≤ L * κ * (2 * ((n + E + 1) * Φ)) := Nat.mul_le_mul_left _ h3
      _ = _ := by ring
  · calc _ = L * κ * ((n + 1) * Φ + 1) := by ring
      _ ≤ L * κ * (2 * ((n + E + 1) * Φ)) := Nat.mul_le_mul_left _ h4
      _ = _ := by ring

/-- `SpaceStmt`; the programs become the variables `I`, `P`. -/
theorem space_for : ∀ I P : Final.Tree, Top.init = I → Top.prog = P → Top.SpaceStmt := by
  intro I P e1 e2
  have hI : I.val = Top.initV := by rw [← e1, init_val]
  have hP : P.val = Top.progV := by rw [← e2, prog_val]
  unfold Top.SpaceStmt
  rw [e1, e2]
  clear e1 e2
  obtain ⟨κ, bκ, hκ⟩ := Top.programs_ok
  have bK := Top.stateK_le
  have b1 := init_pairs
  have b2 := prog_pairs
  have b3 := order_pairs
  have b4 := take_pairs
  have b5 := go_pairs
  rw [← hI, tree_pairs] at b1
  have b6 := b2
  rw [← hP, tree_pairs] at b6
  have bound : 3 * Top.progV.pairs + 2 * (I.pairs + P.pairs) + 2 * (C.RangeLIS.Machine.orderT.code (lK := stateK)).pairs + takeC.pairs + 2 * (1 + (LaterRule.goC stateK).pairs) + 60 + 60 * κ
      ≤ 10 ^ 36 := by omega
  refine ⟨3 * Top.progV.pairs + 2 * (I.pairs + P.pairs) + 2 * (C.RangeLIS.Machine.orderT.code (lK := stateK)).pairs + takeC.pairs + 2 * (1 + (LaterRule.goC stateK).pairs) + 60 + 60 * κ,
    κ + stateK, bound, by omega, fun σ L ag room n B E s b a₀ policy hn hB ok _ _ h' d t₀ T' es r r' ht => ?_⟩
  obtain rfl : σ.L = L := ag.word
  have R := hκ σ b.whole (b.slow.mono rfl) (room.mono (by omega))
  have hΦ := one_le_phi 153 n
  have L1 : 1 ≤ σ.L := by have := σ.pos; omega
  have cost := Worst.tradeoff corridor_good (by norm_num : 2 ≤ 149) a₀ hn b.pos (Wrap.fixed_val E n) (Wrap.fixed_cost E n)
  obtain ⟨T, eT⟩ : ∃ T, T = σ.L * (κ * ((n / E + 1) * Phi 153 n + 1)) := ⟨_, rfl⟩
  obtain ⟨T₀, eT₀⟩ : ∃ T₀, T₀ = σ.L * (κ * ((n + 1) * Phi 153 n + 1)) := ⟨_, rfl⟩
  have hT : ∀ ops x v, σ.L * (κ * ((Worst.assign corridor (Top.stateOf E a₀ ops) x v).cost + 1)) ≤ T := fun ops x v => by
    rw [eT]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ ((cost ops).2.2.2.1 x v)))
  have hT₀ : σ.L * (κ * ((Worst.build corridor (Wrap.fixed E) (Worst.phiS 149) a₀).cost + 1)) ≤ T₀ := by
    rw [eT₀]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ (cost []).2.2.1))
  obtain ⟨t1, t2⟩ := times_le (L := σ.L) (κ := κ) (n := n) b.pos hΦ
  rw [← eT] at t1
  rw [← eT₀] at t2
  have X1 : n + E + 1 ≤ σ.L * ((n + E + 1) * Phi 153 n) := (Nat.le_mul_of_pos_right _ hΦ).trans (Nat.le_mul_of_pos_left _ L1)
  have S := sum_le (P := Top.progV.pairs) (P₀ := I.pairs + P.pairs) (g := (LaterRule.goC stateK).pairs) (o := (C.RangeLIS.Machine.orderT.code (lK := stateK)).pairs)
    (k := takeC.pairs) b.pos X1 t1 t2
  obtain ⟨SJ, eJ⟩ : ∃ SJ, SJ = (I.pairs + P.pairs + Top.progV.pairs + (2 * n + 2) + 3 * T₀) + (2 * n + (3 * E + 3) + 1 + (C.RangeLIS.Machine.orderT.code (lK := stateK)).pairs + 3 * T) := ⟨_, rfl⟩
  obtain ⟨G, eG⟩ : ∃ G, G = 1 + (LaterRule.goC stateK).pairs + 3 * T := ⟨_, rfl⟩
  simp only [← eJ, ← eG] at S
  obtain ⟨SI, eI⟩ : ∃ SI, SI = SJ + E * G + takeC.pairs + 3 * T := ⟨_, rfl⟩
  rw [← eI] at S
  have en : Enough n E T SI SJ G := ⟨eG.ge, by rw [orderS]; omega, eI.ge⟩
  have start : I.pairs + P.pairs + (2 * n + 2) + 3 * T₀ ≤ SJ := by omega
  obtain ⟨k, rp⟩ := keep_init (G := G) hI hP ag R b hn hB hT₀ (SI := SI) (by omega) start r
  have run := keep_run ag R (room.mono (by omega)) b hn hB hT en ok s (seen := []) (ops := []) (by simp) (fun o ho => by simp at ho) k rp r' ht
  exact RunB.more S run

/-- **The space of the state**, for every number of operations: part 4 of `FinalParts.lean`. -/
theorem spacePart : Top.SpaceStmt := space_for _ _ rfl rfl

end RangeLIS.Machine.Space
