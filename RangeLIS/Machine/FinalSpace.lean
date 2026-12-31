import RangeLIS.Machine.FinalTime

/-!
# `IntervalLIS`, with space

`final_of_parts`: the first theorem of `Statement.lean`, exactly as it is stated there, from the four statements of `FinalParts.lean`, which are its hypotheses.
All four are proved; the theorem without hypotheses is `Space.intervalLIS` in `SpaceFinal.lean`.

Space inside an operation, and in preprocessing, comes from the time (three pairs for each step: `RunB.run`, `RunsT.within`); between two operations it is `SpaceStmt`.

What the theorem does NOT say: that reachable pairs are the memory of a word RAM (this is in `RamMain.lean`); anything for more than `n ^ a` operations at one word size; how large `C` is: it contains the sizes of the programs and the constant of
the counted bounds, which is not computed. (The word size and the power of `bits` are in the statement.)
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Top

open V RangeLIS.Corridor
open Final (Op Correct answer Play bits cell listOf Heap Within)
open Final.Word

/-- The bound of `SpaceStmt`, as a power of `n`. -/
theorem between_real {L n E D₁ : ℕ} {K ε : ℝ} (hn : 1 ≤ n) (hE : E ≤ n + 1) (hε : 0 < ε) (hK1 : 1 ≤ K) (hK : (Phi 153 n : ℝ) ≤ K * ((n : ℝ) + 1) ^ ε)
    (hD : 2 * K * 2 ^ (1 + ε) ≤ D₁) : (between L n E : ℝ) ≤ L * (D₁ * (n : ℝ) ^ (1 + ε)) := by
  have p : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ((n + E + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + 1) := by exact_mod_cast (by omega : n + E + 1 ≤ 2 * (n + 1))
  have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ ε = ((n : ℝ) + 1) ^ (1 + ε) := by rw [Real.rpow_add p, Real.rpow_one]
  unfold between
  rw [Nat.cast_mul, Nat.cast_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ((n + E + 1 : ℕ) : ℝ) * (Phi 153 n : ℝ) ≤ 2 * ((n : ℝ) + 1) * (K * ((n : ℝ) + 1) ^ ε) := by gcongr
    _ = 2 * K * ((n : ℝ) + 1) ^ (1 + ε) := by rw [← h2]; ring
    _ ≤ 2 * K * (2 ^ (1 + ε) * (n : ℝ) ^ (1 + ε)) := by gcongr; exact succ_rpow hn (by linarith) le_rfl
    _ = 2 * K * 2 ^ (1 + ε) * (n : ℝ) ^ (1 + ε) := by ring
    _ ≤ _ := by gcongr

/-- `SpaceStmt` for any two programs. In the proof they are variables, so that nobody looks into the large terms `init`, `prog`. -/
def SpaceFor (I P : Final.Tree) (c Q : ℕ) : Prop := ∀ (σ : Setting) (L : ℕ), Sim.Matches σ ⟨L, []⟩ → σ.Room Q → ∀ (n B E s : ℕ), Big σ n B E s →
  ∀ (a₀ : _root_.RangeLIS.Arr) (policy : List ℤ → Op), a₀.length = n → (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ seen, (policy seen).Ok n B) → I.Fits L → P.Fits L →
    let (h, i) := I.load #[]
    let (h, p) := P.load h
    let (h, x) := (Final.Tree.pair (listOf (a₀.map cell)) (.pair (.num B) (.num E))).load h
    ∀ (h' : Heap) (d : Final.Word) (t₀ T : ℕ) (es : List Final.Event), Sim.RunsT ⟨L, []⟩ t₀ h i x h' d → Sim.RunT ⟨L, []⟩ p policy s h' d [] es →
      (∀ e ∈ es, e.time ≤ T) → Sim.RunB ⟨L, []⟩ p policy (c * between L n E) T s h' d [] es

/-- `SpaceStmt` and `SpaceFor` use different auxiliary functions for `match`. To compare them the programs must be variables: with `init`, `prog` the kernel would compute with the large terms. -/
theorem SpaceStmt.for_equal (h : SpaceStmt) : ∀ I P : Final.Tree, init = I → prog = P → ∃ c Q, c ≤ 10 ^ 36 ∧ Q ≤ 10 ^ 36 ∧ SpaceFor I P c Q := by
  intro I P e1 e2
  unfold SpaceStmt at h
  rw [e1, e2] at h
  exact h

theorem SpaceStmt.for_programs (h : SpaceStmt) : ∃ c Q, c ≤ 10 ^ 36 ∧ Q ≤ 10 ^ 36 ∧ SpaceFor init prog c Q := h.for_equal init prog rfl rfl

/-- A run by certificates, and the space between operations: this is `Play`. -/
theorem play_of_space {I P : Final.Tree} {c Q : ℕ} (hP : SpaceFor I P c Q) {σ : Setting} {L n B E s t₀ T S : ℕ} {A : List (Option ℤ)} {policy : List ℤ → Op}
    {es : List Final.Event} (m : Sim.Matches σ ⟨L, []⟩) (room : σ.Room Q) (big : Big σ n B E s) (hlen : A.length = n) (hB : ∀ y, some y ∈ A → |y| ≤ B)
    (hpol : ∀ seen, (policy seen).Ok n B) (play : Sim.EvPlay L σ σ I P (.pair (.num B) (.num E)) A policy t₀ s es) (short : ∀ e ∈ es, e.time ≤ T)
    (one : c * between L n E + 3 * T + 4 ≤ S) (start : I.pairs + P.pairs + (Final.Tree.pair (listOf (A.map cell)) (.pair (.num B) (.num E))).pairs + 3 * t₀ ≤ S) :
    Play L [] [] I P (.pair (.num B) (.num E)) A policy t₀ S s es := by
  obtain ⟨f1, f2, f3, h', d, r, r'⟩ := play.heap m m
  have between_ := hP σ L m room n B E s big A policy hlen hB hpol f1 f2 h' d t₀ T es r r' short
  have w0 : Within #[] [] 0 := Sim.within_iff.2 ⟨∅, by simp, by simp, fun a ha => by simp at ha⟩
  have w := Sim.within_load (Final.Tree.pair (listOf (A.map cell)) (.pair (.num B) (.num E))) (Sim.within_load P (Sim.within_load I w0))
  have r₀ := (r.within (w.mono (ds' := [_, _]) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto) le_rfl)).1
  exact ⟨f1, f2, f3, h', d, ⟨r₀.1, fun i hi s e => (r₀.2 i hi s e).mono (fun _ => id) (by omega)⟩, run_more one s (between_.run s)⟩

attribute [local irreducible] init prog in
/-- **`IntervalLIS` from the four parts.** -/
theorem final_of_parts (hS : BuildSafeStmt) (hA : AssignSafeStmt) (hQ : QuerySafeStmt) (hP : SpaceStmt) : Final.IntervalLIS := by
  obtain ⟨c, Q, -, bQ, hP⟩ := hP.for_programs
  refine ⟨init, prog, fun a ε hε => ?_⟩
  obtain ⟨W, eW⟩ : ∃ W, W = 1000 + 2 * a := ⟨_, rfl⟩
  rw [← eW]
  obtain ⟨D₀, hc⟩ := core hS hA hQ bQ eW hε
  obtain ⟨K, hK1, hK⟩ := phi_subpoly 153 hε
  obtain ⟨D₁, hD₁⟩ := exists_nat_ge (2 * K * 2 ^ (1 + ε))
  obtain ⟨D, eD⟩ : ∃ D, D = 3 * D₀ + (init.pairs + prog.pairs) + 4 + c * D₁ := ⟨_, rfl⟩
  refine ⟨W * D, fun α n B A policy s h0 h1 hlen hn hB hpol hs => ?_⟩
  obtain ⟨C, eC⟩ : ∃ C, C = W * D := ⟨_, rfl⟩
  rw [← eC]
  intro b N
  obtain ⟨σ, es, m, room, big, play, each, right⟩ := hc α n B A policy s h0 h1 hlen hn hB hpol hs
  have hβ := two_le_bits (B := B) hn
  have hL : 1 ≤ W * bits n B := Nat.mul_pos (by omega) (by omega)
  have time : ∀ e : ℝ, machT (W * bits n B) D₀ n e ≤ ⌊(n : ℝ) ^ e * b⌋₊ := fun e => machT_le eC.ge (by omega)
  have X0 : 0 ≤ (n : ℝ) ^ (1 + ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have L0 : (0 : ℝ) ≤ (W * bits n B : ℕ) := Nat.cast_nonneg _
  -- in an operation
  have one : c * between (W * bits n B) n ⌈((n : ℝ) + 1) ^ α⌉₊ + 3 * machT (W * bits n B) D₀ n (1 + ε) + 4 ≤ N := by
    refine absorb eC.ge ?_
    have h := ops_pairs (D₀ := D₀) hL hn (by linarith : 0 ≤ 1 + ε)
    have h' := mul_le_mul_of_nonneg_left (between_real (L := W * bits n B) hn (period_le h1) hε hK1 (hK n) hD₁) (Nat.cast_nonneg (α := ℝ) c)
    have h'' : (0 : ℝ) ≤ (init.pairs + prog.pairs : ℕ) * ((W * bits n B : ℕ) * (n : ℝ) ^ (1 + ε)) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg L0 X0)
    rw [eD]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h h' h'' ⊢
    linarith
  -- in preprocessing
  have start : startP A B ⌈((n : ℝ) + 1) ^ α⌉₊ + 3 * machT (W * bits n B) D₀ n (1 + ε) ≤ N := by
    refine absorb eC.ge ?_
    have h := start_pairs (L := W * bits n B) (D₀ := D₀) (B := B) (E := ⌈((n : ℝ) + 1) ^ α⌉₊) hL hn hlen hε
    have h'' : (0 : ℝ) ≤ (c * D₁ : ℕ) * ((W * bits n B : ℕ) * (n : ℝ) ^ (1 + ε)) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg L0 X0)
    rw [eD]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h h'' ⊢
    linarith
  have short : ∀ e ∈ es, e.time ≤ machT (W * bits n B) D₀ n (1 + ε) := fun e he => by
    have h := each e he
    have m1 := machT_mono (W * bits n B) D₀ hn (by linarith : 1 - α + ε ≤ 1 + ε)
    have m2 := machT_mono (W * bits n B) D₀ hn (by linarith : α + ε ≤ 1 + ε)
    split at h <;> omega
  unfold startP at start
  have run : Play (W * bits n B) [] [] init prog (.pair (.num B) (.num ⌈((n : ℝ) + 1) ^ α⌉₊)) A policy (machT (W * bits n B) D₀ n (1 + ε)) N s es :=
    play_of_space hP m room big hlen hB hpol play short one start
  refine ⟨es, play_mono run (time (1 + ε)), fun e he => ?_, right⟩
  have h := each e he
  cases c : e.op.isAssign
  · simp only [c, Bool.false_eq_true, ite_false] at h ⊢; exact h.trans (time _)
  · simp only [c, ite_true] at h ⊢; exact h.trans (time _)

end RangeLIS.Machine.Top
