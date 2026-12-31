import RangeLIS.PaperText.XGapDet

/-!
# Paper 1 with insertions, deletions and empty places

* **`cor_indel`** (`CorIndel`): cor:indel (a), from thm:worst (`RangeLIS.Headline.CorridorWorst`): every single query, assignment and emptying; insertions and deletions amortised.
* **`list_line`** (`ListLine`): from thm:main (`RangeLIS.Headline.Corridor`), one amortised bound for all updates.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.Headline (prob)

variable (V : Dyn Unit Arr (ℕ × Option ℤ))

/-- A deterministic structure keeps the contract with probability `1`. -/
theorem det_fixed {N T : ℕ} {P U Q : ℝ} (hs : ∀ a : Arr, a.length = N → ((V.start () a).cost : ℝ) ≤ P)
    (hr : ∀ a : Arr, a.length = N → ∀ ops l r, (V.ask (afterV V a ops) l r).val = rangeLis (opsApply a ops) l r ∧ ((V.ask (afterV V a ops) l r).cost : ℝ) ≤ Q)
    (he : ∀ a : Arr, a.length = N → ∀ qs, ((editTimes (playOn V cellsW (V.start () a).val a qs)).sum : ℝ) ≤ (editTimes (playOn V cellsW (V.start () a).val a qs)).length * U) :
    Fixed V cellsW (fun a => a.length = N ∧ Vals (fun _ => True) a) (CellsOk (fun _ => True) N) {()} T 0 P U Q where
  right a ha qs _ _ := by
    classical
    have : ∀ ω : Unit, AllRight cellsW (playOn V cellsW (V.start ω a).val a qs) := fun ω => (det_right V (hr a ha.1) qs []).1
    unfold prob
    rw [Finset.filter_true_of_mem fun ω _ => this ω, Finset.card_singleton]; norm_num
  start _ _ a ha := hs a ha.1
  edits _ _ a ha qs _ := he a ha.1 qs
  asks _ _ a ha qs _ := (det_right V (hr a ha.1) qs []).2

theorem all_ok (qs : List (Op Edit)) : ∀ q ∈ qs, ListOk (fun _ => True) q := fun q _ => by
  cases q with
  | edit e => cases e <;> simp [ListOk]
  | ask l r => trivial

/-- What both instances have in common. -/
theorem line_common {n T : ℕ} {P U Q R ε a Z : ℝ} {mem : Mem Unit Arr (ℕ × Option ℤ)} (hn : 1 ≤ n) (hU : 0 ≤ U) (hQ : 0 ≤ Q)
    (F : Fixed V cellsW (fun a => a.length = slotN n ∧ Vals (fun _ => True) a) (CellsOk (fun _ => True) (slotN n)) {()} (T * (5 * lg n ^ 2 + 1)) 0 P U Q)
    (hm : ∀ a : Arr, a.length = slotN n → ∀ rs, ∃ M : ℕ, (M : ℝ) ≤ Z ∧ mem () a rs M) (h1 : P + 240 * n ≤ R * ((n : ℝ) + 1) ^ (1 + ε)) (h2 : Z + 240 * n ≤ R * ((n : ℝ) + 1) ^ (1 + ε)) (h3 : Q + 2 * lg n + 4 ≤ R * ((n : ℝ) + 1) ^ (a + ε))
    {xs : Arr} (hx : xs.length ≤ n) (adv : Adv Edit) : LineBounds (gapV V n) (memG (fun _ => True) mem n) R ε a n xs (play (gapV V n) (listW n) adv T ((gapV V n).start () xs).val xs []) ∧
      ∀ k : ℕ, (((editTimes (play (gapV V n) (listW n) adv T ((gapV V n).start () xs).val xs [])).take k).sum : ℝ) ≤ k * (5 * lg n ^ 2 * (U + 20)) := by
  have A := coupled _ _ (by positivity) (gap_fixed V hn hU hQ F)
  have hv : Vals (fun _ => True) xs := fun _ _ => trivial
  have ok : ∀ seen, ListOk (fun _ => True) (adv seen) := fun seen => all_ok [adv seen] _ List.mem_cons_self
  have mem1 := Finset.mem_singleton_self ()
  refine ⟨⟨prob_unit (p := fun ω => AllRight (listW n) (play (gapV V n) (listW n) adv T ((gapV V n).start ω xs).val xs [])) (A.right xs ⟨hx, hv⟩ adv ok T le_rfl), ?_, ?_, fun x hx' l r hl => (A.asks () mem1 xs ⟨hx, hv⟩ adv ok T x hx' l r hl).trans h3⟩, A.edits () mem1 xs ⟨hx, hv⟩ adv ok T⟩
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact (A.start () mem1 xs ⟨hx, hv⟩).trans (by linarith)
  · obtain ⟨M, m1, m2⟩ := mem_list (ok := fun _ => True) (mem := mem) (ω := ()) (Z := Z) hn hx hv (all_ok _) fun rs _ => hm _ (startG_spec hn hx).1.length_cells rs
    exact ⟨M, m1.trans h2, m2⟩

/-! ### thm:main -/

/-- **`ListLine`.** -/
theorem list_line : ListLine := by
  intro ε hε
  obtain ⟨K, h⟩ := Headline.Corridor.2.2 (ε / 2) (by linarith)
  obtain ⟨R, hR⟩ := line_sizes K hε
  refine ⟨R, fun a n h0 h1 hn => ?_⟩
  intro E L xs hx adv t
  obtain ⟨r1, r2, r3, -, -⟩ := hR a n h0 h1 hn
  have up : ∀ x : ℝ, K * ((slotN n : ℝ) + 1) ^ x ≤ |K| * ((slotN n : ℝ) + 1) ^ x := fun x => mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  have F : Fixed (corV E) cellsW (fun a => a.length = slotN n ∧ Vals (fun _ => True) a) (CellsOk (fun _ => True) (slotN n)) {()} (t * (5 * lg n ^ 2 + 1)) 0
      (|K| * ((slotN n : ℝ) + 1) ^ (1 + ε / 2)) (|K| * ((slotN n : ℝ) + 1) ^ (1 - a + ε / 2)) (|K| * ((slotN n : ℝ) + 1) ^ (a + ε / 2)) := by
    refine det_fixed (corV E) (fun A hA => (h a h0 h1 A _ E hA rfl).1.trans (up _)) (fun A hA ops l r => ?_) (fun A hA qs => ?_)
    · obtain ⟨g1, g2⟩ := ((h a h0 h1 A _ E hA rfl).2 ops).1 l r
      exact ⟨g1, g2.trans (up _)⟩
    · obtain ⟨g1, g2⟩ := det_total (corV E) (a := A) (total := Corridor.Wrap.total Corridor.corridor (Corridor.Wrap.fixed E) A) (fun ops o => Corridor.Wrap.total_snoc A ops o) qs []
      have g3 := ((h a h0 h1 A _ E hA rfl).2 (editsOf qs)).2.1
      have g4 : (editTimes (playOn (corV E) cellsW ((corV E).start () A).val A qs)).sum = Corridor.Wrap.total Corridor.corridor (Corridor.Wrap.fixed E) A (editsOf qs) := (Nat.zero_add _).symm.trans g1
      have g5 : (editTimes (playOn (corV E) cellsW ((corV E).start () A).val A qs)).length = (editsOf qs).length := g2
      rw [g4, g5]
      exact g3.trans (mul_le_mul_of_nonneg_left (up _) (Nat.cast_nonneg _))
  obtain ⟨b1, b2⟩ := line_common (corV E) (T := t) (R := R) (ε := ε) (a := a) (Z := |K| * ((slotN n : ℝ) + 1) ^ (1 + ε / 2)) (mem := memC E) hn (by positivity) (by positivity) F
    (fun A hA rs => ⟨_, ((h a h0 h1 A _ E hA rfl).2 (editsOf rs)).2.2.2.trans (up _), le_rfl⟩) r1 r1 r2 hx adv
  exact ⟨b1, fun k => (b2 k).trans (mul_le_mul_of_nonneg_left r3 (Nat.cast_nonneg k))⟩

/-! ### thm:worst -/

/-- **cor:indel (a).** -/
theorem cor_indel : CorIndel := by
  intro ε hε
  obtain ⟨K, h⟩ := Headline.CorridorWorst.2.2 (ε / 2) (by linarith)
  obtain ⟨R, hR⟩ := line_sizes K hε
  refine ⟨R, fun a n h0 h1 hn => ?_⟩
  intro E L xs hx adv t
  obtain ⟨r1, r2, -, r4, r5⟩ := hR a n h0 h1 hn
  have up : ∀ x : ℝ, K * ((slotN n : ℝ) + 1) ^ x ≤ |K| * ((slotN n : ℝ) + 1) ^ x := fun x => mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  have single : ∀ A : Arr, A.length = slotN n → ∀ qs, EditsLe (playOn (worV E) cellsW ((worV E).start () A).val A qs) (|K| * ((slotN n : ℝ) + 1) ^ (1 - a + ε / 2)) := fun A hA qs =>
    det_single (worV E) (a := A) (fun ops o => (((h a h0 h1 A _ E hA rfl).2 ops).2.1 o.1 o.2).trans (up _)) qs []
  have F : Fixed (worV E) cellsW (fun a => a.length = slotN n ∧ Vals (fun _ => True) a) (CellsOk (fun _ => True) (slotN n)) {()} (t * (5 * lg n ^ 2 + 1)) 0
      (|K| * ((slotN n : ℝ) + 1) ^ (1 + ε / 2)) (|K| * ((slotN n : ℝ) + 1) ^ (1 - a + ε / 2)) (|K| * ((slotN n : ℝ) + 1) ^ (a + ε / 2)) := by
    refine det_fixed (worV E) (fun A hA => (h a h0 h1 A _ E hA rfl).1.trans (up _)) (fun A hA ops l r => ?_) (fun A hA qs => sum_edits (single A hA qs))
    obtain ⟨g1, g2⟩ := ((h a h0 h1 A _ E hA rfl).2 ops).1 l r
    exact ⟨g1, g2.trans (up _)⟩
  obtain ⟨b1, -⟩ := line_common (worV E) (T := t) (R := R) (ε := ε) (a := a) (Z := |K| * ((slotN n : ℝ) + 1) ^ (1 + ε / 2)) (mem := memW E) hn (by positivity) (by positivity) F
    (fun A hA rs => ⟨_, ((h a h0 h1 A _ E hA rfl).2 (editsOf rs)).2.2.trans (up _), le_rfl⟩) r1 r1 r2 hx adv
  -- the single operations, for any fixed requests
  have key := fun qs : List (Op Edit) => gap_single (worV E) (n := n) (U := |K| * ((slotN n : ℝ) + 1) ^ (1 - a + ε / 2)) (by positivity) qs (startG n xs).val ((worV E).start () (cellsOf (startG n xs).val)).val xs (startG_spec hn hx).1
    (single _ (startG_spec hn hx).1.length_cells _)
  have st : ((listWorst E n).start () xs).val = ((startG n xs).val, ((worV E).start () (cellsOf (startG n xs).val)).val) := (gap_start (worV E) hn hx ()).1
  have c0 : credit n (startG n xs).val = 0 := (startG_spec hn hx).2.2.1
  refine ⟨b1, fun x hx' i c hc => ?_, fun k => ?_⟩
  · rw [play_eq (listWorst E n) (listW n) adv, st] at hx'
    exact ((key _).1 x hx' i c hc).trans r4
  · obtain ⟨m, hm⟩ := times_take (fun e : Done Arr Edit => match e.op with
      | .edit d => d.moves
      | .ask _ _ => false) (play (listWorst E n) (listW n) adv t ((listWorst E n).start () xs).val xs []) k
    have hm' : (moveTimes (play (listWorst E n) (listW n) adv t ((listWorst E n).start () xs).val xs [])).take k = moveTimes ((play (listWorst E n) (listW n) adv t ((listWorst E n).start () xs).val xs []).take m) := hm
    have len : ((moveTimes (play (listWorst E n) (listW n) adv t ((listWorst E n).start () xs).val xs [])).take k).length ≤ k := List.length_take_le _ _
    change (((moveTimes (play (listWorst E n) (listW n) adv t ((listWorst E n).start () xs).val xs [])).take k).sum : ℝ) ≤ _
    rw [hm', play_eq (listWorst E n) (listW n) adv, playOn_take, st] at len ⊢
    have g := (key ((List.map Done.op (play (listWorst E n) (listW n) adv t ((startG n xs).val, ((worV E).start () (cellsOf (startG n xs).val)).val) xs [])).take m)).2
    rw [c0, Nat.cast_zero, mul_zero, zero_add] at g
    have g' := (le_add_of_nonneg_right (by positivity)).trans g
    refine g'.trans ?_
    calc _ ≤ (k : ℝ) * (5 * lg n ^ 2 * (|K| * ((slotN n : ℝ) + 1) ^ (1 - a + ε / 2) + 17) + 4 * lg n + 6) := mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left r5 (Nat.cast_nonneg k)

end RangeLIS.PaperText.XGap
