import RangeLIS.PaperText.USizeGoal
import RangeLIS.PaperText.USizeFrame
import RangeLIS.PaperText.LSmall

/-!
# The sizes of all stored numbers of the whole program, for free `S`

* `close`: from the conditions of the file, the frame and the terms to the list `stateQ`, for every bound `B ≥ (n+2)^6` that is large enough for the terms.
* **`goalSized`**: `GoalSized` of `USizeGoal.lean`: if the three kinds of terms have `TermSized`, then after every operation and after every single event, on every tape and for every policy, all stored numbers of `textQ serviceT leaf low high` are at most `(n+2)^b`, the limits and the credit at most `2^9 K lg^e n · n`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf WaveLIS Gap
open RangeLIS.BelowHalf.Frame (Env TermOps Frame FileSize joinT words_size grid_two)
open RangeLIS.BelowHalf.Words (getD_of term_of part_of)
open RangeLIS.PaperText.Below.TextFile (serviceT thin reach_slower)
open RangeLIS.PivotAlg (lg)

/-- What a bound of `(n+2)^6` is enough for. -/
theorem six {n : ℕ} (hn : 2 ≤ n) {B : ℤ} (h : ((n : ℤ) + 2) ^ 6 ≤ B) : 256 * ((n : ℤ) + 2) ≤ B ∧ 8 * (n : ℤ) ^ 2 ≤ B ∧ 1 + 6 * (2 * (n : ℤ) + 1) * n ^ 2 ≤ B := by
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = (n : ℤ) + 2 := ⟨_, rfl⟩
  have x4 : (4 : ℤ) ≤ x := by omega
  have hn' : (n : ℤ) = x - 2 := by omega
  rw [← hx] at h
  rw [hn', show x - 2 + 2 = x by ring]
  have p3 : (64 : ℤ) ≤ x ^ 3 := by calc (64 : ℤ) = 4 ^ 3 := by norm_num
    _ ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) x4 3
  have p5 : (1024 : ℤ) ≤ x ^ 5 := by calc (1024 : ℤ) = 4 ^ 5 := by norm_num
    _ ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) x4 5
  have a : 1024 * x ≤ x ^ 6 := by calc 1024 * x ≤ x ^ 5 * x := mul_le_mul_of_nonneg_right p5 (by omega)
    _ = _ := by ring
  have b : 64 * x ^ 3 ≤ x ^ 6 := by calc 64 * x ^ 3 ≤ x ^ 3 * x ^ 3 := mul_le_mul_of_nonneg_right p3 (by positivity)
    _ = _ := by ring
  have c : 4 * x ^ 2 ≤ x ^ 3 := by calc 4 * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right x4 (by positivity)
    _ = _ := by ring
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

/-- `H ≤ 8n²`, `P ≤ n²`, `E ≤ n`. -/
theorem params_small {n S : ℕ} (z : Sized n S) : sizeE n S ≤ n ∧ S * S ≤ n ^ 2 ∧ sizeH n S ≤ 8 * n ^ 2 := by
  refine ⟨?_, by rw [← pow_two]; exact Nat.pow_le_pow_left z.S_le 2, ?_⟩
  · have h1 := Nat.mul_le_mul_right (sizeE n S) z.S_two
    have h2 := z.epoch'
    omega
  · have h1 := z.first
    have h2 : sizeH n S ≤ sizeH n S * sizeR n S := Nat.le_mul_of_pos_right _ z.R_one
    have h3 : S ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left z.S_le 2
    omega

/-- **The limits and the credit** are at most `2^9 K lg^e n · n`. -/
theorem limits_small {n S : ℕ} (z : Sized n S) (K e : ℕ) : let C := 2 ^ 9 * (K * lg n ^ e * n); capU K e n S ≤ C ∧ capA K e n S ≤ C ∧ sizeE n S * capU K e n S ≤ C := by
  intro C
  have a : capU K e n S ≤ K * lg n ^ e * n := Nat.mul_le_mul_left _ z.S_le
  have b : capA K e n S ≤ 17 * (K * lg n ^ e * n) := (Nat.mul_le_mul_left _ (sizeA_le z)).trans_eq (by ring)
  have c : sizeE n S * capU K e n S ≤ 2 * (K * lg n ^ e * n) := calc
    sizeE n S * capU K e n S = K * lg n ^ e * (S * sizeE n S) := by unfold capU; ring
    _ ≤ K * lg n ^ e * (2 * n) := Nat.mul_le_mul_left _ z.epoch'
    _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩ <;> omega

variable {leaf low high : TermOps} {L : ℤ → leaf.State → Prop} {M : ℤ → low.State → Prop} {H : ℤ → high.State → Prop}
variable {Tl : Entry → List Point → ℕ → leaf.State → Prop} {Tm : Entry → List Point → ℕ → low.State → Prop} {Th : Entry → List Point → ℕ → high.State → Prop}

variable (L M H Tl Tm Th) in
/-- `B` is large enough for the terms. -/
structure Ample (env : Env) (B : ℤ) : Prop where
  leaf : ∀ e Z k s, k ≤ env.E → Tl e Z k s → L B s
  low : ∀ e Z k s, k ≤ env.E → Tm e Z k s → M B s
  high : ∀ e Z k s, k ≤ env.E → Th e Z k s → H B s

theorem epoch_close {n S m : ℕ} {ws : List ℕ} (g : Given n S m ws) {B : ℤ} (h6 : ((n : ℤ) + 2) ^ 6 ≤ B) (hB : Ample L M H Tl Tm Th (envQ n S (2 * m) ws) B) {Z : List Point} {k : ℕ} (hk : k ≤ sizeE n S) {G : (epochQ leaf low high).State}
    (h : EpochAt (envQ n S (2 * m) ws) Tl Tm Th Z k G) : epochN L M H B G := by
  obtain ⟨b1, -, b3⟩ := six (g.fit.two.trans g.fit.le) h6
  have x := g.slots; have p := h.part
  refine ⟨part_of _ (fun e he => ?_) fun d hd => by have : 0 ≤ d ∧ d ≤ 2 * (n : ℤ) := p.divs d hd; rw [abs_le]; omega, fun s hs => ?_⟩
  · have s := p.entries e he
    have id : e.id < G.part.entries.length := by
      have m : e.id ∈ List.range' 0 G.part.entries.length := p.nums ▸ List.mem_map_of_mem he
      simpa using m
    have cnt : ((G.part.entries.length : ℕ) : ℤ) ≤ 1 + 6 * (2 * n + 1) * n ^ 2 := by exact_mod_cast p.count
    obtain ⟨s1, s2, s3⟩ : 0 ≤ e.term.l ∧ e.term.l ≤ e.term.w ∧ e.term.w ≤ 2 * (n : ℤ) := s.within.span
    obtain ⟨⟨m1, m2⟩, m3, m4⟩ : (0 ≤ e.term.h ∧ e.term.h ≤ 2 * (n : ℤ)) ∧ 0 ≤ e.term.v ∧ e.term.v ≤ 2 * (n : ℤ) := s.mid
    refine ⟨by omega, term_of (Y := 2 * n) ⟨by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega⟩ (by omega), fun z hz => ?_⟩
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ : (0 < z.1 ∧ z.1 ≤ ((2 * m : ℕ) : ℤ)) ∧ 0 < z.2 ∧ z.2 ≤ 2 * (n : ℤ) := s.within.cols z hz
    push_cast at a2
    exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩
  · obtain ⟨i, e⟩ := getD_of hs
    obtain ⟨e, -, t⟩ := h.all e
    match s, t with
    | .leaf x, ⟨_, j, a, t⟩ => exact hB.leaf _ _ _ _ (a.trans hk) t
    | .low x, ⟨_, j, a, t⟩ => exact hB.low _ _ _ _ (a.trans hk) t
    | .high x, ⟨_, j, a, t⟩ => exact hB.high _ _ _ _ (a.trans hk) t

/-- **From the conditions to the list.**  `f` are the slots that the frame knows; between two events of an assignment they are not those of the file. -/
theorem close (K e : ℕ) {n S m : ℕ} {ws : List ℕ} (g : Given n S m ws) {B : ℤ} (h6 : ((n : ℤ) + 2) ^ 6 ≤ B) (hB : Ample L M H Tl Tm Th (envQ n S (2 * m) ws) B) {A' : List ℤ} {D : File} {f : Slots} {fr : Frame (epochQ leaf low high).State}
    (F : FileSize n A' D) (hf : ∀ p, some p ∈ f → p < n) (G : FrameAt Tl Tm Th (envQ n S (2 * m) ws) (capU K e n S) (capA K e n S) f fr) : stateQ L M H B (2 ^ 9 * (K * lg n ^ e * n)) (thin D, fr) := by
  have z := sized g.fit
  obtain ⟨b1, b2, -⟩ := six (g.fit.two.trans g.fit.le) h6
  obtain ⟨u1, u2, u3⟩ := limits_small z K e
  obtain ⟨p1, p2, p3⟩ := params_small z
  have x := g.slots; have le := g.fit.le
  obtain ⟨t1, t2, t3, t4⟩ := F.params
  obtain ⟨T, Mi, Li⟩ := G
  have q2 : ((S * S : ℕ) : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast p2
  have q3 : (sizeH n S : ℤ) ≤ 8 * (n : ℤ) ^ 2 := by exact_mod_cast p3
  have n0 : (0 : ℤ) ≤ (n : ℤ) ^ 2 := by positivity
  refine ⟨⟨by omega, by omega, by omega, All.cnt_ofN (Frame.lay_of (by omega) _ F.tree), fun p hp => ?_⟩, ?_⟩
  · obtain ⟨i, h⟩ := getD_of hp
    have := F.own i p h; omega
  · have ag : fr.age < sizeE n S := T.age
    refine ⟨T.env_eq.symm ▸ ⟨by omega, by omega, by push_cast; omega, fun w hw => by have := g.words w hw; omega, by omega, by omega, by omega, by omega⟩, T.U_eq.trans_le u1, T.Q_eq.trans_le u2, fun p hp => ?_, by omega,
      T.credit_le.trans u3, fun x hx => epoch_close g h6 hB ag.le (Li x hx)⟩
    have := hf p (by rw [← Mi]; simpa using hp); omega

/-- **`GoalSized`.** -/
theorem goalSized : GoalSized := by
  intro leaf low high L M H b₁ b₂ b₃ h₁ h₂ h₃
  have given : ∀ (a c S : ℕ) (A : List ℤ), Fit A.length S → ∀ bits, Given A.length S (buildS A).val.own.size (Odds.drawS a c A.length bits).val := fun a c S A fit bits => by
    have hA : 1 ≤ A.length := by have := fit.two; have := fit.le; omega
    have := (buildS_spec A).1.length_slots
    have : (buildS A).val.own.size = (buildS A).val.slots.length := (Array.length_toList ..).symm
    have := slotN_le' hA
    exact ⟨fit, by omega, words_size a c A.length bits⟩
  have large : ∀ (n : ℕ) {i : ℕ}, i ≤ max (max b₁ b₂) (max b₃ 6) → ((n : ℤ) + 2) ^ i ≤ ((n : ℤ) + 2) ^ max (max b₁ b₂) (max b₃ 6) := fun n i h => pow_le_pow_right₀ (by omega) h
  refine ⟨max (max b₁ b₂) (max b₃ 6), fun K e a c S A fit bits π hπ s => ?_, fun K e a c S A fit bits π hπ s p hp v => ?_⟩
  all_goals
    have g := given a c S A fit bits
    obtain ⟨Tl, il, nl⟩ := h₁ g
    obtain ⟨Tm, im, nm⟩ := h₂ g
    obtain ⟨Th, ih, nh⟩ := h₃ g
    have keep : Keeps leaf low high (envAt A.length S a c (buildS A).val.own bits) Tl Tm Th := ⟨il, im, ih⟩
    have ample : Ample L M H Tl Tm Th (envQ A.length S (2 * (buildS A).val.own.size) (Odds.drawS a c A.length bits).val) (((A.length : ℤ) + 2) ^ max (max b₁ b₂) (max b₃ 6)) :=
      ⟨fun e Z k s hk h => nl e Z k s hk h _ (large _ (by omega)), fun e Z k s hk h => nm e Z k s hk h _ (large _ (by omega)), fun e Z k s hk h => nh e Z k s hk h _ (large _ (by omega))⟩
    have h6 := large A.length (i := 6) (by omega)
    intro n V r
  · obtain ⟨F, G⟩ := frameAt_all K e a c S A fit bits hπ s keep
    have q : r = _ := (reach_slower (indexQ (epochQ leaf low high) K e a c S) bits A hπ s).1
    rw [q]
    refine ⟨close K e g h6 ample F (fun p hp => ?_) G, F.keys⟩
    obtain ⟨i, h⟩ := getD_of (a := File.own _) (by simpa [File.slots] using hp)
    exact F.own i p h
  · intro R I
    obtain ⟨F, Q, G⟩ := frameAt_events K e a c S A fit bits hπ s hp v keep
    let r₀ := (service I).reach π s ((service I).start bits A).val []
    obtain ⟨q, inv⟩ : r = ((thin r₀.1.1, r₀.1.2), r₀.2) ∧ FileInv (arrayRun A r₀.2) r₀.1.1 := reach_slower I bits A hπ s
    have eR : R = (thin (assignS r₀.1.1 p v).val.1, (assignS r₀.1.1 p v).val.2) := by
      change (TextFile.assignT r.1.1 p v).val = _
      rw [q]; exact (TextFile.assignT_eq inv (by rw [length_arrayRun]; exact hp) v).1
    have e1 : V.assign r.1 p v = (do let R ← TextFile.assignT r.1.1 p v; let s ← I.pushS r.1.2 R.2; return (R.1, s)) := rfl
    refine ⟨by rw [e1]; simp only [val_bind, val_pure]; rfl, ?_⟩
    rw [eR, q]
    refine ⟨fun z hz => ?_, F.keys, fun zs hz => ?_⟩
    · obtain ⟨z1, z2⟩ := Q z hz
      have b := (six (fit.two.trans fit.le) h6).1
      exact ⟨by change (z.slot : ℤ) ≤ ((A.length : ℤ) + 2) ^ _; omega, by change (z.idx : ℤ) ≤ ((A.length : ℤ) + 2) ^ _; omega⟩
    · obtain ⟨f, hf, w⟩ := G zs hz
      exact close K e g h6 ample F (fun p hp => by obtain ⟨i, h⟩ := List.getElem?_of_mem hp; exact hf.2 p (mem_owners.2 ⟨i, h⟩)) w

end RangeLIS.PaperText.Below.Trade
