module

public import RangeLIS.CubeOuter.ChainTails

/-!
# The chain of blocks: one call of a block

Proofs. `Setting` collects what is assumed once and for all: the contracts of parts 5 and 6 for every block, `CoverStmt`, and a tape that supports
the set `A` of the arrays that occur. `SlotOk a k s`: block `k` is right for the array `a`; it was built from an array of `A` that differs from
`a` in at most `s.used` points of the strip, `s.used` events ago. `external_ok` and `event_ok` check every hypothesis of the two contracts.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O7

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps

variable {β : Type} {M R : ℕ}

/-- What bounds everything. -/
abbrev big (N M B : ℕ) : ℕ := N + M + B + 3

/-- The bound for one reading of a profile, and for one step of a search for a key. -/
abbrev kap (n : ℕ) : ℕ := 10 * lg n

structure Setting (O : Blocks β M R) (inv : ℕ → ℤ → ℤ → BlockInv β M R) (P₁ P₂ : Price) (T c N B : ℕ)
    (ω : Tape (Shared.Scale M) R) (A : Finset Arr) : Prop where
  ht : 5 ≤ T
  tm : T ≤ M
  calm : ∀ n l r, BlockCalm (O.ops n l r) (inv n l r) P₁ T c n l r
  event : ∀ n l r, BlockEvent (O.ops n l r) (inv n l r) P₂ T c n l r
  cover : CoverStmt
  tape : Fixed.Supports T c N A ω

/-- An array that occurs. -/
structure Known (A : Finset Arr) (N B : ℕ) (a : Arr) : Prop where
  mem : a ∈ A
  len : a.length = N
  val : ∀ v ∈ vals a, |v| ≤ B

/-- At most `u` points of the strip are in one of the lists and not in the other. -/
def Near (X Y : Grid) (l r : ℤ) (u : ℕ) : Prop := ∀ i j, edits Y X (l, i) (r, j) ≤ u ∧ edits X Y (l, i) (r, j) ≤ u

def SlotOk (inv : ℕ → ℤ → ℤ → BlockInv β M R) (T N B : ℕ) (ω : Tape (Shared.Scale M) R) (A : Finset Arr) (a : Arr) (k : ℕ) (s : Slot β) : Prop :=
  2 * s.used ≤ T ∧ ∃ b ∈ A, Near (points a) (points b) (bd N M k) (bd N M (k + 1)) s.used ∧
    ∃ V, inv (big N M B) (bd N M k) (bd N M (k + 1)) ω s.st (points b) V (front a (bd N M k)) (points a) (2 * s.used)

/-! ### Few changed points -/

theorem near_self (X : Grid) (l r : ℤ) : Near X X l r 0 := fun i j => by simp [edits]

/-- The same points in the strip. -/
theorem Near.congr {a a' : Arr} {Y : Grid} {l r : ℤ} {u : ℕ} (h : Near (points a) Y l r u)
    (e : ∀ z : Point, l < z.1 → z.1 ≤ r → (z ∈ points a' ↔ z ∈ points a)) : Near (points a') Y l r u := by
  intro i j
  have q : dots (points a') (l, i) (r, j) = dots (points a) (l, i) (r, j) := by
    unfold dots
    rw [filter_ext (point_sorted a' 0) (point_sorted a 0) fun z hz => ?_]
    simp only [WaveLIS.interior, decide_eq_true_eq] at hz
    exact e z hz.1 hz.2.2.1
  have := h i j
  unfold edits at this ⊢
  rw [q]; exact this

/-- One cell changed. -/
theorem Near.step {a a' : Arr} {Y : Grid} {l r x : ℤ} {u : ℕ} (h : Near (points a) Y l r u) (e : Off x a a') :
    Near (points a') Y l r (u + 1) := by
  intro i j
  obtain ⟨h1, h2⟩ := h i j
  have e1 : edits (points a) (points a') (l, i) (r, j) ≤ 1 :=
    (edits_single (Y := points a') (x := x) (point_sorted a 0) (l, i) (r, j) fun z m hz => (e z hz).2 m).trans
    (show _ ≤ 1 by split_ifs <;> omega)
  have e2 : edits (points a') (points a) (l, i) (r, j) ≤ 1 :=
    (edits_single (Y := points a) (x := x) (point_sorted a' 0) (l, i) (r, j) fun z m hz => (e z hz).1 m).trans
    (show _ ≤ 1 by split_ifs <;> omega)
  have t1 := edits_triangle Y (points a) (points a') (l, i) (r, j)
  have t2 := edits_triangle (points a') (points a) Y (l, i) (r, j)
  omega

/-! ### The hypotheses of the contracts -/

variable {O : Blocks β M R} {inv : ℕ → ℤ → ℤ → BlockInv β M R} {P₁ P₂ : Price} {T c N B k : ℕ}
  {ω : Tape (Shared.Scale M) R} {A : Finset Arr} {a a' : Arr}

theorem keys_ok {a₁ a₂ a₃ a₄ : Arr} (h₁ : Known A N B a₁) (h₂ : Known A N B a₂) (h₃ : Known A N B a₃) (h₄ : Known A N B a₄) (y l r : ℤ) :
    Keys (Finset.Icc (-(B : ℤ)) B) (front a₁ y) (front a₂ y) (points a₃) (points a₄) l r := by
  have key : ∀ {a}, Known A N B a → ∀ v ∈ vals a, v ∈ Finset.Icc (-(B : ℤ)) B := fun h v hv => Finset.mem_Icc.2 (abs_le.1 (h.val v hv))
  refine ⟨fun z hz _ _ => key h₃ _ (value_mem hz), fun z hz _ _ => key h₄ _ (value_mem hz), fun i hi => ?_⟩
  rcases hi with hi | hi
  · exact key h₁ i (front_step hi)
  · exact key h₂ i (front_step hi)

theorem width (k : ℕ) : bd N M k ≤ bd N M (k + 1) ∧ (bd N M (k + 1) - bd N M k).toNat ≤ M := by
  obtain ⟨h1, h2⟩ := bd_step N M k; omega

namespace Setting

variable (S : Setting O inv P₁ P₂ T c N B ω A)
include S

theorem one_le : 1 ≤ M := by have := S.ht; have := S.tm; omega

theorem covered {b : Arr} {u : ℕ} (ha : a ∈ A) (hb : b ∈ A) (h : Near (points a) (points b) (bd N M k) (bd N M (k + 1)) u) (hu : u ≤ T) :
    Covered T M c (points a) (points b) (bd N M k) (bd N M (k + 1)) ω := by
  have ht := S.ht
  obtain ⟨w1, w2⟩ := width k
  have cut : ∀ k, bd N M k ∈ Fixed.cuts N := fun k => Finset.mem_Icc.2 (bd_range S.one_le)
  exact S.cover T M R c _ _ _ _ ω (by omega) w1 (point_sorted b 0)
    (S.tape a ha b hb _ (cut k) _ (cut (k + 1)) ⟨w1, w2, fun i j => ⟨(h i j).1.trans hu, (h i j).2.trans hu⟩⟩)

theorem sizes (k : ℕ) : 1 ≤ T ∧ T ≤ M ∧ M ≤ big N M B ∧ bd N M k ≤ bd N M (k + 1) ∧ (bd N M (k + 1) - bd N M k).toNat ≤ M :=
  ⟨by have := S.ht; omega, S.tm, by unfold big; omega, width k⟩

/-- A block that keeps its points and its profile. -/
theorem slot_same {s : Slot β} (h : SlotOk inv T N B ω A a k s) (e : front a (bd N M k) = front a' (bd N M k))
    (p : ∀ z : Point, bd N M k < z.1 → z.1 ≤ bd N M (k + 1) → (z ∈ points a' ↔ z ∈ points a)) : SlotOk inv T N B ω A a' k s := by
  obtain ⟨h1, b, hb, h2, V, h3⟩ := h
  obtain ⟨s1, s2, s3, s4, s5⟩ := S.sizes k
  exact ⟨h1, b, hb, h2.congr p, V, e ▸ ((S.calm _ _ _ s1 s2 s3 s4 s5 ω 0).2 _ _ _ _ _ _ h3).1 _ (point_sorted a' 0) p⟩

/-- A fresh block. -/
theorem build_ok (ha : Known A N B a) {t : Ordnode ℤ} (ht : TailOk a (bd N M k) t) :
    let e := (blockOf O N B k).build ω (readS t) (strip a (bd N M k) (bd N M (k + 1)))
    SlotOk inv T N B ω A a k ⟨e.val, 0⟩ ∧ e.cost ≤ P₁.unit (big N M B) (kap (big N M B)) * (R + 1) * (c + 1) * (M + 1) := by
  obtain ⟨w1, w2⟩ := bd_step N M k
  have hr := readS_ok (n := big N M B) ht (by rw [ha.len]; unfold big; omega)
  obtain ⟨s1, s2, s3, s4, s5⟩ := S.sizes k
  have small : Small (big N M B) (bd N M k) (bd N M (k + 1)) (points a) := ⟨w1, by unfold big; push_cast; omega, fun z hz _ _ => by
    have := abs_le.1 (ha.val _ (value_mem hz)); unfold Fit big; push_cast; omega⟩
  obtain ⟨⟨V, h1⟩, h2⟩ := (S.calm _ _ _ s1 s2 s3 s4 s5 ω (kap (big N M B))).1 (points a) _ (readS t) (point_sorted a 0) small
    (frontStmt a _) hr
  exact ⟨⟨Nat.zero_le _, a, ha.mem, near_self _ _ _, V, h1⟩, h2⟩

/-- **A block after the changed cell**: the profile that enters it changed on `I`. -/
theorem external_ok (ha : Known A N B a) (ha' : Known A N B a') {s : Slot β} (h : SlotOk inv T N B ω A a k s) {x : ℤ} (off : Off x a a')
    (hx : x ≤ bd N M k) {add : Bool} {I : Jump} (hc : Change add (front a (bd N M k)) (front a' (bd N M k)) (some I)) {t t' : Ordnode ℤ}
    (ht : TailOk a (bd N M k) t) (ht' : TailOk a' (bd N M k) t') :
    let e := (blockOf O N B k).external s.st (findS B) (readS (if add then t' else t)) (readS t') I
    SlotOk inv T N B ω A a' k ⟨e.val.1, s.used⟩ ∧ Change add (front a (bd N M (k + 1))) (front a' (bd N M (k + 1))) e.val.2 ∧
      e.cost ≤ P₁.unit (big N M B) (kap (big N M B)) * (kap (big N M B) + 1) * (R + 1) := by
  obtain ⟨h1, b, hb, h2, V, h3⟩ := h
  have p : ∀ z : Point, bd N M k < z.1 → z.1 ≤ bd N M (k + 1) → (z ∈ points a' ↔ z ∈ points a) := fun z q _ => off z (by omega)
  have h2' := h2.congr p
  obtain ⟨s1, s2, s3, s4, s5⟩ := S.sizes k
  have C := S.calm (big N M B) _ _ s1 s2 s3 s4 s5 ω (kap (big N M B))
  have g := (C.2 _ _ _ _ _ _ h3).1 _ (point_sorted a' 0) p
  have r1 := readS_ok (n := big N M B) ht (by rw [ha.len]; unfold big; omega)
  have r2 := readS_ok (n := big N M B) ht' (by rw [ha'.len]; unfold big; omega)
  have hi : Reads (if add then front a' (bd N M k) else front a (bd N M k)) (readS (if add then t' else t)) (kap (big N M B)) := by
    cases add
    · exact r1
    · exact r2
  obtain ⟨g1, g2, g3⟩ := (C.2 _ _ _ _ _ _ g).2.2 _ _ I _ (findS B) _ _ hc.moves hi r2 (keys_ok ha ha' ha' ha' _ _ _)
    (findS_ok (by unfold big; omega)) (S.covered ha'.mem hb h2' (by omega))
  refine ⟨⟨h1, b, hb, h2', V, g1⟩, ?_, g2⟩
  have g4 := g3 (fun j => front a (bd N M (k + 1)) j) (fun j => front a' (bd N M (k + 1)) j) fun j => ⟨?_, composeStmt a' _ _ j (width k).1⟩
  · cases add
    · exact g4.2 rfl
    · exact g4.1 rfl
  · have q := composeStmt a (bd N M k) (bd N M (k + 1)) j (width k).1
    obtain ⟨i, w, e⟩ := q
    have hE : ∀ i, entry (front a (bd N M k)) (points a) (bd N M k) i (bd N M (k + 1), j) =
        entry (front a (bd N M k)) (points a') (bd N M k) i (bd N M (k + 1), j) := by
      intro i
      unfold entry score
      rw [filter_ext (point_sorted a 0) (point_sorted a' 0) fun z hz => ?_]
      simp only [WaveLIS.interior, decide_eq_true_eq] at hz
      exact (p z hz.1 hz.2.2.1).symm
    exact ⟨i, ⟨w.1, fun i' q1 q2 => by rw [← hE, ← hE]; exact w.2 i' q1 q2⟩, (hE i).symm.trans e⟩

/-- **The block of the changed cell.** The point `(x, v)` is in the array with it, and the other array is this one without the point. -/
theorem event_ok (ha : Known A N B a) (ha' : Known A N B a') {s : Slot β} (h : SlotOk inv T N B ω A a k s) (hs : 2 * s.used + 2 ≤ T)
    {x v : ℤ} (off : Off x a a') (hx : bd N M k < x ∧ x ≤ bd N M (k + 1)) (hv : |v| ≤ B) {add : Bool}
    (hz : (x, v) ∈ points (if add then a' else a) ∧ (points (if add then a' else a)).erase (x, v) = points (if add then a else a'))
    {t : Ordnode ℤ} (ht : TailOk a (bd N M k) t) :
    let e := (blockOf O N B k).event s.st (findS B) (readS t) (x, v) add
    SlotOk inv T N B ω A a' k ⟨e.val.1, s.used + 1⟩ ∧ Change add (front a (bd N M (k + 1))) (front a' (bd N M (k + 1))) e.val.2 ∧
      e.cost ≤ P₂.unit (big N M B) (kap (big N M B)) * (kap (big N M B) + 1) * (R + 1) ^ 2 * (c + 1) * (T + M / T) := by
  obtain ⟨h1, b, hb, h2, V, h3⟩ := h
  have low : front a (bd N M k) = front a' (bd N M k) := front_low off hx.1
  have h2' := h2.step off
  have hf : Fit (big N M B) v := by have := abs_le.1 hv; unfold Fit big; push_cast; omega
  have st : CubeOuter.Step add (points a) (points a') (if add then points a else points a') (if add then points a' else points a) (x, v)
      (bd N M k) (bd N M (k + 1)) := by
    cases add
    · exact ⟨⟨point_sorted a 0, hz.1, hz.2.symm, hx.1, hx.2⟩, rfl, rfl⟩
    · exact ⟨⟨point_sorted a' 0, hz.1, hz.2.symm, hx.1, hx.2⟩, rfl, rfl⟩
  obtain ⟨s1, s2, s3, s4, s5⟩ := S.sizes k
  obtain ⟨⟨V', -, g1⟩, g2, g3⟩ := S.event (big N M B) _ _ s1 s2 s3 s4 s5 ω (kap (big N M B)) _ _ _ _ _ _ h3 _ _ _ _ add _ (findS B) (readS t) st hf
    (readS_ok ht (by rw [ha.len]; unfold big; omega)) (keys_ok ha ha ha ha' _ _ _) (findS_ok (by unfold big; omega)) hs
    (S.covered ha.mem hb h2 (by omega)) (S.covered ha'.mem hb h2' (by omega))
  refine ⟨⟨by omega, b, hb, h2', V', low ▸ g1⟩, ?_, g2⟩
  have c1 := fun j => composeStmt a (bd N M k) (bd N M (k + 1)) j (width k).1
  have c2 := fun j => composeStmt a' (bd N M k) (bd N M (k + 1)) j (width k).1
  rw [← low] at c2
  cases add
  · exact g3 _ _ fun j => ⟨c2 j, c1 j⟩
  · exact g3 _ _ fun j => ⟨c1 j, c2 j⟩

end Setting

end DynLIS.CubeOuter.O7
