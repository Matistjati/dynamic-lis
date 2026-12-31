import RangeLIS.BelowHalf.SelTwo

/-!
# E2: one list of pivots with its tree

**Paper:** `lem:pick`.

`Half`: names and arguments on two sides of the pivots `s0 … s1`; every argument goes with every pivot, and the pivots of a name are a final part.

* `Half.family`, `Half.runs`, **`Half.osc`**: the hypotheses of the tree of paper 2, each pivot in a run of its own; the oscillation telescopes to `≤ 2 ℓ`.
* **`half_build`**: "Each root contributes `O(Λ)` tied-copy changes", `≲ 1 + r + ℓ`.
* **`half_ask`**: "all candidates in one such part have received the same constant added score since the last build: therefore the maximizing order in every old subtree is still correct there":
  the tree of the scores `F₀`, `M₀`, read with the scores `F`, `M`, which differ by constants from them on the part.
-/

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps Ord
open DynLIS.CubeOuter (lg Price)
open DynLIS.CubeBlock.K3 (first first_iff first_congr Up Cheap one_le_lg)

/-- The first site of the name `i`. -/
def loOf (B : Frame) (E : ℤ → ℤ → Bool) (i : ℤ) : ℤ := (first B.s0 B.s1 fun k => return E i k).val

/-- Every argument has all sites; the sites of a name are a final part, for a later name a smaller one.  The entries of `M` are lengths, at most `ℓ`. -/
structure Half (B : Frame) (y₀ : ℤ) (E : ℤ → ℤ → Bool) (F M : PMat) (ℓ : ℕ) : Prop where
  okF : ∀ i z, F.ok i z ↔ (B.n0 ≤ i ∧ i ≤ B.n1) ∧ (B.s0 ≤ z ∧ z ≤ B.s1) ∧ E i z = true
  okM : ∀ z x, M.ok z x ↔ (B.s0 ≤ z ∧ z ≤ B.s1) ∧ y₀ ≤ x ∧ x ≤ B.x1
  up : ∀ i z w, B.s0 ≤ z → z ≤ w → w ≤ B.s1 → E i z = true → E i w = true
  down : ∀ i k z, i ≤ k → E k z = true → E i z = true
  incF : F.Inc
  incM : M.Inc
  len : ∀ z x, M.ok z x → 0 ≤ M.val z x ∧ M.val z x ≤ ℓ
  args : y₀ ≤ B.x1

variable {B : Frame} {S : Src} {y₀ : ℤ} {E : ℤ → ℤ → Bool} {F M F₀ M₀ : PMat} {ℓ n κ : ℕ} {i x a b e f c : ℤ}

theorem Half.lo_iff (H : Half B y₀ E F M ℓ) {z : ℤ} (h1 : B.s0 ≤ z) (h2 : z ≤ B.s1) : loOf B E i ≤ z ↔ E i z = true := by
  have := first_iff (p := fun k => return E i k) (lo := B.s0) (hi := B.s1) (fun j k j1 jk k2 h => H.up i j k j1 jk k2 h) h1 h2
  exact this.symm

theorem Half.family (H : Half B y₀ E F M ℓ) (hs : B.s0 ≤ B.s1) : Family B F M (loOf B E) fun _ => y₀ where
  okF i z := by
    rw [H.okF i z]
    exact and_congr_right fun _ => and_congr_right fun h => (H.lo_iff h.1 h.2).symm
  okM := H.okM
  lo_mono i k _ ik _ := by
    have r := DynLIS.CubeBlock.K3.first_range (fun z => return E k z) (show B.s0 ≤ B.s1 + 1 by omega)
    change B.s0 ≤ loOf B E k ∧ loOf B E k ≤ B.s1 + 1 at r
    have r' := DynLIS.CubeBlock.K3.first_range (fun z => return E i z) (show B.s0 ≤ B.s1 + 1 by omega)
    change B.s0 ≤ loOf B E i ∧ loOf B E i ≤ B.s1 + 1 at r'
    by_cases c : loOf B E k ≤ B.s1
    · exact (H.lo_iff r.1 c).2 (H.down i k _ ik ((H.lo_iff r.1 c).1 le_rfl))
    · omega
  ad_mono _ _ _ _ _ := le_rfl
  incF := H.incF
  incM := H.incM

/-- All sites after the first one. -/
abbrev Frame.each (B : Frame) : Steps (List ℤ) := upto B.s1 (B.s0 + 1)

theorem Half.runs (H : Half B y₀ E F M ℓ) : Runs B F M B.each.val := by
  obtain ⟨u1, u2, -⟩ := upto_does B.s1 _ (B.s0 + 1) rfl
  refine ⟨u1, fun e he => by have := (u2 e).1 he; omega, fun z x hz h1 h2 => ?_, fun i z hz h1 h2 => ?_⟩
  · have a := ((H.okM z x).1 h1).1; have b := ((H.okM (z + 1) x).1 h2).1
    exact absurd ((u2 (z + 1)).2 ⟨by omega, b.2⟩) hz
  · have a := ((H.okF i z).1 h1).2.1; have b := ((H.okF i (z + 1)).1 h2).2.1
    exact absurd ((u2 (z + 1)).2 ⟨by omega, b.2⟩) hz

/-- The oscillation of the difference of two neighbouring rows is that between the first and the last argument. -/
theorem Half.osc (H : Half B y₀ E F M ℓ) (hs : B.s0 ≤ B.s1) : ∃ o : ℤ → ℕ, Osc M o ∧ ∑ z ∈ Finset.Ico B.s0 B.s1, o z ≤ 2 * ℓ := by
  have ok : ∀ z x, B.s0 ≤ z → z ≤ B.s1 → y₀ ≤ x → x ≤ B.x1 → M.ok z x := fun z x h1 h2 h3 h4 => (H.okM z x).2 ⟨⟨h1, h2⟩, h3, h4⟩
  refine ⟨fun z => (gap M z (z + 1) y₀ - gap M z (z + 1) B.x1).toNat, fun z x y h1 h2 h3 h4 => ?_, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := (H.okM _ _).1 h1; obtain ⟨b1, -⟩ := (H.okM _ _).1 h2; obtain ⟨-, c2, c3⟩ := (H.okM _ _).1 h3
    have g1 := gap_anti (l := z) (r := z + 1) H.incM (by omega) a2 h1 (ok _ _ b1.1 b1.2 le_rfl H.args)
    have g2 := gap_anti (l := z) (r := z + 1) H.incM (by omega) c3 (ok _ _ a1.1 a1.2 H.args le_rfl) h4
    beta_reduce
    unfold gap at *; omega
  · have tele : ∀ t, B.s0 ≤ t → t ≤ B.s1 → ((∑ z ∈ Finset.Ico B.s0 t, (gap M z (z + 1) y₀ - gap M z (z + 1) B.x1).toNat : ℕ) : ℤ) = gap M B.s0 t y₀ - gap M B.s0 t B.x1 := by
      intro t ht
      induction t, ht using Int.leInduction with
      | base => intro _; simp [gap]
      | succ t ht ih =>
        intro ht2
        have g := gap_anti (l := t) (r := t + 1) H.incM (by omega) H.args (ok t _ ht (by omega) H.args le_rfl) (ok (t + 1) _ (by omega) ht2 le_rfl H.args)
        rw [Ico_succ ht, Finset.sum_insert (by simp), Nat.cast_add, ih (by omega)]
        unfold gap at *; omega
    have := tele B.s1 hs le_rfl
    have a1 := H.len _ _ (ok B.s0 y₀ le_rfl hs le_rfl H.args)
    have a2 := H.len _ _ (ok B.s1 y₀ hs le_rfl le_rfl H.args)
    have a3 := H.len _ _ (ok B.s0 B.x1 le_rfl hs H.args le_rfl)
    have a4 := H.len _ _ (ok B.s1 B.x1 hs le_rfl H.args le_rfl)
    beta_reduce
    unfold gap at this ⊢; omega

/-! ### The build -/

/-- `n` bounds the three axes. -/
structure Half.Fits (B : Frame) (y₀ : ℤ) (n : ℕ) : Prop where
  names : B.n1 - B.n0 ≤ n
  some : B.s0 ≤ B.s1
  sites : B.s1 - B.s0 ≤ n
  args : B.x1 - y₀ ≤ n

/-- A right tree over all sites, each in a run of its own. -/
abbrev Half.Tree (B : Frame) (y₀ : ℤ) (E : ℤ → ℤ → Bool) (F M : PMat) (n : ℕ) (T : Sel.Tree) : Prop := T.Whole B F M (loOf B E) (fun _ => y₀) B.each.val n

/-- **The build**: one price for each site and each unit of length. -/
def half_build : {P : Price // ∀ (n κ : ℕ) (B : Frame) (S : Src) (y₀ : ℤ) (E : ℤ → ℤ → Bool) (F M : PMat) (ℓ : ℕ), Half B y₀ E F M ℓ → Half.Fits B y₀ n →
    S.Reads κ B F M (loOf B E) (fun _ => y₀) → let T := do { let es ← B.each; Tree.build S B es }
      Half.Tree B y₀ E F M n T.val ∧ T.cost ≤ P.unit n κ * (1 + (B.s1 - B.s0).toNat + ℓ)} := by
  obtain ⟨P₂, h₂⟩ := Store.findGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => 2 * (7 + (((lg n * (κ + 1) + 1) + κ + 2 * P₂.unit n (2 * κ) + (lg n * (2 * (lg n * (lg n + 2) + 2 * κ + 1) + 1) + 2) + 4) + 1) * (2 * lg n)) := by cheap
  have hP' : ∀ n κ, 2 * (7 + (Tree.joinCost P₂ n κ (Tree.fullCost n κ (lg n)) + 1) * (2 * lg n)) ≤ P.unit n κ := hP
  refine ⟨P, fun n κ B S y₀ E F M ℓ H hB R => ?_⟩
  obtain ⟨o, o1, o2⟩ := H.osc hB.some
  obtain ⟨u1, u2, u3, u4⟩ := upto_does B.s1 _ (B.s0 + 1) rfl
  obtain ⟨a, b, c, d⟩ := Tree.build_does (H.family hB.some) R H.runs o1 (n := n) ⟨hB.names, hB.some, hB.sites, hB.args⟩ h₂
  simp only [val_bind, cost_bind]
  refine ⟨⟨a, b, c.1, c.2⟩, ?_⟩
  have h1 := one_le_lg n
  have hP'' := hP' n κ
  have len : (B.each.val).length = (B.s1 - B.s0).toNat := by rw [u3]; omega
  have cst : B.each.cost ≤ 2 * (1 + (B.s1 - B.s0).toNat) := by have : B.each.cost ≤ _ := u4; omega
  rw [len] at d
  generalize (B.s1 - B.s0).toNat = r at *
  generalize ∑ z ∈ Finset.Ico B.s0 B.s1, o z = O at *
  generalize Tree.joinCost P₂ n κ (Tree.fullCost n κ (lg n)) + 1 = J at *
  have h2 : 2 * r + 1 + lg n * O ≤ 2 * lg n * (1 + r + 2 * ℓ) := by nlinarith [Nat.mul_le_mul_left (lg n) o2]
  calc _ ≤ 2 * (1 + r) + (5 * (1 + r) + J * (2 * lg n * (1 + r + 2 * ℓ))) := Nat.add_le_add cst (d.trans (Nat.add_le_add_left (Nat.mul_le_mul_left J h2) _))
    _ ≤ (7 + J * (2 * lg n)) * (1 + r + 2 * ℓ) := by nlinarith
    _ ≤ (7 + J * (2 * lg n)) * (2 * (1 + r + ℓ)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (7 + J * (2 * lg n)) * (1 + r + ℓ) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hP''

/-! ### Reading with changed scores -/

/-- The scores `F`, `M` without a program. -/
def pureSrc (B : Frame) (y₀ : ℤ) (E : ℤ → ℤ → Bool) (F M : PMat) : Src := ⟨fun i z => return F.val i z, fun i => return loOf B E i, fun z x => return M.val z x, fun _ => return y₀⟩

theorem pureSrc_reads (B : Frame) (y₀ : ℤ) (E : ℤ → ℤ → Bool) (F M : PMat) : (pureSrc B y₀ E F M).Reads 0 B F M (loOf B E) fun _ => y₀ :=
  ⟨fun _ _ _ => ⟨rfl, le_rfl⟩, fun _ _ _ => ⟨rfl, le_rfl⟩, fun _ _ _ => ⟨rfl, le_rfl⟩, fun _ _ _ => ⟨rfl, le_rfl⟩⟩

namespace Tree

variable {lo ad : ℤ → ℤ} {es : List ℤ} {S' : Src}

/-- If all offers of the tree have grown by `c`, so has what `full` finds; it takes the same path. -/
theorem full_shift {k : ℕ} : ∀ T : Tree, T.Is B F M lo ad es n → (∀ z, T.lo ≤ z → z ≤ T.hi → (bid S i x z).val = (bid S' i x z).val + c ∧ (bid S i x z).cost ≤ k) →
    (full S i x T).val = (full S' i x T).val + c ∧ (full S i x T).cost ≤ (k + 1) * (full S' i x T).cost
  | one l r, h, hb => by
    obtain ⟨h1, h2⟩ := hb r h.1.2.1 le_rfl
    simp only [full, val_bind, cost_bind, cost_tick]
    exact ⟨h1, by nlinarith [Nat.zero_le (k * (bid S' i x r).cost)]⟩
  | two l r sw p q, h, hb => by
    obtain ⟨⟨h1, h2⟩, ⟨rfl, rfl, h3⟩, -⟩ := h
    have a := h1.range; have b := h2.range
    obtain ⟨p1, p2⟩ := full_shift p h1 fun z z1 z2 => hb z z1 (by simp only [hi_two]; omega)
    obtain ⟨q1, q2⟩ := full_shift q h2 fun z z1 z2 => hb z (by simp only [lo_two]; omega) z2
    simp only [full, val_bind, cost_bind, cost_tick, val_ite, cost_ite]
    split_ifs
    · exact ⟨q1, by nlinarith [Nat.zero_le (k * (turn sw x).cost)]⟩
    · exact ⟨p1, by nlinarith [Nat.zero_le (k * (turn sw x).cost)]⟩

/-- The same for a part. -/
theorem part_shift {k : ℕ} : ∀ T : Tree, T.Is B F M lo ad es n → max a T.lo ≤ min b T.hi →
    (∀ z, max a T.lo ≤ z → z ≤ min b T.hi → (bid S i x z).val = (bid S' i x z).val + c ∧ (bid S i x z).cost ≤ k) →
    (part S i x a b T).val = (part S' i x a b T).val + c ∧ (part S i x a b T).cost ≤ (k + 1) * (part S' i x a b T).cost
  | one l r, h, hm, hb => by
    simp only [lo_one, hi_one] at hm hb
    obtain ⟨h1, h2⟩ := hb (min b r) hm le_rfl
    simp only [part, val_bind, cost_bind, cost_tick]
    exact ⟨h1, by nlinarith [Nat.zero_le (k * (bid S' i x (min b r)).cost)]⟩
  | two l r sw p q, h, hm, hb => by
    have h' := h
    obtain ⟨⟨h1, h2⟩, ⟨rfl, rfl, h3⟩, -⟩ := h
    have g1 := h1.range; have g2 := h2.range
    simp only [lo_two, hi_two] at hm hb
    simp only [part, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    by_cases e1 : a ≤ p.lo ∧ q.hi ≤ b
    · simp only [if_pos e1]
      obtain ⟨u, v⟩ := full_shift (S := S) (S' := S') (i := i) (x := x) (c := c) (k := k) _ h' fun z z1 z2 => hb z (by simp only [lo_two] at z1; omega) (by simp only [hi_two] at z2; omega)
      exact ⟨u, by nlinarith⟩
    simp only [if_neg e1]
    by_cases e2 : b ≤ p.hi
    · simp only [if_pos e2]
      obtain ⟨u, v⟩ := part_shift p h1 (by omega) fun z z1 z2 => hb z z1 (by omega)
      exact ⟨u, by nlinarith⟩
    simp only [if_neg e2]
    by_cases e3 : p.hi < a
    · simp only [if_pos e3]
      obtain ⟨u, v⟩ := part_shift q h2 (by omega) fun z z1 z2 => hb z (by omega) z2
      exact ⟨u, by nlinarith⟩
    simp only [if_neg e3]
    obtain ⟨u, v⟩ := part_shift p h1 (by omega) fun z z1 z2 => hb z z1 (by omega)
    obtain ⟨u', v'⟩ := part_shift q h2 (by omega) fun z z1 z2 => hb z (by omega) z2
    exact ⟨by rw [u, u', max_add_add_right], by nlinarith⟩

end Tree

/-- The steps of a question to a tree with changed scores. -/
def movedCost (n κ : ℕ) : ℕ := κ + (lg n * (κ + 1) + 1) + (2 * κ + 1) * (2 * (lg n + 1) * (lg n * (lg n + 2) + 4))

/-- **A question to an old tree.**  `T` was built for `F₀`, `M₀`; on the sites `a … b` the scores of now are those plus `e` and plus `f`. -/
theorem half_ask (H₀ : Half B y₀ E F₀ M₀ ℓ) (H : Half B y₀ E F M ℓ) (hB : Half.Fits B y₀ n) {T : Tree} (hT : Half.Tree B y₀ E F₀ M₀ n T) (R : S.Reads κ B F M (loOf B E) fun _ => y₀)
    (i1 : B.n0 ≤ i) (i2 : i ≤ B.n1) (hx : x ≤ B.x1) (hF : ∀ z, a ≤ z → z ≤ b → F₀.ok i z → F.val i z = F₀.val i z + e) (hM : ∀ z, a ≤ z → z ≤ b → M₀.ok z x → M.val z x = M₀.val z x + f) :
    IsBest (within (offer F M i) a b) x (T.best S B i x a b).val ∧ (T.best S B i x a b).cost ≤ movedCost n κ := by
  have hB' : Sel.Fits B (fun _ => y₀) n := ⟨hB.names, hB.some, hB.sites, hB.args⟩
  obtain ⟨c1, ⟨⟨c2, c3⟩, c4, c5⟩, c6⟩ := Tree.clip_does (H.family hB.some) R hB' i1 i2 hx a b
  have ab : ∀ z, (Tree.clip S B i x a b).val.1 ≤ z → z ≤ (Tree.clip S B i x a b).val.2 → a ≤ z ∧ z ≤ b := fun z z1 z2 => ((c1 z).2 ⟨z1, z2⟩).1.2
  simp only [Tree.best, val_bind, cost_bind, val_ite, cost_ite, val_pure, cost_pure]
  generalize Tree.clip S B i x a b = c at *
  unfold movedCost
  split_ifs with h
  · obtain ⟨p1, p2⟩ := Tree.part_in (H₀.family hB.some) (pureSrc_reads B y₀ E F₀ M₀) H₀.runs hT i1 i2 hx c2 c3 c4 c5 le_rfl h le_rfl
    have bids : ∀ z, max c.val.1 T.lo ≤ z → z ≤ min c.val.2 T.hi → bidV F M i x z = bidV F₀ M₀ i x z + (e + f) ∧ (Tree.bid S i x z).val = (Tree.bid (pureSrc B y₀ E F₀ M₀) i x z).val + (e + f) ∧
        (Tree.bid S i x z).cost ≤ 2 * κ := fun z z1 z2 => by
      obtain ⟨-, k1, k2⟩ := (c1 z).2 ⟨by omega, by omega⟩
      have k1' : F₀.ok i z := (H₀.okF i z).2 ((H.okF i z).1 k1)
      have k2' : M₀.ok z x := (H₀.okM z x).2 ((H.okM z x).1 k2)
      obtain ⟨z3, z4⟩ := ab z (by omega) (by omega)
      obtain ⟨b1, b2⟩ := bid_does R k1 k2
      have e1 : bidV F M i x z = bidV F₀ M₀ i x z + (e + f) := by unfold bidV; rw [hF z z3 z4 k1', hM z z3 z4 k2']; ring
      exact ⟨e1, by rw [b1, e1, (bid_does (pureSrc_reads B y₀ E F₀ M₀) k1' k2').1], b2⟩
    have l1 : max c.val.1 T.lo = c.val.1 := by rw [hT.lo]; omega
    have l2 : min c.val.2 T.hi = c.val.2 := by rw [hT.hi]; omega
    obtain ⟨s1, s2⟩ := Tree.part_shift (S := S) (S' := pureSrc B y₀ E F₀ M₀) (i := i) (x := x) (c := e + f) (k := 2 * κ) T hT.is (by rwa [l1, l2]) fun z z1 z2 => (bids z z1 z2).2
    have p3 : IsHigh (bidV F M i x) c.val.1 c.val.2 (Tree.part S i x c.val.1 c.val.2 T).val := by
      obtain ⟨⟨w, w1, w2⟩, w3⟩ := p1
      refine ⟨⟨w, w1, ?_⟩, fun z z1 z2 => ?_⟩
      · rw [(bids w (by omega) (by omega)).1, w2, s1]
      · rw [(bids z (by omega) (by omega)).1, s1]; have := w3 z z1 z2; omega
    refine ⟨(Tree.answer_of (A := within (offer F M i) a b) (f := bidV F M i x) c1 (fun z => rfl) p3).1, ?_⟩
    have := Nat.mul_le_mul_left (2 * κ + 1) p2
    unfold Tree.partCost at this
    simp only [Nat.mul_zero, Nat.add_zero] at this
    omega
  · exact ⟨fun z hz => by have := (c1 z).1 hz; omega, by omega⟩

end RangeLIS.BelowHalf.Sel
