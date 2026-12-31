module

public import RangeLIS.BelowHalf.LiveChanged

/-!
# Part 5: the new minimizers and the new witness (`pick`, `fresh`, `moved`, `place` of `LiveDefs.lean`)

* `fresh_spec`: one of nine arguments is a new minimizer of the row (`new_probe` of `MeetClamp.lean`), so the best of them is one, and `span` gives all.
* `place_spec`: for a function `f` that never decreases and functions `e` that never increase, `f` takes one value at most on the rows with `f = e`. It is written on all
  rows where `f` has it; elsewhere nothing changes.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Dual

open Steps Store
open Meet
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (first_iff first_range first_cost_le)

variable {B : Base} {n κ K : ℕ} {S : Shape} {M M' : Mat} {b b' G G' g u p q p' q' α β : ℤ → ℤ} {E : Event} {A R : ℤ → ℤ → Prop} {V : Roots}
  {m m' : ℤ → ℤ → Steps ℤ}

theorem pick_spec {f : ℤ → Steps ℤ} {φ : ℤ → ℤ} {a e : ℤ} (hf : ∀ x, a ≤ x → x ≤ e → (f x).val = φ x ∧ (f x).cost ≤ K) : ∀ (cs : List ℤ) (w v : ℤ),
    a ≤ w → w ≤ e → v = φ w → let x := pick f a e w v cs;
    (a ≤ x.val ∧ x.val ≤ e) ∧ (φ x.val ≤ φ w ∧ ∀ c ∈ cs, a ≤ c → c ≤ e → φ x.val ≤ φ c) ∧ x.cost ≤ (K + 1) * cs.length + 1 := by
  intro cs
  induction cs with
  | nil => intro w v h1 h2 _; simp only [pick, val_bind, val_pure, cost_bind, cost_tick, cost_pure]; exact ⟨⟨h1, h2⟩, ⟨le_rfl, by simp⟩, by omega⟩
  | cons c cs ih =>
    intro w v h1 h2 hv
    rw [List.length_cons, Nat.mul_add, Nat.mul_one]
    by_cases hc : a ≤ c ∧ c ≤ e
    · obtain ⟨c1, c2⟩ := hf c hc.1 hc.2
      by_cases hl : φ c < v
      · obtain ⟨i1, ⟨i2, i3⟩, i4⟩ := ih c (φ c) hc.1 hc.2 rfl
        simp only [pick, val_bind, cost_bind, cost_tick, ite_eq_left hc, c1, ite_eq_left hl]
        refine ⟨i1, ⟨by omega, fun d hd h3 h4 => ?_⟩, by omega⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact i2
        · exact i3 d hd h3 h4
      · obtain ⟨i1, ⟨i2, i3⟩, i4⟩ := ih w v h1 h2 hv
        simp only [pick, val_bind, cost_bind, cost_tick, ite_eq_left hc, c1, ite_eq_right hl]
        refine ⟨i1, ⟨i2, fun d hd h3 h4 => ?_⟩, by omega⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · omega
        · exact i3 d hd h3 h4
    · obtain ⟨i1, ⟨i2, i3⟩, i4⟩ := ih w v h1 h2 hv
      simp only [pick, val_bind, cost_bind, cost_tick, ite_eq_right hc]
      refine ⟨i1, ⟨i2, fun d hd h3 h4 => ?_⟩, by omega⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact absurd ⟨h3, h4⟩ hc
      · exact i3 d hd h3 h4

/-- The cost of `fresh`. -/
def freshC (n κ K : ℕ) : ℕ := 2 * K + 4 * κ + (8 * (K + κ + 1) + 1) + (K + κ) + two n (K + κ)

/-- **The minimizers of every row in the new version.** `x` is the old witness. -/
theorem fresh_spec (F : Fr B n κ S) {x : ℤ → Steps ℤ} {g' : ℤ → Steps ℤ} {J : ℤ × ℤ} (hM : Rising S M) (hG : Top S b M G) (hM' : Rising S M')
    (hG' : Top S b' M' G') (V' : Sees S κ K M' G' m' g') (hI : SitEnds S M' G' p' q') (D : Marks E κ S A α β)
    (T : Tame S M G M' G' J.1 (J.2 + 1) α β) (hx : ∀ z, S.Row z → (x z).val = u z ∧ (x z).cost ≤ K) (sit : ∀ z, S.Row z → Sits S M G z (u z)) :
    Rows S (freshC n κ K) M' G' p' q' (fresh B m' g' x E J) := by
  refine ⟨hI, fun z hz => ?_⟩
  obtain ⟨x1, x2⟩ := hx z hz
  obtain ⟨a1, a2⟩ := F.adm z hz
  obtain ⟨r1, r2⟩ := D.rows z hz
  have hs := sit z hz
  obtain ⟨-, f1, f2⟩ := F.feas.1 hs.1
  have rd := fun y (h1 : S.adm z ≤ y) (h2 : y ≤ B.x1) => gapAt_spec F V' (F.feas.2 ⟨hz, h1, h2⟩)
  obtain ⟨g1, g2⟩ := rd _ f1 f2
  obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩, p5⟩ := pick_spec (φ := fun y => G' y - M' z y) rd [J.1, J.1 - 1, J.2 + 1, J.2, α z, α z - 1, β z, β z - 1] _ _ f1 f2 g1
  have new : Sits S M' G' z (pick (gapAt m' g' z) (S.adm z) B.x1 (u z) (gapAt m' g' z (u z)).val [J.1, J.1 - 1, J.2 + 1, J.2, α z, α z - 1, β z, β z - 1]).val := by
    refine ⟨F.feas.2 ⟨hz, p1, p2⟩, fun y hy => ?_⟩
    obtain ⟨a, c, ha, hc, h1, h2, h3, -, h4⟩ := new_probe F.good hM hG T hs
    refine le_trans ?_ (h4.2 y hy)
    obtain ⟨-, c1, c2⟩ := F.feas.1 h4.1
    rw [F.stop_eq] at h3 hc
    have mem : clamp (u z) a c = u z ∨ clamp (u z) a c ∈ [J.1, J.1 - 1, J.2 + 1, J.2, α z, α z - 1, β z, β z - 1] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hc ⊢
      have cases3 : clamp (u z) a c = u z ∨ (clamp (u z) a c = a ∧ u z < a) ∨ clamp (u z) a c = c - 1 ∧ c - 1 < u z := by unfold clamp; omega
      rcases cases3 with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl h
      · rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega
      · rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases mem with h | h
    · rw [h]; exact p3
    · exact p4 _ h c1 c2
  obtain ⟨s1, s2⟩ := span_spec F hM' hG' V' hI hz new
  simp only [fresh, val_bind, cost_bind, x1, a1, r1]
  refine ⟨s1, ?_⟩
  simp only [List.length_cons, List.length_nil] at p5
  unfold freshC
  omega

/-- The new witness. -/
theorem moved_spec {x : ℤ → Steps ℤ} {I : ℤ → Steps (ℤ × ℤ)} {K' : ℕ} (H : Rows S K' M' G' p' q' I) (hx : ∀ z, S.Row z → (x z).val = u z ∧ (x z).cost ≤ K) {z : ℤ}
    (hz : S.Row z) : (moved I x z).val = clamp (u z) (p' z) (q' z) ∧ (moved I x z).cost ≤ K' + K := by
  obtain ⟨h1, h2⟩ := H.read z hz
  obtain ⟨h3, h4⟩ := hx z hz
  simp only [moved, val_bind, val_pure, cost_bind, cost_pure, h1, h3]
  exact ⟨rfl, by omega⟩

/-- The cost of one function in `place`. -/
def placeC (n K : ℕ) (U : ℕ) : ℕ := lg n * (2 * K + 1) + 1 + K + two n K + U + 1

theorem place_spec (F : Fr B n κ S) {u₀ f : ℤ → ℤ} {U : ℕ} {w : ℤ → Steps ℤ} {e : ℕ → ℤ → Steps ℤ} (hw : ∀ z, S.Row z → (w z).val = f z ∧ (w z).cost ≤ K) (hf : Up S f)
    (hU : ∀ v H, Vec.Is False u₀ B.lo B.hi v H → ∀ l h c, Vec.Is False u₀ B.lo B.hi (v.set B.u l h c).val (fun i => if l ≤ i ∧ i ≤ h then c else H i) ∧
      (v.set B.u l h c).cost ≤ U) : ∀ (ks : List ℕ) (v : Vec) (H : ℤ → ℤ), (∀ k ∈ ks, (Down S fun z => (e k z).val) ∧ ∀ z, S.Row z → (e k z).cost ≤ K) →
    Vec.Is False u₀ B.lo B.hi v H → ∃ H', Vec.Is False u₀ B.lo B.hi (place B w e v ks).val H' ∧
      (∀ z, S.Row z → H' z = f z ∨ H' z = H z ∧ ∀ k ∈ ks, f z ≠ (e k z).val) ∧ (place B w e v ks).cost ≤ placeC n K U * ks.length + 1 := by
  intro ks
  induction ks with
  | nil => intro v H _ hv; exact ⟨H, hv, fun z _ => Or.inr ⟨rfl, by simp⟩, by simp [place]⟩
  | cons k ks ih =>
    intro v H he hv
    obtain ⟨e1, e2⟩ := he k (by simp)
    have h0 := F.some
    have up : DynLIS.CubeBlock.K3.Up B.lo B.hi fun z => do let x ← w z; let y ← e k z; return decide (y ≤ x) := fun i j h1 h2 h3 h => by
      have ri : S.Row i := F.row.2 ⟨h1, by omega⟩
      have rj : S.Row j := F.row.2 ⟨by omega, h3⟩
      simp only [val_bind, val_pure, decide_eq_true_eq, (hw i ri).1, (hw j rj).1] at h ⊢
      exact (e1 i j ri rj h2).trans (h.trans (hf i j ri rj h2))
    have key := fun i h1 h2 => first_iff up (i := i) h1 h2
    have rng := first_range (fun z => do let x ← w z; let y ← e k z; return decide (y ≤ x)) (show B.lo ≤ B.hi + 1 by omega)
    have cst := first_cost_le (N := n) (κ := 2 * K) (p := fun z => do let x ← w z; let y ← e k z; return decide (y ≤ x)) F.rows fun i h1 h2 => by
      have := (hw i (F.row.2 ⟨h1, h2⟩)).2
      have := e2 i (F.row.2 ⟨h1, h2⟩)
      simp only [cost_bind, cost_pure]; omega
    simp only [val_bind, val_pure, decide_eq_true_eq] at key
    simp only [place, val_bind, cost_bind, cost_tick, List.length_cons, Nat.mul_add, Nat.mul_one]
    revert key rng cst
    generalize (DynLIS.CubeBlock.K3.first B.lo B.hi fun z => do let x ← w z; let y ← e k z; return decide (y ≤ x)) = s
    intro rng cst key
    by_cases hs : s.val ≤ B.hi
    · have rs : S.Row s.val := F.row.2 ⟨rng.1, hs⟩
      obtain ⟨w1, w2⟩ := hw _ rs
      obtain ⟨b1, -, b3⟩ := both_rows (K := K) F (P := fun z => f s.val ≤ f z) (Q := fun z => f z ≤ f s.val)
        (s := fun z => do let x ← w z; return decide (f s.val ≤ x)) (t := fun z => do let x ← w z; return decide (x ≤ f s.val))
        (fun z hz => by simp only [val_bind, val_pure, cost_bind, cost_pure, decide_eq_true_eq, (hw z hz).1]; exact ⟨trivial, (hw z hz).2⟩)
        (fun z hz => by simp only [val_bind, val_pure, cost_bind, cost_pure, decide_eq_true_eq, (hw z hz).1]; exact ⟨trivial, (hw z hz).2⟩)
        (fun y z hy hz h h' => h'.trans (hf y z hy hz h)) (fun y z hy hz h h' => (hf y z hy hz h).trans h')
      simp only [ite_eq_left hs, val_bind, cost_bind, w1]
      revert b1 b3
      generalize both B.lo B.hi _ _ = r
      intro b1 b3
      obtain ⟨v1, v2⟩ := hU v H hv r.val.1 r.val.2 (f s.val)
      obtain ⟨H', i1, i2, i3⟩ := ih _ _ (fun e' h => he e' (by simp [h])) v1
      refine ⟨H', i1, fun z hz => ?_, by unfold placeC at i3 ⊢; omega⟩
      rcases i2 z hz with h | ⟨h, h'⟩
      · exact Or.inl h
      · by_cases hr : r.val.1 ≤ z ∧ z ≤ r.val.2
        · have := (b1 z hz).2 hr
          rw [h, ite_eq_left hr]; exact Or.inl (le_antisymm this.1 this.2)
        · rw [h, ite_eq_right hr]
          refine Or.inr ⟨rfl, fun e' he' => ?_⟩
          rcases List.mem_cons.1 he' with rfl | he'
          · intro heq
            obtain ⟨z1, z2⟩ := F.row.1 hz
            have sz := (key z z1 z2).1 (by rw [(hw z hz).1]; exact heq.ge)
            have k1 := (key s.val rng.1 hs).2 le_rfl
            rw [w1] at k1
            have k2 := e1 s.val z rs hz sz
            exact hr ((b1 z hz).1 ⟨hf _ _ rs hz sz, by simp only at k2; omega⟩)
          · exact h' e' he'
    · simp only [ite_eq_right hs]
      obtain ⟨H', i1, i2, i3⟩ := ih v H (fun e' h => he e' (by simp [h])) hv
      refine ⟨H', i1, fun z hz => ?_, by unfold placeC at i3 ⊢; omega⟩
      rcases i2 z hz with h | ⟨h, h'⟩
      · exact Or.inl h
      · refine Or.inr ⟨h, fun e' he' => ?_⟩
        rcases List.mem_cons.1 he' with rfl | he'
        · intro heq
          obtain ⟨z1, z2⟩ := F.row.1 hz
          have := (key z z1 z2).1 (by rw [(hw z hz).1]; exact heq.ge)
          omega
        · exact h' e' he'

end RangeLIS.BelowHalf.Dual
