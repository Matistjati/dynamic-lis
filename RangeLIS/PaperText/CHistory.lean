import RangeLIS.PaperText.CTails
import RangeLIS.PaperText.CSampling

/-! # §"The true history": what one event does to the points, the profiles and the copies -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {c : Par} {A : Arr} {h : ℕ} {v : Option ℤ} {up : Bool}

theorem isPts_all (hS : 1 ≤ c.S) (hA : Small c.n c.U A) : IsPts (c.n' * c.M) c.Y (pts c.n c.U A) := isPts_pts hA (Par.n_le c hS)

theorem isPts_block (hS : 1 ≤ c.S) (hA : Small c.n c.U A) {k : ℕ} (hk : 1 ≤ k) : IsPts c.M c.Y (blk c.M (pts c.n c.U A) k) :=
  isPts_blk (isPts_all hS hA) hk

/-- One event of the array is one event of the block of its position. The other blocks do not change. -/
theorem Legal.blocks (hS : 1 ≤ c.S) (hl : Legal c.n c.U A h v up) :
    (∀ k, 1 ≤ k → k ≠ c.blockOf h → blk c.M (pts c.n c.U (Function.update A h v)) k = blk c.M (pts c.n c.U A) k) ∧
    Event (blk c.M (pts c.n c.U A) (c.blockOf h)) (blk c.M (pts c.n c.U (Function.update A h v)) (c.blockOf h)) := by
  classical
  obtain ⟨-, -, b1, b2⟩ := Par.blockOf_spec c hS hl.1 hl.2.1
  obtain ⟨d, rfl, h1, h2⟩ := hl.points
  cases up with
  | true =>
    obtain ⟨h3, h4⟩ := h1 rfl
    obtain ⟨e1, e2, e3⟩ := blk_insert h3 b1 b2
    rw [h4]; exact ⟨e1, _, Or.inl ⟨e3, e2⟩⟩
  | false =>
    obtain ⟨h3, h4⟩ := h2 rfl
    obtain ⟨e1, e2, e3⟩ := blk_insert h3 b1 b2
    rw [h4]; refine ⟨fun k h5 h6 => (e1 k h5 h6).symm, _, Or.inr ⟨by rw [e2]; exact mem_insert_self _ _, ?_⟩⟩
    rw [e2, erase_insert e3]

/-- All profiles before the block of the event stay, and all others change by `0` or `1`, up if a point appears and down if one disappears. -/
theorem Legal.profs (hS : 1 ≤ c.S) (hA : Small c.n c.U A) (hl : Legal c.n c.U A h v up) :
    let f := Cube.prof c.M (pts c.n c.U A); let f' := Cube.prof c.M (pts c.n c.U (Function.update A h v))
    (∀ k < c.blockOf h, ∀ z, f' k z = f k z) ∧
    (up = true → ∀ k ≤ c.n', ∀ z ≤ c.Y, f k z ≤ f' k z ∧ f' k z ≤ f k z + 1) ∧
    (up = false → ∀ k ≤ c.n', ∀ z ≤ c.Y, f' k z ≤ f k z ∧ f k z ≤ f' k z + 1) := by
  classical
  intro f f'
  obtain ⟨-, -, b1, b2⟩ := Par.blockOf_spec c hS hl.1 hl.2.1
  have hP := isPts_all hS hA; have hP' := isPts_all hS (hl.small hA)
  obtain ⟨d, rfl, h1, h2⟩ := hl.points
  have main : ∀ {P P' : Finset (ℕ × ℕ)}, d ∉ P → P' = insert d P → IsPts (c.n' * c.M) c.Y P' →
      (∀ k < c.blockOf d.1, ∀ z, Cube.prof c.M P' k z = Cube.prof c.M P k z) ∧
      ∀ k ≤ c.n', ∀ z ≤ c.Y, Cube.prof c.M P k z ≤ Cube.prof c.M P' k z ∧ Cube.prof c.M P' k z ≤ Cube.prof c.M P k z + 1 := by
    rintro P P' h3 rfl h4
    obtain ⟨a1, I, a2, -⟩ := lem_profile_interval h3 h4 b1 b2
    refine ⟨a1, fun k hk z hz => ?_⟩
    rcases lt_or_ge k (c.blockOf d.1) with h5 | h5
    · rw [a1 k h5]; omega
    · have h6 := (a2 k h5 hk).2.2 z hz
      by_cases h7 : z ∈ I k
      · rw [h6.1 h7]; omega
      · rw [h6.2 h7]; omega
  cases up with
  | true =>
    obtain ⟨h3, h4⟩ := h1 rfl
    have := main h3 h4 hP'
    exact ⟨this.1, fun _ => this.2, fun h => by simp at h⟩
  | false =>
    obtain ⟨h3, h4⟩ := h2 rfl
    have := main h3 h4 hP
    exact ⟨fun k hk z => (this.1 k hk z).symm, fun h => by simp at h, fun _ => this.2⟩

/-! ## The skeleton: arrays and point sets of the copies -/

/-- The conditions on a sequence of point sets apart from "covered". -/
structure Plain (c : Par) (H : Hist) : Prop where
  pts : ∀ P ∈ H, IsPts c.M c.Y P
  ev : H.IsChain fun P' P => Event P P'
  age : H.length ≤ c.S + 1

structure SkInv (c : Par) (s : Skel) : Prop where
  small : Small c.n c.U s.A
  /-- "a copy of every block, which is right for the present points", younger than `⌊S/2⌋` events, and all pairs are in the list -/
  cop : ∀ k, 1 ≤ k → k ≤ c.n' → (s.cop k).head? = some (Cube.blk c.M (Cube.pts c.n c.U s.A) k) ∧ Plain c (s.cop k) ∧ (s.cop k).length ≤ c.S / 2 ∧
    ∀ P ∈ s.cop k, (Hist.base (s.cop k), P) ∈ s.pairs
  /-- every pair of the list comes from a sequence of at most `S` local events -/
  pairs : ∀ p ∈ s.pairs, ∃ H, Hist.base H = p.1 ∧ H.head? = some p.2 ∧ Plain c H

theorem base_cons {P : Finset (ℕ × ℕ)} {H : Hist} (h : H ≠ []) : Hist.base (P :: H) = Hist.base H := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; rfl

theorem skInit_inv (hS : 2 ≤ c.S) (hA : Small c.n c.U A) : SkInv c (c.skInit A) := by
  have pl : ∀ k, 1 ≤ k → Plain c [blk c.M (pts c.n c.U A) k] := fun k hk =>
    ⟨fun P hP => by rw [List.mem_singleton.1 hP]; exact isPts_block (by omega) hA hk, List.isChain_singleton _, by simp⟩
  refine ⟨hA, fun k h1 h2 => ⟨rfl, pl k h1, ?_, fun P hP => ?_⟩, fun p hp => ?_⟩
  · change 1 ≤ c.S / 2; omega
  · rw [List.mem_singleton.1 hP]
    exact List.mem_map.2 ⟨k-1, List.mem_range.2 (by omega), by rw [Nat.sub_add_cancel h1]; rfl⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
    exact ⟨_, rfl, rfl, pl (k+1) (by omega)⟩

/-- One event keeps the invariant. At most two pairs are new: the new point set with its copy, and with a newly built copy. -/
theorem skEvent_inv (hS : 2 ≤ c.S) {s : Skel} (hs : SkInv c s) (hl : Legal c.n c.U s.A h v up) :
    SkInv c (c.skEvent s h v) ∧ s.pairs ⊆ (c.skEvent s h v).pairs ∧ (c.skEvent s h v).pairs.length ≤ s.pairs.length + 2 ∧
    (c.skEvent s h v).A = Function.update s.A h v ∧ Plain c (c.newSet s h v :: s.cop (c.blockOf h)) ∧
    ∀ P ∈ c.newSet s h v :: s.cop (c.blockOf h), (Hist.base (c.newSet s h v :: s.cop (c.blockOf h)), P) ∈ (c.skEvent s h v).pairs := by
  classical
  have hS1 : 1 ≤ c.S := by omega
  obtain ⟨k1, k2, -, -⟩ := Par.blockOf_spec c hS1 hl.1 hl.2.1
  obtain ⟨e1, e2⟩ := hl.blocks hS1
  have hsm := hl.small hs.small
  obtain ⟨c1, c2, c3, c4⟩ := hs.cop _ k1 k2
  have hN : IsPts c.M c.Y (c.newSet s h v) := isPts_block hS1 hsm k1
  have hne : s.cop (c.blockOf h) ≠ [] := fun e => by rw [e] at c1; simp at c1
  have hpl : Plain c (c.newSet s h v :: s.cop (c.blockOf h)) := by
    refine ⟨fun P hP => ?_, ?_, by rw [List.length_cons]; omega⟩
    · rcases List.mem_cons.1 hP with rfl | hP
      · exact hN
      · exact c2.pts P hP
    · refine List.isChain_cons.2 ⟨fun y hy => ?_, c2.ev⟩
      rw [c1] at hy; rw [← Option.some.inj hy]; exact e2
  have hb := base_cons (P := c.newSet s h v) hne
  have other : ∀ {H' : Hist} {L}, s.pairs ⊆ L → ∀ k, 1 ≤ k → k ≤ c.n' → k ≠ c.blockOf h →
      (Function.update s.cop (c.blockOf h) H' k).head? = some (blk c.M (pts c.n c.U (Function.update s.A h v)) k) ∧
      Plain c (Function.update s.cop (c.blockOf h) H' k) ∧ (Function.update s.cop (c.blockOf h) H' k).length ≤ c.S / 2 ∧
      ∀ P ∈ Function.update s.cop (c.blockOf h) H' k, (Hist.base (Function.update s.cop (c.blockOf h) H' k), P) ∈ L := fun hL k h1 h2 h3 => by
    rw [Function.update_of_ne h3, e1 k h1 h3]; have := hs.cop k h1 h2; exact ⟨this.1, this.2.1, this.2.2.1, fun P hP => hL (this.2.2.2 P hP)⟩
  have hnew : ∃ H, Hist.base H = Hist.base (c.newSet s h v :: s.cop (c.blockOf h)) ∧ H.head? = some (c.newSet s h v) ∧ Plain c H := ⟨_, rfl, rfl, hpl⟩
  have hall : ∀ {L : List (Finset (ℕ × ℕ) × Finset (ℕ × ℕ))}, s.pairs ⊆ L → (Hist.base (c.newSet s h v :: s.cop (c.blockOf h)), c.newSet s h v) ∈ L →
      ∀ P ∈ c.newSet s h v :: s.cop (c.blockOf h), (Hist.base (c.newSet s h v :: s.cop (c.blockOf h)), P) ∈ L := fun hL h1 P hP => by
    rcases List.mem_cons.1 hP with rfl | hP
    · exact h1
    · rw [hb]; exact hL (c4 P hP)
  by_cases hr : (c.newSet s h v :: s.cop (c.blockOf h)).length - 1 = c.S / 2
  · have e : c.skEvent s h v = ⟨Function.update s.A h v, Function.update s.cop (c.blockOf h) [c.newSet s h v],
      (c.newSet s h v, c.newSet s h v) :: (Hist.base (c.newSet s h v :: s.cop (c.blockOf h)), c.newSet s h v) :: s.pairs⟩ := by
      unfold Par.skEvent; dsimp only; rw [ite_eq_left hr]
    rw [e]
    have hsub : s.pairs ⊆ (c.newSet s h v, c.newSet s h v) :: (Hist.base (c.newSet s h v :: s.cop (c.blockOf h)), c.newSet s h v) :: s.pairs :=
      fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
    have p1 : Plain c [c.newSet s h v] := ⟨fun P hP => by rw [List.mem_singleton.1 hP]; exact hN, List.isChain_singleton _, by simp⟩
    refine ⟨⟨hsm, fun k h1 h2 => ?_, fun p hp => ?_⟩, hsub, by simp, rfl, hpl, hall hsub (by simp)⟩
    · by_cases h3 : k = c.blockOf h
      · subst h3; dsimp only; rw [Function.update_self]
        exact ⟨rfl, p1, by change 1 ≤ c.S / 2; omega, fun P hP => by rw [List.mem_singleton.1 hP]; exact List.mem_cons_self⟩
      · exact other hsub k h1 h2 h3
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨_, rfl, rfl, p1⟩
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact hnew
        · exact hs.pairs p hp
  · have e : c.skEvent s h v = ⟨Function.update s.A h v, Function.update s.cop (c.blockOf h) (c.newSet s h v :: s.cop (c.blockOf h)),
      (Hist.base (c.newSet s h v :: s.cop (c.blockOf h)), c.newSet s h v) :: s.pairs⟩ := by
      unfold Par.skEvent; dsimp only; rw [ite_eq_right hr]
    rw [e]
    have hsub : s.pairs ⊆ (Hist.base (c.newSet s h v :: s.cop (c.blockOf h)), c.newSet s h v) :: s.pairs := fun p hp => List.mem_cons_of_mem _ hp
    refine ⟨⟨hsm, fun k h1 h2 => ?_, fun p hp => ?_⟩, hsub, by simp, rfl, hpl, hall hsub (by simp)⟩
    · by_cases h3 : k = c.blockOf h
      · subst h3; dsimp only; rw [Function.update_self]
        exact ⟨rfl, hpl, by rw [List.length_cons] at hr ⊢; omega, hall hsub (by simp)⟩
      · exact other hsub k h1 h2 h3
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hnew
      · exact hs.pairs p hp

end RangeLIS.PaperText.Cube
