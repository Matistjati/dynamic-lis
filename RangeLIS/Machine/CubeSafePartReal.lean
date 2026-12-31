import RangeLIS.Machine.CubeSafePart
import RangeLIS.Machine.CubeSafeLayerReal

/-!
# The conditions of a short part, 2: the short parts of the program

Every number that an operation of `shortAt n l r` makes fits into a word (`part_build`, `part_probe`, `part_shift`, `part_admit`, `part_event`), and
the value that a probe returns is at most `Far σ` (`part_found`).

Used about the short index, from `BlocksClaims.lean`: `short_build`, `short_read`, `short_near`, `short_event`, `short_event_near`.

NOT said here: that an answer is right, or that a part stays `PartOk`. The hypotheses are `Spot` (the block, and room on the machine), `Reads B d` (the reader of the profile, right or wrong) and `PartOk`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open BlocksSafe (Room Far far_pos)

variable {σ : Setting} {T M R n b k : ℕ} {l r B : ℤ} {d d' : ℤ → Run ℤ}

/-! ### The bounds -/

/-- Room for the answers of a short index, which are at most `40 * legCap T n`. -/
theorem Spot.own' (H : Spot σ T M R n b l r B) : Small σ B (40 * legCap T n) n := by
  obtain ⟨h1, -, h3, -, -⟩ := H.room.lin
  have c := cap_big n; have o := H.room.one; have b1 := H.low; have c0 := H.own.legs
  change 2 ^ 20 * legCap T n ≤ Far σ at h3
  exact ⟨H.own.half, H.base, by omega, by omega⟩

theorem short_fine (H : Spot σ T M R n b l r B) {g : ShortT} (h : K9.Short ((n : ℤ) + 1) n T g) : ShortFine (shortsAt n l r) (Own.shortRead σ n l r) (40 * legCap T n) g :=
  ⟨fun i j => BlocksSafe.short_read H.room H.strip.room h i j, fun i j => (BlocksSafe.short_near H.strip.room h i j).trans (by unfold legCap; rw [mul_assoc])⟩

theorem PartOk.fine (H : Spot σ T M R n b l r B) {s : ShortPart ShortT RowTree} (h : PartOk n k B s) (hk : k ≤ T) : PartFine (shortsAt n l r) (Own.shortRead σ n l r) B (40 * legCap T n) n s := by
  obtain ⟨g, vals, base, news, newA, t, t'⟩ := s
  obtain ⟨⟨-, h1, h2, h3, h4, h5, h6⟩, hg, ht⟩ := h
  have b0 := H.base
  have f := few_of ht.news b0 h3
  have a : newA.size = news.length := by rw [← Array.length_toList, ht.newA]
  have l1 := ht.vals; have l2 := ht.base
  simp only at l1 l2 f
  exact ⟨short_fine H (hg.mono hk), h1, h2, h3, h4, h5, h6, by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩

/-! ### The operations -/

theorem part_build (H : Spot σ T M R n b l r B) (hd : Reads B d) {w : Win} {pts ps : List Point} {vals : List ℤ} (hz : ∀ z ∈ pts, Nums.pt ((n : ℤ) + 1) z) (hw : ∀ x, w.a = some x → |x| ≤ (n : ℤ) + 1)
    (lz : pts.length ≤ n) (hv : ∀ v ∈ vals, |v| ≤ B) (lv : vals.length ≤ n) : Own.partBuild σ n l r d w pts vals ps := by
  have g : K9.grown ((n : ℤ) + 1) n 0 = 4 * n := by unfold K9.grown; push_cast; ring
  have g' : K9.grown ((n : ℤ) + 1) n 0 ≤ K9.grown (n + 1) n T := K9.grown_mono (Nat.zero_le T)
  intro _ _ _ _
  exact short_build H.own' hd (BlocksSafe.short_build (H.room.mono H.room.one le_rfl (by positivity) (g ▸ g')) H.strip.room w hz lz)
    (short_fine H ((K9.short_new H.strip.room hw lz).mono (Nat.zero_le T))) hv lv

theorem part_probe (H : Spot σ T M R n b l r B) (hd : Reads B d) {s : ShortPart ShortT RowTree} (h : PartOk n T B s) {j : ℤ} (hj : σ.Half j) : Own.partProbe σ n l r d s j := by
  intro _ _
  exact short_probe H.own' hd (h.fine H le_rfl) hj

theorem part_shift (H : Spot σ T M R n b l r B) (hd : Reads B d) (hd' : Reads B d') {I : Jump} (hI : Words.jump B I) {s : ShortPart ShortT RowTree} (h : PartOk n T B s) : Own.partShift σ n l r d d' I s := by
  intro _ _ _
  exact short_shift H.own' hd' hI (h.fine H le_rfl)

theorem part_admit (H : Spot σ T M R n b l r B) (hd : Reads B d) {y : ℤ} (hy : |y| ≤ B) {s : ShortPart ShortT RowTree} (h : PartOk n T B s) : Own.partAdmit σ n l r d y s := by
  intro _ _
  exact short_admit H.own' hd hy (h.fine H le_rfl)

theorem part_event (H : Spot σ T M R n b l r B) (hd : Reads B d) (hk : k < T) {z : Point} (hz : Nums.pt ((n : ℤ) + 1) z) (add : Bool) {s : ShortPart ShortT RowTree} (h : PartOk n k B s) :
    Own.partEvent σ n l r d z add s := by
  have R' : Room σ (K9.cap (n + 1) n) (K9.grown (n + 1) n (k + 1)) := H.room.mono H.room.one le_rfl K9.grown_pos (K9.grown_mono hk)
  have far := H.room.lin.1; have o := H.room.one
  obtain ⟨q1, q2⟩ := BlocksSafe.short_event_near H.strip.room h.index z add
  intro _ _ _
  refine short_event H.own' hd (h.fine H hk.le) (BlocksSafe.short_event R' H.strip.room h.index hz add) (short_fine H ((K9.short_change h.index z add).2.mono hk)) (by omega) fun b hb => ?_
  have q := q2 b hb
  exact ⟨q.2.2.2.trans (by omega), fun c hc => (q.2.2.1 c hc).trans (by omega)⟩

/-! ### The answers -/

/-- What a probe returns. -/
theorem part_found (H : Spot σ T M R n b l r B) (hd : Reads B d) {s : ShortPart ShortT RowTree} (h : PartOk n T B s) {j : ℤ} (hj : σ.Half j) : |((shortAt n l r).probe d s j).val.value| ≤ Far σ := by
  have a := H.own'.sum; have b0 := H.base; have c0 := H.own'.legs; have p := far_pos (σ := σ)
  have F := h.fine H le_rfl
  have le : B ≤ Far σ := by omega
  have L : Words.shortPart (Far σ) (Words.ShortSay (shortsAt n l r) (Far σ) (40 * legCap T n)) s := by
    obtain ⟨g, vals, base, news, newA, t, t'⟩ := s
    exact ⟨fun i j _ _ => F.index.near i j, fun v h => (F.vals v h).trans le, fun v h => (F.base v h).trans le, fun v h => (F.news v h).trans le, fun v h => (F.newA v h).trans le, row_mono le F.told, row_mono le F.tnew⟩
  exact (Words.short_small hd c0 L (((H.own'.half j).1 hj).trans (by omega))).1.trans (by omega)

end RangeLIS.Machine.CubeSafe
