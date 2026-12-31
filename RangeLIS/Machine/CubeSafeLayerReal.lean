import RangeLIS.Machine.CubeSafeLayerOps

/-!
# The conditions of a layer of pivots, 3: the layers of the program

Every number that an operation of `longAt T n l r` makes fits into a word (`layer_build`, `layer_probe`, `layer_shift`, `layer_admit`, `layer_event`),
the second half of a leg can be read (`layer_half`), and what a probe or the second half returns is at most `Far σ` (`layer_found`, `layer_half_near`).

Used about the leg index, from `BlocksClaims.lean`: `leg_build`, `leg_front`, `leg_back`, `leg_near`, `leg_event`, `leg_event_near`, `leg_event_length`.

NOT said here: that an answer is right, or that a layer stays `LayerOk`. The hypotheses are `Spot` (the block, and room on the machine), `Reads B d` (the reader of the profile, right or wrong) and `LayerOk`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open BlocksSafe (Room Far far_pos)

variable {σ : Setting} {T M R n b k : ℕ} {l r B : ℤ} {d d' : ℤ → Run ℤ}

/-! ### The bounds -/

/-- What a leg index returns after at most `T` events. -/
def legCap (T n : ℕ) : ℤ := (K9.cap (n + 1) n + 1) ^ 2 * (K9.grown (n + 1) n T + 1)

theorem Spot.base (H : Spot σ T M R n b l r B) : 0 ≤ B := le_trans (Nat.cast_nonneg b) H.site.vals

theorem cap_big (n : ℕ) : 280 * ((n : ℤ) + 1) ≤ K9.cap (n + 1) n := by
  have : ((n : ℤ) + 1) ≤ ((n : ℤ) + 1) * ((n : ℤ) + 1) ^ 2 := le_mul_of_one_le_right (by omega) (one_le_pow₀ (by omega))
  unfold K9.cap
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left this (by norm_num)

theorem Spot.small (H : Spot σ T M R n b l r B) {B' : ℤ} (h0 : 0 ≤ B') (h : B' ≤ 5 * n + 5) : Small σ B' (legCap T n) n := by
  obtain ⟨h1, h2, h3, -, -⟩ := H.room.lin
  have c := cap_big n
  have o := H.room.one; have s := H.room.sums
  refine ⟨fun z => H.room.half, h0, mul_nonneg (sq_nonneg _) (by omega), ?_⟩
  change 2 ^ 20 * legCap T n ≤ Far σ at h3
  have : 0 ≤ legCap T n := mul_nonneg (sq_nonneg _) (by omega)
  omega

theorem Spot.own (H : Spot σ T M R n b l r B) : Small σ B (legCap T n) n := H.small H.base (by have := H.low; omega)

/-! ### The leg index -/

theorem leg_fine (H : Spot σ T M R n b l r B) {g : LegT} (h : K9.Leg ((n : ℤ) + 1) n T g) : LegFine σ (legsAt T n l r) (Own.legFront σ T n l r) (Own.legBack σ T n l r) (legCap T n) g :=
  ⟨fun t i => BlocksSafe.leg_front H.room H.strip.room h t i, fun _ i ht => BlocksSafe.leg_back H.room H.strip.room h ht i, fun t i => (BlocksSafe.leg_near h t i).1, fun t i => (BlocksSafe.leg_near h t i).2⟩

theorem LayerOk.fine (H : Spot σ T M R n b l r B) {s : Layer LegT RowTree} (h : LayerOk n k B s) (hk : k ≤ T) : LayerFine σ (legsAt T n l r) (Own.legFront σ T n l r) (Own.legBack σ T n l r) B (legCap T n) n s := by
  obtain ⟨⟨g, ps, t1, n1⟩, nums, numA, base, news, newA, t2⟩ := s
  obtain ⟨⟨⟨-, h1, h2, h3⟩, h4, h5, h6, h7, h8, h9⟩, hg, ht⟩ := h
  have b0 := H.base
  have f := few_of ht.news b0 h7
  have a : newA.size = news.length := by rw [← Array.length_toList, ht.newA]
  have l1 := ht.nums; have l2 := ht.numA; have l3 := ht.base
  simp only at l1 l2 l3 f
  exact ⟨⟨leg_fine H (hg.mono hk), h1, ht.piv, h2, h3⟩, h4, h5, h6, h7, h8, h9, by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩

theorem pt_near {B : ℤ} : ∀ {p : Point}, Nums.pt B p → Words.pt B p
  | (_, _), h => h

theorem row_mono {B B' : ℤ} (hB : B ≤ B') : ∀ {t : RowTree}, Words.rowTree B t → Words.rowTree B' t
  | .nil, _ => trivial
  | .leaf _, h => le_trans h hB
  | .node _ _ _ _ _ _, ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1.trans hB, h2.trans hB, h3.mono hB, h4.mono hB, row_mono hB h5, row_mono hB h6⟩

/-! ### The operations -/

theorem layer_build (H : Spot σ T M R n b l r B) (hd : Reads B d) {w : Win} {pts ps : List Point} {vals : List ℤ} (hz : ∀ z ∈ pts, Nums.pt ((n : ℤ) + 1) z) (hp : ∀ p ∈ ps, Nums.pt ((n : ℤ) + 1) p)
    (lz : pts.length ≤ n) (lp : ps.length ≤ n) (hv : ∀ v ∈ vals, |v| ≤ B) (lv : vals.length ≤ n) : Own.layerBuild σ T n l r d w pts vals ps := by
  have lo := H.low; have c := cap_big n; have o := H.room.one; have m1 := H.site.le; have m2 := H.site.wide
  have g : K9.grown ((n : ℤ) + 1) n 0 = 4 * n := by unfold K9.grown; push_cast; ring
  have g' : K9.grown ((n : ℤ) + 1) n 0 ≤ K9.grown (n + 1) n T := K9.grown_mono (Nat.zero_le T)
  intro _ _ _ _
  exact long_build (H.small (B' := 5 * n + 5) (by positivity) le_rfl) (by omega) (fun i => (hd i).trans (by omega))
    (BlocksSafe.leg_build (H.room.mono o le_rfl (by positivity) (g ▸ g')) H.strip.room w hz hp lz lp (by omega))
    (leg_fine H ((K9.leg_new T H.strip.room w hz hp lz lp).mono (Nat.zero_le T)))
    (fun p h => pt_near ⟨(hp p h).1.trans (by omega), (hp p h).2.trans (by omega)⟩) lp (fun v h => (hv v h).trans (by omega)) lv

theorem layer_probe (H : Spot σ T M R n b l r B) (hd : Reads B d) {s : Layer LegT RowTree} (h : LayerOk n T B s) {j : ℤ} (hj : σ.Half j) : Own.layerProbe σ T n l r d s j := by
  intro _ _
  exact long_probe H.own hd (h.fine H le_rfl) hj

theorem layer_shift (H : Spot σ T M R n b l r B) (hd : Reads B d) (hd' : Reads B d') {I : Jump} (hI : Words.jump B I) {s : Layer LegT RowTree} (h : LayerOk n T B s) : Own.layerShift σ T n l r d d' I s := by
  intro _ _ _
  exact long_shift H.own hd hd' hI (h.fine H le_rfl)

theorem layer_admit (H : Spot σ T M R n b l r B) (hd : Reads B d) {y : ℤ} (hy : |y| ≤ B) {s : Layer LegT RowTree} (h : LayerOk n T B s) : Own.layerAdmit σ T n l r d y s := by
  intro _ _
  exact long_admit H.own hd hy (h.fine H le_rfl)

theorem layer_event (H : Spot σ T M R n b l r B) (hd : Reads B d) (hk : k < T) {z : Point} (hz : Nums.pt ((n : ℤ) + 1) z) (add : Bool) {s : Layer LegT RowTree} (h : LayerOk n k B s) :
    Own.layerEvent σ T n l r d z add s := by
  have R' : Room σ (K9.cap (n + 1) n) (K9.grown (n + 1) n (k + 1)) := H.room.mono H.room.one le_rfl K9.grown_pos (K9.grown_mono hk)
  have far := H.room.lin.1; have o := H.room.one
  intro _ _ _
  refine long_event H.own hd (h.fine H hk.le) (BlocksSafe.leg_event (T := T) R' H.strip.room h.legs hz add) (leg_fine H ((K9.leg_change h.legs z add).2.mono hk))
    (by exact_mod_cast BlocksSafe.leg_event_length h.legs z add) fun o ho b hb => ?_
  have q := (BlocksSafe.leg_event_near H.strip.room h.legs z add o ho).1 b hb
  exact ⟨q.2.2.2.trans (by omega), fun c hc => (q.2.2.1 c hc).trans (by omega)⟩

/-! ### The second half of a leg, and the answers -/

theorem layer_half (H : Spot σ T M R n b l r B) {s : Layer LegT RowTree} (h : LayerOk n T B s) {t : ℕ} (ht : (t : ℤ) ≤ Far σ) (j : ℤ) : Own.layerHalf σ M R T 1 n l r s t j := by
  have w := H.strip.wide; have w' := H.strip.le; have a := H.own.sum; have b0 := H.base; have c0 := H.own.legs; have p := far_pos (σ := σ)
  exact ⟨fun _ _ => ⟨H.own.fit (by rw [abs_le]; omega), H.own.fit (by rw [abs_le]; omega)⟩, fun _ _ => BlocksSafe.leg_back (T := T) H.room H.strip.room h.legs ht j⟩

theorem layer_half_near (H : Spot σ T M R n b l r B) {s : Layer LegT RowTree} (h : LayerOk n T B s) (t : ℕ) (j : ℤ) : |(O3.half (legsAt T n l r) s t j).val| ≤ Far σ := by
  have a := H.own.sum; have b0 := H.base; have c0 := H.own.legs
  exact ((leg_fine H h.legs).nearB t j).trans (by omega)

/-- What a probe returns. -/
theorem layer_found (H : Spot σ T M R n b l r B) (hd : Reads B d) {s : Layer LegT RowTree} (h : LayerOk n T B s) {j : ℤ} (hj : σ.Half j) : ∀ f t W, ((longAt T n l r).probe d s j).val = some (f, t, W) →
    |f.value| ≤ Far σ ∧ |W| ≤ Far σ ∧ (t : ℤ) ≤ Far σ := by
  intro f t W e
  have a := H.own.sum; have b0 := H.base; have c0 := H.own.legs; have p := far_pos (σ := σ)
  have F := h.fine H le_rfl
  have le : B ≤ Far σ := by omega
  have L : Words.layer (Far σ) (Words.LegsSay (legsAt T n l r) (Far σ) (legCap T n)) s := by
    obtain ⟨⟨g, ps, t1, n1⟩, nums, numA, base, news, newA, t2⟩ := s
    exact ⟨⟨F.front.nums.1, fun q hq => match q, F.front.piv q hq with | (_, _), h' => ⟨h'.1.trans le, h'.2.trans le⟩, row_mono le F.front.t1, row_mono le F.front.n1⟩, fun v h => (F.nums v h).trans le,
      fun v h => (F.numA v h).trans le, fun v h => (F.base v h).trans le, fun v h => (F.news v h).trans le, fun v h => (F.newA v h).trans le, row_mono le F.t2⟩
  obtain ⟨h1, h2, h3⟩ := Words.long_small hd (by omega) b0 c0 L (((H.own.half j).1 hj).trans (by omega)) e
  exact ⟨h1.1.trans (by omega), h3.trans (by omega), h2⟩

end RangeLIS.Machine.CubeSafe
