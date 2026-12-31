import RangeLIS.PaperText.BStep

set_option linter.style.longLine false

/-!
# lem:step (Section 15 of paper 1)

The call at the child `t+1` is `(ops n j).profiles kid (!rev) (stepReqs …)`, where `kid` is the child with number `t` (from 0) in the direction `rev`.
`KidOK` (library) is the sentence "In the backward direction the transfer of the child from `n-z` to `n-s` is `T_{t+1}(s,z)`. … their snapshot transfer from
`n-s` to `n-x^i` is `P⁰_t(x^i,s)`" (`child_backward`).
-/

namespace RangeLIS.PaperText.B

open RangeLIS.Corridor RangeLIS.Corridor.Alg

/-- (eq:flip) "`Req^i_t: X = n-R^i_{t+1}, Z = n-R^i_t, y = n-x^i, δ(n-s) = γ^i_t(s)` for `s ∈ R^i_t`". `rs` is a list of runs of `δ`. -/
def stepReq (n t : ℕ) (m : MidAsk) (rs : List Run) : Req := ⟨⟨n - m.hi (t + 1), n - m.lo (t + 1), n - m.hi t, n - m.lo t⟩, n - m.x, rs⟩
/-- `rs` is a list of runs of `δ`, where `δ(n-s) = γ_t(s)` on `n - R_t`. -/
def ShowsGam (n : ℕ) (v : Alg.View) (rev : Bool) (t : ℕ) (m : MidAsk) (rs : List Run) : Prop :=
  Shows rs (fun y => m.gam n v rev t (n - y)) (n - m.hi t) (n - m.lo t)

/-- The middle ask `as[i]` with the known paths `pm`, `pp` next to its group. -/
def midAsk (k : ℕ) (a : Req × ℕ) (pm pp : ℕ → ℕ) : MidAsk := ⟨a.2, rowLo k pm a.1.box a.2, rowHi pp a.1.box a.2⟩

variable {n : ℕ} {v : Alg.View} {rev : Bool}

/-- The segments of lem:neighbour have the properties that lem:step needs, and they are the sets `Seg` of that lemma. -/
theorem mid_of_neighbour (G : Good n v rev) {as : List (Req × ℕ)} (ho : OrderedAsks as) (ha : ∀ a ∈ as, AskIn n a) {i : ℕ}
    (hi : i < as.length) {pm pp : ℕ → ℕ} (hm : pm = (fun _ => 0) ∨ ∃ (j : ℕ) (h : j < i), CanP n v rev (as[j]'(h.trans hi)) pm)
    (hp : pp = (fun _ => n) ∨ ∃ (j : ℕ) (_ : i < j) (h : j < as.length), CanP n v rev as[j] pp) :
    (midAsk v.k as[i] pm pp).OK n v rev ∧
    ∀ t ≤ v.k, Seg v.k as[i].2 as[i].1.box.z0 as[i].1.box.z1 pm pp t = Set.Icc ((midAsk v.k as[i] pm pp).lo t) ((midAsk v.k as[i] pm pp).hi t) := by
  obtain ⟨⟨-, h2⟩, h3⟩ := neighbour_good G ho ha hi hm hp
  have e := fun t (ht : t ≤ v.k) => seg_eq (k := v.k) as[i].1.box as[i].2 pm pp ht
  have hai := ha _ (List.getElem_mem hi)
  have hb : ∀ t < v.k, rowLo v.k pm as[i].1.box as[i].2 t ≤ rowHi pp as[i].1.box as[i].2 t ∧
      rowLo v.k pm as[i].1.box as[i].2 (t + 1) ≤ rowHi pp as[i].1.box as[i].2 (t + 1) ∧
      rowLo v.k pm as[i].1.box as[i].2 t ≤ rowLo v.k pm as[i].1.box as[i].2 (t + 1) ∧
      rowHi pp as[i].1.box as[i].2 t ≤ rowHi pp as[i].1.box as[i].2 (t + 1) := fun t ht => by
    obtain ⟨b, ⟨b1, b2, b3, b4⟩, b5, b6⟩ := h2 (t + 1) (by omega) ht
    rw [Nat.add_sub_cancel, e t ht.le] at b5
    rw [e (t + 1) ht] at b6
    have c1 := (Set.Icc_subset_Icc_iff b1).1 b5.ge
    have c2 := (Set.Icc_subset_Icc_iff b2).1 b6.ge
    have c3 := (Set.Icc_subset_Icc_iff (c1.1.trans (b1.trans c1.2))).1 b5.le
    have c4 := (Set.Icc_subset_Icc_iff (c2.1.trans (b2.trans c2.2))).1 b6.le
    omega
  have hk := G.k
  refine ⟨⟨⟨rfl, rfl⟩, fun t ht => ?_, fun t ht => (hb t ht).2.2, fun t _ => ?_, fun t t1 t2 z z1 z2 s hs => ?_⟩, e⟩
  · rcases Nat.lt_or_ge t v.k with h | h
    · exact (hb t h).1
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      exact (hb s (by omega)).2.1
  · have : as[i].1.box.z1 ≤ n := hai.1.2.1.trans hai.1.2.2.1
    have := hai.2.2.trans hai.1.1.2.2.2
    simp only [midAsk, rowHi]; split_ifs <;> omega
  · have h4 := h3 t t1 t2 z (by rw [e (t + 1) t2]; exact ⟨z1, z2⟩) s hs
    rwa [e t t2.le] at h4

/-- "Between two middle asks there is an ask whose path `p*` was found in an earlier round. Hence `max R^i_t ≤ p*_t ≤ min R^{i+1}_t` for `t ≥ 1`, and
`x^i ≤ x^{i+1}`." The known path behind the `i`-th middle ask belongs to `as[c]`, the one before the next middle ask to `as[c']`, and `c ≤ c'`. -/
theorem mids_before (hv : NodeOK n v) {as : List (Req × ℕ)} (ho : OrderedAsks as) (ha : ∀ a ∈ as, AskIn n a) {i i' c c' : ℕ}
    (h1 : i < c) (h2 : c ≤ c') (h3 : c' < i') (hi' : i' < as.length) {p p' q q' : ℕ → ℕ} (hp : CanP n v rev as[c] p)
    (hp' : CanP n v rev as[c'] p') : (midAsk v.k as[i] q p).Before v (midAsk v.k as[i'] p' q') := by
  have hw := (List.pairwise_iff_getElem.1 (ho.pairwise ha) i i' (by omega) hi' (by omega)).1
  refine ⟨hw, fun t ht => ?_⟩
  have hpp : p t ≤ p' t := by
    rcases h2.eq_or_lt with rfl | h2
    · exact order_two (hv.good rev).k (hv.good rev).A (hv.good rev).P ⟨le_rfl, .inl rfl⟩ hp hp' t ht
    · exact (lem_order hv ho ha h2 (by omega)).1 p p' hp hp' t ht
  simp only [midAsk, rowHi, rowLo]
  split_ifs
  · exact hw
  · exact ((min_le_left _ _).trans hpp).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact ((min_le_left _ _).trans hpp).trans (le_max_left _ _)

/-- "In the backward direction the transfer of the child from `n-z` to `n-s` is `T_{t+1}(s,z)`. The siblings that follow the child in this direction are the
children `t,…,1`, and their snapshot transfer from `n-s` to `n-x^i` is `P⁰_t(x^i,s)`." For the child itself, `u` is what it stands for. -/
theorem child_backward {j : ℕ} {b : Blk (j + 1)} (h : Is n (j + 1) b v) (rev : Bool) :
    (kidsD b rev).val.length = v.k ∧ ∀ t (ht : t < (kidsD b rev).val.length), ∃ u, Is n j (kidsD b rev).val[t] u ∧
      ∀ s z, s ≤ n → z ≤ n → u.C n (!rev) (n - z) (n - s) = v.A n rev t s z ∧ u.C₀ n (!rev) (n - z) (n - s) = v.A₀ n rev t s z ∧
        T (u.next n (!rev)) (n - z) (n - s) = v.P₀ n rev t s z := by
  obtain ⟨h1, h2⟩ := kidsStmt _ n _ b v h rev
  exact ⟨h1, fun t ht => by obtain ⟨u, h3, -, -, h4⟩ := h2 t ht; exact ⟨u, h3, h4⟩⟩

/-- "So this is the function `g` of `Req^i_t` at the start `n-z`" (it is `P_{t+1}(x^i,z)`). "The free value of the start `n-z` is
`max_{x^i≤s≤z} (T⁰_{t+1}(s,z)+P⁰_t(x^i,s)) = P⁰_{t+1}(x^i,z)`." -/
theorem step_value (G : Good n v rev) {m : MidAsk} (h : m.OK n v rev) {t : ℕ} (ht : t < v.k) {u : Alg.View} (K : V4.KidOK n v rev t u)
    {rs : List Run} (hr : ShowsGam n v rev t m rs) {z : ℕ} (h1 : m.lo (t + 1) ≤ z) (h2 : z ≤ m.hi (t + 1)) :
    gP n u (!rev) (stepReq n t m rs) (n - z) = v.P n rev (t + 1) m.x z ∧
    freeV n u (!rev) (stepReq n t m rs) (n - z) = v.P₀ n rev (t + 1) m.x z := by
  have a1 := h.top (t + 1) ht
  have a2 := h.top t ht.le
  have a3 := h.low t ht.le
  have a4 := h.mono t ht
  have a5 := h.ne t ht.le
  have dp := eq_segment_dp G (x := m.x) (R := fun t => Set.Icc (m.lo t) (m.hi t)) (by simp [h.first]) (fun t ht s hs => (h.low t ht).trans hs.1)
    (fun t t1 t2 z hz s hs => h.pred t t1 t2 z hz.1 hz.2 s hs) ht (z := z) ⟨h1, h2⟩
  have score : ∀ s, m.lo t ≤ s → s ≤ min (m.hi t) z →
      u.C n (!rev) (n - z) (n - s) + wt (u.next n (!rev)) (stepReq n t m rs) (n - s) = v.P n rev t m.x s + v.A n rev t s z := fun s s1 s2 => by
    have e : n - (n - s) = s := by omega
    rw [wt, (K s z (by omega) (by omega)).1, show (stepReq n t m rs).y = n - m.x from rfl, (K m.x s (by omega) (by omega)).2.2,
      show (stepReq n t m rs).runs = rs from rfl, hr.2 _ (by omega) (by omega)]
    simp only [e, MidAsk.gam]
    ring
  constructor
  · obtain ⟨⟨s, s1, s2, s3⟩, d2⟩ := dp
    have e : max (n - z) (n - m.hi t) = n - min (m.hi t) z := by omega
    rw [gP, gain, show (stepReq n t m rs).box = ⟨n - m.hi (t + 1), n - m.lo (t + 1), n - m.hi t, n - m.lo t⟩ from rfl]
    simp only
    rw [e, V4.opt_refl (g := fun s => v.P n rev t m.x s + v.A n rev t s z) (by omega) (by omega) score,
      opt_eq (t := s) s1.1 (le_min s1.2 s2) fun r r1 r2 => ?_]
    · exact s3
    · rw [s3]; exact d2 ⟨r, ⟨r1, r2.trans (min_le_left _ _)⟩, r2.trans (min_le_right _ _), rfl⟩
  · rw [V4.P₀_succ v n rev t (show m.x ≤ z by omega)]
    refine V4.opt_refl (by omega) (by omega) fun s s1 s2 => ?_
    rw [(K s z (by omega) (by omega)).2.1, show (stepReq n t m rs).y = n - m.x from rfl, (K m.x s (by omega) (by omega)).2.2]
    ring

end RangeLIS.PaperText.B

namespace RangeLIS.PaperText

open RangeLIS.Corridor RangeLIS.Corridor.Alg B

variable {n j : ℕ} {b : Blk (j + 1)} {v : Alg.View}

/-- lem:step, the runs. "For a fixed `t`, all the functions `γ^i_t` have at most `N'+2d` maximal runs together." The number of maximal runs is the number
of breaks plus one (`runs_eq_breaks`). `ms` are the `N'` middle asks. Difference: none. -/
theorem lem_step_runs (h : Is n (j + 1) b v) (rev : Bool) {ms : List MidAsk} (hm : ∀ m ∈ ms, m.OK n v rev) (ho : ms.IsChain (MidAsk.Before v))
    {t : ℕ} (ht : t ≤ v.k) :
    (ms.map fun m => breaks (m.gam n v rev t) (m.lo t) (m.hi t) + 1).sum ≤ ms.length + 2 * v.d := by
  obtain ⟨K, M, hF⟩ := exists_isF n (j + 1) b v h
  obtain ⟨e, he, E⟩ := W3.prefix_edits (IsF.diff j) (hF K M le_rfl le_rfl).1 rev t
  have hp : ms.Pairwise (MidAsk.Before v) := chain_pairwise (P := fun m => m.OK n v rev)
    (fun a a' a'' _ h' _ h1 h2 => ⟨h1.1.trans h2.1, fun t ht => (h1.2 t ht).trans ((h'.ne t ht).trans (h2.2 t ht))⟩) hm ho
  have h1 := sum_breaks E (ms.map fun m => (m.x, m.lo t, m.hi t)) (fun p hp' => by
    obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hp'; exact (hm m hm').ne t ht) (List.pairwise_map.2 (hp.imp fun h => ⟨h.1, h.2 t ht⟩))
  rw [List.map_map] at h1
  have h2 := sum_map_lin 1 1 (fun m : MidAsk => breaks (m.gam n v rev t) (m.lo t) (m.hi t)) (fun _ => 1) ms
  simp only [one_mul, List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h2
  rw [h2]
  have h3 : (ms.map fun m => breaks (m.gam n v rev t) (m.lo t) (m.hi t)).sum ≤ 2 * e := h1
  omega

/-- lem:step. "For `t < k`, the call of Gains at the child `t+1` with the `N'` requests (eq:flip) returns the functions `γ^i_{t+1}`." `ms` are the middle asks,
`i = 1,…,N'`; the requests are listed for `i = N',…,1`; `rss` are lists of runs of the functions `δ`. The parts: the requests are allowed and ordered;
for every `i` the answer is `γ^i_{t+1}` on `n - R^i_{t+1}`, in backward coordinates, as the list of its maximal runs; and these lists have at most
`N'+2d` runs together. Difference: none. -/
theorem lem_step (h : Is n (j + 1) b v) (rev : Bool) {ms : List MidAsk} (hm : ∀ m ∈ ms, m.OK n v rev) (ho : ms.IsChain (MidAsk.Before v))
    {t : ℕ} (ht : t < (kidsD b rev).val.length) {rss : List (List Run)} (hr : List.Forall₂ (ShowsGam n v rev t) ms.reverse rss) :
    let qs := List.zipWith (stepReq n t) ms.reverse rss
    let out := ((ops n j).profiles (kidsD b rev).val[t] (!rev) qs).val
    (qs.length = ms.length ∧ (∀ q ∈ qs, ReqOK n q) ∧ OrderedBoxes (qs.map Req.box)) ∧
    List.Forall₂ (fun m rs => ShowsGam n v rev (t + 1) m rs ∧ rs.IsChain fun r s => r.val ≠ s.val) ms.reverse out ∧
    (out.map List.length).sum ≤ ms.length + 2 * v.d := by
  intro qs out
  obtain ⟨hk, hc⟩ := child_backward h rev
  obtain ⟨u, hu, K⟩ := hc t ht
  have ht' : t < v.k := hk ▸ ht
  have hl := hr.length_eq
  rw [List.length_reverse] at hl
  have hq : List.Forall₂ (fun m q => (m.OK n v rev) ∧ ∃ rs, ShowsGam n v rev t m rs ∧ q = stepReq n t m rs) ms.reverse qs := by
    refine List.forall₂_iff_get.2 ⟨by simp [qs, hl], fun i i1 i2 => ⟨hm _ (List.mem_reverse.1 (List.get_mem _ _)), ?_⟩⟩
    have i3 : i < rss.length := by simp at i1; omega
    exact ⟨rss[i], (List.forall₂_iff_get.1 hr).2 i i1 i3, by simp [qs]⟩
  have hok : ∀ q ∈ qs, ReqOK n q := fun q hq' => by
    obtain ⟨m, -, k, rs, k1, rfl⟩ := V4.F₂.mem hq q hq'
    have a1 := k.ne t ht'.le; have a2 := k.ne (t + 1) ht'; have a3 := k.mono t ht'; have a4 := k.low t ht'.le
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, k1.1⟩ <;> simp only [stepReq] <;> omega
  have hp : ms.Pairwise (MidAsk.Before v) := chain_pairwise (P := fun m => m.OK n v rev)
    (fun a a' a'' _ h' _ h1 h2 => ⟨h1.1.trans h2.1, fun t ht => (h1.2 t ht).trans ((h'.ne t ht).trans (h2.2 t ht))⟩) hm ho
  have hord : (qs.map Req.box).Pairwise Box.Before := by
    refine List.pairwise_map.2 (V4.F₂.pairwise hq (List.pairwise_reverse.2 hp) ?_)
    rintro m m' q q' ⟨-, rs, -, rfl⟩ ⟨-, rs', -, rfl⟩ hb
    have b1 := hb.2 t ht'.le; have b2 := hb.2 (t + 1) ht'
    refine ⟨?_, ?_⟩ <;> simp only [stepReq] <;> omega
  have g := thm_contract_c hu (!rev) qs hord.isChain hok
  have hout : List.Forall₂ (fun m rs => ShowsGam n v rev (t + 1) m rs ∧ rs.IsChain fun r s => r.val ≠ s.val) ms.reverse out := by
    refine List.forall₂_iff_get.2 ⟨hq.length_eq.trans g.length_eq, fun i i1 i2 => ?_⟩
    have i3 : i < qs.length := g.length_eq ▸ i2
    obtain ⟨k, rs, k1, k2⟩ := (List.forall₂_iff_get.1 hq).2 i i1 i3
    obtain ⟨g1, g2, g3⟩ := (List.forall₂_iff_get.1 g).2 i i3 i2
    rw [k2] at g1 g2
    generalize ms.reverse.get ⟨i, i1⟩ = m at *
    have a1 := k.top (t + 1) ht'; have a2 := k.ne (t + 1) ht'
    refine ⟨⟨g1, fun y y1 y2 => ?_⟩, g3⟩
    have hz := step_value (is_good h rev) k ht' K k1 (z := n - y) (by omega) (by omega)
    rw [show n - (n - y) = y by omega] at hz
    exact (g2 y y1 y2).trans (by rw [hz.1, hz.2]; rfl)
  refine ⟨⟨by simp [qs, ← hl], hok, hord.isChain⟩, hout, ?_⟩
  refine le_trans (le_of_eq ?_) (lem_step_runs h rev hm ho ht')
  refine Eq.trans ?_ (by rw [List.map_reverse, List.sum_reverse] : (ms.reverse.map fun m => breaks (m.gam n v rev (t + 1)) (m.lo (t + 1)) (m.hi (t + 1)) + 1).sum = _)
  congr 1
  refine List.ext_getElem (by simp [hout.length_eq.symm]) fun i i1 i2 => ?_
  rw [List.getElem_map, List.getElem_map]
  have i3 : i < ms.reverse.length := by simpa using i2
  have hk' := (List.forall₂_iff_get.1 hout).2 i i3 (by simpa using i1)
  have hmem := hm _ (List.mem_reverse.1 (List.getElem_mem i3))
  exact (runs_eq_breaks hk'.1 hk'.2).trans (congrArg (· + 1) (breaks_flip _ (hmem.top (t + 1) ht')))

/-- lem:step for one round as the text describes it. `gs` are the `N'` middle asks: for each one its place `g.1` in the ordered list `as` and the two known
paths next to its group, `g.2.1` (or `0`) and `g.2.2` (or `n`), as in lem:neighbour. Between two of them there is a known path: `g.2.2` belongs to `as[c]`
and the lower path of the next one to `as[c']` with `c ≤ c'`. The segments are those of lem:neighbour (`mid_of_neighbour`). Difference: none. -/
theorem step_text (h : Is n (j + 1) b v) (rev : Bool) {as : List (Req × ℕ)} (ho : OrderedAsks as) (ha : ∀ a ∈ as, AskIn n a)
    {gs : List (Fin as.length × (ℕ → ℕ) × (ℕ → ℕ))}
    (h1 : ∀ g ∈ gs, (g.2.1 = (fun _ => 0) ∨ ∃ (c : ℕ) (hc : c < g.1), CanP n v rev (as[c]'(hc.trans g.1.2)) g.2.1) ∧
      (g.2.2 = (fun _ => n) ∨ ∃ (c : ℕ) (_ : g.1 < c) (hc : c < as.length), CanP n v rev as[c] g.2.2))
    (h2 : gs.IsChain fun g g' => ∃ c c' : Fin as.length, g.1 < c ∧ c ≤ c' ∧ c' < g'.1 ∧ CanP n v rev as[c] g.2.2 ∧ CanP n v rev as[c'] g'.2.1)
    {t : ℕ} (ht : t < (kidsD b rev).val.length) {rss : List (List Run)} :
    let ms := gs.map fun g => midAsk v.k as[g.1] g.2.1 g.2.2
    List.Forall₂ (ShowsGam n v rev t) ms.reverse rss →
    let qs := List.zipWith (stepReq n t) ms.reverse rss
    let out := ((ops n j).profiles (kidsD b rev).val[t] (!rev) qs).val
    (qs.length = gs.length ∧ (∀ q ∈ qs, ReqOK n q) ∧ OrderedBoxes (qs.map Req.box)) ∧
    List.Forall₂ (fun m rs => ShowsGam n v rev (t + 1) m rs ∧ rs.IsChain fun r s => r.val ≠ s.val) ms.reverse out ∧
    (out.map List.length).sum ≤ gs.length + 2 * v.d := by
  intro ms hr
  have hv := nodeOK_of_is h
  have hm : ∀ m ∈ ms, m.OK n v rev := fun m hm => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hm
    exact (mid_of_neighbour (hv.good rev) ho ha g.1.2 (h1 g hg).1 (h1 g hg).2).1
  have hc : ms.IsChain (MidAsk.Before v) := by
    refine (List.isChain_map _).2 (h2.imp ?_)
    rintro g g' ⟨c, c', c1, c2, c3, c4, c5⟩
    exact mids_before hv ho ha c1 c2 c3 g'.1.2 c4 c5
  have := lem_step h rev hm hc ht hr
  rwa [show ms.length = gs.length from List.length_map _] at this

end RangeLIS.PaperText
