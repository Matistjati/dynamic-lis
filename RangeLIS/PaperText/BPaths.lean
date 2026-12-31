import RangeLIS.PaperText.BDefs

set_option linter.style.longLine false

/-!
# Section "Canonical paths": lem:monotone, lem:split, lem:order, lem:neighbour (Section 15 of paper 1)

Proved from `RangeLIS/Corridor/PathsMono.lean`, `PathsNeighbour.lean`, `PathsRow.lean`.
-/

namespace RangeLIS.PaperText

open RangeLIS.Corridor RangeLIS.Corridor.Alg B

/-- lem:monotone, for the least heights. "Let `T` be a transfer, `x ≤ x'`, and let `I = [λ₁,λ₂]` and `I' = [λ₁',λ₂']` be intervals with
`λ₁ ≤ λ₁'` and `λ₂ ≤ λ₂'`. Let `ω` be weights on `I ∪ I'`. Suppose that `I ∩ [x,n]` and `I' ∩ [x',n]` are not empty. Let `z` be the
least height in `I ∩ [x,n]` where `T(x,·)+ω` is maximal, and `z'` the least height in `I' ∩ [x',n]` where `T(x',·)+ω` is maximal. Then
`z ≤ z'`." Difference: none (that the two sets are not empty follows from the existence of `z` and `z'`). -/
theorem lem_monotone_least {n : ℕ} {w : Word} (_hw : OnGrid n w) {x x' l₁ l₂ l₁' l₂' : ℕ} (hx : x ≤ x') (h1 : l₁ ≤ l₁') (h2 : l₂ ≤ l₂')
    (hn : l₂' ≤ n) (ω : ℕ → ℤ) {z z' : ℕ} (hz : LeastBest (Set.Icc l₁ l₂ ∩ Set.Icc x n) (fun s => T w x s + ω s) z)
    (hz' : LeastBest (Set.Icc l₁' l₂' ∩ Set.Icc x' n) (fun s => T w x' s + ω s) z') : z ≤ z' := by
  have e : ∀ a b y : ℕ, b ≤ n → Set.Icc a b ∩ Set.Icc y n = Set.Icc (max a y) b := fun a b y hb => by
    rw [Set.Icc_inter_Icc, min_eq_left hb]
  rw [e _ _ _ (h2.trans hn), leastBest_iff] at hz
  rw [e _ _ _ hn, leastBest_iff] at hz'
  exact hz.mono_start (isTransfer_T w) hx (max_le_max h1 hx) h2 (le_max_right _ _) hz'

/-- lem:monotone, "The same is true for the greatest heights." -/
theorem lem_monotone_greatest {n : ℕ} {w : Word} (_hw : OnGrid n w) {x x' l₁ l₂ l₁' l₂' : ℕ} (hx : x ≤ x') (h1 : l₁ ≤ l₁') (h2 : l₂ ≤ l₂')
    (hn : l₂' ≤ n) (ω : ℕ → ℤ) {z z' : ℕ} (hz : GreatestBest (Set.Icc l₁ l₂ ∩ Set.Icc x n) (fun s => T w x s + ω s) z)
    (hz' : GreatestBest (Set.Icc l₁' l₂' ∩ Set.Icc x' n) (fun s => T w x' s + ω s) z') : z ≤ z' := by
  have e : ∀ a b y : ℕ, b ≤ n → Set.Icc a b ∩ Set.Icc y n = Set.Icc (max a y) b := fun a b y hb => by
    rw [Set.Icc_inter_Icc, min_eq_left hb]
  rw [e _ _ _ (h2.trans hn), greatestBest_iff] at hz
  rw [e _ _ _ hn, greatestBest_iff] at hz'
  exact hz.mono_start (isTransfer_T w) hx (max_le_max h1 hx) h2 (le_max_right _ _) hz'

/-- lem:split. "Let `P` and `T` be transfers. For `x ≤ z` let `φ(x,z)` be the greatest `s ∈ [x,z]` for which `P(x,s)+T(s,z)` is maximal.
If `x ≤ x'`, `z ≤ z'`, `x ≤ z` and `x' ≤ z'`, then `φ(x,z) ≤ φ(x',z')`." Difference: none. `P`, `T` are the transfers of words `u`, `w`. -/
theorem lem_split {n : ℕ} {u w : Word} (_hu : OnGrid n u) (_hw : OnGrid n w) (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ x z, x ≤ z → z ≤ n → GreatestBest (Set.Icc x z) (fun s => T u x s + T w s z) (φ x z)) {x x' z z' : ℕ} (hx : x ≤ x')
    (hz : z ≤ z') (hxz : x ≤ z) (hxz' : x' ≤ z') (hn : z' ≤ n) : φ x z ≤ φ x' z' :=
  split_mono (isTransfer_T u) (isTransfer_T w) hx hz (greatestBest_iff.1 (hφ x z hxz (hz.trans hn))) (greatestBest_iff.1 (hφ x' z' hxz' hn))

/-- The function `φ` of lem:split exists. -/
theorem lem_split_exists (u w : Word) {x z : ℕ} (h : x ≤ z) : ∃ s, GreatestBest (Set.Icc x z) (fun s => T u x s + T w s z) s := by
  obtain ⟨s, hs⟩ := exists_isGreatest (fun s => T u x s + T w s z) h
  exact ⟨s, greatestBest_iff.2 hs⟩

section
variable {n : ℕ} {v : Alg.View} {rev : Bool}

/-- Every allowed ask has a canonical path, in the present and in the snapshot. (It is unique on the cuts `0..k`: `canon_unique`.) -/
theorem canonical_exists (hv : NodeOK n v) {a : Req × ℕ} (ha : AskIn n a) : (∃ p, CanP n v rev a p) ∧ ∃ p, CanS n v rev a p :=
  have hb : max a.2 a.1.box.z0 ≤ a.1.box.z1 := max_le (ha.2.2.trans ha.1.1.2.2.2) ha.1.1.2.1
  ⟨exists_canon _ _ _ _ _ _ hb (hv.good rev).k, exists_canon _ _ _ _ _ _ hb (hv.good rev).k⟩

/-- The sentences after def:canonical, for the present: "By induction on `t`, `P_t(x,p_t) = ∑_{i≤t} T_i(p_{i-1},p_i)`. So `p` is an optimal
path from `x` to `p_k`, and `val(p) + ω(p_k) = g(x)`." (Here `P_t(x,p_t)` for `t ≥ 1`; for `t = 0` both sides are `0`.) -/
theorem canonical_optimal (hv : NodeOK n v) {a : Req × ℕ} (ha : AskIn n a) {p : ℕ → ℕ} (hp : CanP n v rev a p) :
    (∀ t, 1 ≤ t → t ≤ v.k → v.P n rev t a.2 (p t) = ∑ i ∈ Finset.range t, v.A n rev i (p i) (p (i + 1))) ∧
    IsPath v.k p a.2 (p v.k) ∧ pathVal (v.A n rev) v.k p = v.C n rev a.2 (p v.k) ∧
    (a.1.box.z0 ≤ p v.k ∧ p v.k ≤ a.1.box.z1) ∧
    pathVal (v.A n rev) v.k p + wt (v.next n rev) a.1 (p v.k) = gP n v rev a.1 a.2 := by
  have G := hv.good rev
  have h := canonOptStmt v.k _ _ _ _ _ _ G.k G.J ha.1.1 ha.2.2 hp
  have h1 := h.1.2; have h2 := h.2.2.2
  rw [G.C] at h1 h2
  refine ⟨fun t t1 t2 => ?_, h.1.1, h1, ⟨(le_max_right _ _).trans h.2.1, h.2.2.1⟩, by rw [h1]; exact h2⟩
  induction t, t1 using Nat.le_induction with
  | base =>
    rw [(G.J 1 le_rfl t2).unique (joins_one _) (hp.low t2)]
    simp [hp.1]
  | succ t t1 ih =>
    rw [Finset.sum_range_succ, ← ih (by omega), joins_step (G.J t t1 (by omega)) (G.J (t + 1) (by omega) t2) (hp.low t2)]
    exact (hp.2.2 t t1 t2).opt_eq

/-- The same for the snapshot. -/
theorem canonical_optimal_snapshot (hv : NodeOK n v) {a : Req × ℕ} (ha : AskIn n a) {p : ℕ → ℕ} (hp : CanS n v rev a p) :
    IsPath v.k p a.2 (p v.k) ∧ pathVal (v.A₀ n rev) v.k p = v.C₀ n rev a.2 (p v.k) ∧
    pathVal (v.A₀ n rev) v.k p + wt (v.next n rev) a.1 (p v.k) = gS n v rev a.1 a.2 := by
  have G := hv.good rev
  have h := canonOptStmt v.k _ _ _ _ _ _ G.k G.J₀ ha.1.1 ha.2.2 hp
  have h1 := h.1.2; have h2 := h.2.2.2
  rw [G.C₀] at h1 h2
  exact ⟨h.1.1, h1, by rw [h1]; exact h2⟩

/-- Two asks with an ordered pair of requests (or the same request). -/
theorem order_two {A P : ℕ → ℕ → ℕ → ℤ} {k : ℕ} (hk : 1 ≤ k) (hA : ∀ t, IsTransfer (A t)) (hP : ∀ t, IsTransfer (P t)) {u : Word}
    {a a' : Req × ℕ} (hr : a.2 ≤ a'.2 ∧ (a.1 = a'.1 ∨ a.1.box.Before a'.1.box)) {p p' : ℕ → ℕ}
    (hp : Canon A k P (wt u a.1) a.1.box p a.2) (hp' : Canon A k P (wt u a'.1) a'.1.box p' a'.2) : ∀ t ≤ k, p t ≤ p' t :=
  have hl : LeftOf a.1.box (wt u a.1) a'.1.box (wt u a'.1) := hr.2.imp (fun e => by rw [e]; exact ⟨rfl, rfl⟩) id
  NbLeft.le_canon (.inr ⟨_, _, _, hl, hr.1, hp⟩) hk (fun t _ => hA t) (fun t _ _ => hP t) hp'

/-- The canonical path of an ask is unique on the cuts `0..k`. -/
theorem canon_unique (hv : NodeOK n v) {a : Req × ℕ} {p q : ℕ → ℕ}
    (hp : CanP n v rev a p) (hq : CanP n v rev a q) : ∀ t ≤ v.k, p t = q t := fun t ht =>
  le_antisymm (order_two (hv.good rev).k (hv.good rev).A (hv.good rev).P ⟨le_rfl, .inl rfl⟩ hp hq t ht)
    (order_two (hv.good rev).k (hv.good rev).A (hv.good rev).P ⟨le_rfl, .inl rfl⟩ hq hp t ht)

/-- lem:order. "In an ordered list of asks the canonical paths are ordered: `p ≤ p'` if the ask of `p` comes before that of `p'`. The
same is true for the canonical paths in the snapshot." `i < j` are places in the list. Difference: none. -/
theorem lem_order (hv : NodeOK n v) {as : List (Req × ℕ)} (ho : OrderedAsks as) (ha : ∀ a ∈ as, AskIn n a) {i j : ℕ} (hij : i < j)
    (hj : j < as.length) :
    (∀ p p', CanP n v rev as[i] p → CanP n v rev as[j] p' → ∀ t ≤ v.k, p t ≤ p' t) ∧
    (∀ p p', CanS n v rev as[i] p → CanS n v rev as[j] p' → ∀ t ≤ v.k, p t ≤ p' t) := by
  have G := hv.good rev
  have h := List.pairwise_iff_getElem.1 (ho.pairwise ha) i j (hij.trans hj) hj hij
  exact ⟨fun _ _ hp hp' => order_two G.k G.A G.P h hp hp', fun _ _ hp hp' => order_two G.k G.A₀ G.P₀ h hp hp'⟩

/-! ### lem:neighbour -/

/-- The segment `R_t` of lem:neighbour: `R_0 = {x}`, `R_t = [max(x,p⁻_t), min(z₁,p⁺_t)]` for `1 ≤ t < k`,
`R_k = [max(x,z₀,p⁻_k), min(z₁,p⁺_k)]`. -/
def Seg (k x z₀ z₁ : ℕ) (pm pp : ℕ → ℕ) (t : ℕ) : Set ℕ :=
  if t = 0 then {x} else if t < k then Set.Icc (max x (pm t)) (min z₁ (pp t)) else Set.Icc (max x (max z₀ (pm t))) (min z₁ (pp t))

/-- The rows of the library are these segments. -/
theorem seg_eq {k : ℕ} (b : Box) (x : ℕ) (pm pp : ℕ → ℕ) {t : ℕ} (ht : t ≤ k) :
    Seg k x b.z0 b.z1 pm pp t = Set.Icc (rowLo k pm b x t) (rowHi pp b x t) := by
  unfold Seg rowLo rowHi
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · simp
  have h1 : t ≠ 0 := by omega
  rcases Nat.lt_or_ge t k with h | h
  · simp only [h1, h.ne, h, ite_true, ite_false]
    rw [max_comm x, min_comm b.z1]
  · obtain rfl : t = k := by omega
    simp only [h1, lt_irrefl, ite_true, ite_false]
    rw [min_comm b.z1, max_comm b.z0, ← max_assoc, max_comm x]

/-- lem:neighbour from the facts of a node in one direction (`Good`). -/
theorem neighbour_good (G : Good n v rev) {as : List (Req × ℕ)} (ho : OrderedAsks as) (ha : ∀ a ∈ as, AskIn n a) {i : ℕ}
    (hi : i < as.length) {pm pp : ℕ → ℕ} (hm : pm = (fun _ => 0) ∨ ∃ (j : ℕ) (h : j < i), CanP n v rev (as[j]'(h.trans hi)) pm)
    (hp : pp = (fun _ => n) ∨ ∃ (j : ℕ) (_ : i < j) (h : j < as.length), CanP n v rev as[j] pp) :
    let R := Seg v.k as[i].2 as[i].1.box.z0 as[i].1.box.z1 pm pp
    ((∀ p, CanP n v rev as[i] p → ∀ t ≤ v.k, p t ∈ R t) ∧
      ∀ t, 1 ≤ t → t ≤ v.k → ∃ b : Box, b.Good ∧ R (t - 1) = Set.Icc b.x0 b.x1 ∧ R t = Set.Icc b.z0 b.z1) ∧
    ∀ t, 1 ≤ t → t < v.k → ∀ z ∈ R (t + 1), ∀ s, GreatestBest (Set.Icc as[i].2 z) (fun s => v.P n rev t as[i].2 s + v.A n rev t s z) s →
      s ∈ R t := by
  intro R
  have hw := List.pairwise_iff_getElem.1 (ho.pairwise ha)
  have hai := ha _ (List.getElem_mem hi)
  have hn : as[i].1.box.z1 ≤ n := hai.1.2.1.trans hai.1.2.2.1
  have hl : NbLeft (v.A n rev) v.k (v.P n rev) (wt (v.next n rev) as[i].1) as[i].1.box as[i].2 pm := by
    rcases hm with h | ⟨j, h, hc⟩
    · exact .inl fun t _ => by rw [h]
    · have r := hw j i (h.trans hi) hi h
      exact .inr ⟨_, _, _, r.2.imp (fun e => by rw [e]; exact ⟨rfl, rfl⟩) id, r.1, hc⟩
  have hr : NbRight (v.A n rev) v.k (v.P n rev) (wt (v.next n rev) as[i].1) as[i].1.box n as[i].2 pp := by
    rcases hp with h | ⟨j, h, h', hc⟩
    · exact .inl fun t _ => by rw [h]
    · have r := hw i j hi h' h
      have hj := ha _ (List.getElem_mem h')
      exact .inr ⟨_, _, _, hj.1.1, r.2.imp (fun e => by rw [e]; exact ⟨rfl, rfl⟩) id, r.1, hj.2.2, hc⟩
  have hA := fun t (_ : t < v.k) => G.A t
  have hP := fun t (_ : 1 ≤ t) (_ : t ≤ v.k) => G.P t
  have e : ∀ t ≤ v.k, R t = Set.Icc (rowLo v.k pm as[i].1.box as[i].2 t) (rowHi pp as[i].1.box as[i].2 t) := fun t ht =>
    seg_eq as[i].1.box _ _ _ ht
  have hle := rowLo_le_rowHi G.k hA hP hai.1.1 hai.2.2 hn hl hr
  refine ⟨⟨fun p hc t ht => ?_, fun t h1 h2 => ?_⟩, fun t h1 h2 z hz s hs => ?_⟩
  · rw [e t ht]; exact canon_mem_row G.k hA hP hn hl hr hc t ht
  · obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    exact ⟨⟨_, _, _, _⟩, ⟨hle t (by omega), hle (t + 1) h2, rowLo_mono hl t h2, rowHi_mono G.k hA hP hai.1.1 hai.2.2 hn hr t h2⟩,
      e t (by omega), e (t + 1) h2⟩
  · rw [e t h2.le]
    rw [e (t + 1) h2] at hz
    exact (neighbour_rows hA hP hn hl hr).pred t h1 h2 z s hz.1 hz.2 (greatestBest_iff.1 hs)

/-- lem:neighbour. The middle ask is `as[i]`; `pm` is the canonical path of an ask before it in the list, or `0`; `pp` that of an ask behind
it, or `n`. (a) `p_t ∈ R_t` for all `t`, and `R_{t-1} × R_t` is a box; (b) for `1 ≤ t < k` and `z ∈ R_{t+1}` the greatest `s ∈ [x,z]` for
which `P_t(x,s) + T_{t+1}(s,z)` is maximal lies in `R_t`. Difference: the text allows `0` and `n` only if there is no ask before or behind;
here they are always allowed. -/
theorem lem_neighbour (hv : NodeOK n v) {as : List (Req × ℕ)} (ho : OrderedAsks as) (ha : ∀ a ∈ as, AskIn n a) {i : ℕ}
    (hi : i < as.length) {pm pp : ℕ → ℕ} (hm : pm = (fun _ => 0) ∨ ∃ (j : ℕ) (h : j < i), CanP n v rev (as[j]'(h.trans hi)) pm)
    (hp : pp = (fun _ => n) ∨ ∃ (j : ℕ) (_ : i < j) (h : j < as.length), CanP n v rev as[j] pp) :
    let R := Seg v.k as[i].2 as[i].1.box.z0 as[i].1.box.z1 pm pp
    ((∀ p, CanP n v rev as[i] p → ∀ t ≤ v.k, p t ∈ R t) ∧
      ∀ t, 1 ≤ t → t ≤ v.k → ∃ b : Box, b.Good ∧ R (t - 1) = Set.Icc b.x0 b.x1 ∧ R t = Set.Icc b.z0 b.z1) ∧
    ∀ t, 1 ≤ t → t < v.k → ∀ z ∈ R (t + 1), ∀ s, GreatestBest (Set.Icc as[i].2 z) (fun s => v.P n rev t as[i].2 s + v.A n rev t s z) s →
      s ∈ R t := by
  exact neighbour_good (hv.good rev) ho ha hi hm hp

/-- (eq:segment-dp) "`P_{t+1}(x,z) = max_{s ∈ R_t, s ≤ z} (P_t(x,s) + T_{t+1}(s,z))` for `0 ≤ t < k`, `z ∈ R_{t+1}`. These are the true scores,
although only heights `s ∈ R_t` are used." (`P_0 = 0`.) From lem:neighbour (b), in any setting where that holds
(`NodeOK.good` gives `Good` for a node). -/
theorem eq_segment_dp (G : Good n v rev) {x : ℕ} {R : ℕ → Set ℕ} (h0 : R 0 = {x}) (hx : ∀ t ≤ v.k, ∀ s ∈ R t, x ≤ s)
    (hR : ∀ t, 1 ≤ t → t < v.k → ∀ z ∈ R (t + 1), ∀ s, GreatestBest (Set.Icc x z) (fun s => v.P n rev t x s + v.A n rev t s z) s → s ∈ R t)
    {t : ℕ} (ht : t < v.k) {z : ℕ} (hz : z ∈ R (t + 1)) :
    _root_.IsGreatest {m | ∃ s ∈ R t, s ≤ z ∧ v.P n rev t x s + v.A n rev t s z = m} (v.P n rev (t + 1) x z) := by
  have hxz := hx (t + 1) ht z hz
  rcases Nat.eq_zero_or_pos t with rfl | h1
  · have e : v.P n rev (0 + 1) x z = v.A n rev 0 x z := (G.J 1 le_rfl ht).unique (joins_one _) hxz
    have e0 : v.P n rev 0 x x = 0 := (G.P 0).diag x x le_rfl
    rw [h0]
    refine ⟨⟨x, rfl, hxz, by rw [e, e0, zero_add]⟩, ?_⟩
    rintro m ⟨s, rfl, h2, rfl⟩
    rw [e, e0, zero_add]
  · obtain ⟨s, hs⟩ := exists_isGreatest (fun s => v.P n rev t x s + v.A n rev t s z) hxz
    have e := joins_step (G.J t h1 ht.le) (G.J (t + 1) (by omega) ht) hxz
    refine ⟨⟨s, hR t h1 ht z hz s (greatestBest_iff.2 hs), hs.1.2, by rw [e, hs.opt_eq]⟩, ?_⟩
    rintro m ⟨r, h2, h3, rfl⟩
    rw [e]
    exact le_opt (fun s => v.P n rev t x s + v.A n rev t s z) (hx t ht.le r h2) h3

end

end RangeLIS.PaperText
