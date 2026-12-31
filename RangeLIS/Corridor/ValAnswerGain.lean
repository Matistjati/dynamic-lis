module

public import RangeLIS.Corridor.ValAnswerBase
public import RangeLIS.Corridor.CertStmts

/-!
# The change of the weighted optimum on an interval of starts

* `gain_const`, `least_const`: in a box where present = snapshot + `c`, the optimum moves by `c` and the least best end stays.
* `now_pick`, `now_score`: what a canonical present path tells.
* `flat_const`: if both pairs of paths from the ends of an interval of starts are certified and the scores change by `c` at both ends,
  the optimum changes by `c` for every start between (`certWStmt` on the box with these starts).
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V6

open Steps

variable {C : Type}

/-- The change of the best score, with the weights on both sides. -/
def dg (n : ℕ) (v : View) (rev : Bool) (q : Req) (x : ℕ) : ℤ :=
  gain (v.C n rev) (wt (v.next n rev) q) q.box x - gain (v.C₀ n rev) (wt (v.next n rev) q) q.box x

/-! ### Certified boxes -/

theorem gain_const {C C₀ : ℕ → ℕ → ℤ} {b : Box} {c : ℤ} (h : Const (fun x z => C x z - C₀ x z) b c) (hb : b.Good) (β : ℕ → ℤ)
    {x : ℕ} (h0 : b.x0 ≤ x) (h1 : x ≤ b.x1) : gain C β b x - gain C₀ β b x = c := by
  have hz : max x b.z0 ≤ b.z1 := max_le (h1.trans hb.2.2.2) hb.2.1
  have e : gain C β b x = opt (fun z => (C₀ x z + β z) + c) (max x b.z0) b.z1 := by
    refine opt_congr fun z a a' => ?_
    have := h x z h0 h1 ((le_max_right _ _).trans a) a' ((le_max_left _ _).trans a)
    simp only at this
    omega
  rw [e, opt_add_const _ _ hz]
  unfold gain
  ring

theorem least_const {C C₀ : ℕ → ℕ → ℤ} {b : Box} {c : ℤ} (h : Const (fun x z => C x z - C₀ x z) b c) (β : ℕ → ℤ)
    {x : ℕ} (h0 : b.x0 ≤ x) (h1 : x ≤ b.x1) {p : ℤ × ℕ} (hp : Pick (fun z => C₀ x z + β z) (max x b.z0) b.z1 (some p)) :
    Pick (fun z => C x z + β z) (max x b.z0) b.z1 (some (p.1 + c, p.2)) := by
  have e : ∀ z, max x b.z0 ≤ z → z ≤ b.z1 → C x z + β z = (C₀ x z + β z) + c := fun z a a' => by
    have := h x z h0 h1 ((le_max_right _ _).trans a) a' ((le_max_left _ _).trans a)
    simp only at this
    omega
  obtain ⟨⟨h2, h3, h4⟩, h5⟩ := hp
  refine ⟨⟨h2, fun t a a' => ?_, fun t a a' => ?_⟩, ?_⟩
  · have := h3 t a a'
    simp only [e t a a', e p.2 h2.1 h2.2] at this ⊢
    omega
  · have := h4 t a a'
    simp only [e t a (a'.le.trans h2.2), e p.2 h2.1 h2.2] at this ⊢
    omega
  · simp only [e p.2 h2.1 h2.2] at h5 ⊢
    omega

/-! ### Paths -/

theorem now_pick (h0 : FactsStmt) {n : ℕ} {b : Block C} {v : View} (hf : Frame n b v) {rev : Bool} {a : Ask} {p : Path}
    (h : IsNow n v rev a p) :
    Pick (fun z => v.C n rev a.x z + wt (v.next n rev) a.job.toReq z) (max a.x a.job.box.z0) a.job.box.z1
      (some (pathEnd p).val) := by
  obtain ⟨-, -, -, ⟨hk, -⟩, -⟩ := h0 C n b v hf rev
  obtain ⟨h1, ⟨-, h2, -⟩, h3⟩ := h
  have e : (pathEnd p).val = (p.score, bdF p.bd v.k) := by
    simp [pathEnd, lastL_eq p.bd 0 v.k h1]
  rw [e]
  rw [hk] at h2
  exact ⟨h2, h3.trans h2.opt_eq⟩

/-- The box with the starts `lo, …, hi` only. -/
def cut (b : Box) (lo hi : ℕ) : Box := ⟨lo, hi, max lo b.z0, b.z1⟩

theorem cut_good {b : Box} (hb : b.Good) {lo hi : ℕ} (h : lo ≤ hi) (h1 : hi ≤ b.x1) : (cut b lo hi).Good :=
  ⟨h, max_le ((h.trans h1).trans hb.2.2.2) hb.2.1, le_max_left _ _, h1.trans hb.2.2.2⟩

theorem cut_gain (C : ℕ → ℕ → ℤ) (β : ℕ → ℤ) (b : Box) {lo hi x : ℕ} (h : lo ≤ x) : gain C β (cut b lo hi) x = gain C β b x := by
  have : max x (max lo b.z0) = max x b.z0 := by omega
  simp only [gain, cut, this]

theorem cut_optW {A : ℕ → ℕ → ℕ → ℤ} {k : ℕ} {C : ℕ → ℕ → ℤ} {β : ℕ → ℤ} {b : Box} {p : ℕ → ℕ} {x lo hi : ℕ}
    (h : IsOptW A k C β b p x) (hx : lo ≤ x) : IsOptW A k C β (cut b lo hi) p x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_, h3, by rw [cut_gain C β b hx]; exact h4⟩
  simp only [cut]; omega

/-- Two certified pairs of canonical paths with the same change of the score at both ends. -/
theorem flat_const (h0 : FactsStmt) (h1 : CanonOptStmt) {n : ℕ} {b : Block C} {v : View} (hf : Frame n b v) {rev : Bool}
    {q : Part} (hq : ReqOK n q.job.toReq) (hlo : q.job.box.x0 ≤ q.lo) (hle : q.lo ≤ q.hi) (hhi : q.hi ≤ q.job.box.x1)
    {p : Pane} {c : ℤ} (n0 : IsNow n v rev (ends q).1 p.now0) (n1 : IsNow n v rev (ends q).2 p.now1)
    (o0 : IsOld n v rev (ends q).1 p.old0) (o1 : IsOld n v rev (ends q).2 p.old1)
    (f0 : Flat n v rev (p.now0.bd, p.now1.bd)) (f1 : Flat n v rev (p.old0.bd, p.old1.bd))
    (c0 : p.now0.score - p.old0.score = c) (c1 : p.now1.score - p.old1.score = c) {x : ℕ} (hx : q.lo ≤ x) (hx' : x ≤ q.hi) :
    dg n v rev q.job.toReq x = c := by
  obtain ⟨k1, ht, hj, ⟨hk, hk₀⟩, -⟩ := h0 C n b v hf rev
  have hb : q.job.box.Good := hq.1
  set β := wt (v.next n rev) q.job.toReq
  have hJ : ∀ t, 1 ≤ t → t ≤ v.k → IsTransfer (v.P n rev t) ∧ Joins (v.A n rev) t (v.P n rev t) :=
    fun t a a' => ⟨(ht t).2.2.1, (hj t a a').1⟩
  have hJ₀ : ∀ t, 1 ≤ t → t ≤ v.k → IsTransfer (v.P₀ n rev t) ∧ Joins (v.A₀ n rev) t (v.P₀ n rev t) :=
    fun t a a' => ⟨(ht t).2.2.2, (hj t a a').2⟩
  have w0 := h1 _ _ _ _ _ _ _ k1 (fun t a a' => (hJ t a a').2) hb (hle.trans hhi) n0.2.1
  have w1 := h1 _ _ _ _ _ _ _ k1 (fun t a a' => (hJ t a a').2) hb hhi n1.2.1
  have u0 := h1 _ _ _ _ _ _ _ k1 (fun t a a' => (hJ₀ t a a').2) hb (hle.trans hhi) o0.2.1
  have u1 := h1 _ _ _ _ _ _ _ k1 (fun t a a' => (hJ₀ t a a').2) hb hhi o1.2.1
  rw [hk] at w0 w1
  rw [hk₀] at u0 u1
  have m := canonMonoStmt v.k _ _ β β _ _ _ _ _ _ k1 (fun t _ => (ht t).1) hJ hb hb (.inl ⟨rfl, rfl⟩) hlo (hle.trans hhi)
    (hlo.trans hle) hhi hle n0.2.1 n1.2.1
  have m₀ := canonMonoStmt v.k _ _ β β _ _ _ _ _ _ k1 (fun t _ => (ht t).2.1) hJ₀ hb hb (.inl ⟨rfl, rfl⟩) hlo (hle.trans hhi)
    (hlo.trans hle) hhi hle o0.2.1 o1.2.1
  have r := certWStmt v.k (v.A n rev) (v.A₀ n rev) (v.C n rev) (v.C₀ n rev) β (cut q.job.box q.lo q.hi) (bdF p.now0.bd)
    (bdF p.now1.bd) (bdF p.old0.bd) (bdF p.old1.bd) c (fun t _ => ⟨(ht t).1, (ht t).2.1⟩)
    (hk ▸ (hj v.k k1 le_rfl).1) (hk₀ ▸ (hj v.k k1 le_rfl).2) (cut_good hb hle hhi)
    (cut_optW w0 le_rfl) (cut_optW w1 hle) (cut_optW u0 le_rfl) (cut_optW u1 hle)
    (fun t a => ⟨m t a, m₀ t a⟩) (fun t a => ⟨f0 t a, f1 t a⟩)
    (by
      change gain _ β (cut q.job.box q.lo q.hi) q.lo - gain _ β (cut q.job.box q.lo q.hi) q.lo = c
      rw [cut_gain _ _ _ le_rfl, cut_gain _ _ _ le_rfl, ← c0, n0.2.2, o0.2.2]; rfl)
    (by
      change gain _ β (cut q.job.box q.lo q.hi) q.hi - gain _ β (cut q.job.box q.lo q.hi) q.hi = c
      rw [cut_gain _ _ _ hle, cut_gain _ _ _ hle, ← c1, n1.2.2, o1.2.2]; rfl) x hx hx'
  rw [cut_gain _ _ _ hx, cut_gain _ _ _ hx] at r
  exact r

end RangeLIS.Corridor.Alg.V6
