import RangeLIS.Curve.HJobs

/-!
# The text word for word, §11: **`lem_peak`**, **`lem_star`**, **`lem_potential`**

**Paper:** `lem:peak`, `lem:star`, `lem:potential`.

| the text | here |
|---|---|
| `w°_i(p)`, `o_i(p) = w°_i(p) + β°(p, z_i)`, `Δ_i(p)` | `G.W c i p`, `G.K c i p`, `G.g c i p` |
| best sum of input `i` with a site in `X = [s₀, s₁]`, at the reference | `G.R c i s₀ s₁ p` |
| a separator `i` with its first contact `p_i` and its old winner `π_i` | `m : Sep` with `m.i`, `m.p`, `m.q`, right by `SepOk` |
| the deficit `d_i = o_i(π_i) - o_i(p_i)` | `deficit G c m` |
| `Φ(i₋, i₊)` | `Phi G c l r`: forward if `π_{i₊} < p_{i₋}`, reversed otherwise |
| the private optimizer with (eq:borrowed) | `KeptOk G I c l r b k`: right weights on `[p_l, p_r]`, up to `k.off`, and outside every pivot has a smaller sum |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open Steps
open RangeLIS.Curve.High

variable {ι σ : Type} {G : High.Group ι} {t : ℕ} {c : ι}

/-- **lem:peak (Rise and fall).**  "Let `i` and `i'` be inputs, and let `X` be an interval of sites of input `i` in the rectangle.  The difference between the best sum of input `i` with a site in `X` and the best sum of input `i'` with any site, both at the reference, first does not decrease and then does not increase with the pivot."

`e` is the first pivot of the second part. -/
theorem lem_peak (h : G.Ok t) (hc : c ∈ G.vis) {i i' s₀ s₁ : ℤ} (hi : G.Req c i) (hi' : G.Req c i') (h0 : (G.box c).x0 ≤ s₀) (h1 : s₀ ≤ s₁) (h2 : s₁ ≤ (G.box c).x1) :
    ∃ e, ∀ p p', (G.box c).p0 ≤ p → p ≤ p' → p' ≤ (G.box c).p1 →
      (p' < e → G.R c i s₀ s₁ p - G.W c i' p ≤ G.R c i s₀ s₁ p' - G.W c i' p') ∧ (e ≤ p → G.R c i s₀ s₁ p' - G.W c i' p' ≤ G.R c i s₀ s₁ p - G.W c i' p) := by
  classical
  choose y hy using fun p => exists_first (h.cellX c hc).2.1 fun x => G.fh i' x + (G.leg c).A0 x p
  have hy' : ∀ p, (G.box c).p0 ≤ p → p ≤ (G.box c).p1 → First (G.box c).x0 (G.box c).x1 (fun x => G.fh i' x + (G.leg c).A0 x p) (y p) := fun p _ _ => hy p
  set Q : ℤ → Prop := fun p => if i ≤ i' then s₀ ≤ y p else s₁ < y p with hQ
  have up : ∀ p p', (G.box c).p0 ≤ p → p ≤ p' → p' ≤ (G.box c).p1 → Q p → Q p' := fun p p' a b d q => by
    have := site_mono h hc hy' a b d
    simp only [hQ] at q ⊢
    split_ifs at q ⊢ <;> omega
  by_cases E : ∃ p, ((G.box c).p0 ≤ p ∧ p ≤ (G.box c).p1) ∧ Q p
  · obtain ⟨e, ⟨⟨e1, e2⟩, e3⟩, e4⟩ := Int.exists_least_of_bdd ⟨(G.box c).p0, fun z hz => hz.1.1⟩ E
    refine ⟨e, fun p p' a b d => ⟨fun l => ?_, fun l => ?_⟩⟩
    · exact rise_part h hc hi hi' h0 h1 h2 hy' a b d fun q => by have := e4 p' ⟨⟨a.trans b, d⟩, q⟩; omega
    · exact fall_part h hc hi hi' h0 h1 h2 hy' a b d (up e p e1 l (b.trans d) e3)
  · refine ⟨(G.box c).p1 + 1, fun p p' a b d => ⟨fun _ => ?_, fun l => by omega⟩⟩
    exact rise_part h hc hi hi' h0 h1 h2 hy' a b d fun q => E ⟨p', ⟨a.trans b, d⟩, q⟩

/-- "For a separator `i` let its *deficit* be `d_i = o_i(π_i) - o_i(p_i)`." -/
def deficit (G : High.Group ι) (c : ι) (m : Sep) : ℤ := G.K c m.i m.q - G.K c m.i m.p

theorem deficit_eq {m : Sep} (h : SepOk G c m) : deficit G c m = G.dfc c m.i m.p := by
  have := h.win.1.eq
  unfold deficit High.Group.dfc; omega

/-- **lem:star (One inequality).**  "Let `i₋ < i₊` be separators with `π_{i₊} < p_{i₋}`, and let `i'` be a separator with `i₋ ≤ i' ≤ i₊`.  For every `p ∈ I = [p_{i₋}, p_{i₊}]`, `o_{i₊}(p) - o_{i₊}(p_{i'}) ≤ d_{i'} - d_{i₊} + osc_I Δ_{i₊}`.  If `p_{i₊} < π_{i₋}`, the same holds after reversing the orders of the requests and of the pivots." -/
theorem lem_star (h : G.Ok t) (hc : c ∈ G.vis) {l r m : Sep} (hl : SepOk G c l) (hr : SepOk G c r) (hm : SepOk G c m) (m1 : l.i ≤ m.i) (m2 : m.i ≤ r.i) {p : ℤ} (p1 : l.p ≤ p) (p2 : p ≤ r.p) :
    (r.q < l.p → G.K c r.i p - G.K c r.i m.p ≤ deficit G c m - deficit G c r + osc l.p r.p (G.g c r.i)) ∧
      (r.p < l.q → G.K c l.i p - G.K c l.i m.p ≤ deficit G c m - deficit G c l + osc l.p r.p (G.g c l.i)) := by
  have a := (h.sep_mono hc hl hm m1).1
  have b := (h.sep_mono hc hm hr m2).1
  rw [deficit_eq hm, deficit_eq hl, deficit_eq hr]
  exact ⟨fun q => h.star hc hr hm (Or.inl ⟨m2, by omega⟩) hl.p.1 hr.p.2 (by omega) le_rfl p1 p2,
    fun q => h.star hc hl hm (Or.inr ⟨m1, by omega⟩) hl.p.1 hr.p.2 le_rfl (by omega) p1 p2⟩

/-- "`Φ(i₋,i₊) = d_{i₋} - d_{i₊} + osc_I Δ_{i₊}` if `π_{i₊} < p_{i₋}`, and the reversed expression `d_{i₊} - d_{i₋} + osc_I Δ_{i₋}` if `p_{i₊} < π_{i₋}`." -/
def Phi (G : High.Group ι) (c : ι) (l r : Sep) : ℤ :=
  if r.q < l.p then deficit G c l - deficit G c r + osc l.p r.p (G.g c r.i) else deficit G c r - deficit G c l + osc l.p r.p (G.g c l.i)

/-- The input `i'` whose optimizer is used: `i₊` forward, `i₋` backward; and the other separator. -/
def lender (l r : Sep) : Sep := if r.q < l.p then r else l
def other (l r : Sep) : Sep := if r.q < l.p then l else r

/-- (eq:advantage): `max_{x ∈ X} (ω_i(x) + α(x,p)) - w°_{i'}(p) + β(p,z_i) - β°(p,z_i)`. -/
def advantage (G : High.Group ι) (c : ι) (i i' s₀ s₁ p : ℤ) : ℤ := G.B c i s₀ s₁ p - G.W c i' p + ((G.leg c).C p (G.j i) - (G.leg c).C0 p (G.j i))

section

variable (h : G.Ok t) (hc : c ∈ G.vis) {l r : Sep} (hl : SepOk G c l) (hr : SepOk G c r) (lr : l.i < r.i) (far : r.q < l.p ∨ r.p < l.q)

theorem lender_orient (l r : Sep) : Orient (lender l r) (other l r) l r := by
  unfold lender other Orient; split_ifs <;> simp

include far lr in
theorem lender_side : Side (lender l r) (other l r) l.p r.p := by
  unfold lender other Side
  split_ifs with q
  · exact Or.inl ⟨rfl, rfl, lr.le, q⟩
  · exact Or.inr ⟨rfl, rfl, lr.le, far.resolve_left q⟩

include hl hr in
theorem Phi_eq : Phi G c l r = G.phi c (lender l r) (other l r) l.p r.p := by
  unfold Phi lender other High.Group.phi
  rw [deficit_eq hl, deficit_eq hr]
  split_ifs <;> rfl

include hl hr in
theorem lender_ok : SepOk G c (lender l r) ∧ SepOk G c (other l r) := by
  unfold lender other; split_ifs
  · exact ⟨hr, hl⟩
  · exact ⟨hl, hr⟩

theorem lender_ends (lr : l.i < r.i) : min (lender l r).i (other l r).i = l.i ∧ max (lender l r).i (other l r).i = r.i := by
  unfold lender other; split_ifs <;> constructor <;> omega

include h hc hl hr lr far

/-- **lem:potential (a).**  "`Φ(i₋,i₊) ≥ 0`." -/
theorem lem_potential_a : 0 ≤ Phi G c l r := by
  rw [Phi_eq hl hr]
  exact h.phi_nonneg hc (lender_ok hl hr).1 (lender_ok hl hr).2 (lender_side lr far)

/-- **lem:potential (b).**  "A provisional offer that is at least `g_i(z_i)` has `λ ≤ osc_I Δ_i + Φ(i₋,i₊)`."

`advantage` is (eq:advantage) for the sites `X = [s₀, s₁]`.  `top` is its value at a pivot `p' ∈ I`; the provisional offer comes from `p ∈ I` and is `w°_{i'}(p) + β°(p,z_i) + top - λ`, where `i'` is the lender. -/
theorem lem_potential_b {i s₀ s₁ p p' lam : ℤ} (hi : G.Req c i) (i1 : l.i ≤ i) (i2 : i ≤ r.i) (h0 : (G.box c).x0 ≤ s₀) (h1 : s₀ ≤ s₁) (h2 : s₁ ≤ (G.box c).x1) (p1 : l.p ≤ p) (p2 : p ≤ r.p) (q1 : l.p ≤ p') (q2 : p' ≤ r.p)
    (hv : G.O i ≤ G.W c (lender l r).i p + (G.leg c).C0 p (G.j i) + advantage G c i (lender l r).i s₀ s₁ p' - lam) :
    lam ≤ osc l.p r.p (G.g c i) + Phi G c l r := by
  rw [Phi_eq hl hr]
  obtain ⟨e1, e2⟩ := lender_ends (l := l) (r := r) lr
  have ht : advantage G c i (lender l r).i s₀ s₁ p' ≤ G.W c i p' - G.W c (lender l r).i p' + G.g c i p' := by
    have : G.B c i s₀ s₁ p' ≤ G.V c i p' := mx_sub h0 h2 h1
    unfold advantage High.Group.g; omega
  have := h.trial_far hc (lender_ok hl hr).1 (lender_ok hl hr).2 (lender_side lr far) hi (by omega) (by omega) p1 p2 q1 q2 ht (lam := lam) (by omega)
  omega

variable {m : Sep} (hm : SepOk G c m) (m1 : l.i < m.i) (m2 : m.i < r.i)
include hm m1 m2

/-- **lem:potential (d).**  "`Φ(i₋,i) + Φ(i,i₊) ≤ Φ(i₋,i₊) + osc_I Δ_i`, if `i` is a separator." -/
theorem lem_potential_d : Phi G c l m + Phi G c m r ≤ Phi G c l r + osc l.p r.p (G.g c m.i) := by
  have a := h.sep_mono hc hl hm m1.le
  have b := h.sep_mono hc hm hr m2.le
  have o1 := osc_sub (f := G.g c m.i) (le_refl l.p) b.1 a.1
  have o2 := osc_sub (f := G.g c m.i) a.1 (le_refl r.p) b.1
  have o3 := osc_sub (f := G.g c r.i) a.1 (le_refl r.p) b.1
  have o4 := osc_sub (f := G.g c l.i) (le_refl l.p) b.1 a.1
  unfold Phi
  rcases far with q | q
  · rw [if_pos q, if_pos (by omega : m.q < l.p), if_pos (by omega : r.q < m.p)]; omega
  · have lw := hl.win.1.1
    rw [if_neg (by omega : ¬r.q < l.p), if_neg (by omega : ¬m.q < l.p), if_neg (by omega : ¬r.q < m.p)]; omega

/-- **lem:potential (c).**  "Let `π_{i₊} < p_{i₋}`, and let `i` become a separator.  If `i` takes the place of `i₊`, the optimizer of `i₊` becomes that of `i`, with (eq:borrowed), by `≲ 1 + Φ(i,i₊) + osc_I Δ_{i₊}` changes of weights.  If `i` takes the place of `i₋`, the optimizer of `i₊` is kept, and `≲ 1 + osc_I Δ_i` changes restore (eq:borrowed).  In the other direction the same holds with `i₋` and `i₊` exchanged."

Here the program `renew` and its time; `x ≤ C (1 + …)` with `C ≲ 1`.  **The first bound differs:** `Φ(i₋,i₊) + osc_I Δ_i` instead of `Φ(i,i₊) + osc_I Δ_{i₊}`.  `X` is any bound of the oscillation. -/
theorem lem_potential_c {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F pr Lg : ℕ} (hE : E.Good G I F pr) {k : Kept σ} (hk : KeptOk G I c l r (lender l r) k) (hP : (G.box c).p1 - (G.box c).p0 + 2 ≤ 2 ^ Lg) (X : ℕ) :
    (Phi G c l r + osc l.p r.p (G.g c m.i) ≤ X → 2 * X + 2 ≤ 2 ^ Lg →
      let l' := if r.q < l.p then l else m; let r' := if r.q < l.p then m else r
      let u := renew E G.box G.j Lg c m.i l' r' (some k)
      KeptOk G I c l' r' m u.val ∧ u.cost ≤ (12 * pr + unitK Lg pr + 3) * (X + 1)) ∧
    (osc l.p r.p (G.g c m.i) ≤ X → X + 2 ≤ 2 ^ Lg →
      let l' := if r.q < l.p then m else l; let r' := if r.q < l.p then r else m
      let u := renew E G.box G.j Lg c (lender l r).i l' r' (some k)
      KeptOk G I c l' r' (lender l r) u.val ∧ u.cost ≤ (8 * pr + 2) * (X + 1)) := by
  have S := lender_side lr far
  have O := lender_orient l r
  constructor
  · intro hX hL
    rw [Phi_eq hl hr] at hX
    have := renew_new (L := Lg) h hc hl hr lr O S hm m1 m2 hk hE (l' := if r.q < l.p then l else m) (r' := if r.q < l.p then m else r) (by unfold other Orient; split_ifs <;> simp) (by split_ifs <;> omega) hX hL hP
    refine ⟨this.1, this.2.trans ?_⟩
    nlinarith [Nat.zero_le (pr * X), Nat.zero_le (unitK Lg pr)]
  · intro hX hL
    have := renew_keep (L := Lg) h hc hl hr lr O S hm m1 m2 hk hE (l' := if r.q < l.p then m else l) (r' := if r.q < l.p then r else m) (by unfold lender Orient; split_ifs <;> simp) (by split_ifs <;> omega) hX hL
    refine ⟨this.1, this.2.trans ?_⟩
    nlinarith [Nat.zero_le (pr * X)]

end

end RangeLIS.Curve.Text
