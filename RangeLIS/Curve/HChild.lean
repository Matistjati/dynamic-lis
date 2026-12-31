import RangeLIS.Curve.HExcess

/-!
# Letter H, proofs 8: the private optimizers of the two children (H5)

**Paper:** `thm:ordered-maxima`, `lem:potential`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Rising Mat)

variable {ι σ : Type} {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {pr t L : ℕ} {c : ι}

/-- The oscillation as a natural number. -/
def oscN (lo hi : ℤ) (f : ℤ → ℤ) : ℕ := (osc lo hi f).toNat

/-- `b` is the base and `s` the other one of the separators `l`, `r`. -/
def Orient (b s l r : Sep) : Prop := (b = r ∧ s = l) ∨ (b = l ∧ s = r)

/-- The private optimizer `t` is right for the interval between `l` and `r`, with the name of `b`. -/
def KeptOk (G : Group ι) (I : ι → σ → (ℤ → ℤ) → Prop) (c : ι) (l r b : Sep) (t : Kept σ) : Prop :=
  t.k = b.i ∧ ∃ w, I c t.s w ∧ (∀ p, l.p ≤ p → p ≤ r.p → w p + t.off = G.W c b.i p) ∧ Excess (G.box c) (G.leg c).C0 w l.p r.p (G.j l.i) (G.j r.i) (-1)

/-- What is kept for an interval: a right private optimizer exactly if `P` and `Q'` are disjoint. -/
def KeepOk (G : Group ι) (I : ι → σ → (ℤ → ℤ) → Prop) (c : ι) : Option Sep → Option Sep → Option (Kept σ) → Prop
  | some l, some r, some t => ∃ b s, Orient b s l r ∧ Side b s l.p r.p ∧ KeptOk G I c l r b t
  | some l, some r, none => l.p ≤ r.q ∧ l.q ≤ r.p
  | _, _, some _ => False
  | _, _, none => True

/-- The potential of a block. -/
def potOf (G : Group ι) (c : ι) : Option Sep → Option Sep → Option (Kept σ) → ℕ
  | some l, some r, some _ => if r.q < l.p then (G.phi c r l l.p r.p).toNat else (G.phi c l r l.p r.p).toNat
  | _, _, _ => 0

/-- The price of a unit in `child`. -/
def childK (L pr : ℕ) : ℕ := unitK L pr + 32 * pr + 16

section

variable (h : G.Ok t) (hc : c ∈ G.vis) {b s l r : Sep} (hl : SepOk G c l) (hr : SepOk G c r) (lr : l.i < r.i) (O : Orient b s l r)
include h hc hl hr lr O

theorem Orient.ok : (SepOk G c b ∧ SepOk G c s) ∧ min b.p s.p = l.p ∧ max b.p s.p = r.p ∧ min b.i s.i = l.i ∧ max b.i s.i = r.i ∧ l.p ≤ r.p ∧ l.q ≤ r.q := by
  have m := h.sep_mono hc hl hr lr.le
  rcases O with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨hr, hl⟩, by omega, by omega, by omega, by omega, m⟩
  · exact ⟨⟨hl, hr⟩, by omega, by omega, by omega, by omega, m⟩

variable (S : Side b s l.p r.p)
include S

theorem Orient.pot (k : Kept σ) : (potOf G c (some l) (some r) (some k) : ℤ) = G.phi c b s l.p r.p := by
  obtain ⟨⟨hb, hs⟩, m⟩ := Orient.ok h hc hl hr lr O
  have n := h.phi_nonneg hc hb hs S
  unfold potOf
  rcases O with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : b.q < s.p := by rcases S with S | S <;> omega
    dsimp only
    rw [if_pos this]; omega
  · have : ¬s.q < b.p := by rcases S with S | S <;> omega
    dsimp only
    rw [if_neg this]; omega

theorem Orient.child (old : Option (Kept σ)) : child E G.box G.j L c old (some l) (some r) = (do let t ← renew E G.box G.j L c b.i l r old; return some t) := by
  obtain ⟨-, m⟩ := Orient.ok h hc hl hr lr O
  unfold High.child
  rcases O with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : b.q < s.p := by rcases S with S | S <;> omega
    dsimp only
    rw [if_pos this]
  · have : ¬s.q < b.p := by rcases S with S | S <;> omega
    have k : s.p < b.q := by rcases S with S | S <;> omega
    dsimp only
    rw [if_neg this, if_pos k]

/-- The last step of `renew`: suppression. -/
theorem suppress_kept (hE : E.Good G I F pr) {v : σ} {w : ℤ → ℤ} {off : ℤ} {D : ℕ} (hv : I c v w) (hw : ∀ p, l.p ≤ p → p ≤ r.p → w p + off = G.W c b.i p)
    (ex : Excess (G.box c) (G.leg c).C0 w l.p r.p (G.j l.i) (G.j r.i) D) (hD : D + 2 ≤ 2 ^ L) :
    let u := suppress E G.box c l.p r.p (G.j l.i) (G.j r.i) (2 ^ L) v
    KeptOk G I c l r b ⟨b.i, u.val, off⟩ ∧ u.cost ≤ (D + 2) * (4 * pr + 1) := by
  obtain ⟨-, -, -, -, -, m, -⟩ := Orient.ok h hc hl hr lr O
  obtain ⟨-, -, z1, z2⟩ := h.req hc hl.req
  obtain ⟨a1, a2, z1', z2'⟩ := h.req hc hr.req
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ L = n + 1 := ⟨2 ^ L - 1, by omega⟩
  obtain ⟨w', g1, g2, g3, g4⟩ := suppress_spec (hE.old c hc) (h.second c hc).2 hl.p.1 m hr.p.2 z1 (h.ends _ _ (h.req hc hl.req).1 lr.le a2) z2' n (D + 1) (by omega) hv (by push_cast; rw [add_sub_cancel_right]; exact ex)
  dsimp only
  rw [hn]
  exact ⟨⟨rfl, w', g1, fun p p1 p2 => by rw [g2 p p1 p2, hw p p1 p2], g3⟩, g4⟩

/-- **The first disjoint interval.** -/
theorem renew_none (hE : E.Good G I F pr) {X : ℕ} (hX : G.dfc c b.i b.p + G.dfc c s.i s.p ≤ X) (hL : X + 2 ≤ 2 ^ L) :
    let u := renew E G.box G.j L c b.i l r none
    KeptOk G I c l r b u.val ∧ u.cost ≤ pr + (X + 2) * (4 * pr + 1) := by
  obtain ⟨⟨hb, hs⟩, m1, m2, m3, m4, -⟩ := Orient.ok h hc hl hr lr O
  obtain ⟨s1, s2⟩ := hE.start c hc b.i hb.req.1 hb.req.2
  have ex := (h.ex_start hc hb hs S).le hX
  rw [m3, m4] at ex
  obtain ⟨g1, g2⟩ := suppress_kept (L := L) h hc hl hr lr O S hE (off := 0) s1 (fun p _ _ => by ring) ex hL
  have e : renew E G.box G.j L c b.i l r none = (do let s ← E.start c b.i; let u ← suppress E G.box c l.p r.p (G.j l.i) (G.j r.i) (2 ^ L) s; return ⟨b.i, u, 0⟩) := rfl
  dsimp only
  rw [e]
  simp only [val_bind, cost_bind, val_pure, cost_pure]
  exact ⟨g1, by omega⟩

variable {m : Sep} (hm : SepOk G c m) (m1 : l.i < m.i) (m2 : m.i < r.i) {k : Kept σ} (hk : KeptOk G I c l r b k)
include hm m1 m2 hk

/-- **The child with the same name.**  `l'`, `r'` are its separators. -/
theorem renew_keep (hE : E.Good G I F pr) {l' r' : Sep} (O' : Orient b m l' r') (l1 : l'.i < r'.i) {X : ℕ} (hX : osc l.p r.p (G.g c m.i) ≤ X) (hL : X + 2 ≤ 2 ^ L) :
    let u := renew E G.box G.j L c b.i l' r' (some k)
    KeptOk G I c l' r' b u.val ∧ u.cost ≤ (X + 2) * (4 * pr + 1) := by
  obtain ⟨⟨hb, hs⟩, n1, n2, n3, n4, -⟩ := Orient.ok h hc hl hr lr O
  obtain ⟨kk, w, w1, w2, w3⟩ := hk
  rw [← n3, ← n4] at w3
  have ex := (h.ex_keep hc hb hs S hm (by omega) (by omega) w2 w3).le hX
  obtain ⟨d, q1, q2⟩ := h.sides hc hb hs S hm (by omega) (by omega)
  have lr' : SepOk G c l' ∧ SepOk G c r' ∧ l.p ≤ l'.p ∧ r'.p ≤ r.p ∧ Side b m l'.p r'.p := by
    rcases O with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases O' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases d with ⟨e1, e2, d, d', e3, e4⟩ | ⟨e1, e2, d, d', e3, e4⟩ <;> first
      | exact ⟨hm, hr, q1, le_rfl, d'⟩
      | exact ⟨hl, hm, le_rfl, q2, d'⟩
      | omega
  obtain ⟨l2, l3, l4, l5, l6⟩ := lr'
  obtain ⟨-, n1', n2', n3', n4', -⟩ := Orient.ok h hc l2 l3 l1 O'
  rw [n1', n2', n3', n4'] at ex
  obtain ⟨g1, g2⟩ := suppress_kept (L := L) h hc l2 l3 l1 O' l6 hE w1 (fun p p1 p2 => w2 p (l4.trans p1) (p2.trans l5)) ex hL
  dsimp only
  unfold renew
  simp only [if_pos kk, val_bind, cost_bind, val_pure, cost_pure]
  exact ⟨g1, by omega⟩

/-- **The child with the new name** `m`. -/
theorem renew_new (hE : E.Good G I F pr) {l' r' : Sep} (O' : Orient m s l' r') (l1 : l'.i < r'.i) {X : ℕ} (hX : G.phi c b s l.p r.p + osc l.p r.p (G.g c m.i) ≤ X) (hL : 2 * X + 2 ≤ 2 ^ L) (hP : (G.box c).p1 - (G.box c).p0 + 2 ≤ 2 ^ L) :
    let u := renew E G.box G.j L c m.i l' r' (some k)
    KeptOk G I c l' r' m u.val ∧ u.cost ≤ 1 + 4 * pr + X * unitK L pr + (2 * X + 2) * (4 * pr + 1) := by
  obtain ⟨⟨hb, hs⟩, n1, n2, n3, n4, -⟩ := Orient.ok h hc hl hr lr O
  obtain ⟨kk, w, w1, w2, w3⟩ := hk
  rw [← n3, ← n4] at w3
  have ex := (h.ex_new hc hb hs S hm (by omega) (by omega) w2 w3).le hX
  have va := h.rename_var hc hb hs S hm (by omega) (by omega)
  obtain ⟨d, q1, q2⟩ := h.sides hc hb hs S hm (by omega) (by omega)
  have lr' : SepOk G c l' ∧ SepOk G c r' ∧ l.p ≤ l'.p ∧ r'.p ≤ r.p ∧ Side m s l'.p r'.p ∧ l'.p ≤ r'.p ∧
      (b.i ≤ m.i ∨ m.i ≤ b.i) ∧ ((G.W c m.i r'.p - G.W c b.i r'.p) - (G.W c m.i l'.p - G.W c b.i l'.p)).natAbs ≤ X := by
    rcases O with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases O' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases d with ⟨e1, e2, d, d', e3, e4⟩ | ⟨e1, e2, d, d', e3, e4⟩ <;> first
      | exact ⟨hm, hr, q1, le_rfl, d, q2, by omega, by omega⟩
      | exact ⟨hl, hm, le_rfl, q2, d, q1, by omega, by omega⟩
      | omega
  obtain ⟨l2, l3, l4, l5, l6, l7, l8, l9⟩ := lr'
  obtain ⟨-, n1', n2', n3', n4', -⟩ := Orient.ok h hc l2 l3 l1 O'
  rw [n1', n2', n3', n4'] at ex
  have ne : k.k ≠ m.i := by
    rw [kk]
    rcases O with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have P0 := l2.p.1
  have P1 := l3.p.2
  have mono : Mono (fun p => G.W c m.i p - G.W c k.k p) l'.p r'.p := by
    rw [kk]
    rcases l8 with o | o
    · exact Or.inl fun p q p1 p2 p3 => by have := h.W_use hc hb.req hm.req o (P0.trans p1) p2 (p3.trans P1); dsimp only; omega
    · exact Or.inr fun p q p1 p2 p3 => by have := h.W_use hc hm.req hb.req o (P0.trans p1) p2 (p3.trans P1); dsimp only; omega
  have HV := handover_spec (hE.old c hc) (L := L) (i := m.i) (k := k.k) (off := k.off) (Wi := G.W c m.i) (Wk := G.W c k.k) l7 P1 (by omega) (fun p p1 p2 => hE.W c hc _ hm.req.1 hm.req.2 p (P0.trans p1) (p2.trans P1))
    (fun p p1 p2 => by rw [kk]; exact hE.W c hc _ hb.req.1 hb.req.2 p (P0.trans p1) (p2.trans P1)) mono w1 (fun p p1 p2 => by rw [kk]; exact w2 p (l4.trans p1) (p2.trans l5))
  obtain ⟨w', v1, v2, v3, v4⟩ := HV
  rw [kk] at v3 v4
  have ex' := (ex.shift P1 v3).le (D' := (2 * X : ℕ)) (by omega)
  obtain ⟨g1, g2⟩ := suppress_kept (L := L) h hc l2 l3 l1 O' l6 hE v1 v2 ex' hL
  have e : renew E G.box G.j L c m.i l' r' (some k) = (do let u ← handover E G.box L c m.i k.k l'.p r'.p (k.s, k.off); let v ← suppress E G.box c l'.p r'.p (G.j l'.i) (G.j r'.i) (2 ^ L) u.1; return ⟨m.i, v, u.2⟩) := by
    unfold renew
    simp only [if_neg ne]
  dsimp only
  rw [e]
  simp only [val_bind, cost_bind, val_pure, cost_pure]
  refine ⟨g1, ?_⟩
  have := Nat.mul_le_mul_right (unitK L pr) l9
  rw [← kk] at v4 this
  have e2 : ((G.W c m.i r'.p - G.W c k.k r'.p) - (G.W c m.i l'.p - G.W c k.k l'.p)).natAbs * (L * (2 * pr + 2) + pr + 2) = ((G.W c m.i r'.p - G.W c k.k r'.p) - (G.W c m.i l'.p - G.W c k.k l'.p)).natAbs * unitK L pr := rfl
  rw [e2] at v4
  omega

end

end RangeLIS.Curve.High
