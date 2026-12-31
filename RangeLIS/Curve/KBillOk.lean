import RangeLIS.Curve.KBillGroup
import RangeLIS.Curve.PCellStatements
import RangeLIS.Curve.TMild

/-!
# D4, (26)–(28) with (33): the sum over all groups of a high cell

**Paper:** `lem:high-step`.

**`billOk`**: `BillOk` from `PicksOk` (of it only (23), `r S ≲ S + p`, and that no layer is empty).

| index | bound | from |
|---|---|---|
| layers | `Q = 16 (3 B + 20) L⁵` | `Cell.Good.lays` |
| orientations | 2 | `Layer.Bill` |
| roles, each once | `≤ 2 r + 8 G + 1` | `Flank.Own.wide` |
| points at the birth, events | `(B + 1) p`, `(B + 1) u` | `Flank.Bill.le` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.PaperText.Below (bits)

variable {A : Maker} {Z : Spec A} {W : Truth} {I : Place} {q : Plot} {B D : ℕ} {p : Par} {k : ℕ × ℕ} {κ₀ κ K : ℕ}

/-- The numbers of one flank. -/
theorem flank_sum {S G P r R m u K₀ : ℕ} (hr : R ≤ 2 * r + 8 * G + 1) (h1 : r * S ≤ K₀ * (S + P)) (h2 : G * S ≤ P) (hm : m ≤ P) :
    11 * K ^ 2 * ((B + 1) * m + S * R) + 48 * K ^ 4 * S * ((B + 1) * u) ≤ 11 * K ^ 2 * (B + 2 * K₀ + 9) * (S + P) + 48 * K ^ 4 * (B + 1) * (S * u) := by
  have a : S * R ≤ (2 * K₀ + 8) * (S + P) := by
    calc S * R ≤ S * (2 * r + 8 * G + 1) := Nat.mul_le_mul_left _ hr
      _ = 2 * (r * S) + 8 * (G * S) + S := by ring
      _ ≤ 2 * (K₀ * (S + P)) + 8 * P + S := by omega
      _ ≤ _ := by nlinarith
  have b : (B + 1) * m ≤ (B + 1) * (S + P) := Nat.mul_le_mul_left _ (by omega)
  refine Nat.add_le_add ?_ (by apply le_of_eq; ring)
  calc 11 * K ^ 2 * ((B + 1) * m + S * R) ≤ 11 * K ^ 2 * ((B + 1) * (S + P) + (2 * K₀ + 8) * (S + P)) := Nat.mul_le_mul_left _ (Nat.add_le_add b a)
    _ = _ := by ring

/-- **One layer.** -/
theorem Layer.Bill.le {N : Num} {L : Layer A} {T : ℕ → ℕ} {x K₀ : ℕ} {v : ℕ} (h : L.Bill Z W p k κ₀ T D x) (g : L.Good Z W p k κ₀ B κ I q T D) (H : Holds B p (p.num k.2) k κ₀ K A Z)
    (hW : W.Ok B) (hn : W.n = p.n) (h1 : 1 ≤ p.S) (hN : N.S = p.S) (s : Site W I N q v) (hG : N.G ≤ N.S) (hr : L.lay.ps.size * N.S ≤ K₀ * (N.S + q.p)) (h0 : 1 ≤ L.lay.ps.size) :
    x ≤ 2 * (11 * K ^ 2 * (B + 2 * K₀ + 9) * (N.S + q.p) + 48 * K ^ 4 * (B + 1) * (N.S * (home I q).loc W D)) := by
  obtain ⟨x₁, x₂, b1, b2, rfl⟩ := h
  have hfx := s.fix
  have last : L.lay.last = (L.lay.ps.size : ℤ) - 1 := rfl
  have pts : ((home I q).pop W q.D).card ≤ q.p := by
    have e : (home I q).pop W q.D = q.pts.toFinset := by ext c; rw [List.mem_toFinset]; exact (s.list.1 c).symm
    rw [e]; exact (List.toFinset_card_le _).trans s.list.2.2
  have hg : N.G * N.S ≤ q.p := by
    have := s.large.1
    calc N.G * N.S ≤ N.S * N.S := Nat.mul_le_mul_right _ hG
      _ = N.S ^ 2 := by ring
      _ ≤ q.p := this.le
  have wide : ∀ two, (L.side two).net.roles.length ≤ 2 * L.lay.ps.size + 8 * N.G + 1 := fun two => by
    obtain ⟨w1, w2⟩ := (g.legs two).2.wide
    have e : q.fx.N.G = N.G := by rw [hfx]
    rw [e] at w1
    cases two
    · have := g.linked.one.2.1
      simp only [Layer.side, Bool.false_eq_true, if_false] at w1 w2 ⊢
      rw [this.1, this.2, last] at w2; omega
    · have := g.linked.two.2.1
      simp only [Layer.side, if_true] at w1 w2 ⊢
      rw [this.1, this.2, last] at w2; omega
  have two : L.two.J = home I q := by rw [g.linked.two.1, hfx]; rfl
  have one : L.one.J = ((home I q).turn W) := by rw [g.linked.one.1, hfx]; rfl
  have y1 := b1.le (g.legs false).1 H hW hn h1
  have y2 := b2.le (g.legs true).1 H hW hn h1
  rw [one, loc_turn] at y1
  rw [show ((home I q).turn W).D₀ = q.D from rfl, pop_turn] at y1
  rw [two, show (home I q).D₀ = q.D from rfl] at y2
  rw [← hN] at y1 y2
  have z1 := y1.trans (flank_sum (B := B) (K := K) (u := (home I q).loc W D) (wide false) hr hg pts)
  have z2 := y2.trans (flank_sum (B := B) (K := K) (u := (home I q).loc W D) (wide true) hr hg pts)
  omega

theorem sum_forall {α : Type} {R : α → ℕ → Prop} {M : ℕ} {L : List α} {x : List ℕ} (h : List.Forall₂ R L x) (hR : ∀ a ∈ L, ∀ y, R a y → y ≤ M) : x.sum ≤ L.length * M := by
  induction h with
  | nil => simp
  | @cons a y L x h1 _ ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    have := hR a List.mem_cons_self y h1
    have := ih fun a ha => hR a (List.mem_cons_of_mem _ ha)
    omega

/-- A smaller exponent of the slack; the constant follows the exponent. -/
theorem env_less {b b' : ℕ} {st : Stage} {K₁ K' v : ℕ} (h : Env B b p st k κ₀ K K₁ K' A Z W I q v) (hb : b' ≤ b) : Env B b' p st k κ₀ K K₁ ((2 * bits p.n) ^ b' * K₁ ^ b') A Z W I q v := by
  have hL := one_le_bits p.n
  have le : (2 * bits p.n) ^ b' ≤ (2 * bits p.n) ^ b := Nat.pow_le_pow_right (by omega) hb
  have hp := h.big.par
  have hs := h.big.place
  have hn := hs.num
  exact ⟨⟨⟨hp.one, le.trans hp.big, (Nat.mul_le_mul_right _ le).trans hp.last, fun i hi => (Nat.mul_le_mul_right _ le).trans (hp.step i hi), (Nat.mul_le_mul_right _ le).trans hp.first, hp.root, hp.grid, hp.near⟩, h.big.deep,
    ⟨⟨hn.same, hn.one, le.trans hn.bins, hn.roles, ⟨(Nat.mul_le_mul_right _ le).trans hn.wide.1, (Nat.mul_le_mul_right _ le).trans hn.wide.2.1, (Nat.mul_le_mul_right _ le).trans hn.wide.2.2⟩,
      (Nat.mul_le_mul_right _ le).trans hn.adopt, hn.high, hn.save, hn.low, hn.few⟩, hs.high, hs.low⟩, ⟨le.trans h.big.read.1, h.big.read.2⟩, le_rfl⟩,
    h.le, h.kids, h.truth, h.site, h.high, h.rank⟩

/-- The constants: `K₀` of `PicksOk` with the exponent `b`. -/
theorem bill_const (B b l K₁ K : ℕ) (hl : 2 ≤ l) (k1 : 1 ≤ K₁) (h2 : K ≤ K₁) {c : ℕ} (hc : c = 32 * (3 * B + 20) * (59 * B + 170)) : let K₀ := l ^ b * K₁ ^ b
    16 * (3 * B + 20) * l ^ 5 * (2 * (11 * K ^ 2 * (B + 2 * K₀ + 9) + 48 * K ^ 4 * (B + 1))) ≤ l ^ (b + 5 + c) * K₁ ^ (b + 5 + c) := by
  intro K₀
  have p0 : 1 ≤ K₀ := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos k1)
  have a1 : K ^ 2 ≤ K₁ ^ 4 := (Nat.pow_le_pow_left h2 2).trans (Nat.pow_le_pow_right k1 (by norm_num))
  have a2 : K ^ 4 ≤ K₁ ^ 4 := Nat.pow_le_pow_left h2 4
  have a3 : B + 2 * K₀ + 9 ≤ (B + 11) * K₀ := by nlinarith
  have a4 : B + 1 ≤ (B + 1) * K₀ := Nat.le_mul_of_pos_right _ p0
  have cl : c ≤ l ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hl c)
  calc _ ≤ 16 * (3 * B + 20) * l ^ 5 * (2 * (11 * K₁ ^ 4 * ((B + 11) * K₀) + 48 * K₁ ^ 4 * ((B + 1) * K₀))) := by gcongr
    _ = 32 * (3 * B + 20) * (59 * B + 169) * (l ^ 5 * K₁ ^ 4 * K₀) := by ring
    _ ≤ c * (l ^ 5 * K₁ ^ 4 * K₀) := by rw [hc]; gcongr; omega
    _ ≤ l ^ c * (l ^ 5 * K₁ ^ 4 * K₀) := Nat.mul_le_mul_right _ cl
    _ = l ^ (b + 5 + c) * K₁ ^ (b + 4) := by show _ * (_ * (l ^ b * K₁ ^ b)) = _; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right k1 (by omega))

/-- **(26)–(28), (33): `BillOk`**, from B3 at the birth. -/
theorem billOk (hP : PicksOk B) : BillOk B := by
  obtain ⟨e₀, hP⟩ := hP
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨b, hP⟩ := hP e he
  obtain ⟨C, hC⟩ : ∃ C, C = 32 * (3 * B + 20) * (59 * B + 170) := ⟨_, rfl⟩
  refine ⟨b + 5 + C, fun p st k κ₀ K K₁ K' A Z W I q v E c X hc hX => ?_⟩
  have hL : 1 ≤ bits p.n := one_le_bits p.n
  have big := E.big
  have k1 : 1 ≤ K₁ := (Nat.one_le_pow _ _ (by omega)).trans (big.read.1.trans big.read.2)
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = (2 * bits p.n) ^ b * K₁ ^ b := ⟨_, rfl⟩
  have E' := env_less E (show b ≤ b + 5 + C by rw [Nat.add_assoc]; exact Nat.le_add_right _ _)
  rw [← hK₀] at E'
  obtain ⟨l1, l2⟩ := hP p st k κ₀ K K₁ K₀ A Z W I q v E'
  obtain ⟨hW, hn⟩ := E.truth
  have num := big.place.num
  have hS := big.par.one.1
  have hG : st.N.G ≤ st.N.S := (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))).trans num.wide.1
  obtain ⟨x, hx, rfl⟩ := hX
  have len : c.lays.length = 16 * (3 * B + 20) * bits p.n ^ 5 := by
    have := congrArg List.length hc.lays
    rw [List.length_map, l1, hW.layers, hn] at this; exact this
  have each := sum_forall hx fun L hL' y hy => by
    have g := hc.each L hL'
    obtain ⟨⟨n0, -⟩, -, -, n3⟩ := l2 _ g.pick
    rw [Array.length_toList] at n3
    have ne : 1 ≤ L.lay.ps.size := by
      rw [← Array.length_toList]; exact List.length_pos_iff.2 n0
    exact Layer.Bill.le hy g E.kids hW hn hS num.same.1 E.site hG n3 ne
  refine each.trans ?_
  have cst := bill_const B b (2 * bits p.n) K₁ K (by omega) k1 E.le hC
  simp only [← hK₀] at cst
  have cst := cst.trans big.up
  have q5 : bits p.n ^ 5 ≤ (2 * bits p.n) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  rw [len]
  generalize (home I q).loc W v = u
  obtain ⟨a, ha⟩ : ∃ a, a = 11 * K ^ 2 * (B + 2 * K₀ + 9) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 48 * K ^ 4 * (B + 1) := ⟨_, rfl⟩
  rw [← ha, ← hd] at cst ⊢
  calc _ ≤ 16 * (3 * B + 20) * (2 * bits p.n) ^ 5 * (2 * (a * (st.N.S + q.p) + d * (st.N.S * u))) := by gcongr
    _ ≤ 16 * (3 * B + 20) * (2 * bits p.n) ^ 5 * (2 * ((a + d) * (st.N.S + q.p) + (a + d) * (st.N.S * u))) := by gcongr <;> omega
    _ = (16 * (3 * B + 20) * (2 * bits p.n) ^ 5 * (2 * (a + d))) * (st.N.S + q.p) + (16 * (3 * B + 20) * (2 * bits p.n) ^ 5 * (2 * (a + d))) * st.N.S * u := by ring
    _ ≤ _ := by gcongr

end RangeLIS.Curve.Ind.Tall
