import RangeLIS.Curve.IStep

/-!
# The induction for the interior: the step, all heights, and one outermost step, from the parts

**Paper:** `thm:levels`.  `holds_all` belongs to `thm:levels`.

`step`: a group at the place `st` from its children.  `Parts` are the only hypothesis.  `tower`: the program with at most `h` large steps at the level `i`; `holds_all`: **the induction hypothesis at every height, with the constant (34a)**; `holds_top`: one more use of the step at any place above the interior — the roots of LEFT, CENTER and RIGHT.
All of this is proved here: the parts fit together, and the induction on `h`, for all levels at once, is well-founded.  The base `h = 0` is the step without children.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (bits)

theorem Par.Ok.mono {p : Par} {c c' : ℕ} (h : p.Ok c) (hc : c' ≤ c) : p.Ok c' :=
  ⟨h.one, hc.trans h.big, (Nat.mul_le_mul_right _ hc).trans h.last, fun i hi => (Nat.mul_le_mul_right _ hc).trans (h.step i hi), (Nat.mul_le_mul_right _ hc).trans h.first, h.root, h.grid, h.near⟩

theorem Stage.Ok.mono {st : Stage} {p : Par} {c c' : ℕ} (h : st.Ok p c) (hc : c' ≤ c) : st.Ok p c' :=
  ⟨⟨h.num.same, h.num.one, hc.trans h.num.bins, h.num.roles, ⟨(Nat.mul_le_mul_right _ hc).trans h.num.wide.1, (Nat.mul_le_mul_right _ hc).trans h.num.wide.2.1, (Nat.mul_le_mul_right _ hc).trans h.num.wide.2.2⟩,
    (Nat.mul_le_mul_right _ hc).trans h.num.adopt, h.num.high, h.num.save, h.num.low, h.num.few⟩, h.high, h.low⟩

/-- One multiplication of the constants. -/
def up (L b K : ℕ) : ℕ := (2 * L) ^ b * K ^ b

theorem up_mono {L b b' K K' : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hb : b ≤ b') (h : K ≤ K') : up L b K ≤ up L b' K' :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hb) ((Nat.pow_le_pow_left h b).trans (Nat.pow_le_pow_right (hK.trans h) hb))

theorem le_up {L b K : ℕ} (hL : 1 ≤ L) (hb : 1 ≤ b) : K ≤ up L b K := by
  have h1 : 1 ≤ (2 * L) ^ b := Nat.one_le_pow _ _ (by omega)
  exact (Nat.le_self_pow (by omega) K).trans (Nat.le_mul_of_pos_left _ h1)

theorem up_pow (L c K x y : ℕ) : up L c ((2 * L) ^ x * K ^ y) = (2 * L) ^ (c + x * c) * K ^ (y * c) := by
  unfold up; rw [Nat.mul_pow ((2 * L) ^ x), ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]

/-- Five multiplications in a row. -/
theorem up_five {L c K : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) : up L c (up L c (up L c (up L c (up L c K)))) ≤ up L (c + (c + (c + (c + c * c) * c) * c) * c) K := by
  have e : up L c K = (2 * L) ^ c * K ^ c := rfl
  rw [e, up_pow, up_pow, up_pow, up_pow]
  refine Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right hK ?_)
  have : (c + (c + (c + (c + c * c) * c) * c) * c) = c * c * c * c * c + (c + c * c + c * c * c + c * c * c * c) := by ring
  omega

variable {B : ℕ} {Φ : Step} {Ψ : Sense Φ}

/-- **The step**, at every place. -/
theorem step (P : Parts B Φ Ψ) : ∃ b : ℕ, 1 ≤ b ∧ ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A'),
    1 ≤ bits p.n → Big B b p st κ₀ K K' → Kids B p st κ₀ K Z Z' → Holds B p st.N st.top κ₀ K' (Φ.make st.N A A') (Ψ.of st.N Z Z') := by
  obtain ⟨b₁, h1⟩ := P.frame
  obtain ⟨b₂, h2⟩ := P.small
  obtain ⟨b₃, h3⟩ := P.high
  obtain ⟨b₄, h4⟩ := P.low
  obtain ⟨b₅, h5⟩ := P.test
  obtain ⟨b₆, h6⟩ := P.capture
  obtain ⟨b₇, h7⟩ := P.search
  obtain ⟨b₈, h8⟩ := P.desk
  obtain ⟨b₉, h9⟩ := P.door
  obtain ⟨b₀, h0⟩ := P.work
  obtain ⟨b', h'⟩ := P.honest
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈ + b₉ + b₀ + b' := ⟨_, rfl⟩
  have c1 : 1 ≤ c := by omega
  obtain ⟨b, hb⟩ : ∃ b, b = c + (c + (c + (c + c * c) * c) * c) * c := ⟨_, rfl⟩
  have cb : c ≤ b := by rw [hb]; exact Nat.le_add_right _ _
  refine ⟨b, c1.trans cb, fun p st κ₀ K K' A A' Z Z' hL hB hK W hW hn r hr hR => ?_⟩
  have hs : Setting B p st κ₀ (Ψ.of st.N Z Z') W r := ⟨⟨hW, hn⟩, hr, hR⟩
  have k0 : 1 ≤ K := (Nat.one_le_pow _ _ (by omega)).trans (hB.read.1.trans hB.read.2)
  -- the five constants
  have k5 : up (bits p.n) c (up (bits p.n) c (up (bits p.n) c (up (bits p.n) c (up (bits p.n) c K)))) ≤ K' := (up_five hL k0).trans (by rw [← hb]; exact hB.up)
  obtain ⟨L, hLd⟩ : ∃ L, L = bits p.n := ⟨_, rfl⟩
  rw [← hLd] at hL k5
  have hB1 : p.Ok ((2 * L) ^ b) := by rw [hLd]; exact hB.par
  have hB2 : st.Ok p ((2 * L) ^ b) := by rw [hLd]; exact hB.place
  have hB3 : (2 * L) ^ b ≤ κ₀ := by rw [hLd]; exact hB.read.1
  have k1 := le_up (K := K) hL c1
  obtain ⟨K₁, e1⟩ : ∃ x, x = up L c K := ⟨_, rfl⟩
  rw [← e1] at k1 k5
  have k2 := le_up (K := K₁) hL c1
  obtain ⟨K₂, e2⟩ : ∃ x, x = up L c K₁ := ⟨_, rfl⟩
  rw [← e2] at k2 k5
  have k3 := le_up (K := K₂) hL c1
  obtain ⟨K₃, e3⟩ : ∃ x, x = up L c K₂ := ⟨_, rfl⟩
  rw [← e3] at k3 k5
  have k4 := le_up (K := K₃) hL c1
  obtain ⟨K₄, e4⟩ : ∃ x, x = up L c K₃ := ⟨_, rfl⟩
  rw [← e4] at k4 k5
  have k5' : K₄ ≤ K' := (le_up hL c1).trans k5
  have big : ∀ x X X', x ≤ c → K ≤ X → up L c X ≤ X' → Big B x p st κ₀ X X' := fun x X X' hx hX hX' => by
    have q : (2 * L) ^ x ≤ (2 * L) ^ b := Nat.pow_le_pow_right (by omega) (hx.trans cb)
    have u : up L x X ≤ X' := (up_mono hL (k0.trans hX) hx le_rfl).trans hX'
    exact ⟨by rw [← hLd]; exact hB1.mono q, hB.deep, by rw [← hLd]; exact hB2.mono q, ⟨by rw [← hLd]; exact q.trans hB3, hB.read.2.trans hX⟩, by rw [← hLd]; exact u⟩
  have l1 : b₁ ≤ c := by omega
  have l2 : b₂ ≤ c := by omega
  have l3 : b₃ ≤ c := by omega
  have l4 : b₄ ≤ c := by omega
  have l5 : b₅ ≤ c := by omega
  have l6 : b₆ ≤ c := by omega
  have l7 : b₇ ≤ c := by omega
  have l8 : b₈ ≤ c := by omega
  have l9 : b₉ ≤ c := by omega
  have l0 : b₀ ≤ c := by omega
  have l' : b' ≤ c := by omega
  have hK₂ : K ≤ K₂ := k1.trans k2
  have hK₃ : K ≤ K₃ := hK₂.trans k3
  have hK₄ : K ≤ K₄ := hK₃.trans k4
  have fr : ∀ X', K₁ ≤ X' → Frame Ψ st.N X' Z Z' W r := fun X' hX => h1 p st κ₀ K K X' A A' Z Z' W r (big _ _ _ l1 le_rfl (e1 ▸ hX)) le_rfl hK hs trivial
  have body : ∀ X', K₂ ≤ X' → Body Ψ st.N X' Z Z' W r := fun X' hX =>
    ⟨fr X' (k2.trans hX), h2 p st κ₀ K₁ X' A A' Z Z' W r (big _ _ _ l2 k1 (e2 ▸ hX)) hs (fr _ le_rfl), h3 p st κ₀ K K₁ X' A A' Z Z' W r (big _ _ _ l3 k1 (e2 ▸ hX)) k1 hK hs (fr _ le_rfl),
      h4 p st κ₀ K K₁ X' A A' Z Z' W r (big _ _ _ l4 k1 (e2 ▸ hX)) k1 hK hs (fr _ le_rfl)⟩
  have te : ∀ X', K₃ ≤ X' → TestGoal Ψ st.N X' Z Z' W r := fun X' hX => h5 p st κ₀ K₂ X' A A' Z Z' W r (big _ _ _ l5 hK₂ (e3 ▸ hX)) hs (body _ le_rfl)
  have ca : ∀ X', K₃ ≤ X' → CaptureGoal Ψ st.N X' Z Z' W r := fun X' hX => h6 p st κ₀ K₂ X' A A' Z Z' W r (big _ _ _ l6 hK₂ (e3 ▸ hX)) hs (body _ le_rfl)
  have se : SearchGoal Ψ st.N K₄ Z Z' W r ∧ NameDues Ψ st.N K₄ Z Z' W r := h7 p st κ₀ K₃ K₄ A A' Z Z' W r (big _ _ _ l7 hK₃ e4.ge) hs ⟨body _ k3, ca _ le_rfl⟩
  have de := h8 p st κ₀ K₄ K' A A' Z Z' W r (big _ _ _ l8 hK₄ k5) hs ⟨body _ (k3.trans k4), te _ k4, se.1⟩
  have dr := h9 p st κ₀ K₄ K' A A' Z Z' W r (big _ _ _ l9 hK₄ k5) hs (body _ (k3.trans k4))
  have ho : Honest Ψ st.N K₄ Z Z' W r := h' p st κ₀ K₁ K₄ A A' Z Z' W r (big _ _ _ l' k1 (e2.ge.trans (k3.trans k4))) hs (fr _ le_rfl)
  have wo := h0 p st κ₀ K₄ K' A A' Z Z' W r (big _ _ _ l0 hK₄ k5) hs ⟨body _ (k3.trans k4), se.2, ho⟩
  have te' := te _ (k4.trans k5')
  have ca' := ca _ (k4.trans k5')
  have B' := body _ ((k3.trans k4).trans k5')
  have F := B'.frame
  exact ⟨⟨F.shows, F.good, F.levels, F.ruled, F.start, ⟨F.few, B'.high.2, B'.low.2⟩⟩,
    fun k D hk => ⟨te' k D hk, de k D hk, fun t h h' => (ca' k D hk t h h').1, dr k D hk⟩, wo.paid, wo.expose, wo.opened⟩

/-! ### All heights -/

/-- The program for at most `h` remaining large steps at the level `i`; `o` is any program, and it is never run on a true history. -/
def tower (Φ : Step) (p : Par) (o : Maker) : ℕ → ℕ → Maker
  | 0, i => Φ.make (p.num i) o o
  | h + 1, i => Φ.make (p.num i) (tower Φ p o h (i + 1)) (tower Φ p o h i)

def tower.spec (Ψ : Sense Φ) (p : Par) {o : Maker} (z : Spec o) : ∀ h i, Spec (tower Φ p o h i)
  | 0, i => Ψ.of (p.num i) z z
  | h + 1, i => Ψ.of (p.num i) (tower.spec Ψ p z h (i + 1)) (tower.spec Ψ p z h i)

/-- The program for the groups of one kind at a place above the interior. -/
def kid (Φ : Step) (p : Par) (o : Maker) : Option (ℕ × ℕ) → Maker
  | none => o
  | some k => tower Φ p o k.1 k.2

def kid.spec (Ψ : Sense Φ) (p : Par) {o : Maker} (z : Spec o) : ∀ x, Spec (kid Φ p o x)
  | none => z
  | some k => tower.spec Ψ p z k.1 k.2

/-- **The program of the outermost group**, from the numbers alone: one step at the place `st` above the interior. -/
def rootMaker (Φ : Step) (p : Par) (o : Maker) (st : Stage) : Maker := Φ.make st.N (kid Φ p o st.high) (kid Φ p o st.low)

def rootSpec (Ψ : Sense Φ) (p : Par) {o : Maker} (z : Spec o) (st : Stage) : Spec (rootMaker Φ p o st) := Ψ.of st.N (kid.spec Ψ p z st.high) (kid.spec Ψ p z st.low)

theorem Kh_pos {L b : ℕ} (hL : 1 ≤ L) : ∀ h, 1 ≤ Kh L b h
  | 0 => Nat.one_le_pow _ _ (by omega)
  | h + 1 => Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Kh_pos hL h))

theorem le_Kh {L b : ℕ} (hL : 1 ≤ L) : ∀ h, (2 * L) ^ b ≤ Kh L b h
  | 0 => le_rfl
  | h + 1 => Nat.le_mul_of_pos_right _ (Nat.pow_pos (Kh_pos hL h))

/-- **The induction hypothesis holds at every height and level**, with `K_h` of (34a) and one price `κ₀` of a lent read for all heights. -/
theorem holds_all (P : Parts B Φ Ψ) : ∃ b b₀ : ℕ, 1 ≤ b₀ ∧ b₀ ≤ b ∧ ∀ (p : Par) (o : Maker) (z : Spec o), 1 ≤ bits p.n → p.Ok ((2 * bits p.n) ^ b) → p.n < p.F ^ B →
    (∀ h i, Holds B p (p.num i) (h, i) ((2 * bits p.n) ^ b₀) (Kh (bits p.n) b h) (tower Φ p o h i) (tower.spec Ψ p z h i)) ∧
    ∀ (st : Stage) (h : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A'), st.Ok p ((2 * bits p.n) ^ b) → Kids B p st ((2 * bits p.n) ^ b₀) (Kh (bits p.n) b h) Z Z' →
      Holds B p st.N st.top ((2 * bits p.n) ^ b₀) (Kh (bits p.n) b (h + 1)) (Φ.make st.N A A') (Ψ.of st.N Z Z') := by
  obtain ⟨b₀, h0, hS⟩ := step P
  refine ⟨b₀ + b₀ * b₀, b₀, h0, by omega, fun p o z hL hp hF => ?_⟩
  set L := bits p.n
  have hb : b₀ ≤ b₀ + b₀ * b₀ := by omega
  have pw : (2 * L) ^ b₀ ≤ (2 * L) ^ (b₀ + b₀ * b₀) := Nat.pow_le_pow_right (by omega) hb
  have one : 2 ≤ (2 * L) ^ b₀ := (show 2 ≤ 2 * L by omega).trans (Nat.le_self_pow (by omega) _)
  have par := hp.mono pw
  have low : ∀ h, (2 * L) ^ b₀ ≤ Kh L (b₀ + b₀ * b₀) h := fun h => pw.trans (le_Kh hL h)
  have top : ∀ (st : Stage) (h : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A'), st.Ok p ((2 * L) ^ (b₀ + b₀ * b₀)) → Kids B p st ((2 * L) ^ b₀) (Kh L (b₀ + b₀ * b₀) h) Z Z' →
      Holds B p st.N st.top ((2 * L) ^ b₀) (Kh L (b₀ + b₀ * b₀) (h + 1)) (Φ.make st.N A A') (Ψ.of st.N Z Z') := fun st h A A' Z Z' hst hk =>
    hS p st _ _ _ A A' Z Z' hL ⟨par, hF, hst.mono pw, ⟨le_rfl, low h⟩, Nat.mul_le_mul pw (Nat.pow_le_pow_right (Kh_pos hL h) hb)⟩ hk
  refine ⟨fun h => ?_, top⟩
  induction h with
  | zero =>
    intro i W hW hn r hr hR
    exact hS p (Stage.inner p 0 i) _ ((2 * L) ^ b₀) _ o o z z hL ⟨par, hF, (inner_ok hp (one.trans pw) hR.1 0).mono pw, ⟨le_rfl, le_rfl⟩, by rw [Kh, ← pow_mul, ← pow_add]⟩
      ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩ W hW hn r hr hR
  | succ h ih =>
    intro i W hW hn r hr hR
    refine top (Stage.inner p (h + 1) i) h _ _ _ _ (inner_ok hp (one.trans pw) hR.1 (h + 1)) ⟨fun k hk => ?_, fun k hk => ?_⟩ W hW hn r hr hR
    · have hk' : (if i < p.d then some (h, i + 1) else none) = some k := hk
      split_ifs at hk'
      cases hk'
      exact ih (i + 1)
    · cases hk
      exact ih i

end RangeLIS.Curve.Ind
