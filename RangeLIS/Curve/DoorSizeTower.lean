import RangeLIS.Curve.DoorSizeAll

/-!
# The size of the stored numbers, part 23: the groups at every height

**Paper:** `sec:formal`, "The size of the numbers".

* `fix_small`, `num_small`: the parameters of the inner groups are at most `X` too.
* `towers_in`: **the induction**: every group of the interior, at every height, has all its numbers below `X^c₃`, and tells and lends only numbers below `X^c₂`, `X^c₁`.  The exponents do not grow with the height: every bound is a power of the same `X`, which bounds the dates, the size and the parameters of all groups.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (composeMake theTools theStep bigLess)

/-- **The fixed numbers of any group**: its ten parameters, the seed with its random integers, the number of bits, the place. -/
theorem fix_small {W : Truth} {N : Ind.Num} {I : Ind.Place} (s : NumIn ((W.n + 2) ^ 4) N) (hX : W.X ≤ 12 * W.n) (hχ : ∀ i, W.χ i < 2 ^ bits W.n) {X : ℤ} (h1 : ((W.n + 2 : ℕ) : ℤ) ^ 9 ≤ X)
    (a1 : |I.a| ≤ X) (a2 : |I.b| ≤ X) (a3 : |I.d| ≤ X) (a4 : |I.e| ≤ X) (a5 : (I.D₀ : ℤ) ≤ X) : Sized X (fixN ⟨N, W.seed, bits W.n, I⟩) := by
  have t := two_bits W.n
  have l : bits W.n < 2 ^ bits W.n := Nat.lt_two_pow_self
  have h1' : (((W.n + 2) ^ 9 : ℕ) : ℤ) ≤ X := by exact_mod_cast h1
  have u : (W.n + 2) ^ 4 ≤ (W.n + 2) ^ 9 := pow_up (by norm_num)
  have v : 12 * W.n ≤ (W.n + 2) ^ 9 := by
    have : 2 ^ 8 ≤ (W.n + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    calc 12 * W.n ≤ 2 ^ 8 * (W.n + 2) := by omega
      _ ≤ (W.n + 2) ^ 8 * (W.n + 2) := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have c : ∀ x : ℕ, x ≤ (W.n + 2) ^ 9 → |(x : ℤ)| ≤ X := fun x hx => by
    rw [Nat.abs_cast]; exact (by exact_mod_cast hx : (x : ℤ) ≤ (((W.n + 2) ^ 9 : ℕ) : ℤ)).trans h1'
  obtain ⟨S, F, V, G, L, D, hi, lo, save, q⟩ := N
  obtain ⟨⟨s1, s2, s3, s4, s5⟩, s6, s7, s8, s9, s10⟩ := s
  obtain ⟨g, a, b, d, e, D₀⟩ := I
  intro x hx
  unfold fixN Truth.seed seedL at hx
  rcases List.mem_append.1 hx with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    all_goals first | exact a1 | exact a2 | exact a3 | exact a4 | (rw [Nat.abs_cast]; exact a5)
  · rcases List.mem_cons.1 h with rfl | h
    · exact c _ (by omega)
    · rcases List.mem_cons.1 h with rfl | h
      · exact c _ (by omega)
      · obtain ⟨i, rfl⟩ : ∃ i, x = (W.χ i : ℤ) := by simpa using h
        exact c _ (by have := hχ i; omega)

theorem num_small {p : Par} {c i : ℕ} (h : p.Ok c) (hc : 1 ≤ c) (hi : i ≤ p.d) : NumIn ((p.n + 2) ^ 4) (p.num i) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := par_small h hc
  have j : p.J i ≤ p.J 0 := (h.level hc hi).2
  have j1 : p.F * p.J i ≤ p.F * p.J 0 := Nat.mul_le_mul_left _ j
  have j2 : p.F ^ 3 * p.J i ≤ p.F ^ 3 * p.J 0 := Nat.mul_le_mul_left _ j
  have n3 : p.n ^ 3 ≤ (p.n + 2) ^ 4 := (Nat.pow_le_pow_left (by omega) 3).trans (pow_up (by norm_num))
  have n1 : p.n + 2 ≤ (p.n + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  show (p.S ≤ _ ∧ p.F ≤ _ ∧ p.J i ≤ _ ∧ p.J i ≤ _ ∧ p.F ≤ _) ∧ p.F * p.J i ≤ _ ∧ p.J i ≤ _ ∧ p.F ^ 3 * p.J i ≤ _ ∧ p.F * p.J i ≤ _ ∧ p.S ≤ _
  exact ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega⟩

/-- `Wide` for a group with small parameters. -/
theorem num_wide {N : Ind.Num} {D : ℕ} {W : Truth} {I : Ind.Place} {X : ℤ} {B : ℕ} (hN : NumIn ((W.n + 2) ^ 4) N) (hW : W.Ok B) (hχ : ∀ i, W.χ i < 2 ^ bits W.n) (hI : I.Ok W) (h0 : I.D₀ ≤ D)
    (h1 : ((W.n + 2 : ℕ) : ℤ) ^ 9 ≤ X) (h2 : (12 * W.n : ℤ) + D + 2 ≤ X) : Wide W ⟨N, W.seed, bits W.n, I⟩ D X := by
  obtain ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩, -⟩ := hI
  have x := hW.pos.2
  refine ⟨h1, h2, fix_small hN x hχ h1 ?_ ?_ ?_ ?_ (by omega)⟩ <;> (rw [abs_le]; omega)

/-- **One group from its kids**, with the slack `(2L)^b₀`. -/
theorem one_inner {B b₀ c₁ c₂ c₃ κ₀ K : ℕ} {P : InnerIn} (hA : AllAt B P b₀ c₁ c₂ c₃) {p : Par} {st : Stage} (hN : NumIn ((p.n + 2) ^ 4) st.N) (par : p.Ok ((2 * bits p.n) ^ b₀)) (hF : p.n < p.F ^ B)
    (hst : st.Ok p ((2 * bits p.n) ^ b₀)) (hκ : (2 * bits p.n) ^ b₀ = κ₀) (hK : κ₀ ≤ K) {W : Truth} {X M : ℤ} (hW : W.Ok B) (hn : W.n = p.n) (hχ : ∀ i, W.χ i < 2 ^ bits W.n) (x1 : ((W.n + 2 : ℕ) : ℤ) ^ 9 ≤ X) (hM : X ^ c₃ ≤ M)
    {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {QA : A.State → Prop} {QA' : A'.State → Prop} (kids : Kids B p st κ₀ K Z Z')
    (ins : ∀ D : ℕ, (12 * W.n : ℤ) + D + 2 ≤ X → (∀ k, st.high = some k → Inside P (X ^ c₂) Z W p k κ₀ D QA ∧ Blocks P (X ^ c₁) Z W p k κ₀ D) ∧ ∀ k, st.low = some k → Inside P (X ^ c₂) Z' W p k κ₀ D QA' ∧ Blocks P (X ^ c₁) Z' W p k κ₀ D)
    (r : Script (composeMake (theTools B) B st.N A A')) (hr : r.Right ((Comp.sense (theTools B) B).of st.N Z Z') W p.S κ₀) (hR : r.I.Rank W p st.top r.now) (x2 : (12 * W.n : ℤ) + r.now + 2 ≤ X) :
    (∀ t, r.I.D₀ ≤ t → t ≤ r.now → ∃ m ≤ X ^ c₁, P.block m ((composeMake (theTools B) B st.N A A').block ((composeMake (theTools B) B st.N A A').capture (r.play W.seed r.cs.length) t).val)) ∧
      (SaidIn P (X ^ c₂) r → ToldIn (X ^ c₂) r → GroupAll P QA QA' M (r.play W.seed r.cs.length)) := by
  have big : Big B b₀ p st κ₀ K ((2 * bits p.n) ^ b₀ * K ^ b₀) := ⟨par, hF, hst, ⟨hκ.le, hK⟩, le_rfl⟩
  obtain ⟨g1, g2⟩ := hA p _ _ K K _ A A' Z Z' QA QA' W r X big le_rfl kids ⟨⟨hW, hn⟩, hr, hR⟩ (num_wide (hn ▸ hN) hW hχ hr.place hr.span.1 x1 x2)
  exact ⟨g1, fun said told => g2 (ins _ x2).1 (ins _ x2).2 said told _ _ (Comp.upto_all hr) M hM⟩

set_option maxHeartbeats 1000000 in
/-- **The induction for the sizes.** -/
theorem towers_in {B : ℕ} {P : InnerIn} (H : PartsIn B P) (pt : Ind.Parts B (theStep B) (Comp.sense (theTools B) B)) :
    ∃ b₀ b c₁ c₂ c₃ : ℕ, AllAt B P b₀ c₁ c₂ c₃ ∧ 1 ≤ b₀ ∧ b₀ ≤ b ∧ ∀ (p : Par) (o : Maker) (z : Spec o) (Qo : o.State → Prop), 1 ≤ bits p.n → p.Ok ((2 * bits p.n) ^ b) → p.n < p.F ^ B →
      ∀ (W : Truth) (X M : ℤ), W.Ok B → W.n = p.n → (∀ i, W.χ i < 2 ^ bits W.n) → ((W.n + 2 : ℕ) : ℤ) ^ 9 ≤ X → X ^ c₃ ≤ M → ∀ h i,
        Ind.Holds B p (p.num i) (h, i) ((2 * bits p.n) ^ b₀) (Kh (bits p.n) b h) (tower (theStep B) p o h i) (tower.spec (Comp.sense (theTools B) B) p z h i) ∧
        ∀ D : ℕ, (12 * W.n : ℤ) + D + 2 ≤ X →
          Inside P (X ^ c₂) (tower.spec (Comp.sense (theTools B) B) p z h i) W p (h, i) ((2 * bits p.n) ^ b₀) D (TowerIn P Qo M h i) ∧
          Blocks P (X ^ c₁) (tower.spec (Comp.sense (theTools B) B) p z h i) W p (h, i) ((2 * bits p.n) ^ b₀) D := by
  obtain ⟨a₀, c₁, c₂, c₃, hA⟩ := group_all H
  obtain ⟨s₀, s1, hS⟩ := Ind.step pt
  obtain ⟨b₀, q₀⟩ : ∃ b₀, b₀ = a₀ + s₀ := ⟨_, rfl⟩
  have hA' : AllAt B P b₀ c₁ c₂ c₃ := fun p st κ₀ K K₁ K' A A' Z Z' QA QA' W r X big => hA p st κ₀ K K₁ K' A A' Z Z' QA QA' W r X (bigLess big (by omega))
  refine ⟨b₀, b₀ + b₀ * b₀, c₁, c₂, c₃, hA', by omega, by omega, fun p o z Qo hL hp hF W X M hW hn hχ x1 hM => ?_⟩
  set L := bits p.n
  have pw : (2 * L) ^ b₀ ≤ (2 * L) ^ (b₀ + b₀ * b₀) := Nat.pow_le_pow_right (by omega) (by omega)
  have one : 2 ≤ (2 * L) ^ b₀ := (show 2 ≤ 2 * L by omega).trans (Nat.le_self_pow (by omega) _)
  have par := hp.mono pw
  have num : ∀ h i, i ≤ p.d → NumIn ((p.n + 2) ^ 4) (Stage.inner p h i).N := fun h i hi => by cases h <;> exact num_small par (by omega) hi
  have ok : ∀ h i, i ≤ p.d → (Stage.inner p h i).Ok p ((2 * L) ^ b₀) := fun h i hi => (inner_ok hp (one.trans pw) hi h).mono pw
  intro h
  induction h with
  | zero =>
    intro i
    have kids : Kids B p (Stage.inner p 0 i) ((2 * L) ^ b₀) ((2 * L) ^ b₀) z z := ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    have G := fun hi => one_inner (QA := Qo) (QA' := Qo) hA' (num 0 i hi) par hF (ok 0 i hi) rfl le_rfl hW hn hχ x1 hM kids fun D _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    refine ⟨fun W hW hn r hr hR => ?_, fun D hD => ⟨fun r hr hR h' said told => ?_, fun r hr hR h' => ?_⟩⟩
    · exact hS p (Stage.inner p 0 i) _ ((2 * L) ^ b₀) _ o o z z hL (bigLess ⟨par, hF, (inner_ok hp (one.trans pw) hR.1 0).mono pw, ⟨le_rfl, le_rfl⟩, by rw [Kh, ← pow_mul, ← pow_add]⟩ (by omega)) ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩ W hW hn r hr hR
    · exact (G hR.1 r hr hR (by omega)).2 said told
    · exact (G hR.1 r hr hR (by omega)).1
  | succ h ih =>
    intro i
    have low : (2 * L) ^ b₀ ≤ Kh L (b₀ + b₀ * b₀) h := pw.trans (le_Kh hL h)
    have hk : ∀ k, (Stage.inner p (h + 1) i).high = some k → k = (h, i + 1) := fun k hk => by
      have hk' : (if i < p.d then some (h, i + 1) else none) = some k := hk
      split_ifs at hk'
      exact (Option.some.inj hk').symm
    have hl : ∀ k, (Stage.inner p (h + 1) i).low = some k → k = (h, i) := fun k hk => (Option.some.inj hk).symm
    have kids : Kids B p (Stage.inner p (h + 1) i) ((2 * L) ^ b₀) (Kh L (b₀ + b₀ * b₀) h) (tower.spec (Comp.sense (theTools B) B) p z h (i + 1)) (tower.spec (Comp.sense (theTools B) B) p z h i) :=
      ⟨fun k e => by rw [hk k e]; exact (ih (i + 1)).1, fun k e => by rw [hl k e]; exact (ih i).1⟩
    have G := fun hi => one_inner (QA := TowerIn P Qo M h (i + 1)) (QA' := TowerIn P Qo M h i) hA' (num (h + 1) i hi) par hF (ok (h + 1) i hi) rfl low hW hn hχ x1 hM kids fun D hD => ⟨fun k e => by rw [hk k e]; exact (ih (i + 1)).2 D hD, fun k e => by rw [hl k e]; exact (ih i).2 D hD⟩
    refine ⟨fun W hW hn r hr hR => ?_, fun D hD => ⟨fun r hr hR h' said told => ?_, fun r hr hR h' => ?_⟩⟩
    · exact hS p (Stage.inner p (h + 1) i) _ (Kh L (b₀ + b₀ * b₀) h) _ _ _ _ _ hL
        (bigLess ⟨par, hF, (inner_ok hp (one.trans pw) hR.1 (h + 1)).mono pw, ⟨le_rfl, low⟩, Nat.mul_le_mul pw (Nat.pow_le_pow_right (Kh_pos hL h) (by omega))⟩ (by omega)) kids W hW hn r hr hR
    · exact (G hR.1 r hr hR (by omega)).2 said told
    · exact (G hR.1 r hr hR (by omega)).1

end RangeLIS.Curve.Size
