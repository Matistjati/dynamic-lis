import RangeLIS.Short.ContactsHit

/-!
# Short proof, §12.2: **lost layers** (eq:lost)

**Paper:** `sec:contacts`, "Lost layers".

The pairs are solved in rounds.  `r j` is the round of the pair `j`; the pairs `ι` are listed in their order.  The neighbours of `j` are the nearest pairs of earlier rounds below and above it (`LowNbr`, `UpNbr`).  This contains one halving, two halvings one after the other, and the rounds of lem:group-intervals, where both ends of an interval are solved in the same round.

* `ancestors_near`: every neighbour of a neighbour … of `j` is one of the two pairs that are nearest to `j` among the pairs before some round.  So there are at most `2 r(j)` of them (`ancestors_card`).
* `lem_lost`: at most `6 r(j) m` layers are not used for `j`, and at most `(6 r(j) + 1) m` report nothing, if each pair of the term is missed by at most `m` layers (`m = ηQ`).

**Difference.**  The text counts `3ψ` pairs, `ψ` the length of the longest sequence of neighbours, "for all neighbours of `(i,z)` and their neighbours belong to one path of the halving".  With both ends of an interval solved in one round this is not so (they are no neighbours of each other, and the middle of the interval has both as neighbours); two pairs in each round are the right count.  The factor 2 goes into `κ`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.BelowHalf.Meet (Mat)

section Rounds
variable {ι : Type} [LinearOrder ι]

/-- `a` is the lower solved neighbour of `j`: the last pair below `j` of an earlier round. -/
def LowNbr (r : ι → ℕ) (j a : ι) : Prop := a < j ∧ r a < r j ∧ ∀ b, b < j → r b < r j → b ≤ a
/-- `a` is the upper solved neighbour of `j`. -/
def UpNbr (r : ι → ℕ) (j a : ι) : Prop := j < a ∧ r a < r j ∧ ∀ b, j < b → r b < r j → a ≤ b
def Nbr (r : ι → ℕ) (j a : ι) : Prop := LowNbr r j a ∨ UpNbr r j a

/-- `a` is nearest to `j`, below or above, among the pairs of the rounds before `t`. -/
def Near (r : ι → ℕ) (j : ι) (t : ℕ) (a : ι) : Prop :=
  (a < j ∧ r a < t ∧ ∀ b, b < j → r b < t → b ≤ a) ∨ (j < a ∧ r a < t ∧ ∀ b, j < b → r b < t → a ≤ b)

/-- The neighbours of `j`, their neighbours, and so on. -/
theorem ancestors_near {r : ι → ℕ} {j a : ι} (h : Relation.TransGen (Nbr r) j a) : ∃ t, 1 ≤ t ∧ t ≤ r j ∧ Near r j t a := by
  induction h with
  | single h => exact ⟨r j, by rcases h with h | h <;> have := h.2.1 <;> omega, le_rfl, h⟩
  | @tail a c _ h ih =>
    obtain ⟨t, -, t2, n⟩ := ih
    have ra : r a < t := by rcases n with n | n <;> exact n.2.1
    have rc : r c < r a := by rcases h with h | h <;> exact h.2.1
    have ne : c ≠ j := by rintro rfl; omega
    refine ⟨r a, by omega, by omega, ?_⟩
    rcases n with n | n <;> rcases h with h | h
    · refine Or.inl ⟨h.1.trans n.1, rc, fun b b1 b2 => h.2.2 b (lt_of_le_of_ne (n.2.2 b b1 (by omega)) (by rintro rfl; omega)) b2⟩
    · refine Or.inr ⟨?_, rc, fun b b1 b2 => h.2.2 b (n.1.trans b1) b2⟩
      by_contra k
      exact absurd (n.2.2 c (lt_of_le_of_ne (not_lt.1 k) ne) (by omega)) (not_le.2 h.1)
    · refine Or.inl ⟨?_, rc, fun b b1 b2 => h.2.2 b (b1.trans n.1) b2⟩
      by_contra k
      exact absurd (n.2.2 c (lt_of_le_of_ne (not_lt.1 k) ne.symm) (by omega)) (not_le.2 h.1)
    · refine Or.inr ⟨n.1.trans h.1, rc, fun b b1 b2 => h.2.2 b (lt_of_le_of_ne (n.2.2 b b1 (by omega)) (by rintro rfl; omega)) b2⟩

open Classical in
/-- At most two of them for each round. -/
theorem ancestors_card [Fintype ι] (r : ι → ℕ) (j : ι) : (Finset.univ.filter fun a => Relation.TransGen (Nbr r) j a).card ≤ 2 * r j := by
  have sub : (Finset.univ.filter fun a => Relation.TransGen (Nbr r) j a) ⊆ (Finset.Icc 1 (r j)).biUnion fun t => Finset.univ.filter fun a => Near r j t a := fun a ha => by
    obtain ⟨t, h1, h2, h3⟩ := ancestors_near (Finset.mem_filter.1 ha).2
    exact Finset.mem_biUnion.2 ⟨t, Finset.mem_Icc.2 ⟨h1, h2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩⟩
  refine (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul _ _ 2 fun t _ => ?_).trans (by simp [mul_comm]))
  have : (Finset.univ.filter fun a => Near r j t a) ⊆ (Finset.univ.filter fun a => a < j ∧ r a < t ∧ ∀ b, b < j → r b < t → b ≤ a) ∪ Finset.univ.filter fun a => j < a ∧ r a < t ∧ ∀ b, j < b → r b < t → a ≤ b := fun a ha => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ha ⊢
    exact ha
  refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
  have c1 : (Finset.univ.filter fun a => a < j ∧ r a < t ∧ ∀ b, b < j → r b < t → b ≤ a).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact le_antisymm (hb.2.2 a ha.1 ha.2.1) (ha.2.2 b hb.1 hb.2.1)
  have c2 : (Finset.univ.filter fun a => j < a ∧ r a < t ∧ ∀ b, j < b → r b < t → a ≤ b).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact le_antisymm (ha.2.2 b hb.1 hb.2.1) (hb.2.2 a ha.1 ha.2.1)
  omega

end Rounds

/-! ### Who reports -/

/-- The solved pairs of a group in their order: end `z j`, site `x j`, round `r j`. -/
structure Rounds (ι : Type) where
  r : ι → ℕ
  z : ι → ℤ
  x : ι → ℤ

variable {ι Γ : Type} [LinearOrder ι]

/-- The contact at the neighbour `a` exists: "For `z_- ≥ c₀` the contact `p_-` is one that `(i_-,z_-)` has reported; for `z_- < c₀` we find it at the column `c₀`. For `p_+` it is the same."  `rep a γ`: the pair `a` has reported a contact in the layer `γ`; `hit x z γ`: the layer `γ` hits `(x,z)`. -/
def LowFound (t : Term) (R : Rounds ι) (hit : ℤ → ℤ → Γ → Prop) (rep : ι → Γ → Prop) (a : ι) (γ : Γ) : Prop :=
  t.Site (R.x a) → if t.C₀ ≤ R.z a then rep a γ else hit (R.x a) t.C₀ γ
def UpFound (t : Term) (R : Rounds ι) (hit : ℤ → ℤ → Γ → Prop) (rep : ι → Γ → Prop) (a : ι) (γ : Γ) : Prop :=
  t.Site (R.x a) → if R.z a ≤ t.C₁ then rep a γ else hit (R.x a) t.C₁ γ

/-- "If a contact that we need does not exist, we do not use the layer." -/
def Used (t : Term) (R : Rounds ι) (hit : ℤ → ℤ → Γ → Prop) (rep : ι → Γ → Prop) (j : ι) (γ : Γ) : Prop :=
  (∀ a, LowNbr R.r j a → LowFound t R hit rep a γ) ∧ ∀ a, UpNbr R.r j a → UpFound t R hit rep a γ

/-- "A solved pair reports …, if `(x,z)` is in a high term, for each layer the first contact of `(x,z)` or that there is none. A layer that is not used for a pair, or does not hit it, reports nothing." -/
def Reports (t : Term) (R : Rounds ι) (hit : ℤ → ℤ → Γ → Prop) (rep : ι → Γ → Prop) : Prop :=
  ∀ j, t.Site (R.x j) → t.End (R.z j) → ∀ γ, rep j γ ↔ Used t R hit rep j γ ∧ hit (R.x j) (R.z j) γ

/-- The layer `γ` misses one of the three pairs of `a`: "the pair itself and the pairs of its site with `c₀` and `c₁`". -/
def Bad (t : Term) (R : Rounds ι) (hit : ℤ → ℤ → Γ → Prop) (a : ι) (γ : Γ) : Prop :=
  t.Site (R.x a) ∧ ((t.End (R.z a) ∧ ¬hit (R.x a) (R.z a) γ) ∨ ¬hit (R.x a) t.C₀ γ ∨ ¬hit (R.x a) t.C₁ γ)

/-- "Each layer that is not used for `(i,z)` does not hit one of …" -/
theorem unused_bad {t : Term} {R : Rounds ι} {hit : ℤ → ℤ → Γ → Prop} {rep : ι → Γ → Prop} (mono : Monotone R.z) (H : Reports t R hit rep) (γ : Γ) :
    ∀ (n : ℕ) (j : ι), R.r j ≤ n → t.End (R.z j) → ¬Used t R hit rep j γ → ∃ a, Relation.TransGen (Nbr R.r) j a ∧ Bad t R hit a γ := by
  intro n
  induction n with
  | zero =>
    intro j hj _ h
    exact absurd ⟨fun a ha => by have := ha.2.1; omega, fun a ha => by have := ha.2.1; omega⟩ h
  | succ n ih =>
    intro j hj hz h
    -- a neighbour in the term that reported nothing
    have step : ∀ a, Nbr R.r j a → t.Site (R.x a) → t.End (R.z a) → ¬rep a γ → ∃ a, Relation.TransGen (Nbr R.r) j a ∧ Bad t R hit a γ := fun a na sa ea hr => by
      by_cases u : Used t R hit rep a γ
      · exact ⟨a, .single na, sa, Or.inl ⟨ea, fun c => hr ((H a sa ea γ).2 ⟨u, c⟩)⟩⟩
      · obtain ⟨b, hb, hb'⟩ := ih a (by rcases na with na | na <;> have := na.2.1 <;> omega) ea u
        exact ⟨b, .head na hb, hb'⟩
    unfold Used at h
    rw [not_and_or] at h
    rcases h with h | h <;> push Not at h <;> obtain ⟨a, na, h⟩ := h
    · unfold LowFound at h
      push Not at h
      obtain ⟨sa, h⟩ := h
      split_ifs at h with c
      · exact step a (Or.inl na) sa ⟨c, (mono na.1.le).trans hz.2⟩ h
      · exact ⟨a, .single (Or.inl na), sa, Or.inr (Or.inl h)⟩
    · unfold UpFound at h
      push Not at h
      obtain ⟨sa, h⟩ := h
      split_ifs at h with c
      · exact step a (Or.inr na) sa ⟨hz.1.trans (mono na.1.le), c⟩ h
      · exact ⟨a, .single (Or.inr na), sa, Or.inr (Or.inr h)⟩

open Classical in
/-- **eq:lost, the count.**  Every pair of the term is hit by all but `m = ηQ` layers (def:dense).  Then for a pair with an end in the term that is solved in round `r(j)`, all but `6 r(j) m` layers are used, and all but `(6 r(j) + 1) m` report if the pair is in the term. -/
theorem lem_lost [Fintype ι] [Fintype Γ] {t : Term} {R : Rounds ι} {hit : ℤ → ℤ → Γ → Prop} {rep : ι → Γ → Prop} (ht : t.C₀ ≤ t.C₁) (mono : Monotone R.z) (H : Reports t R hit rep) {m : ℕ}
    (dense : ∀ x z, t.Site x → t.End z → (Finset.univ.filter fun γ => ¬hit x z γ).card ≤ m) (j : ι) (hz : t.End (R.z j)) :
    (Finset.univ.filter fun γ => ¬Used t R hit rep j γ).card ≤ 6 * R.r j * m ∧
      (t.Site (R.x j) → (Finset.univ.filter fun γ => ¬rep j γ).card ≤ (6 * R.r j + 1) * m) := by
  have one : (Finset.univ.filter fun γ => ¬Used t R hit rep j γ).card ≤ 6 * R.r j * m := by
    have sub : (Finset.univ.filter fun γ => ¬Used t R hit rep j γ) ⊆ (Finset.univ.filter fun a => Relation.TransGen (Nbr R.r) j a).biUnion fun a => Finset.univ.filter fun γ => Bad t R hit a γ := fun γ hγ => by
      obtain ⟨a, h1, h2⟩ := unused_bad mono H γ _ j le_rfl hz (Finset.mem_filter.1 hγ).2
      exact Finset.mem_biUnion.2 ⟨a, by simpa using h1, by simpa using h2⟩
    refine (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul _ _ (3 * m) fun a _ => ?_).trans ?_)
    · by_cases sa : t.Site (R.x a)
      · have d0 := dense _ t.C₀ sa ⟨le_rfl, ht⟩
        have d1 := dense _ t.C₁ sa ⟨ht, le_rfl⟩
        have d2 : (Finset.univ.filter fun γ => t.End (R.z a) ∧ ¬hit (R.x a) (R.z a) γ).card ≤ m := by
          by_cases ea : t.End (R.z a)
          · exact (Finset.card_le_card fun γ h => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h.2).trans (dense _ _ sa ea)
          · simp [ea]
        have : (Finset.univ.filter fun γ => Bad t R hit a γ) ⊆ (Finset.univ.filter fun γ => t.End (R.z a) ∧ ¬hit (R.x a) (R.z a) γ) ∪ ((Finset.univ.filter fun γ => ¬hit (R.x a) t.C₀ γ) ∪ Finset.univ.filter fun γ => ¬hit (R.x a) t.C₁ γ) := fun γ h => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h ⊢
          exact h.2
        have c := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
        have c' := Finset.card_union_le (Finset.univ.filter fun γ => ¬hit (R.x a) t.C₀ γ) (Finset.univ.filter fun γ => ¬hit (R.x a) t.C₁ γ)
        omega
      · simp [Bad, sa]
    · calc _ ≤ 2 * R.r j * (3 * m) := Nat.mul_le_mul_right _ (ancestors_card R.r j)
        _ = _ := by ring
  refine ⟨one, fun sx => ?_⟩
  have : (Finset.univ.filter fun γ => ¬rep j γ) ⊆ (Finset.univ.filter fun γ => ¬Used t R hit rep j γ) ∪ Finset.univ.filter fun γ => ¬hit (R.x j) (R.z j) γ := fun γ h => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h ⊢
    rw [H j sx hz γ] at h
    tauto
  have c := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have := dense _ _ sx hz
  calc _ ≤ 6 * R.r j * m + m := by omega
    _ = _ := by ring

/-- **eq:lost, the number**: "at most `3κ L⁻² Q ≤ Q/8` layers are lost for any pair".  `m = ηQ`, `η = L⁻³`; at most `κL` rounds, and `L` so large that `8 (6κ + 1) ≤ L²`. -/
theorem lost_eighth {L κ Q m r : ℕ} (hL : 1 ≤ L) (hm : m * L ^ 3 ≤ Q) (hr : r ≤ κ * L) (big : 8 * (6 * κ + 1) ≤ L ^ 2) : 8 * ((6 * r + 1) * m) ≤ Q := by
  refine le_trans ?_ hm
  have h1 : 6 * r + 1 ≤ (6 * κ + 1) * L := by nlinarith
  calc 8 * ((6 * r + 1) * m) ≤ 8 * ((6 * κ + 1) * L * m) := by gcongr
    _ = 8 * (6 * κ + 1) * (L * m) := by ring
    _ ≤ L ^ 2 * (L * m) := Nat.mul_le_mul_right _ big
    _ = _ := by ring

end RangeLIS.Short.Pass
