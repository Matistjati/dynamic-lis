import RangeLIS.Short.UnitLife

/-!
# Short proof, units, part 6: names

**Contract:** `ViewClaims.fresh`: a command returns the names of the terms that are new; all other terms were there before and stay.

`Names Q R P P' js`: `P`, `P'` the terms before and after a command (name, term), `js` the reported names, `R` the region of the names, `Q` what a new term has.  Regions of different units are disjoint, so the statement goes from the units to the tree by `Names.both`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

variable {Q : TermView → Prop} {R R₁ R₂ : ℕ → Prop} {P P' P₁ P₁' P₂ P₂' : ℕ → TermView → Prop} {js js₁ js₂ : List ℕ}

structure Names (Q : TermView → Prop) (R : ℕ → Prop) (P P' : ℕ → TermView → Prop) (js : List ℕ) : Prop where
  nodup : js.Nodup
  inside : (∀ j ∈ js, R j) ∧ (∀ j σ, P j σ → R j) ∧ ∀ j σ, P' j σ → R j
  new : ∀ j σ, P' j σ → if j ∈ js then Q σ ∧ ∀ σ₀, ¬ P j σ₀ else ∃ σ₀, P j σ₀ ∧ Stays σ₀ σ

theorem Names.same (h : ∀ j σ, P j σ → R j) : Names Q R P P [] :=
  ⟨List.nodup_nil, ⟨fun _ h => (List.not_mem_nil h).elim, h, h⟩, fun _ σ p => by rw [ite_eq_right List.not_mem_nil]; exact ⟨σ, p, stays_refl σ⟩⟩

theorem Names.wider (h : Names Q R P P' js) (r : ∀ j, R j → R₁ j) : Names Q R₁ P P' js :=
  ⟨h.nodup, ⟨fun j q => r j (h.inside.1 j q), fun j σ q => r j (h.inside.2.1 j σ q), fun j σ q => r j (h.inside.2.2 j σ q)⟩, h.new⟩

/-- Two parts with other names. -/
theorem Names.both (h₁ : Names Q R₁ P₁ P₁' js₁) (h₂ : Names Q R₂ P₂ P₂' js₂) (dis : ∀ j, R₁ j → ¬ R₂ j) (r₁ : ∀ j, R₁ j → R j) (r₂ : ∀ j, R₂ j → R j) :
    Names Q R (fun j σ => P₁ j σ ∨ P₂ j σ) (fun j σ => P₁' j σ ∨ P₂' j σ) (js₂ ++ js₁) := by
  refine ⟨List.nodup_append.2 ⟨h₂.nodup, h₁.nodup, fun a ha c hc e => dis a (e ▸ h₁.inside.1 c hc) (h₂.inside.1 a ha)⟩, ⟨fun j q => ?_, fun j σ q => ?_, fun j σ q => ?_⟩, fun j σ q => ?_⟩
  · rcases List.mem_append.1 q with q | q
    · exact r₂ j (h₂.inside.1 j q)
    · exact r₁ j (h₁.inside.1 j q)
  · rcases q with q | q
    · exact r₁ j (h₁.inside.2.1 j σ q)
    · exact r₂ j (h₂.inside.2.1 j σ q)
  · rcases q with q | q
    · exact r₁ j (h₁.inside.2.2 j σ q)
    · exact r₂ j (h₂.inside.2.2 j σ q)
  · rcases q with q | q
    · have n : j ∉ js₂ := fun m => dis j (h₁.inside.2.2 j σ q) (h₂.inside.1 j m)
      have := h₁.new j σ q
      by_cases m : j ∈ js₁
      · rw [ite_eq_left m] at this
        rw [ite_eq_left (List.mem_append_right _ m)]
        exact ⟨this.1, fun σ₀ w => w.elim (this.2 σ₀) fun w => dis j (h₁.inside.1 j m) (h₂.inside.2.1 j σ₀ w)⟩
      · rw [ite_eq_right m] at this
        rw [ite_eq_right (by rw [List.mem_append]; exact fun w => w.elim n m)]
        exact this.imp fun _ w => ⟨Or.inl w.1, w.2⟩
    · have n : j ∉ js₁ := fun m => dis j (h₁.inside.1 j m) (h₂.inside.2.2 j σ q)
      have := h₂.new j σ q
      by_cases m : j ∈ js₂
      · rw [ite_eq_left m] at this
        rw [ite_eq_left (List.mem_append_left _ m)]
        exact ⟨this.1, fun σ₀ w => w.elim (fun w => dis j (h₁.inside.2.1 j σ₀ w) (h₂.inside.1 j m)) (this.2 σ₀)⟩
      · rw [ite_eq_right m] at this
        rw [ite_eq_right (by rw [List.mem_append]; exact fun w => w.elim m n)]
        exact this.imp fun _ w => ⟨Or.inr w.1, w.2⟩

/-- Everything is new, and what was there has other names. -/
theorem Names.over (h : Names Q R (fun _ _ => False) P' js) (r : ∀ j σ, P j σ → R j ∧ j ∉ js) : Names Q R P P' js := by
  refine ⟨h.nodup, ⟨h.inside.1, fun j σ q => (r j σ q).1, h.inside.2.2⟩, fun j σ q => ?_⟩
  have := h.new j σ q
  by_cases m : j ∈ js
  · rw [ite_eq_left m] at this ⊢; exact ⟨this.1, fun σ₀ w => (r j σ₀ w).2 m⟩
  · rw [ite_eq_right m] at this; obtain ⟨_, w, -⟩ := this; exact w.elim

theorem Names.iff {S S' : ℕ → TermView → Prop} (h : Names Q R P P' js) (e : ∀ j σ, S j σ ↔ P j σ) (e' : ∀ j σ, S' j σ ↔ P' j σ) : Names Q R S S' js := by
  rw [show S = P from funext fun j => funext fun σ => propext (e j σ), show S' = P' from funext fun j => funext fun σ => propext (e' j σ)]; exact h

/-! ### The numbers -/

section
variable {n h i i' : ℕ} {c s c' s' : Bool}

theorem name_parts (hh : h ≤ n) : nameOf n c s h i / 4 % (n + 1) = h ∧ nameOf n c s h i / 2 % 2 = c.toNat ∧ nameOf n c s h i % 2 = s.toNat ∧ nameOf n c s h i / 4 / (n + 1) = i := by
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  have hs : s.toNat ≤ 1 := Bool.toNat_le s
  have e : nameOf n c s h i / 4 = h + i * (n + 1) := by unfold nameOf; omega
  refine ⟨?_, by unfold nameOf; omega, by unfold nameOf; omega, ?_⟩
  · rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem name_inj (hh : h ≤ n) (e : nameOf n c s h i = nameOf n c' s' h i') : i = i' := by
  rw [← (name_parts (c := c) (s := s) (i := i) hh).2.2.2, e, (name_parts hh).2.2.2]

/-- The names of units on the heights `[d, e]`. -/
def Reg (n : ℕ) (d e : ℤ) (j : ℕ) : Prop := d ≤ ((j / 4 % (n + 1) : ℕ) : ℤ) ∧ ((j / 4 % (n + 1) : ℕ) : ℤ) ≤ e ∧ (j / 2 % 2 = 1 → d < ((j / 4 % (n + 1) : ℕ) : ℤ))
/-- The names of one unit. -/
def One (n : ℕ) (c : Bool) (h : ℕ) (j : ℕ) : Prop := j / 4 % (n + 1) = h ∧ j / 2 % 2 = c.toNat

theorem Reg.mono {d e d' e' : ℤ} {j : ℕ} (h1 : d' ≤ d) (h2 : e ≤ e') (h : Reg n d e j) : Reg n d' e' j := ⟨h1.trans h.1, h.2.1.trans h2, fun q => h1.trans_lt (h.2.2 q)⟩
theorem One.reg {d e : ℤ} {j : ℕ} (h1 : d ≤ h) (h2 : (h : ℤ) ≤ e) (h3 : c = true → d < h) (q : One n c h j) : Reg n d e j := by
  unfold Reg; rw [q.1, q.2]; exact ⟨h1, h2, fun w => h3 (by cases c <;> simp_all)⟩
/-- A crossing at `μ`, the units below and above it. -/
theorem reg_apart {d e : ℤ} {j : ℕ} : (One n true h j → ¬ Reg n d (h - 1) j) ∧ (One n true h j → ¬ Reg n h e j) ∧ (Reg n d (h - 1) j → ¬ Reg n h e j) := by
  unfold One Reg
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [a.1] at b; omega
  · rw [a.1, a.2] at b; exact absurd (b.2.2 rfl) (lt_irrefl _)
  · omega
end

/-! ### The terms of units -/

variable {A : Makers}

def UPart.look (U : UPart A) (j : ℕ) (σ : TermView) : Prop := ∃ i, j = U.name i ∧ (U.view.term i).val = some σ
def UTree.look : UTree A → ℕ → TermView → Prop
  | .leaf U => U.look
  | .cross U lo hi => fun j σ => U.look j σ ∨ look lo j σ ∨ look hi j σ

theorem namesT_val (U : UPart A) : ∀ (l acc : List ℕ), (U.namesT l acc).val = (l.map U.name).reverse ++ acc
  | [], acc => rfl
  | j :: l, acc => by
    show (U.namesT l (U.name j :: acc)).val = _
    rw [namesT_val U l]; simp

/-- **One command for one unit**: the new names of its terms `js`, in its own numbers. -/
structure Turn (Q : TermView → Prop) (U U' : UPart A) (js : List ℕ) : Prop where
  nodup : js.Nodup
  key : U'.key = U.key ∧ U'.kind = U.kind ∧ U'.G.sd.n = U.G.sd.n
  same : U'.sus = U.sus → ∀ i σ, (U'.view.term i).val = some σ → if i ∈ js then Q σ ∧ (U.view.term i).val = none else ∃ σ₀, (U.view.term i).val = some σ₀ ∧ Stays σ₀ σ
  other : U'.sus ≠ U.sus → ∀ i σ, (U'.view.term i).val = some σ → i ∈ js ∧ Q σ

/-- The names of a unit. -/
theorem look_one {U : UPart A} (h : U.key ≤ U.G.sd.n) (j : ℕ) : (∀ i, j = U.name i → One U.G.sd.n (decide (U.kind = .cross)) U.key j) ∧ ∀ σ, U.look j σ → One U.G.sd.n (decide (U.kind = .cross)) U.key j := by
  have a : ∀ i, j = U.name i → One U.G.sd.n (decide (U.kind = .cross)) U.key j := fun i e => by
    rw [e]; exact ⟨(name_parts h).1, (name_parts h).2.1⟩
  exact ⟨a, fun σ ⟨i, e, _⟩ => a i e⟩

theorem names_nodup {U : UPart A} (h : U.key ≤ U.G.sd.n) (nd : js.Nodup) : (js.map U.name).reverse.Nodup := List.nodup_reverse.2 (nd.map fun _ _ e => name_inj h e)

theorem Turn.names {U U' : UPart A} (t : Turn Q U U' js) (h : U.key ≤ U.G.sd.n) : Names Q (One U.G.sd.n (decide (U.kind = .cross)) U.key) U.look U'.look (js.map U'.name).reverse := by
  obtain ⟨k1, k2, k3⟩ := t.key
  have h' : U'.key ≤ U'.G.sd.n := by rw [k1, k3]; exact h
  have mem : ∀ i, U'.name i ∈ (js.map U'.name).reverse ↔ i ∈ js := fun i => by
    rw [List.mem_reverse, List.mem_map]
    exact ⟨fun ⟨i', m, e⟩ => name_inj h' e ▸ m, fun m => ⟨i, m, rfl⟩⟩
  have o := fun j => look_one h' j
  rw [k1, k2, k3] at o
  refine ⟨names_nodup h' t.nodup, ⟨fun j m => ?_, fun j => (look_one h j).2, fun j => (o j).2⟩, ?_⟩
  · obtain ⟨i, -, e⟩ := List.mem_map.1 (List.mem_reverse.1 m)
    exact (o j).1 i e.symm
  · rintro j σ ⟨i, rfl, q⟩
    simp only [mem]
    by_cases s : U'.sus = U.sus
    · have nm : ∀ i, U'.name i = U.name i := fun i => by unfold UPart.name; rw [s, k1, k2, k3]
      have := t.same s i σ q
      split_ifs at this ⊢ with m
      · refine ⟨this.1, ?_⟩
        rintro σ₀ ⟨i', e, w⟩
        rw [nm] at e
        rw [name_inj h e, w] at this; cases this.2
      · obtain ⟨σ₀, w, w'⟩ := this
        exact ⟨σ₀, ⟨i, nm i, w⟩, w'⟩
    · obtain ⟨m, w⟩ := t.other s i σ q
      rw [ite_eq_left m]
      refine ⟨w, ?_⟩
      rintro σ₀ ⟨i', e, -⟩
      have a := (name_parts (c := decide (U'.kind = .cross)) (s := U'.sus) (i := i) h').2.2.1
      have b := (name_parts (c := decide (U.kind = .cross)) (s := U.sus) (i := i') h).2.2.1
      unfold UPart.name at e
      rw [e, b] at a
      exact s (by revert a; cases U'.sus <;> cases U.sus <;> simp)

end RangeLIS.Short.Clock
