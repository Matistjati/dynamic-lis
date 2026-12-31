module

public import RangeLIS.SqrtAlgDefs

/-!
# The √N structure, counted: search trees and the replay

A part of a larger file of the development: only what the theorems and tests of this project use, `Sim`, `steps_eq_of`,
`rankS_eq`, `succS_eq`, `insertS_eq`, `splitMinS_eq`, `splitMaxS_eq`, `glueS_spec`, `eraseS_spec`, `eraseC_pos`,
`insertC_pos`, `eraseS_sim` and 3 more.
-/

@[expose] public section

namespace RangeLIS.SqrtAlg

open Steps DynLIS

variable {α : Type}

/-- `m` returns the value of `p`, in at most `c` times the steps. -/
def Sim (c : ℕ) (m : Steps α) (p : α × ℕ) : Prop := m.val = p.1 ∧ m.cost ≤ c * p.2

theorem steps_eq_of {m m' : Steps α} (h : m.val = m'.val) (h' : m.cost = m'.cost) : m = m' := by
  cases m; cases m'; simp_all

/-! ### Search trees -/

theorem rankS_eq (u : ℤ) : ∀ t : Ordnode ℤ, rankS u t = ofPair (rankC u t)
  | .nil => rfl
  | .node s l y r => by
    apply steps_eq_of <;>
      simp only [rankS, rankC, rankS_eq u l, rankS_eq u r, val_bind, cost_bind, val_ite, cost_ite, val_pure,
        cost_pure, val_ofPair, cost_ofPair, cost_tick] <;> split_ifs <;> simp only <;> omega

theorem succS_eq (z : ℤ) : ∀ (t : Ordnode ℤ) (best : WithTop ℤ), succS z t best = ofPair (succC z t best)
  | .nil, _ => rfl
  | .node s l y r, best => by
    apply steps_eq_of <;>
      simp only [succS, succC, succS_eq z l, succS_eq z r, val_bind, cost_bind, val_ite, cost_ite,
        val_ofPair, cost_ofPair, cost_tick] <;> split_ifs <;> simp only <;> omega

theorem insertS_eq (x : ℤ) : ∀ t : Ordnode ℤ, insertS x t = ofPair (insertC x t)
  | .nil => rfl
  | .node s l y r => by
    rcases lt_trichotomy x y with h | h | h
    · have e : cmpLE x y = .lt := by simp [cmpLE, h.le, not_le.2 h]
      apply steps_eq_of <;> simp [insertS, insertC, e, h, insertS_eq x l, Nat.add_comm]
    · subst h
      have e : cmpLE x x = .eq := by simp [cmpLE]
      apply steps_eq_of <;> simp [insertS, insertC, e]
    · have e : cmpLE x y = .gt := by simp [cmpLE, not_le.2 h]
      apply steps_eq_of <;> simp [insertS, insertC, e, h, not_lt.2 h.le, insertS_eq x r, Nat.add_comm]

theorem splitMinS_eq : ∀ (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ),
    splitMinS l x r = ofPair (splitMinC l x r)
  | .nil, _, _ => rfl
  | .node s ll lx lr, x, r => by
    apply steps_eq_of <;> simp [splitMinS, splitMinC, splitMinS_eq ll lx lr, Nat.add_comm]

theorem splitMaxS_eq : ∀ (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ),
    splitMaxS l x r = ofPair (splitMaxC l x r)
  | _, _, .nil => rfl
  | l, x, .node s rl rx rr => by
    apply steps_eq_of <;> simp [splitMaxS, splitMaxC, splitMaxS_eq rl rx rr, Nat.add_comm]

theorem glueS_spec : ∀ l r : Ordnode ℤ, (glueS l r).val = (glueC l r).1 ∧ (glueS l r).cost = (glueC l r).2 + 1
  | .nil, r => by cases r <;> exact ⟨rfl, rfl⟩
  | .node _ _ _ _, .nil => ⟨rfl, rfl⟩
  | .node sl ll lx lr, .node sr rl rx rr => by
    by_cases h : sr < sl <;> simp [glueS, glueC, h, splitMaxS_eq, splitMinS_eq, Nat.add_comm]

theorem eraseS_spec (x : ℤ) : ∀ t : Ordnode ℤ,
    (eraseS x t).val = (eraseC x t).1 ∧ (eraseS x t).cost ≤ (eraseC x t).2 + 1
  | .nil => ⟨rfl, by simp [eraseS, eraseC]⟩
  | .node s l y r => by
    obtain ⟨l1, l2⟩ := eraseS_spec x l
    obtain ⟨r1, r2⟩ := eraseS_spec x r
    rcases lt_trichotomy x y with h | h | h
    · have e : cmpLE x y = .lt := by simp [cmpLE, h.le, not_le.2 h]
      simp only [eraseS, eraseC, e, h, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, l1]
      exact ⟨trivial, by omega⟩
    · subst h
      have e : cmpLE x x = .eq := by simp [cmpLE]
      obtain ⟨g1, g2⟩ := glueS_spec l r
      simp only [eraseS, eraseC, e, lt_irrefl, ↓reduceIte, val_bind, cost_bind, cost_tick, g1, g2]
      exact ⟨trivial, by omega⟩
    · have e : cmpLE x y = .gt := by simp [cmpLE, not_le.2 h]
      simp only [eraseS, eraseC, e, h, not_lt.2 h.le, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure,
        cost_pure, r1]
      exact ⟨trivial, by omega⟩

theorem eraseC_pos (x : ℤ) (t : Ordnode ℤ) : 1 ≤ (eraseC x t).2 := by
  cases t with
  | nil => exact le_rfl
  | node s l y r => unfold eraseC; cases cmpLE x y <;> exact Nat.le_add_left _ _

theorem insertC_pos (x : ℤ) (t : Ordnode ℤ) : 1 ≤ (insertC x t).2 := by
  cases t with
  | nil => exact le_rfl
  | node s l y r => unfold insertC; cases cmpLE x y <;> simp

theorem eraseS_sim (x : ℤ) (t : Ordnode ℤ) : Sim 2 (eraseS x t) (eraseC x t) := by
  obtain ⟨h1, h2⟩ := eraseS_spec x t
  have := eraseC_pos x t
  exact ⟨h1, by omega⟩

theorem memS_cost (x : ℤ) : ∀ t : Ordnode ℤ, (memS x t).cost ≤ hgt t + 1
  | .nil => by simp [memS]
  | .node s l y r => by
    have h1 := memS_cost x l
    have h2 := memS_cost x r
    simp only [memS, cost_bind, cost_ite, cost_tick, cost_pure, hgt]
    split_ifs <;> omega

theorem memS_val (x : ℤ) : ∀ {t : Ordnode ℤ} {o₁ : WithBot ℤ} {o₂ : WithTop ℤ}, Ordnode.Bounded t o₁ o₂ →
    ((memS x t).val = true ↔ x ∈ tset t)
  | .nil, _, _, _ => by simp [memS, tset_nil]
  | .node s l y r, o₁, o₂, h => by
    obtain ⟨hl, hr⟩ := h
    have il := memS_val x hl
    have ir := memS_val x hr
    have bl : ∀ z ∈ tset l, z < y := (all_iff_tset (P := fun z => z < y)).1 (Ordnode.Bounded.mem_lt hl)
    have br : ∀ z ∈ tset r, y < z := (all_iff_tset (P := fun z => y < z)).1 (Ordnode.Bounded.mem_gt hr)
    have hm : x ∈ tset (.node s l y r) ↔ x = y ∨ x ∈ tset l ∨ x ∈ tset r := by
      rw [tset_node, Finset.mem_union, Finset.mem_insert]; tauto
    rw [hm]
    simp only [memS, val_bind, val_ite, val_pure]
    split_ifs with h1 h2
    · rw [il]
      constructor
      · exact fun h => Or.inr (Or.inl h)
      · rintro (h | h | h)
        · omega
        · exact h
        · have := br x h; omega
    · rw [ir]
      constructor
      · exact fun h => Or.inr (Or.inr h)
      · rintro (h | h | h)
        · omega
        · have := bl x h; omega
        · exact h
    · have : x = y := by omega
      simp [this]

/-! ### The replay -/

theorem replayS_spec : ∀ (l : List ℤ) (p : TRep) (ev : List ℤ),
    (replayS l p.t ev).val.1 = (l.foldl rstep p).t ∧
      p.succs + p.work ≤ (l.foldl rstep p).succs + (l.foldl rstep p).work ∧
      (replayS l p.t ev).cost + 3 * (p.succs + p.work) ≤
        3 * ((l.foldl rstep p).succs + (l.foldl rstep p).work) + 1
  | [], p, ev => ⟨rfl, le_rfl, by simp [replayS, Nat.add_comm]⟩
  | z :: l, p, ev => by
    rw [List.foldl_cons]
    cases hq : (succC z p.t ⊤).1 with
    | top =>
      have e : rstep p z = ⟨(insertC z p.t).1, p.ev ++ [(true, z)], p.succs + 1,
          p.work + (succC z p.t ⊤).2 + (insertC z p.t).2⟩ := by simp only [rstep, hq]
      obtain ⟨h1, h2, h3⟩ := replayS_spec l (rstep p z) (z :: ev)
      have e1 : replayS (z :: l) p.t ev = (do
          tick; let q ← succS z p.t ⊤; let t' ← insertS z p.t; replayS l t' (z :: ev)) := by
        apply steps_eq_of <;> simp [replayS, succS_eq, hq]
      rw [e1]
      simp only [val_bind, cost_bind, cost_tick, succS_eq, insertS_eq, val_ofPair, cost_ofPair]
      rw [e] at h1 h2 h3 ⊢
      simp only at h1 h2 h3 ⊢
      exact ⟨h1, by omega, by omega⟩
    | coe s =>
      have e : rstep p z = ⟨(insertC z (eraseC s p.t).1).1, p.ev ++ [(false, s), (true, z)],
          p.succs + 1,
          p.work + (succC z p.t ⊤).2 + (eraseC s p.t).2 + (insertC z (eraseC s p.t).1).2⟩ := by
        simp only [rstep, hq]
      obtain ⟨h1, h2, h3⟩ := replayS_spec l (rstep p z) (s :: z :: ev)
      obtain ⟨g1, g2⟩ := eraseS_sim s p.t
      have e1 : replayS (z :: l) p.t ev = (do
          tick; let q ← succS z p.t ⊤; let t1 ← eraseS s p.t; let t' ← insertS z t1
          replayS l t' (s :: z :: ev)) := by
        apply steps_eq_of <;> simp [replayS, succS_eq, hq]
      rw [e1]
      simp only [val_bind, cost_bind, cost_tick, succS_eq, insertS_eq, val_ofPair, cost_ofPair, g1]
      rw [e] at h1 h2 h3 ⊢
      simp only at h1 h2 h3 ⊢
      exact ⟨h1, by omega, by omega⟩

end RangeLIS.SqrtAlg
