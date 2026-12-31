module

public import RangeLIS.BelowHalf.SizeDuo

/-!
# The ages of the pieces of a low term

`Low.push` installs only at a capture (`fwd`) or when a piece is old enough (`rot`). For the size of the ages the number of phases is enough: **`low_ages`**, at most one more in every phase, and
0 at the birth.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS

variable {ρ γ τ ν σ : Type} {K : Kit ρ γ τ ν} {k : ℕ}

/-- No piece is older than `k`. -/
def Family.Ages (k : ℕ) (F : Family ρ γ ν) : Prop := ∀ s ∈ F.slabs, s.age ≤ k

theorem Family.Ages.mono {k' : ℕ} (h : k ≤ k') {F : Family ρ γ ν} (a : F.Ages k) : F.Ages k' := fun s hs => (a s hs).trans h

theorem editSlabs_ages (z : Point) (up : Bool) : ∀ ss : List (Slab γ), (∀ s ∈ ss, s.age ≤ k) → ∀ s ∈ (editSlabs K z up ss).val.1, s.age ≤ k + 1
  | [], _, s, hs => by simp [editSlabs] at hs
  | s₀ :: ss, h, s, hs => by
    have h0 := h s₀ List.mem_cons_self
    have h' := fun s hs => h s (List.mem_cons_of_mem _ hs)
    simp only [editSlabs, val_bind, val_ite] at hs
    split_ifs at hs <;> rcases List.mem_cons.1 hs with rfl | hs
    · exact h0.trans (Nat.le_succ k)
    · exact editSlabs_ages z up ss h' s hs
    · exact Nat.succ_le_succ h0
    · exact (h' s hs).trans (Nat.le_succ k)

theorem edit_ages {F : Family ρ γ ν} (h : F.Ages k) (z : Point) (up : Bool) (es : List Wave) : (F.edit K z up es).val.1.Ages (k + 1) := by
  have := editSlabs_ages (K := K) z up F.slabs h
  simp only [Family.edit, val_bind]
  split <;> exact this

theorem refresh_ages (lo hi : ℤ) (d : ℕ) : ∀ (ss : List (Slab γ)) (Ls : List (Line ρ γ ν)), (∀ s ∈ ss, s.age ≤ k) → ∀ s ∈ (Route.refresh K lo hi d ss Ls).val.1, s.age ≤ k
  | [], _, _, s, hs => by simp [Route.refresh] at hs
  | s₀ :: ss, Ls, h, s, hs => by
    have ih := refresh_ages lo hi d ss Ls fun s hs => h s (List.mem_cons_of_mem _ hs)
    simp only [Route.refresh, val_bind, val_ite] at hs
    split_ifs at hs <;> rcases List.mem_cons.1 hs with rfl | hs
    · exact Nat.zero_le _
    · exact ih s hs
    · exact h _ List.mem_cons_self
    · exact ih s hs

theorem Family.Ages.refresh {F : Family ρ γ ν} (h : F.Ages k) (d : ℕ) : (F.refresh K d).val.Ages k := refresh_ages F.lo F.hi d F.slabs F.lines h

theorem build_ages (mk : ℕ → Point → ℤ → Steps ρ) (lo hi x₀ : ℤ) (cuts : List ℤ) (ps Z : List Point) : (Family.build K mk lo hi x₀ cuts ps Z).val.Ages 0 :=
  fun s hs => (install_age cuts x₀ Z s hs).le

/-- The ages of both families. -/
def Low.Ages (k : ℕ) (L : Low ρ γ τ ν) : Prop := L.fwd.Ages k ∧ L.rot.Ages k

theorem Low.Ages.capture {L : Low ρ γ τ ν} (h : L.Ages k) (d : ℕ) : (L.capture K d).val.Ages k := by
  have f := h.1.refresh (K := K) ((d + 1) / 2)
  simp only [Low.capture, val_bind]
  split
  · exact ⟨f, h.2⟩
  · exact h

theorem low_ages {L : Low ρ γ τ ν} (h : L.Ages k) (d D : ℕ) (z : Point) (up : Bool) : (L.push K d D z up).val.Ages (k + 1) := by
  have rest : ∀ b : Family ρ γ ν × List Wave, b.1.Ages (k + 1) → (do
      let f ← L.fwd.edit K z up []
      match f.2.1 with
      | none => return L
      | some e =>
        let L' := { L with fwd := f.1, rot := b.1, log := ⟨Low.turnsW L.Y L.l L.c b.2, z.1, e.1, e.2⟩ :: L.log, count := L.count + 1 }
        if D ≤ L.count + 1 then L'.capture K d else return L' : Steps (Low ρ γ τ ν)).val.Ages (k + 1) := by
    intro b hb
    have f := edit_ages (K := K) h.1 z up []
    simp only [val_bind]
    cases (L.fwd.edit K z up []).val.2.1 with
    | none => exact ⟨h.1.mono (Nat.le_succ k), h.2.mono (Nat.le_succ k)⟩
    | some e =>
      simp only [val_ite]
      split_ifs
      · exact Low.Ages.capture (L := { L with fwd := (L.fwd.edit K z up []).val.1, rot := b.1, log := _ :: L.log, count := L.count + 1 }) ⟨f, hb⟩ d
      · exact ⟨f, hb⟩
  unfold Low.push
  by_cases hc : z.2 ≤ L.c
  · rw [if_pos hc]; exact rest _ ((edit_ages (K := K) h.2 (turnP L.X L.Y z) up []).refresh d)
  · rw [if_neg hc]; exact rest (L.rot, []) (h.2.mono (Nat.le_succ k))

theorem low_age_new (S : Start σ ρ) (d : ℕ) (δ X Y l c w : ℤ) (Z : List Point) : (Low.build K S d δ X Y l c w Z).val.Ages 0 := by
  simp only [Low.build, val_bind]
  exact Low.Ages.capture ⟨build_ages _ _ _ _ _ _ _, build_ages _ _ _ _ _ _ _⟩ d

end RangeLIS.BelowHalf.Route
