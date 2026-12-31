module

public import RangeLIS.CubeBlock.LegsGrid
public import RangeLIS.ProductIndex

/-!
# The first strip: spans of the sources from the moves of the cells

The rows of the first strip are the sources. `ψ s t = mat hi s t − mat lo s t` is 0 on the first row, and from the row `e` to the row `e + 1` it
changes only if the cell of the row edge `e` moves: from column `c` to `c'` it grows by one on `c' < t ≤ c` or falls by one on `c < t ≤ c'`
(`gain_step`). On every row the columns with `ψ = 1` are an interval (`gain_between`, from `point_box`), so one span describes them and
`glue` finds the next one from its ends (`glue_ok`). `sweep_ok`: the sweep gives each source the span of its row.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K8

open WaveLIS CubeOuter RangeLIS Steps K3
open DirectLIS (Grid)

variable {X Y : ℤ} {P Q : ℤ → ℤ} {lo hi : Grid} {z : Point}

/-- `o` is the interval of the columns where `f` is one, and `f` is zero elsewhere. -/
def Rep (X Y : ℤ) (f : ℤ → ℤ) (o : Span) : Prop :=
  (∀ I ∈ o, IsV X Y I.1 ∧ IsV X Y I.2 ∧ I.1 ≤ I.2) ∧ ∀ t, IsV X Y t → f t = if ∃ I ∈ o, I.1 ≤ t ∧ t ≤ I.2 then 1 else 0

theorem rep_none {f : ℤ → ℤ} : Rep X Y f none ↔ ∀ t, IsV X Y t → f t = 0 := by simp [Rep]

theorem rep_some {f : ℤ → ℤ} {I : ℤ × ℤ} : Rep X Y f (some I) ↔
    (IsV X Y I.1 ∧ IsV X Y I.2 ∧ I.1 ≤ I.2) ∧ ∀ t, IsV X Y t → f t = if I.1 ≤ t ∧ t ≤ I.2 then 1 else 0 := by simp [Rep]

/-- One cell moves from column `c` to `c'`. -/
theorem glue_ok {f g : ℤ → ℤ} {o : Span} {c c' : ℤ} (hc : IsE X Y c) (hc' : IsE X Y c') (ne : c ≠ c') (hf : Rep X Y f o)
    (hg : ∀ t, IsV X Y t → g t = f t + ((if c' < t then 1 else 0) - if c < t then 1 else 0)) (unit : ∀ t, IsV X Y t → g t = 0 ∨ g t = 1)
    (conv : ∀ t₁ t₂ t₃, t₁ ≤ t₂ → t₂ ≤ t₃ → IsV X Y t₁ → IsV X Y t₃ → g t₁ = 1 → g t₃ = 1 → g t₂ = 1) : Rep X Y g (glue o c c') := by
  unfold IsE at hc hc'
  unfold glue
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [ite_eq_right (by omega)]
    -- the columns `c < t ≤ c'` are lost, so all of them were in the interval
    have v1 : IsV X Y (c + 1) := by unfold IsV; omega
    have v2 : IsV X Y c' := by unfold IsV; omega
    have u1 := unit _ v1
    have u2 := unit _ v2
    have g1 := hg _ v1
    have g2 := hg _ v2
    rw [ite_eq_right (by omega), ite_eq_left (by omega)] at g1 g2
    cases o with
    | none =>
      have := rep_none.1 hf _ v1
      omega
    | some I =>
      obtain ⟨⟨a1, a2, a3⟩, hI⟩ := rep_some.1 hf
      have f1 := hI _ v1
      have f2 := hI _ v2
      have in1 : I.1 ≤ c + 1 ∧ c + 1 ≤ I.2 := by by_contra k; rw [ite_eq_right k] at f1; omega
      have in2 : I.1 ≤ c' ∧ c' ≤ I.2 := by by_contra k; rw [ite_eq_right k] at f2; omega
      have z1 : g (c + 1) = 0 := by rw [ite_eq_left in1] at f1; omega
      simp only
      by_cases h1 : I.1 = c + 1
      · rw [ite_eq_left h1]
        by_cases h2 : I.2 = c'
        · rw [ite_eq_left h2, rep_none]
          intro t ht
          rw [hg t ht, hI t ht]; split_ifs <;> omega
        · rw [ite_eq_right h2, rep_some]
          refine ⟨⟨by unfold IsV at *; dsimp only; omega, a2, by dsimp only; omega⟩, fun t ht => ?_⟩
          rw [hg t ht, hI t ht]; dsimp only; split_ifs <;> omega
      · rw [ite_eq_right h1]
        have h2 : I.2 = c' := by
          by_contra h2
          have g3 := hg _ a1
          have g4 := hg _ a2
          rw [hI _ a1] at g3
          rw [hI _ a2] at g4
          have := conv I.1 (c + 1) I.2 (by omega) (by omega) a1 a2 (by rw [g3]; split_ifs <;> omega) (by rw [g4]; split_ifs <;> omega)
          omega
        rw [rep_some]
        refine ⟨⟨a1, by unfold IsV at *; dsimp only; omega, by dsimp only; omega⟩, fun t ht => ?_⟩
        rw [hg t ht, hI t ht]; dsimp only; split_ifs <;> omega
  · rw [ite_eq_left lt]
    have v1 : IsV X Y (c' + 1) := by unfold IsV; omega
    have v2 : IsV X Y c := by unfold IsV; omega
    cases o with
    | none =>
      rw [rep_some]
      refine ⟨⟨v1, v2, by dsimp only; omega⟩, fun t ht => ?_⟩
      rw [hg t ht, rep_none.1 hf t ht]; dsimp only; split_ifs <;> omega
    | some I =>
      obtain ⟨⟨a1, a2, a3⟩, hI⟩ := rep_some.1 hf
      -- the columns `c' < t ≤ c` are new
      have new : ∀ t, c' < t → t ≤ c → g t = 1 := fun t h1 h2 => by
        have ht : IsV X Y t := by unfold IsV; omega
        have e := hg t ht
        have := unit t ht
        rw [hI t ht] at e
        split_ifs at e <;> omega
      have old : ∀ t, I.1 ≤ t → t ≤ I.2 → g t = 1 := fun t h1 h2 => by
        have ht : IsV X Y t := by unfold IsV at *; omega
        have e := hg t ht
        have := unit t ht
        rw [hI t ht] at e
        split_ifs at e <;> omega
      simp only
      rw [rep_some]
      have m1 : IsV X Y (min I.1 (c' + 1)) := by unfold IsV at *; omega
      have m2 : IsV X Y (max I.2 c) := by unfold IsV at *; omega
      refine ⟨⟨m1, m2, by dsimp only; omega⟩, fun t ht => ?_⟩
      dsimp only
      by_cases k : min I.1 (c' + 1) ≤ t ∧ t ≤ max I.2 c
      · rw [ite_eq_left k]
        refine conv _ t _ k.1 k.2 m1 m2 ?_ ?_
        · rcases min_choice I.1 (c' + 1) with e | e <;> rw [e]
          exacts [old _ le_rfl a3, new _ (by omega) (by omega)]
        · rcases max_choice I.2 c with e | e <;> rw [e]
          exacts [old _ a3 le_rfl, new _ lt le_rfl]
      · rw [ite_eq_right k, hg t ht, hI t ht]; split_ifs <;> omega

/-! ### The gain on the rows of a strip -/

/-- What the point adds to an entry. -/
def gain (P Q : ℤ → ℤ) (lo hi : Grid) (s t : ℤ) : ℤ := mat P Q hi s t - mat P Q lo s t

section

variable (U : UnitStmt) (D : ReadStmt) (G : ToggleStmt) (h : Step X Y lo hi z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hu : Under X Y P Q)

theorem row_sum_cell (U : UnitStmt) {Z : Grid} (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hu : Under X Y P Q) {e c t : ℤ}
    (he : IsE X Y e) (hc : IsE X Y c) (h1 : raw (mat P Q Z) e c = 1) (ht : IsV X Y t) :
    ∑ k ∈ Finset.Ico (-X) t, raw (mat P Q Z) e k = if c < t then 1 else 0 := by
  have eq : ∀ k ∈ Finset.Ico (-X) t, raw (mat P Q Z) e k = if k = c then 1 else 0 := fun k hk => by
    have hk := Finset.mem_Ico.1 hk
    have hk' : IsE X Y k := ⟨hk.1, lt_of_lt_of_le hk.2 ht.2⟩
    by_cases kc : k = c
    · rw [ite_eq_left kc, kc, h1]
    · rw [ite_eq_right kc]
      exact ((U X Y P Q Z hZ hP hQ hu).1 e k he hk').resolve_right fun r => kc (cell_unique U hZ hP hQ hu he hk' hc r h1)
  rw [Finset.sum_congr rfl eq, Finset.sum_ite_eq']
  refine if_congr ?_ rfl rfl
  rw [Finset.mem_Ico]; exact ⟨fun a => a.2, fun a => ⟨hc.1, a⟩⟩

include D h hP hQ hu

theorem gain_eq {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) : gain P Q lo hi s t =
    ∑ e ∈ Finset.Ico (-X) s, (∑ c ∈ Finset.Ico (-X) t, raw (mat P Q hi) e c - ∑ c ∈ Finset.Ico (-X) t, raw (mat P Q lo) e c) := by
  rw [gain, D X Y P Q hi s t h.grid hP hQ hu hs ht, D X Y P Q lo s t h.lo_grid hP hQ hu hs ht, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; omega

theorem gain_first {t : ℤ} (hX : -X ≤ Y) (ht : IsV X Y t) : gain P Q lo hi (-X) t = 0 := by
  rw [gain_eq D h hP hQ hu ⟨le_rfl, hX⟩ ht]; simp

theorem gain_succ {e t : ℤ} (he : IsE X Y e) (ht : IsV X Y t) : gain P Q lo hi (e + 1) t = gain P Q lo hi e t +
    (∑ c ∈ Finset.Ico (-X) t, raw (mat P Q hi) e c - ∑ c ∈ Finset.Ico (-X) t, raw (mat P Q lo) e c) := by
  have v1 : IsV X Y e := ⟨he.1, he.2.le⟩
  have v2 : IsV X Y (e + 1) := ⟨by have := he.1; omega, he.2⟩
  have e1 : Finset.Ico (-X) (e + 1) = insert e (Finset.Ico (-X) e) := by
    ext k; have := he.1; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [gain_eq D h hP hQ hu v2 ht, gain_eq D h hP hQ hu v1 ht, e1, Finset.sum_insert (by simp), add_comm]

include U

/-- A cell that moves. -/
theorem gain_step {mv : List (ℤ × ℤ × ℤ)} (hm : IsMoves X Y P Q lo hi mv) {m : ℤ × ℤ × ℤ} (mem : m ∈ mv) {t : ℤ} (ht : IsV X Y t) :
    gain P Q lo hi (m.1 + 1) t = gain P Q lo hi m.1 t + ((if m.2.2 < t then 1 else 0) - if m.2.1 < t then 1 else 0) := by
  obtain ⟨a1, a2, a3, _, a5, a6⟩ := (hm.2 m.1 m.2.1 m.2.2).1 mem
  rw [gain_succ D h hP hQ hu a1 ht, row_sum_cell U h.grid hP hQ hu a1 a3 a6 ht, row_sum_cell U h.lo_grid hP hQ hu a1 a2 a5 ht]

/-- A cell that stays. -/
theorem gain_stay {mv : List (ℤ × ℤ × ℤ)} (hm : IsMoves X Y P Q lo hi mv) {e : ℤ} (he : IsE X Y e) (no : ∀ m ∈ mv, m.1 ≠ e) {t : ℤ}
    (ht : IsV X Y t) : gain P Q lo hi (e + 1) t = gain P Q lo hi e t := by
  obtain ⟨c, ⟨c1, c2⟩, _⟩ := (U X Y P Q lo h.lo_grid hP hQ hu).2.1 e he
  obtain ⟨c', ⟨c1', c2'⟩, _⟩ := (U X Y P Q hi h.grid hP hQ hu).2.1 e he
  have eq : c = c' := by
    by_contra ne
    exact no _ ((hm.2 e c c').2 ⟨he, c1, c1', ne, c2, c2'⟩) rfl
  subst eq
  rw [gain_succ D h hP hQ hu he ht, row_sum_cell U h.grid hP hQ hu he c1' c2' ht, row_sum_cell U h.lo_grid hP hQ hu he c1 c2 ht]
  omega

end

end DynLIS.CubeBlock.K8
