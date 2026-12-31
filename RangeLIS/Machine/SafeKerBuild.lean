import RangeLIS.Machine.SafeKer

/-!
# Word-size conditions (2): the kernel of a word is made

`kerBuild_safe`: for **every** word `w` (equal heights allowed, heights of any size) it is enough that `2 |w| + 3` fits. The heights are only compared and copied,
so nothing is asked of them. `kerBuild_ok`: the kernel satisfies `KerOK |w|`, so it can be asked (`kerAt_safe`). On the way: `cellPts_safe` (reading `len` cells from
`lo` on: `lo + len`), `fillS_safe`, `lowS_safe`, `wavBuild_safe` (numbers in `[lo, lo + w)`), `wBuild_safe`, `mkWin_safe`, and `flipS_safe`: a word in the other
direction, `n + 1`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg

variable {σ : Setting}

/-- The array with a list as its cells is `Charges.toArrayS` for the machine; its size is the length of the list. -/
theorem size_toArrayL {α : Type} (l : List α) : (toArrayL l).val.size = l.length := List.size_toArray

theorem cellPts_safe {A : Array (Option ℤ)} {lo len : ℕ} (h : lo + len ≤ 2 ^ (σ.L - 1)) : cellPts.Safe σ A lo len := by
  refine ⟨fun _ l m => l + m ≤ 2 ^ (σ.L - 1), h, fun _ l m h => ⟨?_, ?_⟩⟩
  · rintro k rfl; omega
  · rintro k rfl; exact Setting.nat (by omega)

theorem fillS_safe {inf k n : ℕ} {V : View} (h : k + n ≤ 2 ^ (σ.L - 1)) : fillS.Safe σ inf V k n := by
  refine ⟨fun _ _ k n => k + n ≤ 2 ^ (σ.L - 1), h, fun _ V k n h => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> subst_vars <;> first | exact Setting.nat (by omega) | omega

theorem lowS_safe {mid c : ℕ} {l : List ℕ} (h : c + l.length ≤ 2 ^ (σ.L - 1)) : lowS.Safe σ mid l c := by
  refine ⟨fun _ l c => c + l.length ≤ 2 ^ (σ.L - 1), h, fun _ l c h => ⟨?_, ?_⟩⟩
  · rintro x xs rfl
    rw [List.length_cons] at h
    split_ifs <;> omega
  · rintro x xs rfl _
    rw [List.length_cons] at h
    exact Setting.nat (by omega)

theorem wavBuild_safe {lo w : ℕ} {l : List ℕ} (h : lo + w ≤ 2 ^ (σ.L - 1)) (hl : l.length ≤ 2 ^ (σ.L - 1)) : wavBuild.Safe σ lo w l := by
  refine ⟨fun lo w l => lo + w ≤ 2 ^ (σ.L - 1) ∧ l.length ≤ 2 ^ (σ.L - 1), ⟨h, hl⟩, fun lo w l ⟨h, hl⟩ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro _ _; exact Setting.nat (by omega)
  · rintro _ _ _ rfl; exact lowS_safe (by omega)
  · rintro _ _ _ rfl; exact filterL_safe σ fun _ _ => trivial
  · rintro _ _ _ rfl; exact filterL_safe σ fun _ _ => trivial
  · rintro _ _ _ rfl _ rfl; exact ⟨by omega, (List.length_filter_le _ _).trans hl⟩
  · rintro _ _ _ rfl _ rfl; exact ⟨by omega, (List.length_filter_le _ _).trans hl⟩

theorem lowS_getD (mid : ℕ) : ∀ (l : List ℕ) (c i : ℕ), (lowS mid l c).val.getD i 0 ≤ c + i
  | [], c, i => by
    simp only [lowS, val_bind, val_pure]
    rcases i with _ | i <;> simp
  | x :: l, c, 0 => by simp [lowS]
  | x :: l, c, i + 1 => by
    have := lowS_getD mid l (if x < mid then c + 1 else c) i
    simp only [lowS, val_bind, val_pure, List.getD_cons_succ]
    split_ifs at this ⊢ <;> omega

theorem wavBuild_ok : ∀ (w lo : ℕ) (l : List ℕ), WavOK (wavBuild lo w l).val := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro lo l
    rw [wavBuild]
    simp only [val_bind, val_ite, val_pure]
    split_ifs with h1 h2
    · trivial
    · trivial
    · refine ⟨fun i => ?_, ih _ (by omega) _ _, ih _ (by omega) _ _⟩
      have := lowS_getD (lo + w / 2) l 0 i
      rw [val_toArrayL, Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
      omega

theorem wBuild_safe {a : _root_.RangeLIS.Arr} (h : a.length + 2 ≤ 2 ^ (σ.L - 1)) : wBuild.Safe σ a := by
  refine ⟨lenL_safe σ (by omega), ?_, ?_, ?_, ?_⟩
  · rintro _ rfl; exact Setting.nat (by rw [val_lenL]; omega)
  · rintro _ rfl _ _; exact fillS_safe (by rw [val_lenL]; omega)
  · rintro _ rfl; exact Setting.nat (by rw [val_lenL]; omega)
  · rintro _ rfl _ _ _ rfl
    exact wavBuild_safe (by rw [val_lenL]; omega) (by rw [(Wav.fillS_cost _ _ _ _).2, val_lenL]; omega)

theorem wBuild_ok (a : _root_.RangeLIS.Arr) : (wBuild a).val.n = a.length ∧ WavOK (wBuild a).val.tree := ⟨rfl, wavBuild_ok _ _ _⟩

theorem cellPts_length (A : Array (Option ℤ)) : ∀ (len lo : ℕ), (cellPts A lo len).val.length ≤ len
  | 0, _ => Nat.zero_le _
  | len + 1, lo => by
    have := cellPts_length A len (lo + 1)
    simp only [cellPts, val_bind, val_pure]
    split
    · simpa using this
    · omega

theorem mkWin_safe {A : Array (Option ℤ)} {lo len : ℕ} (h : lo + len + 2 ≤ 2 ^ (σ.L - 1)) : mkWin.Safe σ A lo len := by
  have hl := cellPts_length A len lo
  refine ⟨cellPts_safe (by omega), ?_, ?_, ?_, ?_⟩
  · rintro _ rfl; exact lenL_safe σ (by omega)
  · rintro _ rfl _ rfl _ rfl; exact mapL_safe σ fun _ _ => trivial
  · rintro _ rfl _ rfl _ rfl; exact mapL_safe σ fun _ _ => trivial
  · rintro _ rfl _ rfl _ rfl _ rfl
    refine wBuild_safe ?_
    rw [val_mapL, List.length_map, val_ofPair, (msort_perm _ _ _).length_eq]
    omega

theorem mkWin_ok (A : Array (Option ℤ)) (lo len : ℕ) : KerOK len (mkWin A lo len).val := by
  have h := cellPts_length A len lo
  have hp := (msort_perm keyLe (cellPts A lo len).val.length (cellPts A lo len).val).length_eq
  refine ⟨?_, ?_, wavBuild_ok _ _ _⟩
  · simp only [mkWin, val_bind, val_pure, val_lenL, val_ofPair, val_mapL, val_toArrayL, List.size_toArray, List.length_map]; omega
  · simp only [mkWin, val_bind, val_pure, val_lenL, val_ofPair, val_mapL, (wBuild_ok _).1, List.length_map]; omega

/-- **The kernel of a word can be made.** -/
theorem kerBuild_safe {w : Word} (h : w.length + 2 ≤ 2 ^ (σ.L - 1)) : kerBuild.Safe σ w := by
  refine ⟨lenL_safe σ (by omega), mapL_safe σ fun _ _ => trivial, ?_⟩
  rintro _ rfl _ _ _ _
  exact mkWin_safe (by rw [val_lenL]; omega)

/-- **The kernel of a word can be asked.** -/
theorem kerBuild_ok (w : Word) : KerOK w.length (kerBuild w).val := by
  simp only [kerBuild, val_bind]; exact mkWin_ok _ _ _

/-- A word in the other direction. -/
theorem flipS_safe {n : ℕ} {w acc : Word} (h : n + 1 ≤ 2 ^ (σ.L - 1)) : flipS.Safe σ n w acc := by
  refine ⟨fun n _ _ => n + 1 ≤ 2 ^ (σ.L - 1), h, fun n w acc h => ⟨?_, ?_⟩⟩
  · intros; exact h
  · intros; exact Setting.nat h

end RangeLIS.Machine
