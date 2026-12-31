import RangeLIS.Machine.BelowPlace
import RangeLIS.Machine.BelowStartStores
import RangeLIS.BelowHalf.SizeLayersRun

/-!
# The conditions of an assignment, n^(4/9) structure: a new epoch from the mirror

* `points_safe`: the points of the mirror (`pointsS`) fit into words. A slot `k` that holds the index `p` gives the point `(2 k + 2, 2 p + 2)`; all slots have to be proper (`Proper n`), else `p` has no bound.
* `renew_points`: these points are sorted by column, lie on the grid of `Env.std n (side n) Y ws`, and are at most `n`. No sort runs: the slots are walked from the last to the first.
* `renew_of`: a new epoch from the mirror (`eRenew`), if a new epoch from any points on the grid is possible (`hopn`; this is `epoch_safe` of `BelowSafeRenewEpoch.lean`). `renew_safe` in `BelowSafeRenewEpoch.lean` puts the two together.

A mirror without slots is allowed (`Y = 0`), and so is one with slots and no index: then there are no points.
NOT said here: that the epoch is right, or how long it takes; that the mirror of a run is proper (`FrameSize.mirror`, `SizeMain.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowSafe

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Frame.Layers WaveLIS BlocksSafe
open RangeLIS.BelowHalf.Scale (side)

variable {σ : Setting} {n Y : ℕ} {ws : List ℕ} {M : Array (Option ℕ)}

/-- **The points of the mirror.** -/
theorem points_safe (hn : ∀ x : ℤ, 0 ≤ x → x ≤ 50 * n + 50 → σ.fits x = true) (hM : Proper n M.toList) (hl : M.toList.length ≤ 12 * n) : C.RangeLIS.BelowHalf.pointsS.Safe σ M M.size [] := by
  rw [Array.length_toList] at hl
  have own : ∀ {i p : ℕ}, M.getD i none = some p → p < n := fun {i p} e => by
    refine hM.2 p (mem_owners.2 ⟨i, ?_⟩)
    rw [Array.getD_eq_getD_getElem?] at e
    rw [Array.getElem?_toList]
    cases h : M[i]? with
    | none => rw [h] at e; cases e
    | some o => rw [h, Option.getD_some] at e; rw [e]
  refine ⟨fun M' k _ => M' = M ∧ k ≤ M.size, ⟨rfl, le_rfl⟩, ?_⟩
  rintro M' k acc ⟨e, hk⟩
  subst e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro i rfl
  · exact fun _ => ⟨rfl, by omega⟩
  · exact fun _ _ => ⟨rfl, by omega⟩
  · exact fun _ _ => hn _ (by omega) (by omega)
  · exact fun _ _ => hn _ (by omega) (by omega)
  · exact fun p e => by have := own e; exact hn _ (by omega) (by omega)
  · exact fun p e => by have := own e; exact hn _ (by omega) (by omega)

/-- **What an epoch gets from the mirror.** -/
theorem renew_points (hM : Proper n M.toList) (hl : 2 * M.toList.length = Y) :
    Sorted (pointsS M M.size []).val ∧ (∀ z ∈ (pointsS M M.size []).val, OnGrid (Env.std n (side n) Y ws) z) ∧ (pointsS M M.size []).val.length ≤ n := by
  rw [(pointsS_spec M).1]
  refine ⟨gridOf_sorted _, fun z hz => ?_, (length_gridOf _).trans_le hM.length_le⟩
  obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := gridOf_bounds hM z hz
  have w : wide M.toList = Y := by unfold wide; exact_mod_cast hl
  rw [w] at a2
  exact ⟨⟨by omega, a2⟩, by omega, a4⟩

/-- The numbers of the grid fit. -/
theorem Place.grid {env : Env} (H : Place σ env) : ∀ x : ℤ, 0 ≤ x → x ≤ 50 * env.n + 50 → σ.fits x = true := fun x h0 h1 => by
  have l := H.lin.1
  have p : (env.n : ℤ) + 2 ≤ ((env.n : ℤ) + 2) ^ 5 := le_self_pow₀ (by omega) (by norm_num)
  unfold Lam at l
  refine BelowStart.wd_fit ?_
  rw [abs_of_nonneg h0]
  omega

/-- **A new epoch from the mirror**, from a new epoch from any points on the grid. -/
theorem renew_of (H : Place σ (Env.std n (side n) Y ws)) (hY : Y ≤ 24 * n) (hM : Proper n M.toList) (hl : 2 * M.toList.length = Y)
    (hopn : ∀ {Z : List Point}, Sorted Z → (∀ z ∈ Z, OnGrid (Env.std n (side n) Y ws) z) → Z.length ≤ (Env.std n (side n) Y ws).n → C.RangeLIS.BelowHalf.Frame.Layers.eOpn.Safe σ (Env.std n (side n) Y ws) Z (Below.dom σ) (Below.dom σ)) :
    C.RangeLIS.BelowHalf.Frame.Layers.eRenew.Safe σ (Env.std n (side n) Y ws) M (Below.dom σ) (Below.dom σ) := by
  refine ⟨points_safe (n := n) H.grid hM (by omega), ?_⟩
  rintro _ rfl _
  obtain ⟨a, b, c⟩ := renew_points (ws := ws) hM hl
  exact hopn a b c

end RangeLIS.Machine.BelowSafe
