import RangeLIS.Machine.CubeSpot
import RangeLIS.Machine.CubeSafeRows

/-!
# The conditions of the outer layers: the table of a block

`tab_build`, `tab_near`, `tab_put`: the conditions of the three operations of the table of rooms, for `cubeSpace`. They need only that the number of the rooms, or the size of every row, is at most `Far σ`. The table can be any one: it
need not be sorted, and the column `j` can be any integer, because it is only compared.

`rows_safe`, `near_safe`, `put_safe` are the same for any type of rooms. `put_sizes`: `put` does not change the size of a row. `Held.sizes`: in a block (`Held`) the sizes are at most `B`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open BlocksSafe (Room Far far_top far_pos fit_far fit_nat)
open Words (BlockT)
open C.DynLIS.CubeOuter

variable {σ : Setting} {π τ : Type} {F : ℕ}

/-- All numbers up to `F` are at most half a word. -/
theorem upto_far {X : ℕ} (h : (X : ℤ) ≤ 2 ^ 100 * Far σ) : σ.Upto X := by
  have := h.trans (far_top σ)
  unfold BlocksSafe.Top at this
  unfold Setting.Upto
  exact_mod_cast this

theorem rows_safe {f k : ℕ} {rs : List (DynLIS.CubeOuter.Room π τ)} (h : σ.Upto F) (h1 : rs.length ≤ F) (h2 : k + f ≤ F) : O5.rows.Safe σ π τ f k rs := by
  refine ⟨fun f k rs => rs.length ≤ F ∧ k + f ≤ F, ⟨h1, h2⟩, ?_⟩
  rintro f k rs ⟨h1, h2⟩
  have low : ∀ p : DynLIS.CubeOuter.Room π τ → Bool, (filterL p rs).val.length ≤ F := fun p => by rw [val_filterL]; exact (List.length_filter_le _ _).trans h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals rintro f' rfl _ _ _
  · exact filterL_safe σ fun _ _ => trivial
  · exact filterL_safe σ fun _ _ => trivial
  · rintro _ rfl; exact lenL_safe σ ((low _).trans h)
  · rintro _ rfl; exact ⟨low _, by omega⟩
  · exact h.nat (by omega)

theorem seek_safe {p : DynLIS.CubeOuter.Room π τ → Steps Bool} {R : O5.Row π τ} (h : σ.Upto (2 * F + 2)) (h1 : R.size ≤ F) : O5.seek.Safe σ π τ p R fun _ => True := by
  refine ⟨h.int (by rw [abs_le]; push_cast; omega), first_index h (by omega) fun i _ _ => ?_⟩
  intro _ _ _ _; trivial

theorem seek_le (p : DynLIS.CubeOuter.Room π τ → Steps Bool) (R : O5.Row π τ) : (O5.seek p R).val ≤ R.size := by
  have := (K3.first_near (O5.testAt p R) 0 ((R.size : ℤ) - 1)).2
  simp only [O5.seek, val_bind, val_pure]
  omega

theorem pick_safe {j : ℤ} {t : O5.Tr (DynLIS.CubeOuter.Room π τ)} {f i : ℕ} {acc : List (DynLIS.CubeOuter.Room π τ)} (h : σ.Upto F) (h1 : i + f ≤ F) : O5.pick.Safe σ π τ j t f i acc := by
  refine ⟨fun _ _ f i _ => i + f ≤ F, h1, ?_⟩
  rintro _ _ f i _ h1
  exact ⟨fun f' e => by subst e; omega, fun f' e => by subst e; exact h.nat (by omega)⟩

theorem near_safe {s : O5.Table π τ} (h : σ.Upto (2 * F + 3)) (hs : ∀ S ∈ s, S.size ≤ F) (j : ℤ) : O5.near.Safe σ π τ s j := by
  refine ⟨fun s _ => ∀ S ∈ s, S.size ≤ F, hs, ?_⟩
  rintro s j hs
  refine ⟨?_, ?_, ?_⟩
  all_goals rintro S s rfl
  · exact fun S' h' => hs S' (List.mem_cons_of_mem _ h')
  · exact seek_safe (h.mono (by omega)) (hs S List.mem_cons_self)
  · rintro _ rfl _ rfl
    exact pick_safe h (by have := seek_le (fun ρ => pure (O5.reaches ρ.win j)) S; have := hs S List.mem_cons_self; omega)

theorem put_safe {s : O5.Table π τ} (h : σ.Upto (2 * F + 2)) (hs : ∀ S ∈ s, S.size ≤ F) (ρ : DynLIS.CubeOuter.Room π τ) : O5.put.Safe σ π τ s ρ := by
  refine ⟨fun s _ => ∀ S ∈ s, S.size ≤ F, hs, ?_⟩
  rintro s ρ hs
  refine ⟨?_, ?_⟩
  all_goals rintro S s rfl
  · exact fun _ => seek_safe h (hs S List.mem_cons_self)
  · exact fun _ S' h' => hs S' (List.mem_cons_of_mem _ h')

theorem put_sizes (ρ : DynLIS.CubeOuter.Room π τ) : ∀ s : O5.Table π τ, (O5.put s ρ).val.map O5.Row.size = s.map O5.Row.size
  | [] => rfl
  | R :: s => by
    simp only [O5.put, val_bind, val_ite]
    split_ifs
    · rfl
    · simp only [val_pure, List.map_cons, put_sizes ρ s]

/-- The sizes after `put`. -/
theorem put_low {M : ℕ} {s : O5.Table π τ} (hs : ∀ S ∈ s, (S.size : ℤ) ≤ Far σ) (ρ : DynLIS.CubeOuter.Room π τ) : ∀ S ∈ ((tableOps M π τ).put s ρ).val, (S.size : ℤ) ≤ Far σ := fun S hS => by
  have h : S.size ∈ (O5.put s ρ).val.map O5.Row.size := List.mem_map_of_mem hS
  rw [put_sizes] at h
  obtain ⟨S', h', e⟩ := List.mem_map.1 h
  exact e ▸ hs S' h'

/-! ### In `cubeSpace` -/

variable {T M R n b k : ℕ} {l r B : ℤ} {X : Grid} {s : BlockT}

theorem far_nat (σ : Setting) : ∃ F : ℕ, (F : ℤ) = Far σ := ⟨2 ^ (σ.L / 2), by unfold Far; push_cast; rfl⟩

/-- What `omega` needs. -/
theorem Spot.lin (H : Spot σ T M R n b l r B) : 2 ^ 20 * (M + 1 : ℤ) ≤ Far σ ∧ 2 ^ 20 * (n + 1 : ℤ) ^ 2 ≤ Far σ ∧ 2 ^ 20 * (R + 1 : ℤ) ≤ Far σ ∧ 0 ≤ B ∧ 2 ^ 17 * B ≤ Far σ := by
  have h1 := H.room.lin.2.2.2.1
  have h2 := H.site.wide
  have h3 := H.site.pos
  have h4 := H.low
  have h5 := H.walk
  have c1 : (n : ℤ) + 1 ≤ K9.cap (n + 1) n := by
    have : ((n : ℤ) + 1) ≤ ((n : ℤ) + 1) ^ 3 := le_self_pow₀ (by omega) (by norm_num)
    have e : K9.cap ((n : ℤ) + 1) n = 280 * ((n : ℤ) + 1) ^ 3 := Words.inner_eq n
    omega
  have c2 : ((n : ℤ) + 1) ^ 2 ≤ (K9.cap (n + 1) n + 1) ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
  have c3 : (n : ℤ) + 1 ≤ ((n : ℤ) + 1) ^ 2 := le_self_pow₀ (by omega) (by norm_num)
  have c5 : (0 : ℤ) ≤ 2 * M * (Nat.log 2 M + 1) := by positivity
  have c4 : (R + 1 : ℤ) ≤ (R + 1 : ℤ) * (2 * M * (Nat.log 2 M + 1) + 1) := le_mul_of_one_le_right (by omega) (by omega)
  refine ⟨?_, ?_, ?_, h3, ?_⟩ <;> omega

theorem tab_build (H : Spot σ T M R n b l r B) {rs : List (DynLIS.CubeOuter.Room (Layer LegT RowTree) (ShortPart ShortT RowTree))} (hr : (rs.length : ℤ) ≤ Far σ) : Own.tabBuild σ M R T 1 n l r rs := by
  obtain ⟨F, hF⟩ := far_nat σ
  have := H.lin
  have h : σ.Upto (F + 1) := upto_far (by push_cast; omega)
  exact ⟨h.nat (by omega), rows_safe h (by omega) (by omega)⟩

/-- Any column: it is only compared. -/
theorem tab_near (_H : Spot σ T M R n b l r B) (h : ∀ S ∈ s, (S.size : ℤ) ≤ Far σ) (j : ℤ) : Own.tabNear σ M R T 1 n l r s j := by
  obtain ⟨F, hF⟩ := far_nat σ
  have := far_pos (σ := σ)
  exact fun _ => near_safe (F := F) (upto_far (by push_cast; omega)) (fun S hS => by have := h S hS; omega) j

theorem tab_put (_H : Spot σ T M R n b l r B) (h : ∀ S ∈ s, (S.size : ℤ) ≤ Far σ) (ρ : DynLIS.CubeOuter.Room (Layer LegT RowTree) (ShortPart ShortT RowTree)) : Own.tabPut σ M R T 1 n l r s ρ := by
  obtain ⟨F, hF⟩ := far_nat σ
  have := far_pos (σ := σ)
  exact fun _ => put_safe (F := F) (upto_far (by push_cast; omega)) (fun S hS => by have := h S hS; omega) ρ

/-- The sizes are bounded in every block. -/
theorem Held.sizes (H : Spot σ T M R n b l r B) (h : Held T M R n b l r B X k s) : ∀ S ∈ s, (S.size : ℤ) ≤ Far σ := fun S hS => by
  have h1 := (h.fine.scale H.site (fl := fun _ => True) (fs := fun _ => True) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) S hS).2.1
  have := H.lin
  omega

end RangeLIS.Machine.CubeSafe
