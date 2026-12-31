import RangeLIS.Machine.CubeSafeCalm

/-!
# The conditions of the outer layers: what a probe of a block returns

`block_found`: the value, the weight of the tip and the number of its pivot are at most `Far σ`. The local event (O6) computes with them. The answer is always one of the numbers that the parts return, or the profile at the column
itself: O5 only compares. It is not said that the answer is right.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open BlocksSafe (Room Far)
open Words (BlockT)
open O5 (better askLayers askShort askRooms)

/-- The numbers of an answer. -/
def FoundIn (F : ℤ) (o : Found × Option Tip) : Prop := |o.1.value| ≤ F ∧ ∀ u, o.2 = some u → |u.W| ≤ F ∧ (u.t : ℤ) ≤ F

variable {β π τ : Type} {M R : ℕ} {K : Kit β π τ M R} {d : ℤ → Run ℤ} {F : ℤ}

theorem FoundIn.better {x y : Found × Option Tip} (hx : FoundIn F x) (hy : FoundIn F y) : FoundIn F (better x y) := by
  unfold O5.better
  split_ifs
  · exact hy
  · exact hx
  · refine ⟨hx.1, fun u hu => ?_⟩
    simp only at hu
    split at hu
    · exact hx.2 u hu
    · rename_i u' e
      obtain rfl := Option.some.inj hu
      exact hy.2 u' e

theorem askLayers_found {j : ℤ} (w : Win) : ∀ (ss : List π) (q : ℕ) (b : Found × Option Tip), (∀ s ∈ ss, ∀ f t W, (K.long.probe d s j).val = some (f, t, W) → |f.value| ≤ F ∧ |W| ≤ F ∧ (t : ℤ) ≤ F) → FoundIn F b →
    FoundIn F (askLayers K d j w ss q b).val
  | [], _, _, _, h => h
  | s :: ss, q, b, hs, h => by
    have rest := fun s' h' => hs s' (List.mem_cons_of_mem _ h')
    simp only [askLayers, val_bind]
    split
    · exact askLayers_found w ss _ _ rest h
    · rename_i f t W e
      obtain ⟨g1, g2, g3⟩ := hs s List.mem_cons_self f t W e
      simp only [val_bind]
      refine askLayers_found w ss _ _ rest (h.better ⟨g1, fun u hu => ?_⟩)
      obtain rfl := Option.some.inj hu
      exact ⟨g2, g3⟩

theorem askRooms_found {j : ℤ} : ∀ (rs : List (DynLIS.CubeOuter.Room π τ)) (b : Found × Option Tip), (∀ ρ ∈ rs, (∀ s ∈ ρ.layers, ∀ f t W, (K.long.probe d s j).val = some (f, t, W) → |f.value| ≤ F ∧ |W| ≤ F ∧ (t : ℤ) ≤ F) ∧
    ∀ s, ρ.short = some s → |(K.short.probe d s j).val.value| ≤ F) → FoundIn F b → FoundIn F (askRooms K d j rs b).val
  | [], _, _, h => h
  | ρ :: rs, b, hs, h => by
    obtain ⟨h1, h2⟩ := hs ρ List.mem_cons_self
    simp only [askRooms, val_bind]
    refine askRooms_found rs _ (fun ρ' h' => hs ρ' (List.mem_cons_of_mem _ h')) (askLayers_found _ _ _ _ h1 ?_)
    simp only [askShort, val_bind, val_ite]
    split_ifs
    · split
      · exact h
      · rename_i s e
        simp only [val_bind, val_pure]
        exact h.better ⟨h2 s e, fun u hu => absurd hu (by simp)⟩
    · exact h

variable {σ : Setting} {T n b k : ℕ} {l r B : ℤ} {X : Grid} {s : BlockT}

/-- What a probe returns. The local event adds `W` to the second half of a leg. -/
theorem block_found (H : Spot σ T M R n b l r B) (hd : Reads B d) (h : Held T M R n b l r B X k s) (hk : k ≤ T) {j : ℤ} (hj : σ.Half j) : let o := ((blockAt M R T 1 n l r).probe s d j).val
    |o.1.value| ≤ Far σ ∧ ∀ u, o.2 = some u → |u.W| ≤ Far σ ∧ (u.t : ℤ) ≤ Far σ := by
  have := H.lin
  have start : FoundIn (Far σ) (⟨(d j).val, j, j⟩, none) := ⟨(hd j).trans (by omega), fun u hu => absurd hu (by simp)⟩
  have near := h.near H hk j
  exact askRooms_found (K := ⟨cutter, longAt T n l r, O3.pivot, shortAt n l r, tableOps M _ _⟩) _ _ (fun ρ hρ => ⟨fun s hs => layer_found H hd ((near ρ hρ).2.1 s hs) hj, fun s hs => part_found H hd ((near ρ hρ).2.2 s hs) hj⟩) start

end RangeLIS.Machine.CubeSafe
