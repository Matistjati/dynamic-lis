import RangeLIS.Machine.CubeOwn

/-!
# The conditions of the outer layers: the programs of `Calm*.lean`, for any parts

`O5.probe`, `O5.shift`, `O5.search`, `O5.external`, `O5.build` work with any kit `K`: a cutter, layers, short windows, a table. In the condition of such a program every operation of the kit has a domain `D…`, and every function that
is given to it has a domain `N…`, where the operation asks it. Here: the condition holds if the operations are asked inside of their domains (`Askable`, `Shiftable`). The only number that these programs make
themselves is the number of a layer (`q + 1`), so the layers of a room must be countable.

NOT said here: that the parts of `cubeSpace` are inside; that is `CubeSafeCalm.lean`. In the names of the domains the numbers are those of the translator (`K_dom5` is `D5`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe.Calm

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open C.DynLIS.CubeOuter

variable {σ : Setting} {β π τ : Type} {M R : ℕ} {K : Kit β π τ M R} {d d' : ℤ → Run ℤ}
  {N0 : Shared.Scale M → Fin R → Prop} {D1 : ℕ → ℕ → Tape (Shared.Scale M) R → List Point → Prop}
  {N2 : ℤ → Prop} {D3 : (ℤ → Run ℤ) → Win → List Point → List ℤ → List Point → Prop} {N4 : ℤ → Prop} {D5 : (ℤ → Run ℤ) → π → ℤ → Prop} {N6 N7 : ℤ → Prop} {D8 : (ℤ → Run ℤ) → (ℤ → Run ℤ) → Jump → π → Prop}
  {N9 : ℤ → Prop} {D10 : (ℤ → Run ℤ) → ℤ → π → Prop} {N11 : ℤ → Prop} {D12 : (ℤ → Run ℤ) → Point → Bool → π → Prop} {D13 : π → ℕ → Prop}
  {N14 : ℤ → Prop} {D15 : (ℤ → Run ℤ) → Win → List Point → List ℤ → List Point → Prop} {N16 : ℤ → Prop} {D17 : (ℤ → Run ℤ) → τ → ℤ → Prop} {N18 N19 : ℤ → Prop} {D20 : (ℤ → Run ℤ) → (ℤ → Run ℤ) → Jump → τ → Prop}
  {N21 : ℤ → Prop} {D22 : (ℤ → Run ℤ) → ℤ → τ → Prop} {N23 : ℤ → Prop} {D24 : (ℤ → Run ℤ) → Point → Bool → τ → Prop}
  {D25 : List (DynLIS.CubeOuter.Room π τ) → Prop} {D26 : β → ℤ → Prop} {D27 : β → DynLIS.CubeOuter.Room π τ → Prop} {E E' : ℤ → Prop}

/-! ### Probe -/

section
variable (σ K d D5 D13 D17)

/-- The parts of the room `ρ` may be asked at the column `j`, and the pivots that they name exist. -/
structure Askable (j : ℤ) (ρ : DynLIS.CubeOuter.Room π τ) : Prop where
  count : ∀ q ≤ ρ.layers.length, σ.fits (q : ℤ) = true
  long : ∀ s ∈ ρ.layers, D5 d s j ∧ ∀ f t W, (K.long.probe d s j).val = some (f, t, W) → D13 s t
  short : ∀ s, ρ.short = some s → D17 d s j

end

theorem askLayers_safe (h4 : ∀ a, N4 a → E a) {j : ℤ} {w : Win} {ss : List π} {q : ℕ} {b : Found × Option Tip} (hq : ∀ q' ≤ q + ss.length, σ.fits (q' : ℤ) = true)
    (hs : ∀ s ∈ ss, D5 d s j ∧ ∀ f t W, (K.long.probe d s j).val = some (f, t, W) → D13 s t) :
    O5.askLayers.Safe σ β π τ M R K d j w ss q b N0 D1 N2 D3 N4 D5 N6 N7 D8 N9 D10 N11 D12 D13 N14 D15 N16 D17 N18 N19 D20 N21 D22 N23 D24 D25 D26 D27 E := by
  refine ⟨fun j' _ ss q _ => j' = j ∧ (∀ q' ≤ q + ss.length, σ.fits (q' : ℤ) = true) ∧ ∀ s ∈ ss, D5 d s j ∧ ∀ f t W, (K.long.probe d s j).val = some (f, t, W) → D13 s t, ⟨rfl, hq, hs⟩, ?_⟩
  rintro j w ss q b ⟨rfl, hq, hs⟩
  have step : ∀ s ss', ss = s :: ss' → ∀ q' ≤ q + 1 + ss'.length, σ.fits (q' : ℤ) = true := fun s ss' e q' h => hq q' (by rw [e, List.length_cons]; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rintro s ss' e
  · exact h4
  · exact (hs s (e ▸ List.mem_cons_self)).1
  · exact ⟨rfl, step s ss' e, fun s' h' => hs s' (e ▸ List.mem_cons_of_mem _ h')⟩
  · exact step s ss' e _ (by omega)
  · rintro _ rfl _ ho f _ rfl t W rfl
    exact (hs s (e ▸ List.mem_cons_self)).2 f t W ho
  · intros
    exact ⟨rfl, step s ss' e, fun s' h' => hs s' (e ▸ List.mem_cons_of_mem _ h')⟩
  · intros
    exact step s ss' e _ (by omega)

theorem askRooms_safe (h4 : ∀ a, N4 a → E a) (h16 : ∀ a, N16 a → E a) {j : ℤ} {rs : List (DynLIS.CubeOuter.Room π τ)} {b : Found × Option Tip} (hs : ∀ ρ ∈ rs, Askable σ K d D5 D13 D17 j ρ) :
    O5.askRooms.Safe σ β π τ M R K d j rs b N0 D1 N2 D3 N4 D5 N6 N7 D8 N9 D10 N11 D12 D13 N14 D15 N16 D17 N18 N19 D20 N21 D22 N23 D24 D25 D26 D27 E := by
  refine ⟨fun j' rs _ => j' = j ∧ ∀ ρ ∈ rs, Askable σ K d D5 D13 D17 j ρ, ⟨rfl, hs⟩, ?_⟩
  rintro j rs b ⟨rfl, hs⟩
  refine ⟨?_, ?_, ?_⟩
  all_goals rintro ρ rs' rfl
  all_goals have h := hs ρ List.mem_cons_self
  · exact ⟨fun _ _ _ => h16, fun _ s e => h.short s e⟩
  · rintro _ _
    exact askLayers_safe h4 (fun q hq => h.count q (by omega)) h.long
  · intros
    exact ⟨rfl, fun ρ' h' => hs ρ' (List.mem_cons_of_mem _ h')⟩

/-- **Probe.** -/
theorem probe_safe (h4 : ∀ a, N4 a → E a) (h16 : ∀ a, N16 a → E a) {s : β} {j : ℤ} (hj : E j) (h26 : D26 s j) (hs : ∀ ρ ∈ (K.table.near s j).val, Askable σ K d D5 D13 D17 j ρ) :
    O5.probe.Safe σ β π τ M R K s d j N0 D1 N2 D3 N4 D5 N6 N7 D8 N9 D10 N11 D12 D13 N14 D15 N16 D17 N18 N19 D20 N21 D22 N23 D24 D25 D26 D27 E := by
  refine ⟨hj, h26, ?_⟩
  rintro _ _ _ rfl
  exact askRooms_safe h4 h16 hs

/-! ### A change of the profile that enters -/

section
variable (d d' D8 D20)

/-- The parts of the room `ρ` may be told that the profile changed in the interval `I`. -/
structure Shiftable (I : Jump) (ρ : DynLIS.CubeOuter.Room π τ) : Prop where
  long : ∀ s ∈ ρ.layers, D8 d d' I s
  short : ∀ s, ρ.short = some s → D20 d d' I s

end

section Shift

variable (h6 : ∀ a, N6 a → E a) (h7 : ∀ a, N7 a → E' a) (h18 : ∀ a, N18 a → E a) (h19 : ∀ a, N19 a → E' a) {G : β → Prop} (hG : ∀ s ρ, G s → D27 s ρ ∧ G (K.table.put s ρ).val) {I : Jump} {s : β}
include h6 h7 h18 h19 hG

/-- `G` is what the table needs for `put`, and keeps. -/
theorem shiftRooms_safe {skip : Option ℤ} {rs : List (DynLIS.CubeOuter.Room π τ)} (hs : ∀ ρ ∈ rs, Shiftable d d' D8 D20 I ρ) (g : G s) :
    O5.shiftRooms.Safe σ β π τ M R K d d' I skip rs s N0 D1 N2 D3 N4 D5 N6 N7 D8 N9 D10 N11 D12 D13 N14 D15 N16 D17 N18 N19 D20 N21 D22 N23 D24 D25 D26 D27 E E' := by
  refine ⟨fun I' _ rs s => I' = I ∧ (∀ ρ ∈ rs, Shiftable d d' D8 D20 I ρ) ∧ G s, ⟨rfl, hs, g⟩, ?_⟩
  rintro I skip rs s ⟨rfl, hs, g⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals rintro ρ rs' rfl _
  · exact ⟨rfl, fun ρ' h' => hs ρ' (List.mem_cons_of_mem _ h'), g⟩
  · have h := hs ρ List.mem_cons_self
    exact ⟨h6, h7, traverseL_safe σ h.long, fun _ _ _ => h18, fun _ _ _ => h19, fun _ s e => h.short s e⟩
  · rintro ρ' _; exact (hG s ρ' g).1
  · rintro ρ' _ _ rfl
    exact ⟨rfl, fun ρ' h' => hs ρ' (List.mem_cons_of_mem _ h'), (hG s ρ' g).2⟩

omit h6 h7 h18 h19 in
theorem shiftRooms_keeps (skip : Option ℤ) : ∀ (rs : List (DynLIS.CubeOuter.Room π τ)) (s : β), G s → G (O5.shiftRooms K d d' I skip rs s).val
  | [], _, g => g
  | ρ :: rs, s, g => by
    simp only [O5.shiftRooms, val_bind, val_ite]
    split_ifs
    · exact shiftRooms_keeps skip rs s g
    · exact shiftRooms_keeps skip rs _ (hG s _ g).2

theorem shift_safe (g : G s) (ha : D26 s I.first ∧ ∀ ρ ∈ (K.table.near s I.first).val, Shiftable d d' D8 D20 I ρ) (hb : ∀ b, I.stop = some b → D26 s b ∧ ∀ ρ ∈ (K.table.near s b).val, Shiftable d d' D8 D20 I ρ) :
    O5.shift.Safe σ β π τ M R K s d d' I N0 D1 N2 D3 N4 D5 N6 N7 D8 N9 D10 N11 D12 D13 N14 D15 N16 D17 N18 N19 D20 N21 D22 N23 D24 D25 D26 D27 E E' := by
  refine ⟨ha.1, ?_, fun b e => (hb b e).1, ?_⟩
  · rintro _ rfl
    exact shiftRooms_safe h6 h7 h18 h19 hG ha.2 g
  · rintro _ rfl _ rfl b e _ rfl
    exact shiftRooms_safe h6 h7 h18 h19 hG (hb b e).2 (shiftRooms_keeps hG _ _ _ g)

end Shift

/-! ### The search, and the whole change -/

theorem search_safe {F0 : ℤ → Prop} {F1 : (ℤ → Run Bool) → Prop} {s : β} {find : Finder} {I : Jump} (h1 : ∀ f, F1 f)
    (hp : ∀ j, F0 j → O5.probe.Safe σ β π τ M R K s d j N0 D1 N2 D3 N4 D5 N6 N7 D8 N9 D10 N11 D12 D13 N14 D15 N16 D17 N18 N19 D20 N21 D22 N23 D24 D25 D26 D27 E) :
    O5.search.Safe σ β π τ M R K s find d I N0 D1 N2 D3 N4 D5 N6 N7 D8 N9 D10 N11 D12 D13 N14 D15 N16 D17 N18 N19 D20 N21 D22 N23 D24 D25 D26 D27 F0 F1 E := by
  refine ⟨fun _ _ _ => hp, h1 _, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _; exact hp
  · intro _ _ _ _ _ _; exact h1 _

end RangeLIS.Machine.CubeSafe.Calm
