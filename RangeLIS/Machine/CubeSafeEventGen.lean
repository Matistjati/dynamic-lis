import RangeLIS.Machine.CubeOwn

/-!
# The conditions of the outer layers: the local event O6, for any parts

As `CubeSafeCalmGen.lean` for O5. `O6.bothS`, `O6.searchS`, `O6.finishS` work with any kit: a table, layers, short windows. In the condition of such a program every operation of the kit has a domain `D…`, and every function that is
given to it has a domain `N…`, where the operation asks it. Here: the condition holds if the operations are asked inside of their domains.

* `both_safe`: a point changes its rooms, the two blocks are made.
* `search_safe`, `finish_safe`: the search, for any `Look`. `Seen P E` says what is needed: the finder returns only numbers in `P`, both blocks can be probed wherever a test may be asked, and the sum `W + half` of a tip that was found fits.
  The search adds nothing else, and it stays at numbers in `P`.

NOT said here: that the parts of `cubeSpace` are inside; that is `CubeSafeEvent.lean`. Nothing is said about the answers.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe.Event

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open C.DynLIS.CubeOuter

/-! ### The two blocks -/

section Both

variable {σ : Setting} {β π τ : Type} {M R : ℕ} {K : O6.Kit β π τ M R} {d : ℤ → Run ℤ}
  {N0 : Shared.Scale M → Fin R → Prop} {N1 : ℤ → Prop} {D2 : Tape (Shared.Scale M) R → (ℤ → Run ℤ) → List Point → Prop} {N3 : ℤ → Prop} {D4 : β → (ℤ → Run ℤ) → ℤ → Prop} {D5 : β → ℤ → Prop}
  {N6 : (ℤ → Run Bool) → Prop} {N7 N8 : ℤ → Prop} {D9 : β → Finder → (ℤ → Run ℤ) → (ℤ → Run ℤ) → Jump → Prop} {D10 : β → ℤ → Prop} {N11 : (ℤ → Run Bool) → Prop} {N12 : ℤ → Prop}
  {D13 : β → Finder → (ℤ → Run ℤ) → Point → Bool → Prop} {D14 : List (DynLIS.CubeOuter.Room π τ) → Prop} {D15 : β → ℤ → Prop} {D16 : β → DynLIS.CubeOuter.Room π τ → Prop} {N17 : ℤ → Prop}
  {D18 : (ℤ → Run ℤ) → Win → List Point → List ℤ → List Point → Prop} {N19 : ℤ → Prop} {D20 : (ℤ → Run ℤ) → π → ℤ → Prop} {N21 N22 : ℤ → Prop} {D23 : (ℤ → Run ℤ) → (ℤ → Run ℤ) → Jump → π → Prop} {N24 : ℤ → Prop}
  {D25 : (ℤ → Run ℤ) → ℤ → π → Prop} {N26 : ℤ → Prop} {D27 : (ℤ → Run ℤ) → Point → Bool → π → Prop} {D28 : π → ℕ → ℤ → Prop} {N29 : ℤ → Prop} {D30 : (ℤ → Run ℤ) → Win → List Point → List ℤ → List Point → Prop}
  {N31 : ℤ → Prop} {D32 : (ℤ → Run ℤ) → τ → ℤ → Prop} {N33 N34 : ℤ → Prop} {D35 : (ℤ → Run ℤ) → (ℤ → Run ℤ) → Jump → τ → Prop} {N36 : ℤ → Prop} {D37 : (ℤ → Run ℤ) → ℤ → τ → Prop} {N38 : ℤ → Prop}
  {D39 : (ℤ → Run ℤ) → Point → Bool → τ → Prop} {E : ℤ → Prop}

/-- `G` is what the table needs for `put`, and keeps. -/
theorem puts_safe {G : β → Prop} (hG : ∀ s ρ, G s → D16 s ρ ∧ G (K.table.put s ρ).val) {s : β} (g : G s) (rs : List (DynLIS.CubeOuter.Room π τ)) :
    O6.putsS.Safe σ β π τ M R K s rs N0 N1 D2 N3 D4 D5 N6 N7 N8 D9 D10 N11 N12 D13 D14 D15 D16 N17 D18 N19 D20 N21 N22 D23 N24 D25 N26 D27 D28 N29 D30 N31 D32 N33 N34 D35 N36 D37 N38 D39 :=
  ⟨fun s _ => G s, g, fun s _ g => ⟨fun ρ _ _ => (hG s ρ g).1, fun ρ _ _ _ e => e ▸ (hG s ρ g).2⟩⟩

variable (h24 : ∀ a, N24 a → E a) (h26 : ∀ a, N26 a → E a) (h36 : ∀ a, N36 a → E a) (h38 : ∀ a, N38 a → E a) {z : Point} {add : Bool} {s : β}
include h24 h26 h36 h38

/-- **Both blocks.** `hr`: the parts of each room that is read may get a row for the value of the point, and then be changed. -/
theorem both_safe {G : β → Prop} (hG : ∀ s ρ, G s → D16 s ρ ∧ G (K.table.put s ρ).val) (g : G s) (h15 : D15 s z.2)
    (hr : ∀ ρ ∈ (K.table.near s z.2).val, O6.holds ρ.win z.2 = true → ((∀ x ∈ ρ.layers, D25 d z.2 x) ∧ ∀ x, ρ.short = some x → D37 d z.2 x) ∧
      (∀ x ∈ (O6.admitS K d z.2 ρ).val.layers, D27 d z add x) ∧ ∀ x, (O6.admitS K d z.2 ρ).val.short = some x → D39 d z add x) :
    O6.bothS.Safe σ β π τ M R K s d z add N0 N1 D2 N3 D4 D5 N6 N7 N8 D9 D10 N11 N12 D13 D14 D15 D16 N17 D18 N19 D20 N21 N22 D23 N24 D25 N26 D27 D28 N29 D30 N31 D32 N33 N34 D35 N36 D37 N38 D39 E := by
  refine ⟨h15, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ _
    exact filterL_safe σ fun _ _ => trivial
  · rintro _ rfl _ rfl
    refine traverseL_safe σ fun ρ hρ => ?_
    rw [val_filterL] at hρ
    obtain ⟨h1, h2⟩ := (hr ρ (List.mem_filter.1 hρ).1 (List.mem_filter.1 hρ).2).1
    exact ⟨h24, traverseL_safe σ h1, fun _ _ _ => h36, fun x e _ => h2 x e⟩
  · rintro _ rfl _ rfl _ rfl
    refine traverseL_safe σ fun ρ' h' => ?_
    rw [val_traverseL] at h'
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 h'
    rw [val_filterL] at hρ
    obtain ⟨h1, h2⟩ := (hr ρ (List.mem_filter.1 hρ).1 (List.mem_filter.1 hρ).2).2
    exact ⟨h26, traverseL_safe σ h1, fun _ _ => mapL_safe σ fun _ _ => trivial, fun _ _ => mapL_safe σ fun _ _ => trivial, fun _ _ => mapL_safe σ fun _ _ => trivial, fun _ _ _ => h38, fun x e _ => h2 x e⟩
  · intros; exact mapL_safe σ fun _ _ => trivial
  · intros; exact mapL_safe σ fun _ _ => trivial
  · intros; exact mapL_safe σ fun _ _ => trivial
  · intros; exact puts_safe hG g _
  · intros; exact puts_safe hG g _

end Both

/-! ### The search -/

section Search

variable {σ : Setting} {F0 : ℤ → Prop} {F1 : (ℤ → Run Bool) → Prop} {L2 L3 : ℤ → Prop} {L4 : Tip → ℤ → Prop} {L5 : Tip → Prop} {P : ℤ → Prop} {E : O6.Look} {y : ℤ}

/-- What the search needs of the finder (`F0`: where a test may be asked) and of the two blocks. -/
structure Seen (σ : Setting) (F0 : ℤ → Prop) (F1 : (ℤ → Run Bool) → Prop) (L2 L3 : ℤ → Prop) (L4 : Tip → ℤ → Prop) (L5 : Tip → Prop) (P : ℤ → Prop) (E : O6.Look) : Prop where
  find : ∀ f, F1 f
  near : ∀ f v, (E.find f).val = some v → P v
  low : ∀ v, P v → F0 v
  lo : ∀ v, F0 v → L2 v
  up : ∀ v, F0 v → L3 v
  half : ∀ q u v, F0 q → F0 v → (E.lo q).val.2 = some u → L4 u v ∧ σ.fits (u.W + (E.half u v).val) = true
  gain : ∀ u, L5 u

variable (S : Seen σ F0 F1 L2 L3 L4 L5 P E)
include S

theorem test_safe {o : Option ℤ} (h : ∀ v, o = some v → P v) : O6.testS.Safe σ E o F0 F1 L2 L3 L4 L5 := fun v e => ⟨S.lo v (S.low v (h v e)), S.up v (S.low v (h v e))⟩

theorem band_safe (b : Band) : O6.bandS.Safe σ E b F0 F1 L2 L3 L4 L5 :=
  ⟨fun _ _ _ v hv _ _ _ => S.up v hv, S.find _, fun _ e => test_safe S fun v h => S.near _ v (e ▸ h)⟩

omit S in
theorem first_safe {α : Type} {f : α → Run (Option ℤ)} {l : List α} {D : α → Prop} (h : ∀ x ∈ l, D x) : O6.firstS.Safe σ α f l D :=
  ⟨fun l => ∀ x ∈ l, D x, h, fun _ h => ⟨fun x _ e => h x (e ▸ List.mem_cons_self), fun _ _ e x hx => h x (e ▸ List.mem_cons_of_mem _ hx)⟩⟩

theorem gainKey_near (o : Option Jump) (q v : ℤ) (h : (O6.gainKeyS E.find o q).val = some v) : P v := by
  cases o with
  | none => exact absurd h (by simp [O6.gainKeyS])
  | some I => exact S.near _ v h

/-- The walk goes on at a number that the finder returned. -/
theorem step_near {q q' : ℤ} (h : (O6.stepS E y q).val = .go q') : P q' := by
  have go : ∀ (o : Option ℤ), (∀ v, o = some v → P v) → O6.goOn o = .go q' → P q' := fun o ho e => by
    cases o with
    | none => exact absurd e (by simp [O6.goOn])
    | some v => obtain rfl := O6.Next.go.inj e; exact ho v rfl
  simp only [O6.stepS, val_bind, val_ite] at h
  split_ifs at h
  · split at h
    · split at h
      · exact nomatch (show O6.Next.stop = .go q' from h)
      · exact go _ (S.near _) h
    · split at h
      · exact nomatch (show O6.Next.stop = .go q' from h)
      · simp only [val_bind] at h
        split at h
        · exact nomatch (show O6.Next.hit _ = .go q' from h)
        · exact go _ (S.near _) h

theorem step_safe {q : ℤ} (hq : P q) : O6.stepS.Safe σ E y q F0 F1 L2 L3 L4 L5 := by
  have h0 := S.low q hq
  refine ⟨S.lo q h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl _ u e _ _ _ v hv
    have h := S.half q u v h0 hv e
    exact ⟨fun _ _ => S.lo v hv, fun _ _ => h.1, fun _ _ _ e => e ▸ h.2⟩
  · intros; exact S.find _
  · intros; exact ⟨fun _ _ _ _ _ _ _ => S.find _, S.find _⟩
  · intros; exact S.gain _
  · intros; exact fun _ _ => S.find _
  · rintro _ _ _ u _ _ _ _ rfl o' _ _ rfl
    refine first_safe fun o ho => test_safe S fun v e => ?_
    subst e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with h | h | h
    · obtain rfl := Option.some.inj h; exact hq
    · exact S.near _ v h.symm
    · exact gainKey_near S _ _ v h.symm
  · intros; exact S.find _

/-- **The search** for a key that grew, from a value `y` in `P`. -/
theorem search_safe (fuel : ℕ) (hy : P y) : O6.searchS.Safe σ E fuel y F0 F1 L2 L3 L4 L5 :=
  ⟨first_safe fun _ _ => first_safe fun b _ => band_safe S b, fun _ q => P q, hy, fun _ _ hq => ⟨fun _ _ => step_safe S hq, fun _ _ _ e _ e' => step_near S (e ▸ e')⟩⟩

/-- **The ends of the interval** of the keys that grew. -/
theorem finish_safe (o : Option ℤ) : O6.finishS.Safe σ E o F0 F1 L2 L3 L4 L5 := by
  refine ⟨?_, fun _ _ => S.find _, ?_, fun _ _ => S.find _⟩ <;>
  · intro _ _ _ _ _ v hv _ _ _
    exact ⟨S.lo v hv, S.up v hv⟩

end Search

end RangeLIS.Machine.CubeSafe.Event
