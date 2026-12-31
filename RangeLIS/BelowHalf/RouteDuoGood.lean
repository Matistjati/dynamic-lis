module

public import RangeLIS.BelowHalf.RouteAge
public import RangeLIS.BelowHalf.RouteDuoList

/-!
# Marks on two levels: the invariant

* `Level`: the inner family of a main piece `(a, b]`: a right family for the marks strictly inside and the points of the piece, with a cut at every mark.
* **`Duo.Is`**: the main family is right for all marks and points, and every main piece has its inner family. **`Duo.Is.read`**: the last vectors of the main family.
* `Duo.Young`: all pieces are younger than `T`. `Duo.Small h`: fewer than `h` marks and at most `h` pieces inside of a main piece. `Duo.debt`: the potential, the price of one new installation
  times the age, for all pieces of both levels.
* **`Duo.Is.idle`**: a phase with its point outside of the span.

`Slab.cols`: the columns of a piece. No operation changes them (`push_cols`); so the pairs of a main piece and its inner family stay.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open Piece (Turns)
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Point → List Point → Prop} {n T κ : ℕ}
  {x₀ X lo hi : ℤ} {N N' : Past} {𝓕 : Set Frame} {ps Z Z' : List Point}

/-! ### Columns -/

def Slab.cols (s : Slab γ) : ℤ × ℤ := (s.a, s.b)

/-- The columns of the pieces between the cuts `bs` after `x`. -/
def pieces : ℤ → List ℤ → List (ℤ × ℤ)
  | _, [] => []
  | x, b :: bs => (x, b) :: pieces b bs

theorem install_cols (mk : ℕ → Point → ℤ → Steps ρ) : ∀ (bs : List ℤ) (x : ℤ) (Z : List Point), (install K mk lo hi ps x bs Z).val.1.map Slab.cols = pieces x bs
  | [], _, _ => rfl
  | b :: bs, x, Z => by simp only [install, val_bind, val_pure, List.map_cons, install_cols mk bs b, pieces]; rfl

theorem build_cols (mk : ℕ → Point → ℤ → Steps ρ) (bs : List ℤ) : (Family.build K mk lo hi x₀ bs ps Z).val.slabs.map Slab.cols = pieces x₀ bs := install_cols mk bs x₀ Z

theorem editSlabs_cols (z : Point) (up : Bool) : ∀ ss : List (Slab γ), (editSlabs K z up ss).val.1.map Slab.cols = ss.map Slab.cols
  | [] => rfl
  | s :: ss => by
    by_cases c : s.b < z.1
    · simp only [editSlabs, c, ↓reduceIte, val_bind, val_pure, List.map_cons, editSlabs_cols z up ss]
    · simp only [editSlabs, c, ↓reduceIte, val_bind, val_pure, List.map_cons]; rfl

theorem edit_cols (R : Family ρ γ ν) (z : Point) (up : Bool) (es : List Wave) : (R.edit K z up es).val.1.slabs.map Slab.cols = R.slabs.map Slab.cols := by
  have h := editSlabs_cols (K := K) z up R.slabs
  simp only [Family.edit, val_bind]
  split
  · exact h
  · exact h

theorem refresh_cols (m : ℕ) : ∀ (ss : List (Slab γ)) (Ls : List (Line ρ γ ν)), (refresh K lo hi m ss Ls).val.1.map Slab.cols = ss.map Slab.cols
  | [], _ => rfl
  | s :: ss, Ls => by
    by_cases c : m ≤ s.age
    · simp only [refresh, c, ↓reduceIte, val_bind, val_pure, List.map_cons, refresh_cols m ss Ls]; rfl
    · simp only [refresh, c, ↓reduceIte, val_bind, val_pure, List.map_cons, refresh_cols m ss Ls]

theorem push_cols (R : Family ρ γ ν) (z : Point) (up : Bool) (es : List Wave) : (R.push K T z up es).val.1.slabs.map Slab.cols = R.slabs.map Slab.cols := by
  simp only [Family.push, val_bind, val_pure]
  exact (refresh_cols T _ _).trans (edit_cols R z up es)

/-- What holds for all columns holds for all pieces with these columns. -/
theorem all_cols {P : ℤ → ℤ → Prop} {ss ss' : List (Slab γ)} (e : ss'.map Slab.cols = ss.map Slab.cols) (h : ∀ s ∈ ss, P s.a s.b) : ∀ s ∈ ss', P s.a s.b := fun s hs => by
  have : s.cols ∈ ss.map Slab.cols := by rw [← e]; exact List.mem_map_of_mem hs
  obtain ⟨t, ht, e'⟩ := List.mem_map.1 this
  have h1 : t.a = s.a := congrArg Prod.fst e'
  have h2 : t.b = s.b := congrArg Prod.snd e'
  rw [← h1, ← h2]; exact h t ht

theorem match_cols {β : Type} {P : ℤ → ℤ → β → Prop} {ss : List (Slab γ)} {l : List β} : Match (fun s x => P s.a s.b x) ss l ↔ Match (fun (c : ℤ × ℤ) x => P c.1 c.2 x) (ss.map Slab.cols) l :=
  (List.forall₂_map_left_iff (f := Slab.cols) (R := fun (c : ℤ × ℤ) x => P c.1 c.2 x)).symm

/-! ### The invariant -/

/-- The inner family of the main piece `(a, b]`. -/
structure Level (V : KitInv ρ γ τ ν) (n T : ℕ) (lo hi : ℤ) (N : Past) (𝓕 : Set Frame) (ps Z : List Point) (a b : ℤ) (F : Family ρ γ ν) : Prop where
  is : F.Is V n T a b lo hi N (within a b 𝓕) (inside a b ps) ((Frame.mk a b lo hi).box Z)
  cut : ∀ s ∈ F.slabs, ∀ p ∈ ps, ¬ (s.a < p.1 ∧ p.1 < s.b)

/-- **Both levels are right** for the marks `ps` and the points `Z`. -/
structure Duo.Is (V : KitInv ρ γ τ ν) (n T : ℕ) (x₀ X lo hi : ℤ) (N : Past) (𝓕 : Set Frame) (ps Z : List Point) (D : Duo ρ γ ν) : Prop where
  main : D.main.Is V n T x₀ X lo hi N 𝓕 ps Z
  inner : Match (fun s F => Level V n T lo hi N 𝓕 ps Z s.a s.b F) D.main.slabs D.inner

/-- All pieces are younger than `T`. -/
def Duo.Young (T : ℕ) (D : Duo ρ γ ν) : Prop := (∀ s ∈ D.main.slabs, s.age < T) ∧ ∀ F ∈ D.inner, ∀ s ∈ F.slabs, s.age < T

/-- Fewer than `h` marks and at most `h` pieces inside of every main piece. -/
def Duo.Small (h : ℕ) (D : Duo ρ γ ν) : Prop := ∀ F ∈ D.inner, F.lines.length < h ∧ F.slabs.length ≤ h

theorem Duo.Small.mono {h h' : ℕ} {D : Duo ρ γ ν} (H : D.Small h) (hh : h ≤ h') : D.Small h' := fun F hF => ⟨(H F hF).1.trans_le hh, (H F hF).2.trans hh⟩

/-- What the edits since the last installations have put aside for one family, times `T`. -/
def Family.debt (κ T : ℕ) (F : Family ρ γ ν) : ℕ := fresh κ T F.lines.length F.slabs.length * ages F.slabs

def Duo.debt (κ T : ℕ) (D : Duo ρ γ ν) : ℕ := D.main.debt κ T + (D.inner.map (Family.debt κ T)).sum

/-- **Reading a last vector.** -/
theorem Duo.Is.read (G : K.Good V cov n T κ) {D : Duo ρ γ ν} (H : D.Is V n T x₀ X lo hi N 𝓕 ps Z) (hZ : Sorted Z) {L : Line ρ γ ν} (hL : L ∈ D.main.lines) {j : ℤ} (h1 : L.src.2 ≤ j)
    (h2 : j ≤ hi) : (K.rd L.run.out j).val = strip Z L.src.1 X L.src.2 j ∧ (K.rd L.run.out j).cost ≤ κ := H.main.read G hZ hL h1 h2

/-! ### Phases elsewhere -/

theorem match_mem {α β : Type} {R S : α → β → Prop} : ∀ {l : List α} {l' : List β}, Match R l l' → (∀ a b, a ∈ l → b ∈ l' → R a b → S a b) → Match S l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, H => .cons (H _ _ (by simp) (by simp) h) (match_mem t fun a b ha hb => H a b (by simp [ha]) (by simp [hb]))

/-- A phase that has no point in the piece. -/
theorem Level.off {z : Point} {a b : ℤ} {F : Family ρ γ ν} (H : Level V n T lo hi N 𝓕 ps Z a b F) (hN : Passes 𝓕 z N N') (hz : ¬ (Frame.mk a b lo hi).Has z)
    (e : (Frame.mk a b lo hi).box Z' = (Frame.mk a b lo hi).box Z) : Level V n T lo hi N' 𝓕 ps Z' a b F where
  is := by rw [e]; exact H.is.idle hN.sub hz
  cut := H.cut

/-- **A phase with no point in the span** leaves both levels right. -/
theorem Duo.Is.idle {D : Duo ρ γ ν} (H : D.Is V n T x₀ X lo hi N 𝓕 ps Z) {z : Point} (hN : Passes 𝓕 z N N') (hz : ¬ (lo < z.2 ∧ z.2 ≤ hi)) : D.Is V n T x₀ X lo hi N' 𝓕 ps Z where
  main := H.main.idle hN fun h => hz h.2
  inner := match_mem H.inner fun _ _ _ _ h => h.off hN (fun h => hz h.2) rfl

end RangeLIS.BelowHalf.Route
