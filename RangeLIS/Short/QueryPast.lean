import RangeLIS.Short.QueryBuild

/-!
# lem:query: the finished periods

**Paper:** `lem:query`: "The change of `fl(x,·)` from `τ₁` to the last save is a sum of the changes in complete periods, and those are finished: a period with `k_f ≥ 1` events is a sum of `k_f` signed patches and is prepared by lem:signed."

* `Past`: the layers of one term in the complete periods between the dates `u₀` and `u`, the latest first.  As `k_f` we take the number of all events in the period, so `k_f ≥ 1` also if none concerns the term.
* **`told_head`**: the first layer; `past_tail`: the others.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open Pass (Term)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve (Exact Masks full matSum countSum)
open RangeLIS.Curve.Ind (Truth Place)

variable {W : Truth} {I : Place} {t : Term} {ω : ℕ}

/-- A finished layer in the period from `u` to `D`. -/
structure Done (W : Truth) (I : Place) (t : Term) (ω u D : ℕ) (l : LayerView) : Prop where
  fst : Exact l.fst.flat (full t.X₀ t.X₁ 1 l.W) (fun x p => (l.at_ W I D).fl x p - (l.at_ W I u).fl x p) ω
  snd : Exact l.snd.flat (full 1 l.W t.C₀ t.C₁) (fun p z => (l.at_ W I D).sl p z - (l.at_ W I u).sl p z) ω
  one : Masks (full t.X₀ t.X₁ 1 l.W) (D - u) fun x p => (l.at_ W I D).fl x p - (l.at_ W I u).fl x p
  two : Masks (full 1 l.W t.C₀ t.C₁) (D - u) fun p z => (l.at_ W I D).sl p z - (l.at_ W I u).sl p z

/-- **The complete periods** from `u₀` to `u`; `pss` are the pivots of the layers. -/
inductive Past (W : Truth) (I : Place) (t : Term) (ω : ℕ) (pss : List (Array PaperText.Below.Pt)) (u₀ : ℕ) : ℕ → List (List LayerView) → Prop
  | nil : Past W I t ω pss u₀ u₀ []
  | cons {u D : ℕ} {ls : List LayerView} {Hs : List (List LayerView)} : Past W I t ω pss u₀ u Hs → u < D → ls.map LayerView.ps = pss → (∀ l ∈ ls, Done W I t ω u D l) → Past W I t ω pss u₀ D (ls :: Hs)

theorem Past.dates {pss : List (Array PaperText.Below.Pt)} {u₀ u : ℕ} {Hs : List (List LayerView)} (h : Past W I t ω pss u₀ u Hs) : u₀ ≤ u ∧ Hs.length ≤ u - u₀ := by
  induction h with
  | nil => exact ⟨le_rfl, by simp⟩
  | cons _ h1 _ _ ih => rw [List.length_cons]; omega

theorem past_tail {p : Array PaperText.Below.Pt} {pss : List (Array PaperText.Below.Pt)} {u₀ u : ℕ} {Hs : List (List LayerView)} (h : Past W I t ω (p :: pss) u₀ u Hs) : Past W I t ω pss u₀ u (Hs.map List.tail) := by
  induction h with
  | nil => exact .nil
  | cons _ h1 h2 h3 ih =>
    exact .cons ih h1 (by rw [List.map_tail, h2]; rfl) fun l hl => h3 l (List.mem_of_mem_tail hl)

theorem told_nil (S : BelowHalf.Meet.Shape) (B : Mat) (ω c : ℕ) : Told S B B ω c [] := ⟨[], .nil, by simp [countSum], fun p j _ => by simp [matSum]⟩

theorem told_cons {S : BelowHalf.Meet.Shape} {B₀ B₁ B : Mat} {c k c' : ℕ} {ts : List Curve.BoxTest} {t : Curve.BoxTest} (h : Told S B₀ B₁ ω c ts) (h1 : Exact t S (fun p j => B p j - B₁ p j) ω)
    (h2 : Masks S k fun p j => B p j - B₁ p j) (h3 : 1 ≤ k) (h4 : k + c ≤ c') : Told S B₀ B ω c' (t :: ts) := by
  obtain ⟨Ds, a, b, e⟩ := h
  refine ⟨(fun p j => B p j - B₁ p j, k) :: Ds, .cons ⟨h1, h2, h3⟩ a, ?_, fun p j f => ?_⟩
  · unfold countSum at b ⊢; rw [List.map_cons, List.sum_cons]; show k + _ ≤ _; omega
  · have := e p j f
    unfold matSum at this ⊢
    rw [List.map_cons, List.sum_cons]
    show B p j = B₀ p j + (B p j - B₁ p j + _)
    omega

/-- **The first layer.** -/
theorem told_head {l d : LayerView} {pss : List (Array PaperText.Below.Pt)} {u₀ u : ℕ} {Hs : List (List LayerView)} (h : Past W I t ω (l.ps :: pss) u₀ u Hs) :
    Told (full t.X₀ t.X₁ 1 l.W) (l.at_ W I u₀).fl (l.at_ W I u).fl ω (u - u₀) ((Hs.map fun h => h.headD d).map fun h => h.fst.flat) ∧
      Told (full 1 l.W t.C₀ t.C₁) (l.at_ W I u₀).sl (l.at_ W I u).sl ω (u - u₀) ((Hs.map fun h => h.headD d).map fun h => h.snd.flat) := by
  induction h with
  | nil => exact ⟨told_nil _ _ _ _, told_nil _ _ _ _⟩
  | @cons u D ls Hs h0 h1 h2 h3 ih =>
    have := h0.dates.1
    match ls, h2 with
    | l' :: ls, h2 =>
      have e : l'.ps = l.ps := (List.cons.inj h2).1
      have g := h3 l' List.mem_cons_self
      obtain ⟨g1, g2, g3, g4⟩ := g
      rw [W_eq e, at_eq e, at_eq e] at g1 g2 g3 g4
      exact ⟨told_cons ih.1 g1 g3 (by omega) (by omega), told_cons ih.2 g2 g4 (by omega) (by omega)⟩

/-- A layer of a view after `finish`. -/
theorem done_of {l : LayerView} {u D κ cφ cρ k : ℕ} (g : l.Good W I u D ω κ cφ cρ True t k) (hk : k ≤ D - u) : Done W I t ω u D l :=
  ⟨g.fst.flat trivial, g.snd.flat trivial, (g.fst.path.more hk).masks, (g.snd.path.more hk).masks⟩

end RangeLIS.Short.Query
