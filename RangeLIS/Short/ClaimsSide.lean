import RangeLIS.Short.ClaimsCalcDefs

/-!
# Short proof, contract 7b: small facts about helpers

`Side.Good.path` speaks only of the entries of the shape (`Curve.Low.Near`).  What one needs of it:

| need | here |
|---|---|
| both matrices are ordered | `Side.Good.rising` |
| the change is `k` signed masks | `Side.Good.path.masks` (`Near.masks`) |
| a real `Path`, for `k ≥ 1` | `Side.Good.path_pos` |
| a real `Path` for any `k`, to another matrix with the same entries | `Side.Good.cast` |
| other matrices with the same entries | `Side.Good.congr'` |
| larger numbers | `Side.Good.larger` |

**`…Good.open_`**: a helper, a term, a view, all parts that are right as *finished* ones (`fin = True`) are right as unfinished ones: `LegKit.advance` supplies `True`, `thm_calc` wants `False`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf.Meet (Mat Shape Rising)
open RangeLIS.Curve (Path full Entry Exact)
open RangeLIS.Curve.Low (Near OneStep.congr Path.start rising_congr mono_full)
open RangeLIS.Curve.Ind (Truth Place)

/-- A path of at least one step may end in any matrix with the same entries. -/
theorem near_path {S : Shape} {k : ℕ} {A B : Mat} (hS : ∀ i i', S.Row i → S.Row i' → i ≤ i' → S.adm i ≤ S.adm i') (h : Near S k A B) (hk : 1 ≤ k) : Path S k A B := by
  obtain ⟨N, p, e⟩ := h
  cases p with
  | refl _ => omega
  | step p o r => exact .step p (OneStep.congr o (fun _ _ _ => rfl) fun p j f => (e p j f).symm) (rising_congr r (fun p j f => (e p j f).symm) hS)

theorem near_rising {S : Shape} {k : ℕ} {A B : Mat} (hS : ∀ i i', S.Row i → S.Row i' → i ≤ i' → S.adm i ≤ S.adm i') (h : Near S k A B) : Rising S A ∧ Rising S B := by
  obtain ⟨N, p, e⟩ := h
  exact ⟨p.rising.1, rising_congr p.rising.2 (fun p j f => (e p j f).symm) hS⟩

theorem near_congr {S : Shape} {k : ℕ} {A B A' B' : Mat} (hS : ∀ i i', S.Row i → S.Row i' → i ≤ i' → S.adm i ≤ S.adm i') (h : Near S k A B) (e : ∀ p j, S.Feas p j → A' p j = A p j) (e' : ∀ p j, S.Feas p j → B' p j = B p j) :
    Near S k A' B' := by
  obtain ⟨N, p, q⟩ := h
  obtain ⟨N', p', q'⟩ := Path.start hS p e
  exact ⟨N', p', fun p j f => ((q' p j f).trans (q p j f)).trans (e' p j f).symm⟩

namespace Side.Good
variable {s : Side} {S : Shape} {A B A' B' : Mat} {k ω κ φ ρ ω' κ' φ' ρ' : ℕ} {fin : Prop} {r₀ r₁ c₀ c₁ : ℤ}

theorem open_ (h : s.Good S A B k ω κ φ ρ True) : s.Good S A B k ω κ φ ρ False := ⟨h.old, h.path, h.diff, False.elim, False.elim⟩

theorem larger (h : s.Good S A B k ω κ φ ρ fin) (h1 : ω ≤ ω') (h2 : κ ≤ κ') (h3 : φ ≤ φ') (h4 : ρ ≤ ρ') : s.Good S A B k ω' κ' φ' ρ' fin where
  old p z f := (h.old p z f).imp id fun q => q.trans h1
  path := h.path
  diff := ⟨fun l a b => (h.diff.points l a b).imp id fun q => q.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h2) h4),
    fun l a b => (h.diff.test l a b).imp id fun q => ⟨q.1.trans h3, q.2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h2) h4)⟩⟩
  new e p z f := (h.new e p z f).imp id fun q => q.trans h1
  flat e b hb := (h.flat e b hb).imp id fun q => q.trans h1

theorem rising (h : s.Good (full r₀ r₁ c₀ c₁) A B k ω κ φ ρ fin) : Rising (full r₀ r₁ c₀ c₁) A ∧ Rising (full r₀ r₁ c₀ c₁) B := near_rising (fun _ _ _ _ _ => le_rfl) h.path

theorem path_pos (h : s.Good (full r₀ r₁ c₀ c₁) A B k ω κ φ ρ fin) (hk : 1 ≤ k) : Path (full r₀ r₁ c₀ c₁) k A B := near_path (fun _ _ _ _ _ => le_rfl) h.path hk

/-- Other matrices with the same entries. -/
theorem congr' (h : s.Good (full r₀ r₁ c₀ c₁) A B k ω κ φ ρ fin) (e : ∀ p j, (full r₀ r₁ c₀ c₁).Feas p j → A' p j = A p j) (e' : ∀ p j, (full r₀ r₁ c₀ c₁).Feas p j → B' p j = B p j) :
    s.Good (full r₀ r₁ c₀ c₁) A' B' k ω κ φ ρ fin where
  old p z f := by have := h.old p z f; rwa [← e p z f] at this
  path := near_congr (fun _ _ _ _ _ => le_rfl) h.path e e'
  diff := h.diff.congr fun p z f => by beta_reduce; rw [e p z f, e' p z f]
  new q p z f := by have := h.new q p z f; rwa [← e' p z f] at this
  flat q b hb := by
    obtain ⟨h1, h2⟩ := h.flat q b hb
    refine ⟨fun c => (h1 c).trans ⟨fun a p x m => ?_, fun a p x m => ?_⟩, h2⟩ <;>
      · have := a p x m
        have f := hb.2 p x m
        beta_reduce at this ⊢
        first | rwa [e p x f, e' p x f] | rwa [e p x f, e' p x f] at this

/-- **For any `k` there is a real path**, to a matrix with the entries of `B`, and the helper is right for it, too. -/
theorem cast (h : s.Good (full r₀ r₁ c₀ c₁) A B k ω κ φ ρ fin) : ∃ N, Path (full r₀ r₁ c₀ c₁) k A N ∧ (∀ p j, (full r₀ r₁ c₀ c₁).Feas p j → N p j = B p j) ∧ s.Good (full r₀ r₁ c₀ c₁) A N k ω κ φ ρ fin := by
  obtain ⟨N, p, e⟩ := h.path
  exact ⟨N, p, e, h.congr' (fun _ _ _ => rfl) e⟩
end Side.Good

/-! ### Finished parts are right as unfinished ones -/

section
variable {W : Truth} {I : Place} {u D ω κ cφ cρ k : ℕ}

theorem LayerView.Good.open_ {l : LayerView} {t : Pass.Term} (h : l.Good W I u D ω κ cφ cρ True t k) : l.Good W I u D ω κ cφ cρ False t k := ⟨h.marks, h.up, h.inside, h.fst.open_, h.snd.open_⟩

theorem TermView.Good.open_ {τ : TermView} (h : τ.Good W I u D ω κ cφ cρ True) : τ.Good W I u D ω κ cφ cρ False :=
  ⟨h.box, h.kind, fun s e => (h.ord s e).open_, fun ls e => by obtain ⟨a, b, c, d, r⟩ := h.high ls e; exact ⟨a, b, c, fun l m => (d l m).open_, r⟩, h.thin, h.size⟩

theorem GView.Good.open_ {V : GView} {Dom : ℤ → ℤ → Prop} {src : List PaperText.Below.Pt} {i₀ : ℤ} (h : V.Good W I u D ω κ cφ cρ True Dom src i₀) : V.Good W I u D ω κ cφ cρ False Dom src i₀ :=
  ⟨h.all, fun j => ⟨(h.term j).1, (h.term j).2.1, fun τ e => ((h.term j).2.2 τ e).open_⟩, h.part, h.only, h.tree, h.ends, h.sites, h.marked, h.legs.open_⟩

theorem Parts.Good.open_ {X : Parts} {C : Calc} {src : ℕ → List PaperText.Below.Pt} (h : X.Good C W u D ω κ cφ cρ True src) : X.Good C W u D ω κ cφ cρ False src :=
  ⟨fun f a b => (h.group f a b).open_, fun f a => (h.enter f a).open_⟩
end

end RangeLIS.Short
