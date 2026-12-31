import RangeLIS.Short.ClaimsLives
import RangeLIS.Curve.THClose
import RangeLIS.Curve.KPickRow

/-!
# Short proof, leg calculations, 2: a view at other dates, and a still view

**Paper:** `sec:helpers`: "If `k_c = 0`, nothing has changed, and we need no helper."

* `pop_flat`: no event, the same points.
* `GView.Good.move`: a view is right for all dates with the same points and the same events in between.
* `GView.Good.quiet`: without events the still view is right, with every price `≥ 1`, as a finished one.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Curve (Screen Path Exact calmScreen)
open RangeLIS.Curve.Ind (Truth Place)

variable {W : Truth} {J : Place} {b u u' D D' ω κ cφ cρ : ℕ} {fin : Prop}

theorem pop_flat (hW : W.Ok b) {v : ℕ} (h : u ≤ v) (e : J.own W u v = []) : J.pop W u = J.pop W v := by
  induction v, h using Nat.le_induction with
  | base => rfl
  | succ v h ih =>
    rw [Place.own_split h (Nat.le_succ v), List.append_eq_nil_iff] at e
    rw [ih e.1]
    rcases Curve.Ind.Tall.pop_step hW J v with s | ⟨x, s, -⟩
    · exact s.2.symm
    · rw [e.2] at s; cases s

theorem pts_flat (h : J.pop W u = J.pop W u') : ptsOf W J u = ptsOf W J u' := by unfold ptsOf; rw [h]
theorem trans_flat (h : J.pop W u = J.pop W u') : transAt W J u = transAt W J u' := by unfold transAt; rw [pts_flat h]
theorem legs_flat (h : J.pop W u = J.pop W u') (src : List PaperText.Below.Pt) (i₀ : ℤ) : legsAt W J src i₀ u = legsAt W J src i₀ u' := by unfold legsAt; rw [pts_flat h]
theorem layer_flat (h : J.pop W u = J.pop W u') (l : LayerView) : l.at_ W J u = l.at_ W J u' := by unfold LayerView.at_; rw [pts_flat h]

theorem dense_flat (h : J.pop W u = J.pop W u') {ls : List LayerView} {t : Pass.Term} (d : Dense W J ls t u) : Dense W J ls t u' := by
  have e : (fun l : LayerView => l.at_ W J u) = fun l => l.at_ W J u' := funext fun l => layer_flat h l
  have key : ∀ (f g : LayerView → Pass.Layer) (T T' : Mat), f = g → T = T' → (∀ x z, t.Site x → t.End z → Curve.Text.L W.n ^ 3 * (by classical exact ls.countP fun l => decide (¬ (f l).Hits T x z)) ≤ ls.length) →
      ∀ x z, t.Site x → t.End z → Curve.Text.L W.n ^ 3 * (by classical exact ls.countP fun l => decide (¬ (g l).Hits T' x z)) ≤ ls.length := fun f g T T' h1 h2 h3 => by subst h1; subst h2; exact h3
  exact key _ _ _ _ e (trans_flat h) d

/-! ### Other dates -/

section
variable (hu : J.pop W u = J.pop W u') (hD : J.pop W D = J.pop W D') (hk : J.own W u D = J.own W u' D')
include hu hD hk

theorem TermView.Good.move {τ : TermView} (h : τ.Good W J u D ω κ cφ cρ fin) : τ.Good W J u' D' ω κ cφ cρ fin := by
  have hs : ∀ x y, seen W J u D x y = seen W J u' D' x y := fun x y => by unfold seen; rw [hk]
  refine ⟨h.box, h.kind, fun s e => ?_, fun ls e => ?_, fun ls e => ?_, h.size⟩
  · rw [← hs, ← trans_flat hu, ← trans_flat hD]; exact h.ord s e
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.high ls e
    refine ⟨h1, h2, h3, fun l hl => ?_, ?_, ?_⟩
    · have := h4 l hl
      rw [← hs]
      exact ⟨this.marks, this.up, this.inside, by rw [← layer_flat hu, ← layer_flat hD]; exact this.fst, by rw [← layer_flat hu, ← layer_flat hD]; exact this.snd⟩
    · exact dense_flat hu h5
    · exact dense_flat hD h6
  · rw [← trans_flat hu, ← trans_flat hD]; exact h.thin ls e

theorem GView.Good.move {V : GView} {Dom : ℤ → ℤ → Prop} {src : List PaperText.Below.Pt} {i₀ : ℤ} (h : V.Good W J u D ω κ cφ cρ fin Dom src i₀) : V.Good W J u' D' ω κ cφ cρ fin Dom src i₀ where
  all := h.all
  term j := ⟨(h.term j).1, (h.term j).2.1, fun τ e => ((h.term j).2.2 τ e).move hu hD hk⟩
  part := h.part
  only := h.only
  tree := h.tree
  ends := h.ends
  sites := h.sites
  marked := by have := h.marked; unfold seen at this ⊢; rw [hk] at this; exact this
  legs := by rw [← hk, ← legs_flat hu, ← legs_flat hD]; exact h.legs
end

/-! ### Still views -/

theorem Side.Good.quiet {s : Side} {S : Shape} {A B : Mat} {κ' φ ρ φ' ρ' : ℕ} {fin' : Prop} (h : s.Good S A B 0 ω κ φ ρ fin) (e : A = B) (hκ : 1 ≤ κ') : s.still.Good S A B 0 ω κ' φ' ρ' fin' := by
  subst e
  have z : ∀ x j, (fun p z => A p z - A p z : Mat) x j = 0 := fun x j => sub_self _
  have g := Curve.zero_good (S := S) z hκ
  refine ⟨h.old, h.path, ⟨fun L h1 h2 => (g.points L h1 h2).imp id fun q => q.trans (by omega), fun L h1 h2 => ?_⟩, fun _ => h.old, fun _ b hb => ⟨fun c => ⟨fun q p j _ => ?_, fun q => ?_⟩, Nat.zero_le _⟩⟩
  · obtain ⟨g1, g2, g3⟩ := g.test L h1 h2
    exact ⟨g1, g2.trans (Nat.zero_le _), g3.trans (by omega)⟩
  · have : (0 : ℤ) = c := Option.some.inj q
    rw [z, this]
  · show some (0 : ℤ) = some c
    have := q b.r₁ b.c₁ ⟨⟨le_rfl, hb.1.1⟩, le_rfl, hb.1.2⟩
    rw [z] at this; rw [this]

theorem TermView.Good.quiet {τ : TermView} {κ' cφ' cρ' : ℕ} {fin' : Prop} (h : τ.Good W J u D ω κ cφ cρ fin) (e : J.own W u D = []) (hp : J.pop W u = J.pop W D) (hκ : 1 ≤ κ') : τ.still.Good W J u D ω κ' cφ' cρ' fin' := by
  have hs : ∀ x y, seen W J u D x y = 0 := fun x y => by unfold seen; rw [e]; rfl
  obtain ⟨box, leaf, body, rows, size, points⟩ := τ
  refine ⟨h.box, h.kind, fun s q => ?_, fun ls q => ?_, fun ls q => ?_, ?_⟩
  · cases body with
    | high ls => cases q
    | ord s' =>
      cases q
      have := h.ord s' rfl
      simp only [hs, Nat.mul_zero] at this
      show Side.Good _ _ _ _ (seen W J u D _ _) _ _ _ _ _
      rw [hs]; exact this.quiet (trans_flat hp) hκ
  · cases body with
    | ord s => cases q
    | high ls' =>
      cases q
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.high ls' rfl
      have cnt : ∀ (t : Pass.Term) E, Dense W J ls' t E → Dense W J (ls'.map fun l => ⟨l.ps, l.fst.still, l.snd.still⟩) t E := fun t E d x z hx hz => by
        have := d x z hx hz
        rw [List.countP_map, List.length_map]; exact this
      refine ⟨h1, by rw [List.length_map]; exact h2, by rw [List.length_map]; exact h3, fun l hl => ?_, cnt _ _ h5, cnt _ _ h6⟩
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      have g := h4 l' hl'
      have k0 : seen W J u D box.X₀ box.C₁ = 0 := hs _ _
      have g1 := g.fst; have g2 := g.snd
      simp only [hs] at g1 g2
      refine ⟨g.marks, g.up, g.inside, ?_, ?_⟩
      · show Side.Good _ _ _ _ (seen W J u D _ _) _ _ _ _ _
        rw [hs]; exact g1.quiet (congrArg Pass.Layer.fl (layer_flat hp l')) hκ
      · show Side.Good _ _ _ _ (seen W J u D _ _) _ _ _ _ _
        rw [hs]; exact g2.quiet (congrArg Pass.Layer.sl (layer_flat hp l')) hκ
  · cases body with
    | ord s => cases q
    | high ls' =>
      cases q
      obtain ⟨Λ, h1, h2⟩ := h.thin ls' rfl
      refine ⟨Λ, h1, fun l hl => ?_⟩
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      exact h2 l' hl'
  · refine ⟨le_trans (le_of_eq ?_) h.size.1, h.size.2⟩
    cases body with
    | ord s => rfl
    | high ls' => show 1 + ((ls'.map _).map _).sum = 1 + _; rw [List.map_map]; rfl

/-- What `still` does to the terms of a view. -/
theorem GView.still_term {V : GView} {j : ℕ} {τ : TermView} : (V.still.term j).val = some τ ↔ ∃ τ₀, (V.term j).val = some τ₀ ∧ τ = τ₀.still := by
  show (V.term j).val.map TermView.still = some τ ↔ _
  rw [Option.map_eq_some_iff]
  exact ⟨fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩, fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩⟩

theorem GView.Good.quiet {V : GView} {Dom : ℤ → ℤ → Prop} {src : List PaperText.Below.Pt} {i₀ : ℤ} {κ' cφ' cρ' : ℕ} {fin' : Prop} (h : V.Good W J u D ω κ cφ cρ fin Dom src i₀) (e : J.own W u D = []) (hp : J.pop W u = J.pop W D) (hκ : 1 ≤ κ') :
    V.still.Good W J u D ω κ' cφ' cρ' fin' Dom src i₀ where
  all := h.all
  term j := by
    refine ⟨(by have := (h.term j).1; exact (by show (V.term j).cost + _ ≤ ω; simpa using this)), (h.term j).2.1.trans ?_, fun τ q => ?_⟩
    · show _ ↔ (V.term j).val.map TermView.still ≠ none
      simp
    · obtain ⟨τ₀, q₁, rfl⟩ := GView.still_term.1 q
      exact ((h.term j).2.2 τ₀ q₁).quiet e hp hκ
  part x z d := by
    obtain ⟨j, ⟨τ, q, h1, h2⟩, un⟩ := h.part x z d
    refine ⟨j, ⟨τ.still, GView.still_term.2 ⟨τ, q, rfl⟩, h1, h2⟩, fun j' ⟨τ', q', h1', h2'⟩ => ?_⟩
    obtain ⟨τ₀, q₀, rfl⟩ := GView.still_term.1 q'
    exact un j' ⟨τ₀, q₀, h1', h2'⟩
  only j τ q := by
    obtain ⟨τ₀, q₁, rfl⟩ := GView.still_term.1 q
    exact h.only j τ₀ q₁
  tree := by
    obtain ⟨P, h1, h2⟩ := h.tree
    refine ⟨P, h1, fun j τ q => ?_⟩
    obtain ⟨τ₀, q₁, rfl⟩ := GView.still_term.1 q
    exact h2 j τ₀ q₁
  ends z h1 h2 := by
    obtain ⟨a, b, c⟩ := h.ends z h1 h2
    refine ⟨a, b, fun j => (c j).trans ⟨fun ⟨τ, q, r⟩ => ⟨τ.still, GView.still_term.2 ⟨τ, q, rfl⟩, r⟩, fun ⟨τ, q, r⟩ => ?_⟩⟩
    obtain ⟨τ₀, q₁, rfl⟩ := GView.still_term.1 q
    exact ⟨τ₀, q₁, r⟩
  sites z h1 h2 := by
    obtain ⟨a, b, c⟩ := h.sites z h1 h2
    refine ⟨a, b, fun j => (c j).trans ⟨fun ⟨τ, q, r⟩ => ⟨τ.still, GView.still_term.2 ⟨τ, q, rfl⟩, r⟩, fun ⟨τ, q, r⟩ => ?_⟩⟩
    obtain ⟨τ₀, q₁, rfl⟩ := GView.still_term.1 q
    exact ⟨τ₀, q₁, r⟩
  marked := by
    obtain ⟨a, b, c⟩ := h.marked
    refine ⟨a, b, fun j => (c j).trans ⟨fun ⟨τ, q, r⟩ => ⟨τ.still, GView.still_term.2 ⟨τ, q, rfl⟩, r⟩, fun ⟨τ, q, r⟩ => ?_⟩⟩
    obtain ⟨τ₀, q₁, rfl⟩ := GView.still_term.1 q
    exact ⟨τ₀, q₁, r⟩
  legs := by
    have := h.legs
    simp only [e, List.length_nil] at this ⊢
    exact this.quiet (legs_flat hp _ _) hκ

end RangeLIS.Short
