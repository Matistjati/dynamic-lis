import RangeLIS.Short.SweepTerm

/-!
# Short proof: a desk sees its profiles on the sites only

**Paper:** the desk (D2).  Two families that agree on the names and sites of a term have the same desks.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Top Wins)
open OldRow (Old)

theorem old_congr {σ : Type} {E : Old σ} {r0 r1 c0 c1 i0 i1 : ℤ} {F F' S : Mat} {I : ℤ → σ → (ℤ → ℤ) → Prop} {κ : ℕ} (h : E.Good r0 r1 c0 c1 i0 i1 F S I κ) (e : ∀ i s, i0 ≤ i → i ≤ i1 → r0 ≤ s → s ≤ r1 → F i s = F' i s) :
    ∃ I', E.Good r0 r1 c0 c1 i0 i1 F' S I' κ := by
  refine ⟨fun i s w => ∃ w₀, I i s w₀ ∧ ∀ x, r0 ≤ x → x ≤ r1 → w x = w₀ x, ⟨fun i h1 h2 => ⟨?_, ?_⟩, fun i h1 h2 => ⟨⟨_, (h.start i h1 h2).1, fun x x1 x2 => (e i x h1 h2 x1 x2).symm⟩, (h.start i h1 h2).2⟩, fun i s h1 h2 h3 h4 => ?_, h.S⟩⟩
  · rintro s w G ⟨w₀, a, eq⟩ hG j hj
    have row : ∀ {p}, (full r0 r1 c0 c1).Feas p j → w p = w₀ p := fun f => eq _ (feas_full.1 f).1.1 (feas_full.1 f).1.2
    have win : ∀ p, Wins (full r0 r1 c0 c1) w S G p j ↔ Wins (full r0 r1 c0 c1) w₀ S G p j := fun p => and_congr_right fun f => by rw [row f]
    simp only [win]
    refine (h.live i h1 h2).ask s w₀ G a ⟨fun p j' f => ?_, fun j' hj' => ?_⟩ j hj
    · have := hG.le p j' f; rw [eq p (feas_full.1 f).1.1 (feas_full.1 f).1.2] at this; exact this
    · obtain ⟨p, f, r⟩ := hG.hit j' hj'
      exact ⟨p, f, by rw [← eq p (feas_full.1 f).1.1 (feas_full.1 f).1.2]; exact r⟩
  · rintro s w ⟨w₀, a, eq⟩ up v v'
    exact ⟨⟨_, ((h.live i h1 h2).shift s w₀ a up v v').1, fun x x1 x2 => by beta_reduce; rw [eq x x1 x2]⟩, ((h.live i h1 h2).shift s w₀ a up v v').2⟩
  · exact ⟨(h.F i s h1 h2 h3 h4).1.trans (e i s h1 h2 h3 h4), (h.F i s h1 h2 h3 h4).2⟩

theorem TermDesk.Good.congr {E : TermDesk} {W : Truth} {J : Place} {u : ℕ} {i₀ i₁ : ℤ} {F F' : Mat} {ω ω' : ℕ} {τ : TermView} (h : E.Good W J u i₀ i₁ F ω τ) (hω : ω ≤ ω')
    (e : ∀ i s, i₀ ≤ i → i ≤ i₁ → τ.box.X₀ ≤ s → s ≤ τ.box.X₁ → F i s = F' i s) : E.Good W J u i₀ i₁ F' ω' τ := by
  unfold TermDesk.Good at h ⊢
  cases eb : τ.body with
  | ord s =>
    simp only [eb] at h ⊢
    obtain ⟨I, g⟩ := h
    obtain ⟨I', g'⟩ := old_congr g e
    exact ⟨I', g'.mono hω⟩
  | high ls =>
    simp only [eb] at h ⊢
    intro q l hq h1
    obtain ⟨⟨I, g⟩, ⟨I₂, g₂⟩, g₃⟩ := h q l hq h1
    obtain ⟨I', g'⟩ := old_congr g e
    obtain ⟨I₂', g₂'⟩ := old_congr (F' := (l.at_ W J u).w τ.box.X₀ τ.box.X₁ F') g₂ fun i p i1 i2 _ _ => by
      unfold Pass.Layer.w; exact High.mx_congr fun x x1 x2 => by rw [e i x i1 i2 x1 x2]
    exact ⟨⟨I', g'.mono hω⟩, ⟨I₂', g₂'.mono hω⟩, fun x hx => ⟨(g₃ x hx).1.dear hω, (g₃ x hx).2.dear hω⟩⟩

end RangeLIS.Short
