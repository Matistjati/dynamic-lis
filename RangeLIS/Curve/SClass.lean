import RangeLIS.Curve.SLink

/-!
# S2 and S3: from a passed test to the exchanges; the class of layers

**Paper:** `thm:two-dates`, `lem:exchange`.

"Keep layers with all four contacts …  Classify layers … by `P₀ < P₁`, `P₁ < P₀`, `P₀ ∩ P₁ ≠ ∅`.  Retain one largest class.  It has at least `(1 - 4/20)/3 > 4η` of the original layers."

`first_contacts`: "ordered pairs that have contacts have ordered first contacts" (H1).  `class_exists`: one of the three classes has, for **any** two edges at the two dates, a layer that attains on both.  `link_of_test`: every passed test gives `Link f B m`, where `m` is the relation of the chosen class at the inserted cut (`.eq` if no cut is inserted).
-/

set_option autoImplicit false

namespace RangeLIS.Curve

/-- What a passed test gives: ordinary sides or lines, or layers of the class `m`. -/
def Link (f : Factor) (B : Bool → Box) (m : Ordering) : Prop := (m = .eq ∧ Sides f B) ∨ Layered f B m

theorem Link.half {f : Factor} (hf : f.Fair) {B : Bool → Box} {m : Ordering} (h : Link f B m) : Half f B m := by
  rcases h with ⟨rfl, h⟩ | h
  · exact half_of_sides hf h
  · exact half_of_layered h

theorem Link.swap {f : Factor} {B : Bool → Box} {m : Ordering} (h : Link f B m) : Link f.swap (fun d => B !d) m.swap := by
  rcases h with ⟨rfl, h⟩ | h
  · exact Or.inl ⟨rfl, h.swap⟩
  · exact Or.inr h.swap

theorem Link.turn {f : Factor} {B : Bool → Box} {m : Ordering} (h : Link f B m) : Link f.turn (fun d => (B d).flip) m := by
  rcases h with ⟨rfl, h⟩ | h
  · exact Or.inl ⟨rfl, h.turn⟩
  · exact Or.inr h.turn

/-! ### First contacts are ordered (H1) -/

theorem first_contacts {l : Layer} {f : Factor} {d : Bool} (h₁ : l.first.Fair) (h₂ : l.last.Fair) {z : Box} (offer : ∀ x p j, z.Has x j → l.FA x p → l.FC p j → l.A d x p + l.C d p j ≤ f.M d x j)
    {x j x' j' p p' : ℤ} (hz : z.Has x j) (hz' : z.Has x' j') (hx : x ≤ x') (hj : j ≤ j') (hp : IsLeast {p | l.Hits f d x j p} p) (hp' : l.Hits f d x' j' p') : p ≤ p' := by
  by_contra hc
  have hc : p' ≤ p := by omega
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, least⟩ := hp
  obtain ⟨⟨b1, b2⟩, b3⟩ := hp'
  -- `(x, p)`, `(x', p')` cross in the first leg; `(p, j)`, `(p', j')` cross in the second leg
  have u := h₁.crossed x x' p' p hx hc a1 b1
  have v := h₂.crossed p' p j j' hc hj b2 a2
  have w1 := h₁.rises d x x' p' p hx hc a1 b1
  have w2 := h₂.rises d p' p j j' hc hj b2 a2
  change l.A d x p + l.A d x' p' ≤ l.A d x p' + l.A d x' p at w1
  change l.C d p' j' + l.C d p j ≤ l.C d p' j + l.C d p j' at w2
  have f1 : l.FA x p' := u _ _ le_rfl hx le_rfl hc
  have f2 : l.FC p' j := v _ _ le_rfl hc le_rfl hj
  have o1 := offer x p' j hz f1 f2
  have o2 := offer x' p j' hz' (u _ _ hx le_rfl hc le_rfl) (v _ _ hc le_rfl hj le_rfl)
  have := least (show p' ∈ {p | l.Hits f d x j p} from ⟨⟨f1, f2⟩, by omega⟩)
  omega

/-! ### Counting layers -/

open Classical in
/-- **One class for all pairs of edges.**  Four contacts are missing in at most a fifth of the layers in all, and each pair attains in all but a hundredth of them. -/
theorem class_exists {Q : ℕ} (hQ : 0 < Q) {κ : Type} {none' : Bool → Bool → Fin Q → Prop} (hn : ∀ d e, 20 * Nat.card {γ // none' d e γ} ≤ Q) {rel : Fin Q → Ordering → Prop} (hrel : ∀ γ, ∃ m, rel γ m)
    {E : κ → Prop} {miss miss' : κ → Fin Q → Prop} (h : ∀ e, E e → 100 * Nat.card {γ // miss e γ} ≤ Q) (h' : ∀ e, E e → 100 * Nat.card {γ // miss' e γ} ≤ Q) :
    ∃ m, ∀ e, E e → ∃ γ, (∀ d c, ¬ none' d c γ) ∧ rel γ m ∧ ¬ miss e γ ∧ ¬ miss' e γ := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hn h h'
  by_contra hc
  push Not at hc
  choose e he hK using hc
  have small : ∀ m, 100 * ({γ | (∀ d c, ¬ none' d c γ) ∧ rel γ m} : Finset (Fin Q)).card ≤ 2 * Q := fun m => by
    have s : ({γ | (∀ d c, ¬ none' d c γ) ∧ rel γ m} : Finset (Fin Q)) ⊆ ({γ | miss (e m) γ} : Finset (Fin Q)) ∪ ({γ | miss' (e m) γ} : Finset (Fin Q)) := fun γ hγ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hγ ⊢
      by_cases h1 : miss (e m) γ
      · exact Or.inl h1
      · exact Or.inr (hK m γ hγ.1 hγ.2 h1)
    have := (Finset.card_le_card s).trans (Finset.card_union_le _ _)
    have := h _ (he m); have := h' _ (he m)
    omega
  have cover : (Finset.univ : Finset (Fin Q)) ⊆ ((({γ | none' false false γ} : Finset (Fin Q)) ∪ ({γ | none' false true γ} : Finset (Fin Q))) ∪ (({γ | none' true false γ} : Finset (Fin Q)) ∪ ({γ | none' true true γ} : Finset (Fin Q)))) ∪
      ((({γ | (∀ d c, ¬ none' d c γ) ∧ rel γ .lt} : Finset (Fin Q)) ∪ ({γ | (∀ d c, ¬ none' d c γ) ∧ rel γ .eq} : Finset (Fin Q))) ∪ ({γ | (∀ d c, ¬ none' d c γ) ∧ rel γ .gt} : Finset (Fin Q))) := fun γ _ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases h1 : ∀ d c, ¬ none' d c γ
    · obtain ⟨m, hm⟩ := hrel γ
      cases m
      · exact Or.inr (Or.inl (Or.inl ⟨h1, hm⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨h1, hm⟩))
      · exact Or.inr (Or.inr ⟨h1, hm⟩)
    · push Not at h1
      obtain ⟨d, c, h1⟩ := h1
      cases d <;> cases c
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h1))
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inl (Or.inr (Or.inr h1))
  have c0 := Finset.card_le_card cover
  rw [Finset.card_univ, Fintype.card_fin] at c0
  have u1 := Finset.card_union_le ((({γ | none' false false γ} : Finset (Fin Q)) ∪ ({γ | none' false true γ} : Finset (Fin Q))) ∪ (({γ | none' true false γ} : Finset (Fin Q)) ∪ ({γ | none' true true γ} : Finset (Fin Q))))
    ((({γ | (∀ d c, ¬ none' d c γ) ∧ rel γ .lt} : Finset (Fin Q)) ∪ ({γ | (∀ d c, ¬ none' d c γ) ∧ rel γ .eq} : Finset (Fin Q))) ∪ ({γ | (∀ d c, ¬ none' d c γ) ∧ rel γ .gt} : Finset (Fin Q)))
  have u2 := Finset.card_union_le (({γ | none' false false γ} : Finset (Fin Q)) ∪ ({γ | none' false true γ} : Finset (Fin Q))) (({γ | none' true false γ} : Finset (Fin Q)) ∪ ({γ | none' true true γ} : Finset (Fin Q)))
  have u3 := Finset.card_union_le ({γ | none' false false γ} : Finset (Fin Q)) ({γ | none' false true γ} : Finset (Fin Q))
  have u4 := Finset.card_union_le ({γ | none' true false γ} : Finset (Fin Q)) ({γ | none' true true γ} : Finset (Fin Q))
  have u5 := Finset.card_union_le (({γ | (∀ d c, ¬ none' d c γ) ∧ rel γ .lt} : Finset (Fin Q)) ∪ ({γ | (∀ d c, ¬ none' d c γ) ∧ rel γ .eq} : Finset (Fin Q))) ({γ | (∀ d c, ¬ none' d c γ) ∧ rel γ .gt} : Finset (Fin Q))
  have u6 := Finset.card_union_le ({γ | (∀ d c, ¬ none' d c γ) ∧ rel γ .lt} : Finset (Fin Q)) ({γ | (∀ d c, ¬ none' d c γ) ∧ rel γ .eq} : Finset (Fin Q))
  have := small .lt; have := small .eq; have := small .gt
  have := hn false false; have := hn false true; have := hn true false; have := hn true true
  omega

/-! ### From a test to a link -/

theorem rel_total (s : Bool → Bool → ℤ) : ∃ m, Rel s m := by
  by_cases h1 : s true true < s false false
  · exact ⟨.lt, h1⟩
  · by_cases h2 : s false true < s true false
    · exact ⟨.gt, h2⟩
    · exact ⟨.eq, by omega, by omega⟩

/-- "Both date boxes in the same listed high cell." -/
theorem layered_of_same {f : Factor} {B : Bool → Box} (ends : ∀ d, Ends f.F (B d)) {c : Cell} {con : Bool → Bool → Fin c.Q → Option ℤ} (hc : c.Good f) (hin : ∀ d, Inside f.F (B d) c.box)
    (hcon : Contacts c f B con) (legs : ∀ γ (s : Bool → Bool → ℤ), (∀ d e, con d e γ = some (s d e)) → ∀ d, FlatOn (c.layer γ).FA (c.layer γ).first.gain ⟨(B d).r₁, (B d).r₂, s d false, s d true⟩ ∧
        FlatOn (c.layer γ).FC (c.layer γ).last.gain ⟨s d false, s d true, (B d).c₁, (B d).c₂⟩) : ∃ m, Layered f B m := by
  have inz : ∀ d x j, (B d).Has x j → c.box.Has x j := fun d x j h => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (hin d).axes (ends d)
    exact ⟨⟨h1.trans h.1.1, h.1.2.trans h2⟩, h3.trans h.2.1, h.2.2.trans h4⟩
  have e1 : ∀ d, (B d).Has (B d).r₁ (B d).c₁ := fun d => ⟨⟨le_rfl, (ends d).1.1⟩, le_rfl, (ends d).1.2⟩
  have e2 : ∀ d, (B d).Has (B d).r₂ (B d).c₂ := fun d => ⟨⟨(ends d).1.1, le_rfl⟩, (ends d).1.2, le_rfl⟩
  obtain ⟨m, hm⟩ := class_exists hc.some (κ := (ℤ × ℤ) × ℤ × ℤ) (none' := fun d e γ => con d e γ = none) hcon.many (rel := fun γ => Rel fun d e => (con d e γ).getD 0) (fun γ => rel_total _)
    (E := fun e => Edges f B e.1.1 e.1.2 e.2.1 e.2.2) (miss := fun e γ => ¬ ∃ p, (c.layer γ).Hits f false e.1.1 e.1.2 p) (miss' := fun e γ => ¬ ∃ p, (c.layer γ).Hits f true e.2.1 e.2.2 p)
    (fun e he => hc.cover _ _ _ (inz _ _ _ he.old.1)) (fun e he => hc.cover _ _ _ (inz _ _ _ he.new.1))
  refine ⟨m, c.box, hc.full, inz, fun a t b d hE => ?_⟩
  obtain ⟨γ, h1, h2, h3, h4⟩ := hm ((a, t), b, d) hE
  rw [not_not] at h3 h4
  obtain ⟨s, hs⟩ : ∃ s : Bool → Bool → ℤ, ∀ d e, con d e γ = some (s d e) := ⟨fun d e => (con d e γ).getD 0, fun d e => by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h1 d e); simp [hv]⟩
  have h2 : Rel s m := by simpa only [hs, Option.getD_some] using h2
  have fa := (hc.first γ).fair; have fl := (hc.last γ).fair
  have offer := fun d x p j => hc.offer γ d x p j
  have low : ∀ d, IsLeast {p | (c.layer γ).Hits f d (B d).r₁ (B d).c₁ p} (s d false) := fun d => by simpa using hcon.right d false γ _ (by rw [hs]; rfl)
  have high : ∀ d, IsLeast {p | (c.layer γ).Hits f d (B d).r₂ (B d).c₂ p} (s d true) := fun d => by simpa using hcon.right d true γ _ (by rw [hs]; rfl)
  -- the first contact of an interior pair lies in the pivot interval of its date
  have mid : ∀ d x j, (B d).Has x j → (∃ p, (c.layer γ).Hits f d x j p) → ∃ p, (s d false ≤ p ∧ p ≤ s d true) ∧ (c.layer γ).Hits f d x j p := fun d x j hx ⟨p₀, hp₀⟩ => by
    obtain ⟨C, hC⟩ := (hc.first γ).bounded
    obtain ⟨p, hp, least⟩ := Int.exists_least_of_bdd (P := fun p => (c.layer γ).Hits f d x j p) ⟨-C, fun p hp => (abs_le.1 (hC x p hp.1.1).2).1⟩ ⟨p₀, hp₀⟩
    exact ⟨p, ⟨first_contacts fa fl (offer d) (inz _ _ _ (e1 d)) (inz _ _ _ hx) hx.1.1 hx.2.1 (low d) hp,
      first_contacts fa fl (offer d) (inz _ _ _ hx) (inz _ _ _ (e2 d)) hx.1.2 hx.2.2 ⟨hp, fun q hq => least q hq⟩ (high d).1⟩, hp⟩
  obtain ⟨p, hp⟩ := mid false a t hE.old.1 h3
  obtain ⟨q, hq⟩ := mid true b d hE.new.1 h4
  have sle : ∀ d, s d false ≤ s d true := fun d => first_contacts fa fl (offer d) (inz _ _ _ (e1 d)) (inz _ _ _ (e2 d)) (ends d).1.1 (ends d).1.2 (low d) (high d).1
  exact ⟨c.layer γ, s, p, q, ⟨fa, fl, ⟨fun d => ⟨⟨(ends d).1.1, sle d⟩, (low d).1.1.1, (high d).1.1.1⟩, fun d => Or.inl (legs γ s hs d).1⟩,
    ⟨fun d => ⟨⟨sle d, (ends d).1.2⟩, (low d).1.1.2, (high d).1.1.2⟩, fun d => Or.inl (legs γ s hs d).2⟩, h2, offer⟩, hp, hq⟩

/-- **Every passed test gives the exchanges.** -/
theorem link_of_test {f : Factor} {B : Bool → Box} (ends : ∀ d, Ends f.F (B d)) (h : Test f B) : ∃ m, Link f B m := by
  cases h with
  | plain h => exact ⟨.eq, Or.inl ⟨rfl, ends, fun d => Or.inl (h d)⟩⟩
  | same c con h1 h2 h3 h4 => exact (layered_of_same ends h1 h2 h3 h4).imp fun _ => Or.inr
  | edge d z h1 h2 h3 h4 h5 =>
    refine ⟨.eq, Or.inl ⟨rfl, ends, fun e => ?_⟩⟩
    rcases Bool.eq_or_eq_not e d with rfl | rfl
    · exact Or.inr ⟨z, h1, h2, h3, h4⟩
    · rw [Bool.not_not]; exact h5

end RangeLIS.Curve
