import RangeLIS.Machine.HandLoopWords

/-!
# Memory of the loop: one turn

`Push`: what one asks from the function, in a run of its own: from a state with `Inv k` the first call gives a function with `Mid k`, the second (on element `k`) a state with `Inv (k + 1)` and its cost,
each with at most `S` pairs in use. `Inv` and `Mid` must be stable under `Keeps`, see `HandUnder.lean`; stability under `Ext` alone is not enough for this proof.
**`turn_lead`**: then a turn of the loop needs at most `S + B + own` pairs, where `B` bounds what stays anyway: the function, the elements, and the words `ds` of the caller.
The next turn starts from its own state, function and elements only. The loop itself: `HandLoopMain.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Under

theorem Keeps.ext {h h' : Final.Heap} {w : Final.Word} (k : Keeps h h w) (e : Sim.Ext h h') : Keeps h h' w := let ⟨D, h1, h2, _⟩ := k; ⟨D, h1, h2, fun a ha => by
  obtain ⟨u, v, h3, -⟩ := h1 a ha
  rw [h3, e a _ h3]⟩

end RangeLIS.Machine.Under

namespace RangeLIS.Machine.Loop

open RangeLIS.Machine.Under RangeLIS.Machine.Sim
open Final (Word Heap Within)
open Final.Word Shape

/-- A list of values as one value. -/
def codes : List V → V
  | [] => .int 0
  | z :: zs => .pair z (codes zs)

/-- The pairs and steps of the loop itself. A constant. -/
@[irreducible] def own : ℕ := V.pairs prog + 4 * V.pairs body + V.pairs rest₁ + V.pairs rest₂ + V.pairs call + 1000

/-- Sizes, with the sizes of the programs as unknown numbers. -/
macro "own_omega" : tactic => `(tactic| (simp only [turnArg, keep, after₂, after₀, Shape.size, own]
                                         generalize V.pairs prog = q₁, V.pairs body = q₂, V.pairs rest₁ = q₃, V.pairs rest₂ = q₄, V.pairs call = q₅
                                         omega))

/-- What the function does with the words of a state. `cw`: some word for the program `call`; `fw`: the function. -/
structure Push (M : Final.Machine) (h₀ : Heap) (cw fw : Word) (zs : List V) (Inv Mid : ℕ → Heap → Word → Prop) (cost T₁ T₂ : ℕ → ℕ) (S : ℕ) : Prop where
  inv_keeps : ∀ (k : ℕ) (h₁ h₂ : Heap) (w : Word), Keeps h₁ h₂ w → Inv k h₁ w → Inv k h₂ w
  mid_keeps : ∀ (k : ℕ) (h₁ h₂ : Heap) (g : Word), Keeps h₁ h₂ g → Mid k h₁ g → Mid k h₂ g
  first : ∀ k < zs.length, ∀ (h₁ : Heap) (w u : Word), Ext h₀ h₁ → Inv k h₁ w → h₁.at u = some (fw, w) → ∃ t ≤ T₁ k, ∃ h₂ g, Final.Runs M S t h₁ cw u h₂ g ∧ Mid k h₂ g
  second : ∀ (k : ℕ) (hk : k < zs.length) (h₁ : Heap) (g z u : Word), Ext h₀ h₁ → Mid k h₁ g → Rep h₁ z zs[k] → h₁.at u = some (g, z) →
    ∃ t ≤ T₂ k, ∃ h₂ r w, Final.Runs M S t h₁ cw u h₂ r ∧ h₂.at r = some (w, num (cost k)) ∧ Inv (k + 1) h₂ w

variable {M : Final.Machine} {h₀ : Heap} {cw fw k₀ : Word} {zs : List V} {Inv Mid : ℕ → Heap → Word → Prop} {cost T₁ T₂ : ℕ → ℕ} {S B : ℕ} {ds : List Word}

/-- The start of turn `k`, with the count `c` so far: what is in the registers, and that only little can be reached. -/
structure Start (h₀ : Heap) (fw : Word) (zs : List V) (Inv : ℕ → Heap → Word → Prop) (S B : ℕ) (ds : List Word) (k c : ℕ) (h : Heap) (p a l w : Word) : Prop where
  ext : Ext h₀ h
  code : Rep h p body
  val : Is h a (turnArg fw c (word l) w)
  rest : Rep h l (codes (zs.drop k))
  state : Reaches h [w] S
  others : Reaches h (fw :: l :: ds) B
  inv : Inv k h w

theorem turn_lead (P : Push M h₀ cw fw zs Inv Mid cost T₁ T₂ S) (hc : Rep h₀ cw call) (hk₀ : k₀ ∈ ds) {k c : ℕ} (hk : k < zs.length) {h : Heap} {p a l w : Word}
    (s : Start h₀ fw zs Inv S B ds k c h p a l w) (le : c + 1 + cost k < 2 ^ M.L) :
    ∃ t ≤ T₁ k + T₂ k + 270, ∃ h' p' a' l' w', Lead M ds (S + B + own) t ⟨h, true, p, a, k₀⟩ ⟨h', true, p', a', k₀⟩ ∧ Start h₀ fw zs Inv S B ds (k + 1) (c + 1 + cost k) h' p' a' l' w' := by
  obtain ⟨e₁, hp, ha, hl, rw₁, rb, iv⟩ := s
  rw [List.drop_eq_getElem_cons hk] at hl
  obtain ⟨z, l', zl, hz, hl'⟩ := parts_at hl
  have ha' : Is h a (turnArg fw c (two (word z) (word l')) w) := by
    obtain ⟨u, v, i1, i2, u', v', i3, ⟨u'', v'', i4, i5, rfl⟩, i7⟩ := ha
    exact ⟨u, v, i1, i2, u', v', i3, ⟨u'', _, i4, i5, z, l', zl, rfl, rfl⟩, i7⟩
  have rb' : Reaches h (z :: l' :: fw :: ds) B := (rb.at (w := l) (by simp) zl).sub (by simp +contextual) le_rfl
  -- to the first call
  obtain ⟨m₁, b₁, h₂, p₂, u, k₂, s₁, hp₂, hu, hk₂⟩ := phase₁ (M := M) (K := word k₀) h p a k₀ hp ha' rfl
  have x₁ := steps_ext m₁ s₁
  have L₁ : Lead M ds (S + B + own) m₁ ⟨h, true, p, a, k₀⟩ ⟨h₂, true, p₂, u, k₂⟩ := by
    have := ((rb'.append rw₁).is ha' (by simp [turnArg, Shape.Of])).tree hp
    refine ((this.sub (es := p :: a :: k₀ :: ds) (by simp +contextual [hk₀]) le_rfl).lead s₁).mono ?_
    own_omega
  have ru := ((rb'.append rw₁).ext x₁).is hu (by simp [Shape.Of])
  obtain ⟨_, _, u1, rfl, rfl⟩ := hu
  obtain ⟨t₁, b₂, h₂', g, R₁, mid⟩ := P.first k hk h₂ _ u (e₁.trans x₁) (P.inv_keeps k h h₂ _ ((rw₁.keeps (by simp)).ext x₁) iv) u1
  obtain ⟨t₁', b₃, h₃, c₃, L₂, kg, rg⟩ := under R₁ (Keeps.of_ext (hc.mono (e₁.trans x₁)) (Ext.refl _)) (ru.keeps (by simp)) (k₀ := k₂) (ds := ds)
    (((rb'.ext x₁).is hk₂ (by simp [keep, after₂, after₀, Shape.Of, hk₀])).sub (by simp +contextual) le_rfl)
  have J₂ := (L₂.call rfl (hc.mono (e₁.trans x₁)) hp₂).mono (W' := S + B + own) (by own_omega)
  have x₂ : Ext h₂ h₃ := steps_ext t₁' L₂.1
  -- to the second call
  obtain ⟨h₄, p₄, a₄, k₄, s₂, hp₄, ha₄, rfl⟩ := back (M := M) (Y := word g) rfl (hk₂.ext x₂) c₃
  obtain ⟨m₂, b₄, h₅, p₅, u', k₅, s₃, hp₅, hu', hk₅⟩ := phase₂ (M := M) (K := word k₄) h₄ p₄ a₄ k₄ hp₄ ha₄ rfl
  have s₄ := Under.more s₂ s₃
  have x₃ : Ext h₃ h₅ := steps_ext _ s₄
  have r₃ := rg.append (rb'.ext (x₁.trans x₂))
  have L₃ : Lead M ds (S + B + own) (2 + m₂) ⟨h₃, false, c₃, g, k₂⟩ ⟨h₅, true, p₅, u', k₅⟩ := by
    have := r₃.is (hk₂.ext x₂) (by simp [keep, after₂, after₀, Shape.Of, hk₀])
    refine ((this.sub (es := c₃ :: g :: k₂ :: ds) (by simp +contextual) le_rfl).lead s₄).mono ?_
    own_omega
  have ru' := (r₃.ext x₃).is hu' (by simp [Shape.Of])
  obtain ⟨_, _, u2, rfl, rfl⟩ := hu'
  have x₀ := e₁.trans (x₁.trans (x₂.trans x₃))
  obtain ⟨t₂, b₅, h₅', r, w', R₂, r1, iv'⟩ := P.second k hk h₅ _ _ u' x₀ (P.mid_keeps k h₃ h₅ _ ((rg.keeps (by simp)).ext x₃) (P.mid_keeps k h₂' h₃ _ kg mid)) (hz.mono (x₁.trans (x₂.trans x₃))) u2
  obtain ⟨t₂', b₆, h₆, c₆, L₄, kr, rr⟩ := under R₂ (Keeps.of_ext (hc.mono x₀) (Ext.refl _)) (ru'.keeps (by simp)) (k₀ := k₅) (ds := ds)
    (((rb'.ext (x₁.trans (x₂.trans x₃))).is hk₅ (by simp [keep, after₂, after₀, Shape.Of, hk₀])).sub (by simp +contextual) le_rfl)
  have J₄ := (L₄.call rfl (hc.mono x₀) hp₅).mono (W' := S + B + own) (by own_omega)
  have x₄ : Ext h₅ h₆ := steps_ext t₂' L₄.1
  -- to the next turn
  obtain ⟨r2, kw, -⟩ := kr.at r1
  have rw₆ := rr.at (by simp) r2
  obtain ⟨h₇, p₇, a₇, k₇, s₅, hp₇, ha₇, rfl⟩ := back (M := M) (Y := two (word w') (word (num (cost k)))) ⟨_, _, r2, rfl, rfl⟩ (hk₅.ext x₄) c₆
  obtain ⟨m₃, b₇, h₈, p₈, a₈, k₈, s₆, hp₈, ha₈, rfl⟩ := phase₃ (M := M) (K := word k₇) le h₇ p₇ a₇ k₇ hp₇ ha₇ rfl
  have s₇ := Under.more s₅ s₆
  have x₅ : Ext h₆ h₈ := steps_ext _ s₇
  have xx := x₁.trans (x₂.trans (x₃.trans (x₄.trans x₅)))
  have L₅ : Lead M ds (S + B + own) (2 + m₃) ⟨h₆, false, c₆, r, k₅⟩ ⟨h₈, true, p₈, a₈, k₈⟩ := by
    have := (rr.append (rb'.ext (x₁.trans (x₂.trans (x₃.trans x₄))))).is (hk₅.ext x₄) (by simp [keep, after₂, after₀, Shape.Of, hk₀])
    refine ((this.sub (es := c₆ :: r :: k₅ :: ds) (by simp +contextual) le_rfl).lead s₇).mono ?_
    own_omega
  have L := L₁.trans (J₂.trans (L₃.trans (J₄.trans L₅)))
  refine ⟨_, ?_, h₈, p₈, a₈, l', w', L, e₁.trans xx, hp₈, ha₈, hl'.mono xx, (rw₆.sub (by simp) le_rfl).ext x₅, ?_, ?_⟩
  · omega
  · exact (rb'.sub (by simp +contextual) le_rfl).ext xx
  · exact P.inv_keeps _ h₆ h₈ _ ((rw₆.keeps (by simp)).ext x₅) (P.inv_keeps _ h₅' h₆ _ kw iv')

end RangeLIS.Machine.Loop
