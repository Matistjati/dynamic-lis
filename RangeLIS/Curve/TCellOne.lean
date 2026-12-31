import RangeLIS.Curve.TCellBox

/-!
# T3: the conclusion of S2 for one box, and the order of the contacts

**Paper:** `lem:endpoints`, `thm:two-dates`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Rising)

variable {E : List Leg} {x₀ x₁ z₀ z₁ : ℤ} {T : Bool → Mat} {g κ n : ℕ}

/-- The start of the lower (`e = false`) or upper corner. -/
def Box.row (b : Box) (e : Bool) : ℤ := if e then b.r₂ else b.r₁
/-- The end of the lower or upper corner. -/
def Box.col (b : Box) (e : Bool) : ℤ := if e then b.c₂ else b.c₁

/-- What the four tests of one layer say: with the contacts `s d e` of the two corners at the two dates, both leg differences have one value on `I × P_d` and `P_d × J`. -/
def Leg.Passed (l : Leg) (T : Bool → Mat) (b : Box) : Prop :=
  ∀ s : Bool → Bool → ℤ, (∀ d e, IsLeast {p | (l.on d).Hit (T d) (b.row e) (b.col e) p} (s d e)) → ∀ d,
    (∃ c, ∀ x p, (⟨b.r₁, b.r₂, s d false, s d true⟩ : Box).Has x p → l.clipA x p = c) ∧ ∃ c, ∀ p j, (⟨s d false, s d true, b.c₁, b.c₂⟩ : Box).Has p j → l.clipC p j = c

/-- **"S2 (6) and (10) give the tests, with no boundary case."** -/
theorem box_right (h : HighCell E x₀ x₁ z₀ z₁ T g κ n) {b : Box} (hb : b.In (full x₀ x₁ z₀ z₁)) (hp : ∀ l ∈ E, l.Passed T b) {c : ℤ}
    (hc : ∀ e e', T true (b.row e) (b.col e') - T false (b.row e) (b.col e') = c) : ∀ x j, b.Has x j → T true x j - T false x j = c := by
  classical
  have hin : ∀ x j, b.Has x j → InCell x₀ x₁ z₀ z₁ x j := fun x j hx => by
    have := hb.2 x j hx; unfold full Shape.Feas Shape.Row at this; dsimp only at this; unfold InCell; omega
  obtain ⟨⟨hr, hcl⟩, _⟩ := hb
  have cor : ∀ e e', b.Has (b.row e) (b.col e') := fun e e' => by
    unfold Box.Has Box.row Box.col; cases e <;> cases e' <;> simp <;> omega
  let F : ℕ → Factor := fun _ => rawF x₀ x₁ z₀ z₁ T
  let two : ℤ → ℤ → ℕ → ℤ := fun i j k => if k = 0 then i else j
  have hw : ∀ {i j}, InCell x₀ x₁ z₀ z₁ i j → Walk F 1 i j (two i j) := fun {i j} hij => ⟨⟨rfl, rfl⟩, fun k hk => by
    obtain rfl : k = 0 := by omega
    exact hij⟩
  have hs : ∀ {i j d P}, Walk F 1 i j P → walkSum F 1 d P = T d i j := fun {i j d P} hP => by
    unfold walkSum; rw [Finset.sum_range_one, hP.1.1]; show T d i (P 1) = _; rw [hP.1.2]
  have hj : ∀ {i j}, Joined F 1 i j ↔ InCell x₀ x₁ z₀ z₁ i j := fun {i j} => ⟨fun ⟨P, hP⟩ => by
    have := hP.2 0 (by omega); rw [hP.1.1, show (0 : ℕ) + 1 = 1 from rfl, hP.1.2] at this; exact this, fun hij => ⟨_, hw hij⟩⟩
  have hcan : ∀ {i j d}, InCell x₀ x₁ z₀ z₁ i j → Canon F 1 d i j (two i j) := fun {i j d} hij => ⟨⟨hw hij, fun Q hQ => by rw [hs hQ, hs (hw hij)]⟩, fun Q hQ k hk => by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact hQ.1.1.1.ge
    · exact hQ.1.1.2.ge⟩
  have hv : Value F 1 T := fun d i j hij => ⟨⟨_, hw (hj.1 hij), hs (hw (hj.1 hij))⟩, fun s ⟨P, hP, e⟩ => by rw [← e, hs hP]⟩
  -- the contacts
  let con : Bool → Bool → Fin E.length → Option ℤ := fun d e γ =>
    if hc : ∃ s, IsLeast {p | ((E.get γ).on d).Hit (T d) (b.row e) (b.col e) p} s then some hc.choose else none
  have con1 : ∀ d e γ s, con d e γ = some s → IsLeast {p | ((E.get γ).on d).Hit (T d) (b.row e) (b.col e) p} s := fun d e γ s hs => by
    simp only [con] at hs
    split at hs
    · next hc => rw [Option.some.injEq] at hs; rw [← hs]; exact hc.choose_spec
    · cases hs
  have con0 : ∀ d e γ, con d e γ = none → ¬ ∃ p, ((E.get γ).on d).Hit (T d) (b.row e) (b.col e) p := fun d e γ hs ⟨p, hp⟩ => by
    simp only [con] at hs
    split at hs
    · cases hs
    · next hc =>
      refine hc ?_
      have hbd : ∀ q, ((E.get γ).on d).Hit (T d) (b.row e) (b.col e) q → (E.get γ).1.base.p₀ ≤ q := fun q hq => ((Leg.on_may _ d _ _ q).1 hq.1).1.1
      obtain ⟨s, h1, h2⟩ := Int.exists_least_of_bdd (P := fun q => ((E.get γ).on d).Hit (T d) (b.row e) (b.col e) q) ⟨_, hbd⟩ ⟨p, hp⟩
      exact ⟨s, h1, fun q hq => h2 q hq⟩
  have B0 : ∀ d, shade (fun _ => two b.r₁ b.c₁) (fun _ => two b.r₂ b.c₂) 0 d = b := fun d => rfl
  have test : Test (F 0) (shade (fun _ => two b.r₁ b.c₁) (fun _ => two b.r₂ b.c₂) 0) := by
    refine .same (highC E x₀ x₁ z₀ z₁) con (highC_good h) (fun d x j hx _ => hin x j hx) ⟨fun d e γ s hs => ?_, fun d e => ?_⟩ fun γ s hs d => ?_
    · have h1 := con1 d e γ s hs
      have h2 := hin _ _ (cor e e)
      have e2 : {p | ((highC E x₀ x₁ z₀ z₁).layer γ).Hits (F 0) d (b.row e) (b.col e) p} = {p | ((E.get γ).on d).Hit (T d) (b.row e) (b.col e) p} := Set.ext fun p => lay_hits (l := E.get γ) h2
      rw [← e2] at h1
      exact h1
    · have h1 := hin _ _ (cor e e)
      have h2 := h.cover d _ _ h1.1.1 h1.1.2 h1.2.1 h1.2.2
      have h3 : Nat.card {γ : Fin E.length // con d e γ = none} ≤ Nat.card {γ : Fin E.length // ¬ ∃ p, ((E.get γ).on d).Hit (T d) (b.row e) (b.col e) p} :=
        Nat.card_le_card_of_injective (fun γ => ⟨γ.1, con0 d e γ.1 γ.2⟩) fun γ γ' e => Subtype.ext (congrArg (fun q => q.1) e)
      show 20 * Nat.card {γ : Fin E.length // con d e γ = none} ≤ E.length
      omega
    · obtain ⟨⟨c1, h1⟩, c2, h2⟩ := hp _ (List.get_mem E γ) s (fun d e => con1 d e γ _ (hs d e)) d
      refine ⟨⟨c1, fun x p hx hf => ?_⟩, c2, fun p j hx hf => ?_⟩
      · have hf' : ((E.get γ).lay x₀ x₁ z₀ z₁).FA x p := hf
        rw [← h1 x p hx, Leg.clipA, if_pos hf'.2.2]; rfl
      · have hf' : ((E.get γ).lay x₀ x₁ z₀ z₁).FC p j := hf
        rw [← h2 p j hx, Leg.clipC, if_pos hf'.2.2]; rfl
  have pass : Passes F 1 b (fun _ => two b.r₁ b.c₁) (fun _ => two b.r₂ b.c₂) := by
    refine ⟨hr, hcl, fun a b' c d h1 h2 h3 h4 x j h5 h6 h7 h8 => ?_, fun d => hcan (hin _ _ (cor false false)), fun d => hcan (hin _ _ (cor true true)), fun k hk => ?_⟩
    · rw [hj] at h3 h4 ⊢; unfold InCell at *; omega
    · obtain rfl : k = 0 := by omega
      exact test
  intro x j hx
  refine screen_right (fun _ _ => rawF_good h) hv pass (c := c) (fun x j hx hj' _ => ?_) x j hx (hj.2 (hin x j hx))
  rcases hx with rfl | rfl <;> rcases hj' with rfl | rfl
  · exact hc false false
  · exact hc false true
  · exact hc true false
  · exact hc true true

end RangeLIS.Curve
