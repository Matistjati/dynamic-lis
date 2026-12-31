import RangeLIS.Curve.TCellOne

/-!
# T3: the lists of the raw screen, and the order of the contacts

**Paper:** `lem:endpoints`.

"Within an interval the fixed coordinates repeat, so that bisecting the flagged intervals gives ordered lists again"; S2: "The projected lists for each layer and date are ordered by monotonicity of the first contact in the two endpoints, by H1."
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)

section Lists

variable {α β γ δ : Type}

theorem pairT_spec {P : α → β → Prop} {Q : α → γ → Prop} : ∀ {L : List α} {A : List β} {B : List γ}, List.Forall₂ P L A → List.Forall₂ Q L B →
    List.Forall₂ (fun a p => P a p.1 ∧ Q a p.2) L (pairT A B).val ∧ (pairT A B).cost = L.length + 1
  | _, _, _, .nil, .nil => by simp [pairT]
  | _, _, _, .cons h hs, .cons k ks => by
    obtain ⟨h1, h2⟩ := pairT_spec hs ks
    simp only [pairT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    exact ⟨.cons ⟨h, k⟩ h1, by omega⟩

theorem andT_spec {P Q : α → Prop} : ∀ {L : List α} {A B : List Bool}, List.Forall₂ (fun a t => t = true → P a) L A → List.Forall₂ (fun a t => t = true → Q a) L B →
    List.Forall₂ (fun a t => t = true → P a ∧ Q a) L (andT A B).val ∧ (andT A B).val.countP (fun t => !t) ≤ A.countP (fun t => !t) + B.countP (fun t => !t) ∧ (andT A B).cost = L.length + 1
  | _, _, _, .nil, .nil => by simp [andT]
  | _, _, _, .cons (b := a) h hs, .cons (b := b) k ks => by
    obtain ⟨h1, h2, h3⟩ := andT_spec hs ks
    simp only [andT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons, List.countP_cons]
    refine ⟨.cons (fun e => ?_) h1, ?_, by omega⟩
    · rw [Bool.and_eq_true] at e; exact ⟨h e.1, k e.2⟩
    · cases a <;> cases b <;> simp <;> omega

theorem presentT_spec : ∀ L : List (Option α), (presentT L).val = L.filterMap id ∧ (presentT L).cost = L.length + 1
  | [] => by simp [presentT]
  | none :: L => by obtain ⟨h1, h2⟩ := presentT_spec L; simp [presentT, h1, h2]; omega
  | some a :: L => by obtain ⟨h1, h2⟩ := presentT_spec L; simp [presentT, h1, h2]; omega

theorem spreadT_spec {R : α → Option β → Prop} : ∀ (L : List (Option α)) (A : List (Option β)), List.Forall₂ R (L.filterMap id) A →
    List.Forall₂ (fun o t => ∀ b ∈ o, ∃ a, R b a ∧ t = a.isSome) L (spreadT L A).val ∧ (spreadT L A).val.countP (fun t => !t) ≤ A.countP Option.isNone ∧ (spreadT L A).cost = L.length + 1
  | [], A, h => by simp [spreadT]
  | none :: L, A, h => by
    obtain ⟨h1, h2, h3⟩ := spreadT_spec L A (by simpa using h)
    simp only [spreadT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons, List.countP_cons]
    exact ⟨.cons (fun b hb => by simp at hb) h1, by simpa using h2, by omega⟩
  | some b :: L, A, h => by
    have e : (some b :: L).filterMap id = b :: L.filterMap id := List.filterMap_cons_some rfl
    rw [e] at h
    cases h with
    | @cons _ a _ A h hs =>
      obtain ⟨h1, h2, h3⟩ := spreadT_spec L A hs
      simp only [spreadT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons, List.countP_cons]
      refine ⟨.cons (fun c hc => ?_) h1, ?_, by omega⟩
      · rw [Option.mem_def, Option.some.injEq] at hc; subst hc; exact ⟨a, h, rfl⟩
      · cases a <;> simp <;> omega

/-- The order of two boxes that may be missing. -/
def Parted (o o' : Option Box) : Prop := ∀ b ∈ o, ∀ b' ∈ o', b.r₂ ≤ b'.r₁ ∧ b.c₂ ≤ b'.c₁

theorem someT_spec {Q : Screen} {S : Shape} {D : Mat} {κ φ ρ : ℕ} (hQ : Q.Good S D κ φ ρ) {L : List (Option Box)} (hL : ∀ b, some b ∈ L → b.In S) (ho : L.Pairwise Parted) :
    List.Forall₂ (fun o t => t = true → ∀ b ∈ o, ∃ c, ∀ p j, b.Has p j → D p j = c) L (someT Q L).val ∧ (someT Q L).val.countP (fun t => !t) ≤ φ ∧ (someT Q L).cost ≤ (κ + 2) * (L.length + 1) + ρ := by
  obtain ⟨p1, p2⟩ := presentT_spec L
  obtain ⟨q1, q2, q3⟩ := hQ.test (L.filterMap id) (fun b hb => hL b (by simpa using hb)) (List.pairwise_filterMap.2 (ho.imp fun h b hb b' hb' => h b hb b' hb'))
  obtain ⟨s1, s2, s3⟩ := spreadT_spec L _ q1
  have hv : (someT Q L).val = (spreadT L (Q.test (L.filterMap id)).val).val := by simp only [someT, val_bind, p1]
  have hc : (someT Q L).cost = (presentT L).cost + (Q.test (L.filterMap id)).cost + (spreadT L (Q.test (L.filterMap id)).val).cost := by simp only [someT, cost_bind, val_bind, p1]; ring
  rw [hv, hc]
  refine ⟨s1.imp fun o t h ht b hb => ?_, s2.trans q2, ?_⟩
  · obtain ⟨a, h1, h2⟩ := h b hb
    rw [h2, Option.isSome_iff_exists] at ht
    obtain ⟨c, rfl⟩ := ht
    exact ⟨c, h1 c rfl⟩
  · have : κ * ((L.filterMap id).length + 1) ≤ κ * (L.length + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (List.length_filterMap_le _ _))
    have e : (κ + 2) * (L.length + 1) = κ * (L.length + 1) + 2 * (L.length + 1) := by ring
    omega

theorem forall₂_through {R : α → β → Prop} {S : β → γ → Prop} {U : α → γ → Prop} : ∀ {L : List α} {M : List β} {N : List γ}, List.Forall₂ R L M → List.Forall₂ S M N → (∀ a b c, R a b → S b c → U a c) → List.Forall₂ U L N
  | _, _, _, .nil, .nil, _ => .nil
  | _, _, _, .cons h hs, .cons k ks, f => .cons (f _ _ _ h k) (forall₂_through hs ks f)

/-- The order of a list passes to the list that belongs to it. -/
theorem pairwise_along {R : α → β → Prop} {S : α → α → Prop} {S' : β → β → Prop} (h : ∀ a a' b b', R a b → R a' b' → S a a' → S' b b') : ∀ {L : List α} {M : List β}, List.Forall₂ R L M → L.Pairwise S → M.Pairwise S'
  | _, _, .nil, _ => .nil
  | _, _, .cons k ks, hp => by
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun b hb => ?_, pairwise_along h ks hp.2⟩
    obtain ⟨a, ha, hr⟩ := forall₂_mem_right ks b hb
    exact h _ _ _ _ k hr (hp.1 a ha)

end Lists

/-! ### Contacts -/

variable {x₀ x₁ z₀ z₁ : ℤ} {T : Mat} {κ n : ℕ}

/-- A first contact is the first winner of its layer. -/
theorem Leg.Good.won {l : Leg} (hl : l.Good x₀ x₁ z₀ z₁ T κ n) {x j s : ℤ} (hx : InCell x₀ x₁ z₀ z₁ x j) (hs : IsLeast {p | l.Hit T x j p} s) :
    (⟨x, j, (l.1.base.lo x).val, (l.1.base.hi j).val⟩ : Bid).Full l.1.base x₀ x₁ z₀ z₁ ∧ (⟨x, j, (l.1.base.lo x).val, (l.1.base.hi j).val⟩ : Bid).Won l.2.A' l.2.C' (T x j, s) := by
  obtain ⟨l1, l2, _⟩ := hl.solver.lo x hx.1.1 hx.1.2
  obtain ⟨r1, r2, _⟩ := hl.solver.hi j hx.2.1 hx.2.2
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  have a1 := (l2 s h1.1.1 h1.1.2).1 h1.2.1
  have a2 := (r2 s h1.1.1 h1.1.2).1 h1.2.2
  have may : ∀ q, (l.1.base.lo x).val ≤ q → q ≤ (l.1.base.hi j).val → l.May x j q := fun q q1 q2 => ⟨⟨by omega, by omega⟩, (l2 q (by omega) (by omega)).2 q1, (r2 q (by omega) (by omega)).2 q2⟩
  have off := fun q q1 q2 => hl.offer x j q hx.1.1 hx.1.2 hx.2.1 hx.2.2 (may q q1 q2)
  refine ⟨⟨⟨hx.1, hx.2, le_rfl, le_rfl, a1.trans a2⟩, rfl, rfl⟩, ⟨a1, a2⟩, h2.symm, fun q q1 q2 => off q q1 q2, fun q q1 q2 => ?_⟩
  dsimp only at q1 q2 ⊢
  refine lt_of_le_of_ne (off q q1 (by omega)) fun e => ?_
  have := h3 (show q ∈ {p | l.Hit T x j p} from ⟨may q q1 (by omega), e⟩)
  omega

/-- "monotonicity of the first contact in the two endpoints, by H1" -/
theorem Leg.Good.contact_mono {l : Leg} (hl : l.Good x₀ x₁ z₀ z₁ T κ n) {x j x' j' s s' : ℤ} (hx : InCell x₀ x₁ z₀ z₁ x j) (hx' : InCell x₀ x₁ z₀ z₁ x' j') (h1 : x ≤ x') (h2 : j ≤ j')
    (hs : IsLeast {p | l.Hit T x j p} s) (hs' : IsLeast {p | l.Hit T x' j' p} s') : s ≤ s' := by
  obtain ⟨a1, a2⟩ := hl.won hx hs
  obtain ⟨b1, b2⟩ := hl.won hx' hs'
  exact won_mono hl.solver hl.risesA hl.risesC a1 b1 ⟨h1, h2⟩ a2 b2

/-- The zero screen is a screen of a difference that is zero. -/
theorem zero_good {S : Shape} {D : Mat} (hD : ∀ x j, D x j = 0) (h1 : 1 ≤ κ) : calmScreen.Good S D κ 0 0 := by
  refine ⟨fun L _ _ => ⟨?_, ?_⟩, fun L _ _ => ⟨?_, ?_, ?_⟩⟩
  · simp only [calmScreen, val_mapL, hD]
  · simp only [calmScreen, cost_mapL]; nlinarith
  · simp only [calmScreen, val_mapL]
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro b _ c hc p j _
    rw [Option.mem_def, Option.some.injEq] at hc; rw [hD, hc]
  · simp only [calmScreen, val_mapL, List.countP_map]; exact le_of_eq (List.countP_eq_zero.2 fun b _ => by simp)
  · simp only [calmScreen, cost_mapL]; nlinarith

theorem HighCell.on_good {E : List Leg} {T : Bool → Mat} {g : ℕ} (h : HighCell E x₀ x₁ z₀ z₁ T g κ n) {l : Leg} (hl : l ∈ E) : ∀ d, (l.on d).Good x₀ x₁ z₀ z₁ (T d) κ n
  | true => h.layer l hl
  | false => ⟨(h.layer l hl).solver, zero_good (fun x p => by unfold Leg.clipA Leg.on; simp) h.one, zero_good (fun x p => by unfold Leg.clipC Leg.on; simp) h.one, h.risesA l hl, h.risesC l hl, h.offer l hl⟩

end RangeLIS.Curve
