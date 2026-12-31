module

public import RangeLIS.CubeBlock.SelBuild

/-!
# The shared selector: the probe

`ask_does`: the best value over the rows `lo … hi` of a tree; only the stretches that contain one of the two ends are entered, at most two for
each level (`ends` counts them). `probe_does`: clipped to the rows that are comparable with the source and the column this is `Shelf.Best`.
The sources may see different grids.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.multiGoal false

namespace DynLIS.CubeBlock.K5

open WaveLIS DirectLIS CubeOuter RangeLIS RangeLIS.Steps K3

variable {μ : Type} {S : Shelf} {n κ : ℕ} {o : Eyes} {g : Base} {M : MapOps μ} {invM : ℕ → μ → (ℤ → ℤ) → Prop} {PM : Price} {a b : ℤ}

/-- How many of the row edges `x`, `y` are inside `a … b`. -/
def ends (x y a b : ℤ) : ℕ := (if a ≤ x ∧ x < b then 1 else 0) + if a ≤ y ∧ y < b then 1 else 0

theorem ends_split (x y : ℤ) (_ : a ≤ (a + b) / 2) (_ : (a + b) / 2 + 1 ≤ b) :
    ends x y a ((a + b) / 2) + ends x y ((a + b) / 2 + 1) b ≤ ends x y a b := by
  unfold ends; split_ifs <;> omega

theorem ends_le (x y a b : ℤ) : ends x y a b ≤ 2 := by unfold ends; split_ifs <;> omega

/-- The best value over a set of rows. -/
def Part (S : Shelf) (i : ℕ) (t : ℤ) (R : ℤ → Prop) : Option ℤ → Prop
  | none => ∀ w, ¬ R w
  | some x => (∃ w, R w ∧ val S i w t = x) ∧ ∀ w, R w → val S i w t ≤ x

theorem Part.congr {i : ℕ} {t : ℤ} {R R' : ℤ → Prop} (h : ∀ w, R w ↔ R' w) {x : Option ℤ} (hx : Part S i t R x) : Part S i t R' x := by
  have : R = R' := funext fun w => propext (h w)
  exact this ▸ hx

theorem Part.join {i : ℕ} {t : ℤ} {R R' : ℤ → Prop} {x y : Option ℤ} (hx : Part S i t R x) (hy : Part S i t R' y) :
    Part S i t (fun w => R w ∨ R' w) (optMax x y) := by
  rcases x with - | x <;> rcases y with - | y
  · exact fun w h => h.elim (hx w) (hy w)
  · exact hy.imp (fun ⟨w, h, e⟩ => ⟨w, .inr h, e⟩) fun h w hw => hw.elim (fun h' => absurd h' (hx w)) (h w)
  · exact hx.imp (fun ⟨w, h, e⟩ => ⟨w, .inl h, e⟩) fun h w hw => hw.elim (h w) fun h' => absurd h' (hy w)
  · obtain ⟨⟨u, u1, u2⟩, hu⟩ := hx
    obtain ⟨⟨v, v1, v2⟩, hv⟩ := hy
    refine ⟨?_, fun w hw => hw.elim (fun h => (hu w h).trans (le_max_left _ _)) fun h => (hv w h).trans (le_max_right _ _)⟩
    rcases le_total x y with h | h
    · exact ⟨v, .inr v1, by rw [max_eq_right h, v2]⟩
    · exact ⟨u, .inl u1, by rw [max_eq_left h, u2]⟩

theorem Top.part {i : ℕ} {t x : ℤ} (h : Top S i t a b x) : Part S i t (fun w => a ≤ w ∧ w ≤ b) (some x) :=
  ⟨let ⟨w, h1, h2, h3⟩ := h.1; ⟨w, ⟨h1, h2⟩, h3⟩, fun w hw => h.2 w hw.1 hw.2⟩

theorem ask_does (hU : Use S n κ o g) (hM : MapGood M invM PM) (hK : CornerStmt) {i : ℕ} {p : Point} {t lo hi : ℤ} (hi' : S.src[i]? = some p)
    (ht : IsV S.X S.Y t) (hs : Sees S p t lo hi) (hlo : -S.X ≤ lo) (hhi : hi ≤ S.Y) : ∀ (T : Node μ) (k : ℕ) (a b : ℤ), Ok S (invM g.N) T a b →
      -S.X ≤ a → a ≤ b → b ≤ S.Y → b - a < 2 ^ k → Does (ask M o i t lo hi T a b) ((1 + 2 * k * ends (lo - 1) hi a b) * (envC PM g.N κ + 1))
        (Part S i t fun w => (a ≤ w ∧ w ≤ b) ∧ lo ≤ w ∧ w ≤ hi)
  | .flat, k, a, b, h, ha, hab, hb, _ => by
    apply Does.le (c := envC PM g.N κ + 1)
    · apply Does.le
      · apply Does.tick
        refine Does.ite (c := lg g.N * (κ + 1) + 3 * κ + 1) (d := 0) (fun hc => ?_) fun hc => Does.ret fun w hw => by omega
        exact Does.out ((flat_does hU hK hi' (by omega) hc (by omega) ht (fun e h1 h2 => h e (by omega) (by omega))
          (hs.sub (by omega) (by omega))).imp fun x hx => hx.part.congr fun w => by omega)
      · simp only [envC]; omega
    · exact Nat.le_mul_of_pos_left _ (by omega)
  | .fork θ l r, k, a, b, h, ha, _, hb, hk => by
    have hE : 1 ≤ envC PM g.N κ + 1 := by omega
    by_cases h1 : lo ≤ a ∧ b ≤ hi
    · apply Does.le (c := envC PM g.N κ + 1)
      · apply Does.le
        · apply Does.tick
          rw [ite_eq_left h1]
          exact Does.out ((env_does hU hM hK hi' ht (.fork θ l r) (lg g.N) a b h ha h.1.le hb (short hU ha hb) (hs.sub h1.1 h1.2)).imp
            fun x hx => hx.part.congr fun w => by omega)
        · simp only [envC]; omega
      · exact Nat.le_mul_of_pos_left _ (by omega)
    · by_cases h2 : hi < a ∨ b < lo
      · apply Does.le (c := 1 + 0)
        · apply Does.tick
          rw [ite_eq_right h1, ite_eq_left h2]
          exact Does.ret fun w hw => by omega
        · exact hE.trans (Nat.le_mul_of_pos_left _ (by omega))
      · obtain ⟨j, rfl, k1, k2, m1, m2⟩ := halve h.1 hk
        have e1 := ask_does hU hM hK hi' ht hs hlo hhi l j _ _ h.2.1 ha m1 (by omega) k1
        have e2 := ask_does hU hM hK hi' ht hs hlo hhi r j _ _ h.2.2.1 (by omega) m2 hb k2
        have hd := ends_split (lo - 1) hi m1 m2
        have hp : 1 ≤ ends (lo - 1) hi a b := by unfold ends; split_ifs <;> omega
        apply Does.le
        · apply Does.tick
          rw [ite_eq_right h1, ite_eq_right h2]
          step e1 with x hx
          exact Does.out (e2.imp fun y hy => (hx.join hy).congr fun w => by omega)
        · generalize envC PM g.N κ + 1 = E at *
          generalize ends (lo - 1) hi a b = c at *
          generalize ends (lo - 1) hi a ((a + b) / 2) = u at *
          generalize ends (lo - 1) hi ((a + b) / 2 + 1) b = v at *
          have h1 : 2 * j * (u + v) * E ≤ 2 * j * c * E := by gcongr
          have h2 : (1 + 2 * (j + 1) * c) * E = E + 2 * j * c * E + 2 * (c * E) := by ring
          have h3 : (1 + 2 * j * u) * E + (1 + 2 * j * v) * E = 2 * E + 2 * j * (u + v) * E := by ring
          have h4 : E ≤ c * E := Nat.le_mul_of_pos_left _ hp
          omega

def probeC (PM : Price) (n κ : ℕ) : ℕ := κ + 2 * (lg n * (κ + 1)) + 3 + (1 + 4 * lg n) * (envC PM n κ + 1)

theorem probe_does (hU : Use S n κ o g) (hM : MapGood M invM PM) (hK : CornerStmt) {i : ℕ} (hi : i < S.src.length) {t : ℤ} (ht : IsV S.X S.Y t)
    {T : Node μ} (hT : Ok S (invM g.N) T (-S.X) S.Y) (a b : ℤ) : Does (probeS M o ⟨g, T⟩ i t a b) (probeC PM g.N κ) (S.Best i t a b) := by
  obtain ⟨p, hp⟩ : ∃ p, S.src[i]? = some p := ⟨_, List.getElem?_eq_getElem hi⟩
  have cP := hU.good.cutP
  have hw := hU.wide
  have hv := ht.1.trans ht.2
  have rP : ∀ w, Does (o.P w) κ (· = S.P w) := hU.see.1
  have rQ : ∀ w, Does (o.Q w) κ (· = S.Q w) := hU.see.2.1
  have row : ∀ w, S.Row i t a b w ↔ (max a (-S.X) ≤ w ∧ w ≤ min b S.Y) ∧ (p.2 ≤ S.P w + w ∧ S.P w ≤ S.Q t) ∧ p.1 ≤ S.P w ∧ S.P w + w ≤ S.Q t + t := by
    intro w
    simp only [Shelf.Row, IsV, hp, Option.some.injEq, exists_eq_left', Prod.le_def, vertex]
    omega
  have best : ∀ x, Part S i t (S.Row i t a b) x → S.Best i t a b x := fun x hx => by cases x <;> exact hx
  -- without rows in range both searches end at once
  have f1 : Does (first (max a (-S.X)) (min b S.Y) fun w => do let x ← o.P w; return decide (p.2 ≤ x + w ∧ x ≤ S.Q t)) (lg g.N * (κ + 1) + 1)
      fun r => (max a (-S.X) ≤ min b S.Y → max a (-S.X) ≤ r) ∧ (min b S.Y < max a (-S.X) → r = min b S.Y + 1) ∧
        ∀ w, max a (-S.X) ≤ w → w ≤ min b S.Y → (r ≤ w ↔ p.2 ≤ S.P w + w ∧ S.P w ≤ S.Q t) := by
    by_cases h : max a (-S.X) ≤ min b S.Y
    · exact (first_does (N := g.N) (G := fun w => p.2 ≤ S.P w + w ∧ S.P w ≤ S.Q t) (by omega) (by omega)
        (fun w _ _ => ((rP w).imp (Q' := fun x => (decide (p.2 ≤ x + w ∧ x ≤ S.Q t) = true ↔ p.2 ≤ S.P w + w ∧ S.P w ≤ S.Q t))
          (by rintro _ rfl; simp)).out)
        (fun u w h1 h2 h3 h4 => by have := cut_mono cP (s := u) (t := w) (by omega) h2 (by omega); omega)).imp
          fun r ⟨h1, _, h3⟩ => ⟨fun _ => h1, fun h' => by omega, h3⟩
    · exact ⟨⟨fun h' => absurd h' h, fun _ => first_empty _ (by omega), fun w h1 h2 => by omega⟩, first_cost_le (by omega) fun w h1 h2 => by omega⟩
  have f2 : Does (last (max a (-S.X)) (min b S.Y) fun w => do let x ← o.P w; return decide (p.1 ≤ x ∧ x + w ≤ S.Q t + t)) (lg g.N * (κ + 1) + 1)
      fun r => r ≤ min b S.Y ∧ (min b S.Y < max a (-S.X) → r = min b S.Y) ∧
        ∀ w, max a (-S.X) ≤ w → w ≤ min b S.Y → (w ≤ r ↔ p.1 ≤ S.P w ∧ S.P w + w ≤ S.Q t + t) := by
    by_cases h : max a (-S.X) ≤ min b S.Y
    · exact (last_does (N := g.N) (G := fun w => p.1 ≤ S.P w ∧ S.P w + w ≤ S.Q t + t) (by omega) (by omega)
        (fun w _ _ => ((rP w).imp (Q' := fun x => (decide (p.1 ≤ x ∧ x + w ≤ S.Q t + t) = true ↔ p.1 ≤ S.P w ∧ S.P w + w ≤ S.Q t + t))
          (by rintro _ rfl; simp)).out)
        (fun u w h1 h2 h3 h4 => by have := cut_mono cP (s := u) (t := w) (by omega) h2 (by omega); omega)).imp
          fun r ⟨_, h2, h3⟩ => ⟨h2, fun h' => by omega, h3⟩
    · have e : (last (max a (-S.X)) (min b S.Y) fun w => do let x ← o.P w; return decide (p.1 ≤ x ∧ x + w ≤ S.Q t + t)).val = min b S.Y := by
        simp only [last, val_bind, val_pure]; rw [first_empty _ (by omega)]; omega
      exact ⟨⟨e.le, fun _ => e, fun w h1 h2 => by omega⟩, last_cost_le (by omega) fun w h1 h2 => by omega⟩
  unfold probeS
  simp only [hU.fits.X, hU.fits.Y, point_eq hU.fits hp]
  apply Does.le
  · apply Does.tick
    step rQ t with u rfl
    step f1 with lo ⟨l1, l2, l3⟩
    step f2 with hi ⟨h1, h2, h3⟩
    refine Does.ite (c := (1 + 4 * lg g.N) * (envC PM g.N κ + 1)) (d := 0) (fun hc => ?_) fun hc => Does.ret (best none fun w hw => ?_)
    · have h4 : max a (-S.X) ≤ min b S.Y := by by_contra h; have := l2 (by omega); have := h2 (by omega); omega
      have l1 := l1 h4
      have hs : Sees S p t lo hi := fun w w1 w2 => by
        have a1 := (l3 w (by omega) (by omega)).1 w1
        have a2 := (h3 w (by omega) (by omega)).1 w2
        simp only [Prod.le_def, vertex]; omega
      refine ((ask_does hU hM hK hp ht hs (by omega) (by omega) T (lg g.N) _ _ hT le_rfl hv le_rfl (short hU le_rfl le_rfl)).imp
        fun x hx => best x (hx.congr fun w => ?_)).le ?_
      · rw [row]
        constructor
        · rintro ⟨_, w1, w2⟩
          have w3 : max a (-S.X) ≤ w := by omega
          exact ⟨⟨w3, by omega⟩, (l3 w w3 (by omega)).1 w1, (h3 w w3 (by omega)).1 w2⟩
        · rintro ⟨⟨w1, w2⟩, w3, w4⟩
          exact ⟨by omega, (l3 w w1 w2).2 w3, (h3 w w1 w2).2 w4⟩
      · have := ends_le (lo - 1) hi (-S.X) S.Y
        have h5 : 2 * lg g.N * ends (lo - 1) hi (-S.X) S.Y ≤ 2 * lg g.N * 2 := by gcongr
        exact Nat.mul_le_mul_right _ (by omega)
    · obtain ⟨⟨w1, w2⟩, w3, w4⟩ := (row w).1 hw
      have := (l3 w w1 w2).2 w3; have := (h3 w w1 w2).2 w4; omega
  · simp only [probeC, Nat.max_zero]; omega

end DynLIS.CubeBlock.K5
