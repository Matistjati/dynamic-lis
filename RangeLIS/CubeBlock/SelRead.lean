module

public import RangeLIS.CubeBlock.SelGeo

/-!
# The shared selector: reading a tree that satisfies the invariant

`env_does`: a descent finds the best value of a stretch in one path. `wins_does`: so the test of a fork is decided from its two halves.
`frame_does`: the sources and the columns that are comparable with all rows of a stretch are an interval each. None of this needs `Coherent`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.multiGoal false

namespace DynLIS.CubeBlock.K5

open WaveLIS DirectLIS CubeOuter RangeLIS RangeLIS.Steps K3

variable {μ : Type} {S : Shelf} {n κ : ℕ} {o : Eyes} {g : Base} {M : MapOps μ} {invM : ℕ → μ → (ℤ → ℤ) → Prop} {PM : Price} {a b : ℤ}

/-- The fixed data of a state fit the shelf. -/
structure Fits (g : Base) (S : Shelf) : Prop where
  X : g.X = S.X
  Y : g.Y = S.Y
  N : g.N = max (S.X + S.Y).toNat S.src.length
  src : g.src = S.src.toArray

/-- What all programs below may use: a shelf, eyes that see it, a state that fits. -/
structure Use (S : Shelf) (n κ : ℕ) (o : Eyes) (g : Base) : Prop where
  good : S.Good n
  see : S.See o κ
  fits : Fits g S

theorem Use.wide (h : Use S n κ o g) : S.X + S.Y ≤ g.N := by have := h.fits.N; omega
theorem Use.many (h : Use S n κ o g) : S.src.length ≤ g.N := by have := h.fits.N; omega

theorem point_eq (h : Fits g S) {i : ℕ} {p : Point} (hi : S.src[i]? = some p) : g.point i = p := by
  simp [Base.point, h.src, hi]

/-! ### The best value of a stretch -/

def envC (PM : Price) (n κ : ℕ) : ℕ := lg n * (PM.unit n 0 + 1) + lg n * (κ + 1) + 3 * κ + 2

theorem flat_does (hU : Use S n κ o g) (hK : CornerStmt) {i : ℕ} {p : Point} {t : ℤ} (hi : S.src[i]? = some p) (ha : -S.X ≤ a) (hab : a ≤ b)
    (hb : b ≤ S.Y) (ht : IsV S.X S.Y t) (hl : ∀ e, a ≤ e → e < b → label S.P e ∉ labels S.Z₀ ∧ label S.P e ∉ labels S.Z) (hs : Sees S p t a b) :
    Does (flatAt o i t a b) (lg g.N * (κ + 1) + 3 * κ + 1) (Top S i t a b) := by
  have hP := hU.good.cutP
  have rP : ∀ w, Does (o.P w) κ (· = S.P w) := hU.see.1
  have h1 : Does (corner o a b) (κ + (lg g.N * (κ + 1) + 1)) fun w => a ≤ w ∧ w ≤ b ∧ S.P w = S.P a ∧ (w = b ∨ S.P (w + 1) < S.P w) := by
    have hw := hU.wide
    step rP a with x rfl
    have := last_does (N := g.N) (κ := κ) (lo := a) (hi := b) (p := fun w => do let y ← o.P w; return decide (y = S.P a))
      (G := fun w => S.P w = S.P a) (by omega) (by omega)
      (fun w _ _ => ((rP w).imp (Q' := fun y => (decide (y = S.P a) = true ↔ S.P w = S.P a)) (by rintro _ rfl; simp)).out)
      (fun v w h1 h2 h3 h4 => by have := cut_mono hP ha h1 (by omega); have := cut_mono hP (by omega) h2 (by omega); omega)
    refine this.imp fun r ⟨h1, h2, h3⟩ => ?_
    have h4 := (h3 a le_rfl hab).2 rfl
    have h5 := (h3 r h4 h2).1 le_rfl
    refine ⟨h4, h2, h5, ?_⟩
    by_cases hr : r = b
    · exact .inl hr
    · have h6 := (not_congr (h3 (r + 1) (by omega) (by omega))).1 (by omega)
      have := cut_mono hP (s := r) (t := r + 1) (by omega) (by omega) (by omega)
      exact .inr (by omega)
  apply Does.le
  · step h1 with w ⟨h1, h2, h3, h4⟩
    have hv : IsV S.X S.Y w := ⟨by omega, by omega⟩
    have rf : Does (o.f i w) κ (· = S.f i w) := hU.see.2.2.1 i p w hi hv (hs w h1 h2).1
    have rA : Does (o.A w t) κ (· = mat S.P S.Q S.Z w t) := hU.see.2.2.2 w t hv ht
    step rf with x rfl
    refine Does.out (rA.imp ?_)
    rintro _ rfl
    exact corner_top hK hU.good hi ⟨ha, by omega⟩ ⟨by omega, hb⟩ ht hl hs h1 h2 h3 h4
  · omega

/-- Both halves of a stretch have half its length. -/
theorem halve {k : ℕ} (hab : a < b) (hk : b - a < 2 ^ k) :
    ∃ j, k = j + 1 ∧ (a + b) / 2 - a < 2 ^ j ∧ b - ((a + b) / 2 + 1) < 2 ^ j ∧ a ≤ (a + b) / 2 ∧ (a + b) / 2 + 1 ≤ b := by
  rcases k with - | j
  · rw [pow_zero] at hk; omega
  · rw [pow_succ] at hk
    refine ⟨j, rfl, ?_⟩
    generalize (2 : ℤ) ^ j = q at *
    omega

theorem env_does (hU : Use S n κ o g) (hM : MapGood M invM PM) (hK : CornerStmt) {i : ℕ} {p : Point} {t : ℤ} (hi : S.src[i]? = some p)
    (ht : IsV S.X S.Y t) : ∀ (T : Node μ) (k : ℕ) (a b : ℤ), Ok S (invM g.N) T a b → -S.X ≤ a → a ≤ b → b ≤ S.Y → b - a < 2 ^ k → Sees S p t a b →
      Does (env M o i t T a b) (k * (PM.unit g.N 0 + 1) + (lg g.N * (κ + 1) + 3 * κ + 2)) (Top S i t a b)
  | .flat, k, a, b, h, ha, hab, hb, _, hs => by
    apply Does.le
    · apply Does.tick
      exact flat_does hU hK hi ha hab hb ht h hs
    · omega
  | .fork θ l r, k, a, b, ⟨h1, h2, h3, F, h4, h5⟩, ha, _, hb, hk, hs => by
    obtain ⟨j, rfl, k1, k2, m1, m2⟩ := halve h1 hk
    have hx := lt_of_get hi
    have hn := hU.many
    apply Does.le
    · apply Does.tick
      step get_does hM h4 (i := i) ⟨by omega, by omega⟩ with c rfl
      refine Does.ite (c := j * (PM.unit g.N 0 + 1) + (lg g.N * (κ + 1) + 3 * κ + 2)) (d := j * (PM.unit g.N 0 + 1) + (lg g.N * (κ + 1) + 3 * κ + 2))
        (fun hc => ?_) fun hc => ?_
      · exact (env_does hU hM hK hi ht r j _ _ h3 (by omega) m2 hb k2 (hs.sub (by omega) le_rfl)).imp
          fun y hy => hy.later h1 ((h5 i p t hi ht hs).1 hc)
      · exact (env_does hU hM hK hi ht l j _ _ h2 ha m1 (by omega) k1 (hs.sub le_rfl (by omega))).imp
          fun x hx => hx.earlier h1 fun hw => hc ((h5 i p t hi ht hs).2 hw)
    · rw [max_self, Nat.add_mul j 1]; omega

theorem short (hU : Use S n κ o g) (ha : -S.X ≤ a) (hb : b ≤ S.Y) : b - a < 2 ^ lg g.N := by
  have h1 := hU.wide
  have h2 : ((g.N + 2 : ℕ) : ℤ) < ((2 ^ lg g.N : ℕ) : ℤ) := by exact_mod_cast lt_two_pow_lg g.N
  push_cast at h2; omega

/-- The two halves are described by trees. -/
structure Halves (S : Shelf) (I : μ → (ℤ → ℤ) → Prop) (l r : Node μ) (a b : ℤ) : Prop where
  lt : a < b
  left : Ok S I l a ((a + b) / 2)
  right : Ok S I r ((a + b) / 2 + 1) b

theorem wins_does (hU : Use S n κ o g) (hM : MapGood M invM PM) (hK : CornerStmt) {i : ℕ} {p : Point} {t : ℤ} (hi : S.src[i]? = some p)
    (ht : IsV S.X S.Y t) {l r : Node μ} (h : Halves S (invM g.N) l r a b) (ha : -S.X ≤ a) (hb : b ≤ S.Y) (hs : Sees S p t a b) :
    Does (wins M o l r a b i t) (2 * envC PM g.N κ) fun c => c = true ↔ Wins S i t a b := by
  have hab := h.lt
  have e1 := env_does hU hM hK hi ht l (lg g.N) _ _ h.left ha (by omega) (by omega) (short hU ha (by omega)) (hs.sub le_rfl (by omega))
  have e2 := env_does hU hM hK hi ht r (lg g.N) _ _ h.right (by omega) (by omega) hb (short hU (by omega) hb) (hs.sub (by omega) le_rfl)
  unfold wins
  rw [Int.toNat_natCast]
  apply Does.le
  · step e1 with x hx
    exact Does.out (e2.imp fun y hy => by rw [decide_eq_true_iff]; exact hx.wins hy)
  · simp only [envC]; omega

/-! ### The sources and columns that see a stretch -/

/-- `I` are the sources and `J` the columns that see all rows `a … b`. -/
structure Frame (S : Shelf) (a b : ℤ) (I J : ℤ × ℤ) : Prop where
  i₀ : 0 ≤ I.1
  i₁ : I.2 < S.src.length
  j₀ : -S.X ≤ J.1
  j₁ : J.2 ≤ S.Y
  iff : ∀ (i : ℕ) p t, S.src[i]? = some p → IsV S.X S.Y t → (Sees S p t a b ↔ (I.1 ≤ i ∧ i ≤ I.2) ∧ J.1 ≤ t ∧ t ≤ J.2)

def frameC (n κ : ℕ) : ℕ := 4 * κ + 4 * (lg n * (κ + 2) + 1)

theorem frame_does (hU : Use S n κ o g) (ha : -S.X ≤ a) (hab : a ≤ b) (hb : b ≤ S.Y) {α : Type} {f : ℤ × ℤ → ℤ × ℤ → Run α} {d : ℕ} {R : α → Prop}
    (h : ∀ I J, Frame S a b I J → Does (f I J) d R) :
    Does (do let J ← colsOf o g a b; let I ← srcsOf o g a b; f I J) (frameC g.N κ + d) R := by
  have hw := hU.wide; have hn := hU.many
  have cP := hU.good.cutP; have cQ := hU.good.cutQ
  have rP : ∀ w, Does (o.P w) κ (· = S.P w) := hU.see.1
  have rQ : ∀ w, Does (o.Q w) κ (· = S.Q w) := hU.see.2.1
  have hc : Does (colsOf o g a b) (2 * κ + 2 * (lg g.N * (κ + 1) + 1)) fun J => -S.X ≤ J.1 ∧ J.2 ≤ S.Y ∧
      ∀ t, IsV S.X S.Y t → (J.1 ≤ t ∧ t ≤ J.2 ↔ S.P a ≤ S.Q t ∧ S.P b + b ≤ S.Q t + t) := by
    have f1 := first_does (N := g.N) (κ := κ) (lo := -S.X) (hi := S.Y) (p := fun t => do let q ← o.Q t; return decide (S.P b + b ≤ q + t))
      (G := fun t => S.P b + b ≤ S.Q t + t) (by omega) (by omega)
      (fun t _ _ => ((rQ t).imp (Q' := fun q => (decide (S.P b + b ≤ q + t) = true ↔ S.P b + b ≤ S.Q t + t)) (by rintro _ rfl; simp)).out)
      (fun s t h1 h2 h3 h4 => by have := cut_mono cQ h1 h2 h3; omega)
    have f2 := last_does (N := g.N) (κ := κ) (lo := -S.X) (hi := S.Y) (p := fun t => do let q ← o.Q t; return decide (S.P a ≤ q))
      (G := fun t => S.P a ≤ S.Q t) (by omega) (by omega)
      (fun t _ _ => ((rQ t).imp (Q' := fun q => (decide (S.P a ≤ q) = true ↔ S.P a ≤ S.Q t)) (by rintro _ rfl; simp)).out)
      (fun s t h1 h2 h3 h4 => by have := cut_mono cQ h1 h2 h3; omega)
    unfold colsOf
    rw [hU.fits.X, hU.fits.Y]
    apply Does.le
    · step rP a with u rfl
      step rP b with v rfl
      step f1 with j ⟨h1, _, h2⟩
      refine Does.out (f2.imp fun j' ⟨_, h3, h4⟩ => ⟨h1, h3, fun t ht => ?_⟩)
      rw [h2 t ht.1 ht.2, h4 t ht.1 ht.2]; exact and_comm
    · omega
  have hsz : (g.src.size : ℤ) = S.src.length := by simp [hU.fits.src]
  have pt : ∀ i : ℤ, 0 ≤ i → i ≤ (S.src.length : ℤ) - 1 → ∃ h : i.toNat < S.src.length, g.point i = S.src[i.toNat] := fun i h1 h2 =>
    ⟨by omega, by have := point_eq hU.fits (i := i.toNat) (List.getElem?_eq_getElem (by omega)); rwa [Int.toNat_of_nonneg h1] at this⟩
  have an : ∀ i j : ℤ, 0 ≤ i → i ≤ j → j ≤ (S.src.length : ℤ) - 1 → (g.point j).1 ≤ (g.point i).1 ∧ (g.point i).2 ≤ (g.point j).2 := by
    intro i j h1 h2 h3
    rcases h2.eq_or_lt with rfl | h2
    · exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨x1, e1⟩ := pt i h1 (by omega)
      obtain ⟨x2, e2⟩ := pt j (by omega) h3
      rw [e1, e2]
      have := List.pairwise_iff_getElem.1 hU.good.anti i.toNat j.toNat x1 x2 (by omega)
      exact ⟨this.1.le, this.2.le⟩
  have hr : Does (srcsOf o g a b) (2 * κ + 2 * (lg g.N * (1 + 1) + 1)) fun I => 0 ≤ I.1 ∧ I.2 < S.src.length ∧
      ∀ (i : ℕ) p, S.src[i]? = some p → (I.1 ≤ i ∧ i ≤ I.2 ↔ p.1 ≤ S.P b ∧ p.2 ≤ S.P a + a) := by
    have f1 := first_does (N := g.N) (κ := 1) (lo := 0) (hi := (S.src.length : ℤ) - 1) (p := fun i => do tick; return decide ((g.point i).1 ≤ S.P b))
      (G := fun i => (g.point i).1 ≤ S.P b) (by omega) (by omega) (fun i _ _ => ⟨by simp, by simp⟩)
      (fun i j h1 h2 h3 h4 => (an i j h1 h2 h3).1.trans h4)
    have f2 := last_does (N := g.N) (κ := 1) (lo := 0) (hi := (S.src.length : ℤ) - 1)
      (p := fun i => do tick; return decide ((g.point i).2 ≤ S.P a + a)) (G := fun i => (g.point i).2 ≤ S.P a + a) (by omega) (by omega)
      (fun i _ _ => ⟨by simp, by simp⟩)
      (fun i j h1 h2 h3 h4 => (an i j h1 h2 h3).2.trans h4)
    unfold srcsOf
    rw [hsz]
    apply Does.le
    · step rP a with u rfl
      step rP b with v rfl
      step f1 with j ⟨h1, _, h2⟩
      refine Does.out (f2.imp fun j' ⟨_, h3, h4⟩ => ⟨h1, by omega, fun i p hi => ?_⟩)
      have hx := lt_of_get hi
      rw [h2 i (by omega) (by omega), h4 i (by omega) (by omega), point_eq hU.fits hi]
    · omega
  apply Does.le
  · step hc with J ⟨j1, j2, j3⟩
    step hr with I ⟨i1, i2, i3⟩
    exact h I J ⟨i1, i2, j1, j2, fun i p t hi ht => by rw [sees_iff cP ha hab hb, i3 i p hi, j3 t ht]⟩
  · simp only [frameC, Nat.mul_add]; omega

end DynLIS.CubeBlock.K5
