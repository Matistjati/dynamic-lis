module

public import RangeLIS.CubeBlock.SelRead

/-!
# The shared selector: forks as tables, and the build

`Frame.decides`, `Frame.upCol`, `Frame.upSrc`, `Frame.fork`, `Frame.tells` translate between the invariant at a fork and the tables of `SelRun.lean`.
`bld_does`: the build gives a tree with the invariant, for about one sweep step for each cell and level. A test of a fork can begin only at the
first column or right after a listed cell: a cell of a row without a label joins equal labels (`LabelStmt`), and then its two columns do not both
see the stretch (`no_plain`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.multiGoal false

namespace DynLIS.CubeBlock.K5

open WaveLIS DirectLIS CubeOuter RangeLIS RangeLIS.Steps K3

variable {μ : Type} {S : Shelf} {n κ : ℕ} {o : Eyes} {g : Base} {M : MapOps μ} {invM : ℕ → μ → (ℤ → ℤ) → Prop} {PM : Price} {a b : ℤ}
  {I J : ℤ × ℤ}

/-! ### Forks and tables -/

/-- The tests of a fork, with integers for the sources. -/
def WinsZ (S : Shelf) (a b i t : ℤ) : Prop := Wins S i.toNat t a b

theorem Frame.source (h : Frame S a b I J) {i : ℤ} (h1 : I.1 ≤ i) (h2 : i ≤ I.2) : ∃ p, S.src[i.toNat]? = some p ∧ ((i.toNat : ℕ) : ℤ) = i := by
  have := h.i₀; have := h.i₁
  exact ⟨_, List.getElem?_eq_getElem (by omega), by omega⟩

theorem Frame.isV (h : Frame S a b I J) {t : ℤ} (h1 : J.1 ≤ t) (h2 : t ≤ J.2) : IsV S.X S.Y t := ⟨h.j₀.trans h1, h2.trans h.j₁⟩

theorem Frame.sees (h : Frame S a b I J) {i t : ℤ} {p : Point} (hi : S.src[i.toNat]? = some p) (e : ((i.toNat : ℕ) : ℤ) = i) (h1 : I.1 ≤ i)
    (h2 : i ≤ I.2) (h3 : J.1 ≤ t) (h4 : t ≤ J.2) : Sees S p t a b := (h.iff _ p t hi (h.isV h3 h4)).2 ⟨by omega, h3, h4⟩

theorem Frame.decides (h : Frame S a b I J) (hU : Use S n κ o g) (hM : MapGood M invM PM) (hK : CornerStmt) {l r : Node μ}
    (hT : Halves S (invM g.N) l r a b) (ha : -S.X ≤ a) (hb : b ≤ S.Y) :
    Decides (wins M o l r a b) (WinsZ S a b) (2 * envC PM g.N κ) I.1 I.2 J.1 J.2 := by
  intro i t h1 h2 h3 h4
  obtain ⟨p, hp, e⟩ := h.source h1 h2
  have := wins_does hU hM hK hp (h.isV h3 h4) hT ha hb (h.sees hp e h1 h2 h3 h4)
  rwa [e] at this

theorem Frame.upCol (h : Frame S a b I J) (hL : LaterStmt) (hS : S.Good n) (ha : -S.X ≤ a) (hb : b ≤ S.Y) :
    UpCol (WinsZ S a b) I.1 I.2 J.1 J.2 := by
  intro i t t' h1 h2 h3 h4 h5 hw
  obtain ⟨p, hp, e⟩ := h.source h1 h2
  exact wins_col hL hS hp ha hb (h.isV h3 (h4.trans h5)) (h.isV (h3.trans h4) h5) h4 (h.sees hp e h1 h2 h3 (h4.trans h5))
    (h.sees hp e h1 h2 (h3.trans h4) h5) hw

theorem Frame.upSrc (h : Frame S a b I J) (hL : LaterStmt) (hS : S.Good n) (hC : S.Coherent) (ha : -S.X ≤ a) (hb : b ≤ S.Y) :
    UpSrc (WinsZ S a b) I.1 I.2 J.1 J.2 := by
  intro i i' t h1 h2 h3 h4 h5 hw
  obtain ⟨p, hp, e⟩ := h.source h1 (h2.trans h3)
  obtain ⟨p', hp', e'⟩ := h.source (h1.trans h2) h3
  exact wins_src hL hS hC hp hp' (by omega) ha hb (h.isV h4 h5) (h.sees hp e h1 (h2.trans h3) h4 h5) (h.sees hp' e' (h1.trans h2) h3 h4 h5) hw

theorem Frame.fork (h : Frame S a b I J) {F : ℤ → ℤ} (hF : I.1 ≤ I.2 ∧ J.1 ≤ J.2 → Tells F (WinsZ S a b) I.1 I.2 J.1 J.2) (i : ℕ) (p : Point) (t : ℤ)
    (hi : S.src[i]? = some p) (ht : IsV S.X S.Y t) (hs : Sees S p t a b) : F i ≤ t ↔ Wins S i t a b := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (h.iff i p t hi ht).1 hs
  have := hF ⟨h1.trans h2, h3.trans h4⟩ i t h1 h2 h3 h4
  rwa [WinsZ, Int.toNat_natCast] at this

theorem Frame.tells (h : Frame S a b I J) {F : ℤ → ℤ} {W : ℤ → ℤ → Prop}
    (hF : ∀ (i : ℕ) p t, S.src[i]? = some p → IsV S.X S.Y t → Sees S p t a b → (F i ≤ t ↔ W i t)) : Tells F W I.1 I.2 J.1 J.2 := by
  intro i t h1 h2 h3 h4
  obtain ⟨p, hp, e⟩ := h.source h1 h2
  have := hF i.toNat p t hp (h.isV h3 h4) (h.sees hp e h1 h2 h3 h4)
  rwa [e] at this

/-! ### Cells -/

/-- An edge of a stretch and an edge between two columns that see the stretch have different labels. -/
theorem no_plain {X Y : ℤ} {P Q : ℤ → ℤ} (hP : IsCut X Y P) {e t : ℤ} (ha : -X ≤ a) (hb : b ≤ Y) (h1 : a ≤ e) (h2 : e < b)
    (h3 : P a ≤ Q (t + 1)) (h4 : P b + b ≤ Q t + t) : label P e ≠ label Q t := by
  have c1 := cut_mono hP ha h1 (by omega)
  have c2 := cut_mono hP (s := e + 1) (t := b) (by omega) (by omega) hb
  have c3 := cut_mono hP (s := e) (t := e + 1) (by omega) (by omega) (by omega)
  unfold label
  split_ifs with x y y <;> simp only [ne_eq, Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true, true_and] <;> omega

theorem filter_split {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true → False) (l : List α) :
    (l.filter p).length + (l.filter q).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x
    rcases hp : p x with - | - <;> rcases hq : q x with - | - <;> simp [hp, hq] at this ⊢ <;> omega

/-- The columns right after some cells. -/
theorem mem_after {cs : Cells} {p : ℤ × ℤ → Bool} {t : ℤ} :
    t ∈ (cs.filter p).map (fun z => z.2 + 1) ↔ ∃ e, (e, t - 1) ∈ cs ∧ p (e, t - 1) = true := by
  simp only [List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ⟨e, c, ⟨h1, h2⟩, rfl⟩; exact ⟨e, by simpa using h1, by simpa using h2⟩
  · rintro ⟨e, h1, h2⟩; exact ⟨e, t - 1, ⟨h1, h2⟩, by ring⟩

/-- `cs` are the cells of the row edges inside `a … b`, by column. -/
structure Listed (S : Shelf) (cs : Cells) (a b : ℤ) : Prop where
  order : cs.Pairwise fun p q => p.2 ≤ q.2
  mem : ∀ e c, (e, c) ∈ cs ↔ (a ≤ e ∧ e < b) ∧ IsE S.X S.Y c ∧ label S.P e ∈ labels S.Z ∧ raw (mat S.P S.Q S.Z) e c = 1

theorem events_order {cs : Cells} (h : cs.Pairwise fun p q => p.2 ≤ q.2) (c₁ c₂ : ℤ) :
    (c₁ :: (cs.filter fun z => decide (c₁ ≤ z.2 ∧ z.2 < c₂)).map fun z => z.2 + 1).Pairwise (· ≤ ·) := by
  refine List.pairwise_cons.2 ⟨fun t ht => ?_, List.pairwise_map.2 ((h.filter _).imp fun h => by omega)⟩
  obtain ⟨e, _, h⟩ := mem_after.1 ht
  simp only [decide_eq_true_eq] at h; omega

theorem events_range {cs : Cells} {c₁ c₂ : ℤ} (h : c₁ ≤ c₂) :
    ∀ t ∈ c₁ :: (cs.filter fun z => decide (c₁ ≤ z.2 ∧ z.2 < c₂)).map fun z => z.2 + 1, c₁ ≤ t ∧ t ≤ c₂ := by
  intro t ht
  rcases List.mem_cons.1 ht with rfl | ht
  · exact ⟨le_rfl, h⟩
  · obtain ⟨e, _, h⟩ := mem_after.1 ht
    simp only [decide_eq_true_eq] at h; omega

theorem Listed.left {cs : Cells} (h : Listed S cs a b) (hab : (a + b) / 2 ≤ b) :
    Listed S (cs.filter fun z => decide (z.1 < (a + b) / 2)) a ((a + b) / 2) := by
  refine ⟨h.order.filter _, fun e c => ?_⟩
  simp only [List.mem_filter, h.mem, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ => ⟨⟨h1, h4⟩, h3⟩, fun ⟨⟨h1, h4⟩, h3⟩ => ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩⟩

theorem Listed.right {cs : Cells} (h : Listed S cs a b) (hab : a ≤ (a + b) / 2) :
    Listed S (cs.filter fun z => decide ((a + b) / 2 < z.1)) ((a + b) / 2 + 1) b := by
  refine ⟨h.order.filter _, fun e c => ?_⟩
  simp only [List.mem_filter, h.mem, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨_, h2⟩, h3⟩, h4⟩ => ⟨⟨by omega, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨⟨by omega, h2⟩, h3⟩, by omega⟩⟩

/-! ### The build -/

/-- The steps of one fork and one of its cells. -/
def forkC (PM : Price) (n κ : ℕ) : ℕ := frameC n κ + PM.unit n 0 + 3 * turn PM n (2 * envC PM n κ) + 12

theorem bld_does (hU : Use S n κ o g) (hM : MapGood M invM PM) (hK : CornerStmt) (hL : LaterStmt) (hE : EventStmt) (h1 : UnitStmt) (hB : LabelStmt)
    (hC : S.Coherent) (hZ : S.Z = S.Z₀) (hk : 0 < S.src.length) : ∀ (k : ℕ) (cs : Cells) (a b : ℤ), Listed S cs a b → -S.X ≤ a → a ≤ b → b ≤ S.Y →
      b - a < 2 ^ k → Does (bld M o g cs a b) (k * cs.length * forkC PM g.N κ + 1) fun T => Ok S (invM g.N) T a b := by
  obtain ⟨gZ, eZ⟩ := good_grid hU.good hk
  obtain ⟨u1, u2, -⟩ := h1 S.X S.Y S.P S.Q S.Z gZ hU.good.cutP hU.good.cutQ hU.good.under
  have empty : ∀ a b, Listed S [] a b → -S.X ≤ a → b ≤ S.Y → Ok S (invM g.N) .flat a b := by
    intro a b h ha hb e h1 h2
    rw [← hZ, and_self]
    intro hl
    obtain ⟨c, ⟨c1, c2⟩, _⟩ := u2 e ⟨by omega, by omega⟩
    exact absurd ((h.mem e c).2 ⟨⟨h1, h2⟩, c1, hl, c2⟩) (by simp)
  intro k
  induction k with
  | zero =>
    intro cs a b _ ha hab hb hlt
    rw [pow_zero] at hlt
    rw [bld]
    refine Does.le (c := 1 + 0) (Does.tick (Does.no (by omega) (Does.ret fun e h1 h2 => ?_))) (by omega)
    omega
  | succ k ih =>
    intro cs a b hcs ha hab hb hlt
    rw [bld]
    by_cases h : a < b ∧ cs.isEmpty = false
    swap
    · refine Does.le (c := 1 + 0) (Does.tick (Does.no h (Does.ret ?_))) (by omega)
      rcases cs with - | ⟨z, cs⟩
      · exact empty a b hcs ha hb
      · intro e h1 h2; exact absurd ⟨by omega, rfl⟩ h
    obtain ⟨j, hj, k1, k2, m1, m2⟩ := halve h.1 hlt
    obtain rfl : k = j := by omega
    have hl : 1 ≤ cs.length := by have := h.2; rcases cs with - | ⟨z, cs⟩ <;> simp at this ⊢
    have e1 := ih _ _ _ (hcs.left (by omega)) ha m1 (by omega) k1
    have e2 := ih _ _ _ (hcs.right m1) (by omega) m2 hb k2
    have hs := filter_split (fun z : ℤ × ℤ => decide (z.1 < (a + b) / 2)) (fun z => decide ((a + b) / 2 < z.1)) (by simp; omega) cs
    have hn := hU.many
    apply Does.le
    · apply Does.tick
      apply Does.yes h
      step Does.filter _ cs with cl rfl
      step Does.filter _ cs with cr rfl
      step e1 with l okl
      step e2 with r okr
      apply frame_does hU ha hab hb
      intro I J hF
      step const_does hM g.N 0 with θ hθ
      refine Does.ite (c := cs.length + 1 + (cs.length + 1 + (cs.length + 2) * turn PM g.N (2 * envC PM g.N κ))) (d := 0) (fun hIJ => ?_) fun hIJ =>
        Does.ret ⟨h.1, okl, okr, _, hθ, hF.fork (F := fun _ => 0) fun h => absurd h hIJ⟩
      have hlen := List.length_filter_le (fun z : ℤ × ℤ => decide (J.1 ≤ z.2 ∧ z.2 < J.2)) cs
      step Does.filter _ cs with cc rfl
      step (Does.map (fun z : ℤ × ℤ => z.2 + 1) (cs.filter fun z => decide (J.1 ≤ z.2 ∧ z.2 < J.2))).le (d := cs.length + 1) (by omega) with ev rfl
      have hi₁ := hF.i₁
      refine Does.out (((sweep_does hM (n := g.N) (κ := 2 * envC PM g.N κ) (q := wins M o l r a b) (W := WinsZ S a b)
        (hF.decides hU hM hK ⟨h.1, okl, okr⟩ ha hb) (hF.upCol hL hU.good ha hb) (hF.upSrc hL hU.good hC ha hb) hF.i₀ (by omega) (by omega) (by omega)
        _ I.2 θ _ (events_order hcs.order J.1 J.2) (events_range hIJ.2) (by omega) le_rfl hθ
        fun i t i1 i2 t1 t2 => begins (by simp) (fun t t1 t2 ht => ?_) t t1 t2).imp
          fun θ' ⟨F', h1, h2, _⟩ => ⟨h.1, okl, okr, F', h1, hF.fork fun _ => h2⟩).le (Nat.mul_le_mul_right _ (by simp; omega)))
      -- a test begins only right after a listed cell
      obtain ⟨p, hp, e⟩ := hF.source i1 i2
      have s1 := (sees_iff hU.good.cutP ha hab hb).1 (hF.sees hp e i1 i2 (t := t) t1 t2.le)
      have s2 := (sees_iff hU.good.cutP ha hab hb).1 (hF.sees hp e i1 i2 (t := t + 1) (by omega) (by omega))
      have ve : IsE S.X S.Y t := ⟨hF.j₀.trans t1, t2.trans_le hF.j₁⟩
      refine (wins_step hE hU.good (lt_of_get hp) ⟨ha, by omega⟩ ⟨by omega, hb⟩ ve fun e' h1 h2 => ?_).1
      refine (u1 e' t ⟨by omega, by omega⟩ ve).resolve_right fun h3 => ?_
      by_cases h4 : label S.P e' ∈ labels S.Z
      · refine ht (List.mem_cons_of_mem _ (mem_after.2 ⟨e', ?_, ?_⟩))
        · rw [add_sub_cancel_right]; exact (hcs.mem e' t).2 ⟨⟨h1, h2⟩, ve, h4, h3⟩
        · simp only [add_sub_cancel_right, decide_eq_true_eq]; omega
      · rw [hB S.X S.Y S.P S.Q S.Z e' t gZ hU.good.cutP hU.good.cutQ hU.good.under ⟨by omega, by omega⟩ ve (.inl (by rw [eZ]; exact h4)),
          ite_eq_right (no_plain hU.good.cutP ha hb h1 h2 s2.2.1 s1.2.2)] at h3
        omega
    · rw [Nat.max_zero]
      generalize (cs.filter fun z : ℤ × ℤ => decide (z.1 < (a + b) / 2)).length = x at *
      generalize (cs.filter fun z : ℤ × ℤ => decide ((a + b) / 2 < z.1)).length = y at *
      generalize cs.length = m at *
      have t1 : k * x * forkC PM g.N κ + k * y * forkC PM g.N κ ≤ k * m * forkC PM g.N κ := by
        rw [← Nat.add_mul, ← Nat.mul_add]; gcongr
      have t2 : (k + 1) * m * forkC PM g.N κ = k * m * forkC PM g.N κ + m * forkC PM g.N κ := by ring
      have t3 : forkC PM g.N κ ≤ m * forkC PM g.N κ := Nat.le_mul_of_pos_left _ hl
      have t4 : m * forkC PM g.N κ = m * (frameC g.N κ + PM.unit g.N 0) + 3 * (m * turn PM g.N (2 * envC PM g.N κ)) + 12 * m := by
        unfold forkC; ring
      have t5 : frameC g.N κ + PM.unit g.N 0 ≤ m * (frameC g.N κ + PM.unit g.N 0) := Nat.le_mul_of_pos_left _ hl
      have t6 : turn PM g.N (2 * envC PM g.N κ) ≤ m * turn PM g.N (2 * envC PM g.N κ) := Nat.le_mul_of_pos_left _ hl
      rw [t2, Nat.add_mul m 2]
      omega

end DynLIS.CubeBlock.K5
