module

public import RangeLIS.CubeBlock.StripGeo

/-!
# The box of a point and one kernel (`box_iff`, `patch_ker`)

The vertices of `P` that see the point `z` are an interval `r₀ … r₁` that contains neither end of the cut, and so are the vertices of `Q`
that `z` sees; binary searches find them (`first_pos`, `first_key`). With `ToggleStmt` the matrices with and without `z` satisfy `PatchHyp` for this
box, and it has at most `2 h + 4` cells (`flip_patch`). So `patch`, given the new entries in the box, returns the new kernel, the moves and the
box as `StripGood` wants them (`patch_ker`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS DirectLIS
open K3 (first)

variable {X Y : ℤ} {P Q : ℤ → ℤ} {N N' : Grid} {κ n h : ℕ} {z : Point}

/-! ### The box -/

theorem first_pos (hP : IsCut X Y P) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n) {p : Eye} (hp : Reads P p κ) {x : ℤ} (h1 : 1 ≤ x) (h2 : x ≤ X) :
    let f := first (-X) Y (fun s => do let a ← p s; return decide (a < x));
    -X < f.val ∧ f.val ≤ Y ∧ (∀ s, IsV X Y s → (P s < x ↔ f.val ≤ s)) ∧ f.cost ≤ lg n * (κ + 1) + 1 := by
  intro f
  let t : ℤ → Run Bool := fun s => do let a ← p s; return decide (a < x)
  have tv : ∀ s, (t s).val = true ↔ P s < x := fun s => by simp [t, (hp s).1]
  have up : K3.Up (-X) Y t := fun i j a b c g => by
    rw [tv] at g ⊢; exact (K1.IsCut.anti hP a b c).trans_lt g
  have iff : ∀ s, IsV X Y s → (P s < x ↔ f.val ≤ s) := fun s hs => (tv s).symm.trans (K3.first_iff up hs.1 hs.2)
  have a := iff (-X) ⟨le_rfl, by omega⟩
  have b := iff Y ⟨by omega, le_rfl⟩
  rw [hP.first] at a; rw [hP.last] at b
  exact ⟨by omega, by omega, iff, K3.first_cost_le (by omega) fun i _ _ => by simpa [t] using (hp i).2⟩

theorem first_key (hP : IsCut X Y P) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n) {p : Eye} (hp : Reads P p κ) {y : ℤ} (h1 : 1 ≤ y) (h2 : y ≤ Y) :
    let f := first (-X) Y (fun s => do let a ← p s; return decide (y ≤ a + s));
    -X < f.val ∧ f.val ≤ Y ∧ (∀ s, IsV X Y s → (y ≤ P s + s ↔ f.val ≤ s)) ∧ f.cost ≤ lg n * (κ + 1) + 1 := by
  intro f
  let t : ℤ → Run Bool := fun s => do let a ← p s; return decide (y ≤ a + s)
  have tv : ∀ s, (t s).val = true ↔ y ≤ P s + s := fun s => by simp [t, (hp s).1]
  have up : K3.Up (-X) Y t := fun i j a b c g => by
    rw [tv] at g ⊢; exact g.trans (K1.IsCut.mono hP a b c)
  have iff : ∀ s, IsV X Y s → (y ≤ P s + s ↔ f.val ≤ s) := fun s hs => (tv s).symm.trans (K3.first_iff up hs.1 hs.2)
  have a := iff (-X) ⟨le_rfl, by omega⟩
  have b := iff Y ⟨by omega, le_rfl⟩
  rw [hP.first] at a; rw [hP.last] at b
  exact ⟨by omega, by omega, iff, K3.first_cost_le (by omega) fun i _ _ => by simpa [t] using (hp i).2⟩

/-- `r₀ … r₁` are the vertices of `P` that see `z`, `s₀ … s₁` those of `Q` that `z` sees. -/
structure IsRange (X Y : ℤ) (P Q : ℤ → ℤ) (z : Point) (r₀ r₁ s₀ s₁ : ℤ) : Prop where
  r : -X < r₀ ∧ r₀ ≤ r₁ ∧ r₁ < Y
  s : -X < s₀ ∧ s₀ ≤ s₁ ∧ s₁ < Y
  src : ∀ s, IsV X Y s → ((P s < z.1 ∧ P s + s < z.2) ↔ r₀ ≤ s ∧ s ≤ r₁)
  tgt : ∀ t, IsV X Y t → ((z.1 ≤ Q t ∧ z.2 ≤ Q t + t) ↔ s₀ ≤ t ∧ t ≤ s₁)

theorem isRange_of {r₀ r₁ s₀ s₁ : ℤ} (hz : 1 ≤ z.1 ∧ z.1 ≤ X ∧ 1 ≤ z.2 ∧ z.2 ≤ Y) (past : Past P z) (npast : ¬ Past Q z)
    (h1 : -X < r₀ ∧ r₀ ≤ Y ∧ ∀ s, IsV X Y s → (P s < z.1 ↔ r₀ ≤ s)) (h2 : -X < r₁ ∧ r₁ ≤ Y ∧ ∀ s, IsV X Y s → (z.2 ≤ P s + s ↔ r₁ ≤ s))
    (h3 : -X < s₀ ∧ s₀ ≤ Y ∧ ∀ s, IsV X Y s → (z.2 ≤ Q s + s ↔ s₀ ≤ s)) (h4 : -X < s₁ ∧ s₁ ≤ Y ∧ ∀ s, IsV X Y s → (Q s < z.1 ↔ s₁ ≤ s)) :
    IsRange X Y P Q z r₀ (r₁ - 1) s₀ (s₁ - 1) := by
  have hd : IsV X Y (z.2 - z.1) := ⟨by omega, by omega⟩
  unfold Past at past npast
  have a1 := h1.2.2 _ hd; have a2 := h2.2.2 _ hd; have a3 := h3.2.2 _ hd; have a4 := h4.2.2 _ hd
  refine ⟨⟨h1.1, by omega, by omega⟩, ⟨h3.1, by omega, by omega⟩, fun s hs => ?_, fun t ht => ?_⟩
  · have b1 := h1.2.2 s hs; have b2 := h2.2.2 s hs; omega
  · have b1 := h3.2.2 t ht; have b2 := h4.2.2 t ht; omega

variable {r₀ r₁ s₀ s₁ : ℤ}

theorem rowAt_iff (H : IsRange X Y P Q z r₀ r₁ s₀ s₁) {e : ℤ} (he : IsE X Y e) : RowAt P z e ↔ r₀ - 1 ≤ e ∧ e ≤ r₁ := by
  have a := H.src e ⟨he.1, he.2.le⟩
  have b := H.src (e + 1) ⟨by have := he.1; omega, he.2⟩
  have := H.r
  unfold RowAt DynLIS.Dom vertex
  simp only [a, b]; omega

theorem colAt_iff (H : IsRange X Y P Q z r₀ r₁ s₀ s₁) {c : ℤ} (hc : IsE X Y c) : ColAt Q z c ↔ s₀ - 1 ≤ c ∧ c ≤ s₁ := by
  have a := H.tgt c ⟨hc.1, hc.2.le⟩
  have b := H.tgt (c + 1) ⟨by have := hc.1; omega, hc.2⟩
  have := H.s
  unfold ColAt vertex
  rw [Prod.le_def, Prod.le_def]
  simp only [a, b]; omega

/-! ### A point comes or goes -/

theorem Flip.mem_big (hf : Flip N N' z) : z ∈ N ∨ z ∈ N' := by rcases hf with h | h; exacts [Or.inr h.2.1, Or.inl h.1]

/-- The matrices before and after, for the box; the number of its cells. -/
theorem flip_patch (tog : ToggleStmt) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (PQ : Under X Y P Q) (hN : InGrid X Y N) (hN' : InGrid X Y N')
    (hf : Flip N N' z) (past : Past P z) (npast : ¬ Past Q z) (H : IsRange X Y P Q z r₀ r₁ s₀ s₁)
    (h1 : lis (N.map Prod.snd) ≤ h) (h2 : lis (N'.map Prod.snd) ≤ h) :
    ∃ σ σ', PatchHyp X Y (mat P Q N) (mat P Q N') σ σ' r₀ r₁ s₀ s₁ ∧
      ∀ L : List ℤ, L.Nodup → (∀ e ∈ L, (r₀ - 1 ≤ e ∧ e ≤ r₁) ∧ s₀ - 1 ≤ σ' e ∧ σ' e ≤ s₁) → L.length ≤ 2 * h + 4 := by
  have u := unitStmt X Y P Q N hN hP hQ PQ
  have u' := unitStmt X Y P Q N' hN' hP hQ PQ
  obtain ⟨σ, hσ⟩ := exists_col u.1 u.2.1
  obtain ⟨σ', hσ'⟩ := exists_col u'.1 u'.2.1
  have hr := H.r; have hs := H.s
  have lb : ∀ M : Grid, lis ((between P Q M).map Prod.snd) ≤ lis (M.map Prod.snd) := fun M => DynLIS.lis_mono (List.filter_sublist.map _)
  -- the count, for any of the two matrices as the big one
  have cnt : ∀ (M M' : Grid) (τ : ℤ → ℤ), InGrid X Y M' → z ∈ M' → M = M'.erase z → IsCol X Y (mat P Q M') τ → lis (M'.map Prod.snd) ≤ h →
      (∀ s t, IsV X Y s → IsV X Y t → mat P Q M' s t ≠ mat P Q M s t → (r₀ ≤ s ∧ s ≤ r₁) ∧ s₀ ≤ t ∧ t ≤ s₁) ∧
      ∀ L : List ℤ, L.Nodup → (∀ e ∈ L, (r₀ - 1 ≤ e ∧ e ≤ r₁) ∧ s₀ - 1 ≤ τ e ∧ τ e ≤ s₁) → L.length ≤ 2 * h + 4 := by
    intro M M' τ g1 g2 g3 g4 g5
    obtain ⟨t1, -, -, t4⟩ := tog X Y P Q M M' z g1 g2 g3 hP hQ PQ past npast
    refine ⟨fun s t hs ht ne => ?_, fun L nd hL => ?_⟩
    · have := (t1 s t hs ht).2 ne
      exact ⟨(H.src s hs).1 this.1, (H.tgt t ht).1 this.2⟩
    · rw [← List.toFinset_card_of_nodup nd]
      refine (t4 L.toFinset fun e he => ?_).trans (by have := lb M'; omega)
      have a := hL e (List.mem_toFinset.1 he)
      have he : IsE X Y e := ⟨by omega, by omega⟩
      have hc := g4.inE e he
      exact ⟨he, (rowAt_iff H he).2 a.1, τ e, hc, (colAt_iff H hc).2 a.2, (g4.raw_iff he hc).2 rfl⟩
  rcases hf with ⟨_, m, e⟩ | ⟨m, e⟩
  · obtain ⟨c1, c2⟩ := cnt N N' σ' hN' m e hσ' h2
    exact ⟨σ, σ', ⟨hσ, hσ', hr, hs, fun s t hs ht g => by_contra fun ne => g (by have := c1 s t hs ht ne; omega)⟩, c2⟩
  · obtain ⟨c1, c2⟩ := cnt N' N σ hN m e hσ h1
    have H' : PatchHyp X Y (mat P Q N) (mat P Q N') σ σ' r₀ r₁ s₀ s₁ :=
      ⟨hσ, hσ', hr, hs, fun s t hs ht g => by_contra fun ne => g (by have := c1 s t hs ht (Ne.symm ne); omega)⟩
    refine ⟨σ, σ', H', fun L nd hL => c2 L nd fun e he => ?_⟩
    have a := hL e he
    have := (H'.band ⟨by omega, by omega⟩ (e := e)).2 ⟨a.2.1, by omega⟩
    exact ⟨a.1, this.1, by omega⟩

/-! ### One kernel -/

variable {δ : Type} {O : DomOps δ} {invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop} {D : Price}

/-- What the update of one kernel returns, in at most `c` steps. -/
def KerOK (invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop) (n : ℕ) (X Y : ℤ) (P Q : ℤ → ℤ) (N N' : Grid) (z : Point) (c : ℕ)
    (o : Run (δ × Moves × Cells)) : Prop :=
  Holds invD n X Y (mat P Q N') (mat P Q []) o.val.1 ∧ IsMoves X Y P Q N N' o.val.2.1 ∧ IsBox X Y P Q N' z o.val.2.2 ∧ o.cost ≤ c

theorem patch_ker (hO : DomGood O invD D) (tog : ToggleStmt) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n) (hP : IsCut X Y P) (hQ : IsCut X Y Q)
    (PQ : Under X Y P Q) (hN : InGrid X Y N) (hN' : InGrid X Y N') (hf : Flip N N' z) (past : Past P z) (npast : ¬ Past Q z)
    (H : IsRange X Y P Q z r₀ r₁ s₀ s₁) (h1 : lis (N.map Prod.snd) ≤ h) (h2 : lis (N'.map Prod.snd) ≤ h) {old new : ℤ → ℤ → Run ℤ} {w : δ}
    (hold : ∀ s t, IsV X Y s → IsV X Y t → Sees old (mat P Q N) κ s t)
    (hnew : ∀ s t, r₀ ≤ s → s ≤ r₁ → s₀ ≤ t → t ≤ s₁ → Sees new (mat P Q N') κ s t) (hw : Holds invD n X Y (mat P Q N) (mat P Q []) w) :
    KerOK invD n X Y P Q N N' z (cPatch D n κ * (2 * h + 5)) (patch O old new r₀ r₁ s₀ s₁ w) := by
  obtain ⟨σ, σ', PH, count⟩ := flip_patch tog hP hQ PQ hN hN' hf past npast H h1 h2
  obtain ⟨a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩ := patch_spec hO hn hX hY PH hold hnew hw
  have hr := H.r; have hs := H.s
  refine ⟨a1, ⟨a2, fun e c c' => ?_⟩, ⟨a4, fun e c => ?_⟩, a6.trans ?_⟩
  · rw [a3]
    constructor
    · rintro ⟨he, ne, rfl, rfl⟩
      exact ⟨he, PH.old.inE e he, PH.new.inE e he, ne, (PH.old.raw_iff he (PH.old.inE e he)).2 rfl, (PH.new.raw_iff he (PH.new.inE e he)).2 rfl⟩
    · rintro ⟨he, hc, hc', ne, g1, g2⟩
      exact ⟨he, ne, PH.old.eq_of_raw he hc g1, PH.new.eq_of_raw he hc' g2⟩
  · rw [a5]
    constructor
    · rintro ⟨g1, g2, rfl⟩
      have he : IsE X Y e := ⟨by omega, by omega⟩
      have hc := PH.new.inE e he
      exact ⟨he, hc, (rowAt_iff H he).2 g1, (colAt_iff H hc).2 g2, (PH.new.raw_iff he hc).2 rfl⟩
    · rintro ⟨he, hc, g1, g2, g3⟩
      exact ⟨(rowAt_iff H he).1 g1, (colAt_iff H hc).1 g2, PH.new.eq_of_raw he hc g3⟩
  · refine Nat.mul_le_mul_left _ ?_
    generalize (patch O old new r₀ r₁ s₀ s₁ w).val.2.2 = B at *
    have := count (B.map Prod.fst) (List.Nodup.map_on (fun x hx y hy e => by
        obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
        have b1 := ((a5 x1 x2).1 hx).2.2
        have b2 := ((a5 y1 y2).1 hy).2.2
        simp only at e; rw [b1, b2, e]) a4) fun e he => by
      obtain ⟨⟨e, c⟩, hm, rfl⟩ := List.mem_map.1 he
      have b := (a5 e c).1 hm
      simp only
      exact ⟨b.1, by omega⟩
    rw [List.length_map] at this
    omega

end DynLIS.CubeBlock.K6
