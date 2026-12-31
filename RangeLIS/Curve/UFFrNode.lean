import RangeLIS.Curve.CContracts

/-!
# The tree of H: the deepest dyadic node that contains the span of a cell

**Paper:** `lem:regions`.

`nodeOf b f k l h` (CContracts) goes down from the node `l … h` at the depth `k`.
* `node_in`: the node contains the span, and its depth is at most `k + f`.
* `node_apart`: two nodes at one depth are equal or disjoint.
* `node_owner`: the region of a dyadic partition that contains the cell owns the pair in the middle of the node.  So two regions with cells at one node are the same.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp

theorem node_in (b : Box) : ∀ (f k : ℕ) (l h : ℤ), l ≤ b.r₁ → b.c₂ ≤ h → let o := nodeOf b f k l h
    (k ≤ o.1 ∧ o.1 ≤ k + f) ∧ (o.2.1 ≤ b.r₁ ∧ b.c₂ ≤ o.2.2) ∧ l ≤ o.2.1 ∧ o.2.2 ≤ h
  | 0, k, l, h, h1, h2 => ⟨⟨le_rfl, le_rfl⟩, ⟨h1, h2⟩, le_rfl, le_rfl⟩
  | f + 1, k, l, h, h1, h2 => by
    unfold nodeOf
    have hf : l < h → l ≤ half l h ∧ half l h < h := half_bounds
    split_ifs with c c1 c2
    · have := node_in b f (k + 1) l (half l h) h1 c1
      have := hf c; dsimp only at *; omega
    · have := node_in b f (k + 1) (half l h + 1) h (by omega) h2
      have := hf c; dsimp only at *; omega
    · dsimp only; omega
    · dsimp only; omega

/-- **At one depth the nodes are equal or disjoint.** -/
theorem node_apart (b b' : Box) : ∀ (f k : ℕ) (l h : ℤ), (l ≤ b.r₁ ∧ b.c₂ ≤ h) → (l ≤ b'.r₁ ∧ b'.c₂ ≤ h) → let o := nodeOf b f k l h; let o' := nodeOf b' f k l h
    o.1 = o'.1 → o = o' ∨ o.2.2 < o'.2.1 ∨ o'.2.2 < o.2.1
  | 0, _, _, _, _, _ => fun _ => .inl rfl
  | f + 1, k, l, h, h1, h2 => by
    intro o o' e
    by_cases c : l < h
    swap
    · left; show nodeOf b (f + 1) k l h = nodeOf b' (f + 1) k l h; unfold nodeOf; rw [if_neg c, if_neg c]
    -- the three ways of a cell
    have way : ∀ x : Box, l ≤ x.r₁ ∧ x.c₂ ≤ h → (x.c₂ ≤ half l h ∧ nodeOf x (f + 1) k l h = nodeOf x f (k + 1) l (half l h)) ∨
        ((¬ x.c₂ ≤ half l h ∧ half l h < x.r₁) ∧ nodeOf x (f + 1) k l h = nodeOf x f (k + 1) (half l h + 1) h) ∨ nodeOf x (f + 1) k l h = (k, l, h) := fun x _ => by
      rw [nodeOf, if_pos c]
      split_ifs with c1 c2
      · exact .inl ⟨c1, rfl⟩
      · exact .inr (.inl ⟨⟨c1, c2⟩, rfl⟩)
      · exact .inr (.inr rfl)
    have eo : o = nodeOf b (f + 1) k l h := rfl
    have eo' : o' = nodeOf b' (f + 1) k l h := rfl
    rcases way b h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | a2 <;> rcases way b' h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | b2 <;> rw [a2] at eo <;> rw [b2] at eo'
    · rw [eo, eo'] at e ⊢; exact node_apart b b' f (k + 1) l _ ⟨h1.1, a1⟩ ⟨h2.1, b1⟩ e
    · have x := node_in b f (k + 1) l _ h1.1 a1
      have y := node_in b' f (k + 1) (half l h + 1) h (by omega) h2.2
      rw [← eo] at x; rw [← eo'] at y; dsimp only at x y; right; omega
    · have x := node_in b f (k + 1) l _ h1.1 a1
      rw [← eo] at x; rw [eo'] at e; dsimp only at x e; omega
    · have x := node_in b f (k + 1) (half l h + 1) h (by omega) h1.2
      have y := node_in b' f (k + 1) l _ h2.1 b1
      rw [← eo] at x; rw [← eo'] at y; dsimp only at x y; right; omega
    · rw [eo, eo'] at e ⊢; exact node_apart b b' f (k + 1) _ h ⟨by omega, h1.2⟩ ⟨by omega, h2.2⟩ e
    · have x := node_in b f (k + 1) (half l h + 1) h (by omega) h1.2
      rw [← eo] at x; rw [eo'] at e; dsimp only at x e; omega
    · have y := node_in b' f (k + 1) l _ h2.1 b1
      rw [← eo'] at y; rw [eo] at e; dsimp only at y e; omega
    · have y := node_in b' f (k + 1) (half l h + 1) h (by omega) h2.2
      rw [← eo'] at y; rw [eo] at e; dsimp only at y e; omega
    · left; rw [eo, eo']

/-- **The region `q` of a dyadic partition of `l … h` that contains the cell `b` owns the middle of the node of `b`.** -/
theorem node_owner {b q : Box} (hb : b.r₁ ≤ b.r₂ ∧ b.r₂ ≤ b.c₁ ∧ b.c₁ ≤ b.c₂) (hb' : b.r₁ < b.c₂) (hq : b.Within q) {l h : ℤ} {L : List Box} (P : RangeLIS.Curve.Parts l h L) (hL : q ∈ L) : ∀ (f k : ℕ), h - l < 2 ^ f →
    let o := nodeOf b f k l h; q.Owns (half o.2.1 o.2.2) (half o.2.1 o.2.2 + 1) := by
  -- the node is split by the cell
  have mid : ∀ (f k : ℕ) (l h : ℤ), l ≤ b.r₁ → b.c₂ ≤ h → h - l < 2 ^ f → let o := nodeOf b f k l h; b.r₁ ≤ half o.2.1 o.2.2 ∧ half o.2.1 o.2.2 < b.c₂ := by
    intro f
    induction f with
    | zero => intro k l h h1 h2 h3; rw [pow_zero] at h3; omega
    | succ f ih =>
      intro k l h h1 h2 h3
      rw [pow_succ] at h3
      have hl : l < h := by omega
      have hh : half l h = (l + h) / 2 := rfl
      rw [nodeOf, if_pos hl]
      split_ifs with c1 c2
      · exact ih _ _ _ h1 c1 (by omega)
      · exact ih _ _ _ (by omega) h2 (by omega)
      · dsimp only; omega
  induction P with
  | @leaf l h hlh =>
    intro f k hf
    obtain rfl := List.mem_singleton.1 hL
    unfold Box.Within tri at hq; dsimp only at hq
    have x := mid f k l h (by omega) (by omega) hf
    have y := node_in b f k l h (by omega) (by omega)
    unfold Box.Owns Box.Has tri; dsimp only at x y ⊢; omega
  | @node l h A₁ A₂ hlh hA hB iA iB =>
    intro f k hf
    have hh : half l h = (l + h) / 2 := rfl
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := by
      cases f with
      | zero => rw [pow_zero] at hf; omega
      | succ f => exact ⟨f, rfl⟩
    rw [pow_succ] at hf
    rcases List.mem_cons.1 hL with rfl | hL
    · unfold Box.Within cross at hq; dsimp only at hq
      rw [nodeOf, if_pos hlh, if_neg (by omega), if_neg (by omega)]
      unfold Box.Owns Box.Has cross; dsimp only; omega
    · rcases List.mem_append.1 hL with hL | hL
      · have w := hq.trans (hA.mem hL).2
        unfold Box.Within tri at w; dsimp only at w
        rw [nodeOf, if_pos hlh, if_pos (by omega)]
        exact iA hL f (k + 1) (by omega)
      · have w := hq.trans (hB.mem hL).2
        unfold Box.Within tri at w; dsimp only at w
        rw [nodeOf, if_pos hlh, if_neg (by omega), if_pos (by omega)]
        exact iB hL f (k + 1) (by omega)

/-- The node of a cell with one label only is this label. -/
theorem node_point {b : Box} (hb : b.r₁ = b.c₂) : ∀ (f k : ℕ) (l h : ℤ), l ≤ b.r₁ → b.c₂ ≤ h → h - l < 2 ^ f → let o := nodeOf b f k l h; o.2.1 = b.r₁ ∧ o.2.2 = b.r₁
  | 0, k, l, h, h1, h2, h3 => by rw [pow_zero] at h3; unfold nodeOf; dsimp only; omega
  | f + 1, k, l, h, h1, h2, h3 => by
    rw [pow_succ] at h3
    have hh : half l h = (l + h) / 2 := rfl
    rw [nodeOf]
    split_ifs with c c1 c2
    · exact node_point hb f _ _ _ h1 c1 (by omega)
    · exact node_point hb f _ _ _ (by omega) h2 (by omega)
    · omega
    · dsimp only; omega

/-- **Two cells at one node are in one region.** -/
theorem node_common {b b' q q' : Box} (hb : b.r₁ ≤ b.r₂ ∧ b.r₂ ≤ b.c₁ ∧ b.c₁ ≤ b.c₂) (hb' : b'.r₁ ≤ b'.r₂ ∧ b'.r₂ ≤ b'.c₁ ∧ b'.c₁ ≤ b'.c₂) (hq : b.Within q) (hq' : b'.Within q') {l h : ℤ} {L : List Box}
    (P : RangeLIS.Curve.Parts l h L) (hL : q ∈ L) (hL' : q' ∈ L) (i : l ≤ b.r₁ ∧ b.c₂ ≤ h) (i' : l ≤ b'.r₁ ∧ b'.c₂ ≤ h) {f k : ℕ} (hf : h - l < 2 ^ f) (e : nodeOf b f k l h = nodeOf b' f k l h) : ∃ x j, q.Owns x j ∧ q'.Owns x j := by
  have x := node_in b f k l h i.1 i.2
  have x' := node_in b' f k l h i'.1 i'.2
  unfold Box.Within at hq hq'
  by_cases c : b.r₁ < b.c₂
  · by_cases c' : b'.r₁ < b'.c₂
    · have y := node_owner hb c hq P hL f k hf
      have y' := node_owner hb' c' hq' P hL' f k hf
      rw [← e] at y'
      exact ⟨_, _, y, y'⟩
    · have z := node_point (b := b') (by omega) f k l h i'.1 i'.2 hf
      rw [← e] at z; dsimp only at z x; omega
  · have z := node_point (b := b) (by omega) f k l h i.1 i.2 hf
    rw [← e] at x'
    dsimp only at z x x'
    refine ⟨b.r₁, b.r₁, ?_, ?_⟩ <;> unfold Box.Owns Box.Has <;> omega

end RangeLIS.Curve.Ind.Comp
