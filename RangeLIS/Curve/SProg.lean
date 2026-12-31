import RangeLIS.Curve.SProgLists

/-!
# S4: the screen of a product is right, with its price and its flags

**Paper:** `lem:flags`, `lem:term-tests`.

* `clip_ok`: "The new diagonal corners are feasible, the feasible subset is unchanged"; `clip_order`: "the clipped boxes remain ordered".
* `masks_wide`: "Every real leg edit is a mask also on this extension, so the same count holds."
* `answer_right`: a certified constant is right on **all** pairs of the box, feasible or not.  `answer_flag`: a box that passes all factors is flagged only if the extended difference is not constant on it.
* **`prodScreen_good`**: `Screen.Good` on the whole rectangle for the extended difference; **`Screen.Good.narrow`**: so also on the domain for the difference itself.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Boxed Edit)
open Steps

variable {S : Shape} {c₀ : ℤ}

/-! ### The rectangle and the domain -/

theorem rect_feas {x j : ℤ} : (rect S c₀).Feas x j ↔ S.Row x ∧ c₀ ≤ j ∧ j < S.stop := by
  simp only [rect, full, Shape.Feas, Shape.Row]; constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

theorem masks_wide (hc : ∀ x, S.Row x → c₀ ≤ S.adm x) {K : ℕ} {D : Mat} (h : Masks S K D) : Masks (rect S c₀) K (wide S D) := by
  have up : ∀ {x j}, S.Feas x j → (rect S c₀).Feas x j := fun h => rect_feas.2 ⟨h.1, (hc _ h.1).trans h.2.1, h.2.2⟩
  have dn : ∀ {x j}, (rect S c₀).Feas x j → S.adm x ≤ j → S.Feas x j := fun h h' => ⟨(rect_feas.1 h).1, h', (rect_feas.1 h).2.2⟩
  have E : ∀ {M M' : Mat} {A : ℤ → ℤ → Prop}, Edit S M M' A → Edit (rect S c₀) (wide S M) (wide S M') A := fun h => by
    refine ⟨fun x j ha => up (h.sub x j ha), h.box, fun x j ha => ?_, fun x j hx ha => ?_⟩
    · have := (h.sub x j ha).2.1
      simp only [wide, if_pos this]; exact h.gain x j ha
    · by_cases hj : S.adm x ≤ j
      · simp only [wide, if_pos hj]; exact h.same x j (dn hx hj) ha
      · simp only [wide, if_neg hj]
  induction h with
  | zero h => exact Masks.zero fun x j hx => by unfold wide; split
                                                · exact h x j (dn hx ‹_›)
                                                · rfl
  | step _ hs ih =>
    obtain ⟨A, h | h⟩ := hs
    · exact Masks.step ih ⟨A, Or.inl (E h)⟩
    · exact Masks.step ih ⟨A, Or.inr (E h)⟩

/-- A screen for the extended difference is one for the difference on its domain. -/
theorem Screen.Good.narrow (hc : ∀ x, S.Row x → c₀ ≤ S.adm x) {Q : Screen} {D : Mat} {κ φ ρ : ℕ} (h : Q.Good (rect S c₀) (wide S D) κ φ ρ) : Q.Good S D κ φ ρ := by
  have up : ∀ {x j}, S.Feas x j → (rect S c₀).Feas x j := fun h => rect_feas.2 ⟨h.1, (hc _ h.1).trans h.2.1, h.2.2⟩
  have e : ∀ {x j}, S.Feas x j → wide S D x j = D x j := fun h => if_pos h.2.1
  refine ⟨fun L hL o => ?_, fun L hL o => ?_⟩
  · obtain ⟨h1, h2⟩ := h.points L (fun x hx => up (hL x hx)) o
    exact ⟨h1.trans (List.map_congr_left fun x hx => e (hL x hx)), h2⟩
  · obtain ⟨h1, h2⟩ := h.test L (fun b hb => ⟨(hL b hb).1, fun p j hp => up ((hL b hb).2 p j hp)⟩) o
    rw [List.forall₂_iff_get] at h1
    exact ⟨List.forall₂_iff_get.2 ⟨h1.1, fun i hi hi' c hc p j hp => (e ((hL _ (List.get_mem _ _)).2 p j hp)).symm.trans (h1.2 i hi hi' c hc p j hp)⟩, h2⟩

/-- `places` for a list. -/
theorem places_get {α : Type} (L : List α) (P : α → Prop) [DecidablePred P] : places (fun i : Fin L.length => P (L.get i)) = L.countP fun a => decide (P a) := by
  rw [places_count]
  conv_rhs => rw [← List.map_get_finRange L, List.countP_map]
  rfl

/-! ### Clipping -/

/-- What is known of the clip `c` of the box `b`. -/
structure Clipped (S : Shape) (b : Box) (c : Clip) : Prop where
  row₁ : c.box.r₁ = b.r₁
  row₂ : b.r₁ ≤ c.box.r₂ ∧ c.box.r₂ ≤ b.r₂
  col₁ : c.box.c₁ = max b.c₁ (S.adm b.r₁)
  col₂ : c.box.c₂ = max b.c₂ (S.adm b.r₁)
  last : S.adm c.box.r₂ ≤ c.box.c₂ ∧ ∀ x, c.box.r₂ < x → x ≤ b.r₂ → c.box.c₂ < S.adm x
  mid : c.mid = max c.box.c₁ (S.adm c.box.r₂)
  none : c.none = decide (b.c₂ < S.adm b.r₁)
  whole : c.whole = decide (S.adm b.r₂ ≤ b.c₁)

variable {ν : Type} {W : Walker ν} {f : ℕ → Factor} {n e : ℕ} {D : Bool → Mat} {can : Bool → ℤ × ℤ → ℕ → ℤ} {Note : ℕ → Bool → ℤ → ℤ → ν → Prop} {N : ℕ → ℕ} {κ κp ρ : ℕ} {τ : ℕ → ℕ}

theorem clip_ok (gS : S.Good) (hW : W.Good f n S D can Note N κ ρ τ κp) (he : S.hi - S.lo ≤ 2 ^ e) {b : Box} (hb : b.In (rect S c₀)) :
    Clipped S b (clipOneT W.low e b).val ∧ (clipOneT W.low e b).cost ≤ 3 * κ + e * (κ + 1) + 2 := by
  have r₁ := (rect_feas.1 (hb.2 b.r₁ b.c₁ ⟨⟨le_rfl, hb.1.1⟩, le_rfl, hb.1.2⟩)).1
  have r₂ := (rect_feas.1 (hb.2 b.r₂ b.c₁ ⟨⟨hb.1.1, le_rfl⟩, le_rfl, hb.1.2⟩)).1
  obtain ⟨u1, u2⟩ := hW.low _ r₁
  obtain ⟨v1, v2⟩ := hW.low _ r₂
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := lastRow_spec gS.mono hW.low e b.r₁ b.r₂ r₁ r₂ hb.1.1 (by have := r₁.1; have := r₂.2; omega) (le_max_right b.c₂ (S.adm b.r₁))
  obtain ⟨w1, w2⟩ := hW.low _ (show S.Row (lastRowT W.low (max b.c₂ (S.adm b.r₁)) e b.r₁ b.r₂).val from ⟨r₁.1.trans a1.1, a1.2.trans_lt r₂.2⟩)
  constructor
  · simp only [clipOneT, val_bind, val_pure, u1, v1, w1]
    exact ⟨rfl, a1, rfl, rfl, ⟨a2, a3⟩, rfl, rfl, rfl⟩
  · simp only [clipOneT, cost_bind, cost_pure, cost_tick, u1]
    omega

/-- The clipped box has four feasible corners. -/
theorem clip_feas (gS : S.Good) {b : Box} (hb : b.In (rect S c₀)) {c : Clip} (h : Clipped S b c) :
    (S.Feas c.lo.1 c.lo.2 ∧ S.Feas c.hi.1 c.hi.2 ∧ S.Feas c.up.1 c.up.2 ∧ S.Feas c.down.1 c.down.2) ∧ (c.box.r₁ ≤ c.box.r₂ ∧ c.box.c₁ ≤ c.box.c₂) ∧ c.box.c₁ ≤ c.mid ∧ c.mid ≤ c.box.c₂ := by
  obtain ⟨r1, -, s1⟩ := rect_feas.1 (hb.2 b.r₁ b.c₂ ⟨⟨le_rfl, hb.1.1⟩, hb.1.2, le_rfl⟩)
  obtain ⟨r2, -, -⟩ := rect_feas.1 (hb.2 b.r₂ b.c₂ ⟨⟨hb.1.1, le_rfl⟩, hb.1.2, le_rfl⟩)
  have h1 := h.row₁; have h2 := h.row₂; have h3 := h.col₁; have h4 := h.col₂; have h5 := h.last.1; have h6 := h.mid
  have f1 := gS.full _ r1
  have hc := hb.1.2
  have rr : S.Row c.box.r₂ := ⟨r1.1.trans h2.1, h2.2.trans_lt r2.2⟩
  have r1' : S.Row c.box.r₁ := h1 ▸ r1
  have a1 : S.adm c.box.r₁ = S.adm b.r₁ := by rw [h1]
  simp only [Clip.lo, Clip.hi, Clip.up, Clip.down, Shape.Feas]
  exact ⟨⟨⟨r1', by omega, by omega⟩, ⟨rr, by omega, by omega⟩, ⟨r1', by omega, by omega⟩, rr, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩

/-- "The clipped boxes remain ordered", here for the four corners. -/
theorem clip_order (gS : S.Good) {b b' : Box} (hb : b.In (rect S c₀)) (hb' : b'.In (rect S c₀)) (o : b.r₂ ≤ b'.r₁ ∧ b.c₂ ≤ b'.c₁) {c c' : Clip} (h : Clipped S b c) (h' : Clipped S b' c') : c.box.r₂ ≤ c'.box.r₁ ∧ c.box.c₂ ≤ c'.box.c₁ := by
  obtain ⟨r1, -, -⟩ := rect_feas.1 (hb.2 b.r₁ b.c₂ ⟨⟨le_rfl, hb.1.1⟩, hb.1.2, le_rfl⟩)
  obtain ⟨r2, -, -⟩ := rect_feas.1 (hb'.2 b'.r₁ b'.c₂ ⟨⟨le_rfl, hb'.1.1⟩, hb'.1.2, le_rfl⟩)
  have := gS.mono _ _ r1 r2 (hb.1.1.trans o.1)
  have h1 := h'.row₁; have h2 := h.row₂; have h3 := h'.col₁; have h4 := h.col₂
  exact ⟨by omega, by omega⟩

/-! ### The answer for one box -/

/-- The four differences that the program computes. -/
def cornerGains (D : Mat) (c : Clip) : (ℤ × ℤ) × ℤ × ℤ := ((D c.lo.1 c.lo.2, D c.hi.1 c.hi.2), D c.up.1 c.up.2, D c.down.1 c.down.2)

theorem answer_right (gS : S.Good) (hf : ∀ k < n, (f k).Good) (hD : Value f n D) (hS : ∀ i j, Joined f n i j ↔ S.Feas i j) (hcan : ∀ d x, S.Feas x.1 x.2 → Canon f n d x.1 x.2 (can d x)) {b : Box} (hb : b.In (rect S c₀)) {c : Clip} (h : Clipped S b c)
    {ok : Bool} (hok : ok = true → ∀ k < n, Test (f k) (shade (fun d => can d c.lo) (fun d => can d c.hi) k)) :
    ∀ v ∈ answer c (cornerGains (fun x j => D true x j - D false x j) c) ok, ∀ x j, b.Has x j → wide S (fun x j => D true x j - D false x j) x j = v := by
  intro v hv x j hx
  obtain ⟨rx, -, -⟩ := rect_feas.1 (hb.2 x j hx)
  obtain ⟨r1, -, -⟩ := rect_feas.1 (hb.2 b.r₁ b.c₂ ⟨⟨le_rfl, hb.1.1⟩, hb.1.2, le_rfl⟩)
  obtain ⟨r2, -, -⟩ := rect_feas.1 (hb.2 b.r₂ b.c₂ ⟨⟨hb.1.1, le_rfl⟩, hb.1.2, le_rfl⟩)
  have m1 := gS.mono _ _ r1 rx hx.1.1
  have m2 := gS.mono _ _ rx r2 hx.1.2
  unfold answer at hv
  split at hv
  · -- no feasible pair
    rename_i h0
    rw [h.none, decide_eq_true_eq] at h0
    have : v = 0 := by simpa using hv.symm
    rw [this]; exact if_neg (by have := hx.2.2; omega)
  · split at hv
    · rename_i h1
      obtain ⟨h1, h2, h3, h4, h5⟩ := h1
      have ev : v = (cornerGains (fun x j => D true x j - D false x j) c).1.1 := by simpa using hv.symm
      obtain ⟨⟨f1, f2, f3, f4⟩, ⟨g1, g2⟩, g3, g4⟩ := clip_feas gS hb h
      have pass : Passes f n c.box (fun d => can d c.lo) (fun d => can d c.hi) := by
        refine ⟨g1, g2, fun a b' s t ha hs h1 h2 x j hx1 hx2 hj1 hj2 => ?_, fun d => hcan d _ f1, fun d => hcan d _ f2, hok h1⟩
        rw [hS] at h1 h2 ⊢
        have rx : S.Row x := ⟨h1.1.1.trans hx1, hx2.trans_lt h2.1.2⟩
        exact ⟨rx, ((gS.mono _ _ rx h2.1 hx2).trans h2.2.1).trans hj1, hj2.trans_lt h1.2.2⟩
      have corners : Corners (Joined f n) (fun x j => D true x j - D false x j) c.box v := by
        intro y k hy hk hF
        have down : c.box.c₁ = c.mid ∨ ¬ S.adm c.box.r₂ ≤ c.box.c₁ := by have := h.mid; omega
        rw [hS] at hF
        subst ev
        rcases hy with rfl | rfl <;> rcases hk with rfl | rfl
        · rfl
        · exact h3
        · rcases down with e | e
          · rw [e]; exact h4
          · exact absurd hF.2.1 e
        · exact h2
      by_cases hj : S.adm x ≤ j
      · rw [wide, if_pos hj]
        refine screen_right hf hD pass corners x j ⟨⟨h.row₁ ▸ hx.1.1, ?_⟩, ?_, ?_⟩ ((hS x j).2 ⟨rx, hj, (rect_feas.1 (hb.2 x j hx)).2.2⟩)
        · by_contra hc
          have := h.last.2 x (not_le.1 hc) hx.1.2; have := h.col₂; have := hx.2.2; omega
        · have := h.col₁; have := hx.2.1; omega
        · have := h.col₂; have := hx.2.2; omega
      · rw [wide, if_neg hj, ev]
        rcases h5 with h5 | h5
        · exact h5.symm
        · rw [h.whole, decide_eq_true_eq] at h5
          have := hx.2.1; omega
    · simp at hv

theorem answer_flag (gS : S.Good) {G : Mat} {b : Box} (hb : b.In (rect S c₀)) {c : Clip} (h : Clipped S b c) {ok : Bool} (hn : (answer c (cornerGains G c) ok).isNone = true) :
    ¬ FlatOn (rect S c₀).Feas (wide S G) b ∨ ok = false := by
  by_cases hok : ok = true
  · left
    rintro ⟨u, hu⟩
    have hu : ∀ x j, b.Has x j → wide S G x j = u := fun x j hx => hu x j hx (hb.2 x j hx)
    obtain ⟨⟨f1, f2, f3, f4⟩, ⟨g1, g2⟩, g3, g4⟩ := clip_feas gS hb h
    unfold answer at hn
    split at hn
    · simp at hn
    · rename_i h0
      rw [h.none, decide_eq_true_eq] at h0
      have h1 := h.row₁; have h2 := h.row₂; have h3 := h.col₁; have h4 := h.col₂
      have hc := hb.1.2
      have val : ∀ x : ℤ × ℤ, S.Feas x.1 x.2 → b.Has x.1 x.2 → G x.1 x.2 = u := fun x h1 h2 => by rw [← hu _ _ h2, wide, if_pos h1.2.1]
      have v1 := val _ f1 (by simp only [Clip.lo, Box.Has]; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
      have v2 := val _ f2 (by simp only [Clip.hi, Box.Has]; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
      have v3 := val _ f3 (by simp only [Clip.up, Box.Has]; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
      have v4 := val _ f4 (by simp only [Clip.down, Box.Has]; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
      split at hn
      · simp at hn
      · rename_i h5
        refine h5 ⟨hok, v2.trans v1.symm, v3.trans v1.symm, v4.trans v1.symm, ?_⟩
        by_cases hw : S.adm b.r₂ ≤ b.c₁
        · exact Or.inr (by rw [h.whole]; exact decide_eq_true hw)
        · left
          have := hu b.r₂ b.c₁ ⟨⟨hb.1.1, le_rfl⟩, le_rfl, hb.1.2⟩
          rw [wide, if_neg hw] at this
          exact v1.trans this.symm
  · exact Or.inr (Bool.eq_false_iff.2 hok)

end RangeLIS.Curve
