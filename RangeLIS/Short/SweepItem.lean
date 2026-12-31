import RangeLIS.Short.SweepNumbers
import RangeLIS.Short.ClockPoints

/-!
# Short proof: one item is right, and the items attain every score

**Paper:** `lem:sweep`, *Line 1* and *Reading*: "No result is too large, by lem:steep (b), and since high terms are dense, one of them is `F^f_i(z)`."

* `item_good`: an item with weights on its sites: start, one more on a suffix of the sites, the largest offer at an end.
* `item_offer`: an offer is at most `T_f(x,z)`.   * `item_cover`: some offer for `(x,z)` is `T_f(x,z)`, for all `x ≤ z`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (TermOps Ver Block Plain Layered)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Store (Vec vecGood)
open WaveLIS
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open Pass (Term)

variable {b : ℕ} {W : Truth} {I : Place} {u D ω κ cφ cρ : ℕ} {fin : Prop} {V : GView} {src : List PaperText.Below.Pt} {i₀ : ℤ}

/-- The points of a place: by increasing slots, with different heights. -/
theorem pts_ok (hW : W.Ok b) : Sorted (ptsOf W I u) ∧ ((ptsOf W I u).map Prod.snd).Nodup := by
  have h := Clock.pts_rise (J := I) (D := u) hW
  refine ⟨h, List.pairwise_map.2 (h.imp_of_mem fun {c c'} hc hc' h e => ?_)⟩
  have := Ind.Tall.pop_single hW I u c (Clock.mem_pts.1 hc) c' (Clock.mem_pts.1 hc') (Or.inr e)
  rw [this] at h; omega

/-- The numbers of a place. -/
theorem place_range (hI : I.Ok W) : I.a ≤ I.b ∧ 0 ≤ I.d ∧ I.e ≤ W.n := ⟨hI.slab.2.1, hI.labels.1, hI.labels.2.2⟩

/-- `Ω` is larger than the range of the weights and the range of heights together. -/
theorem Om_wide (n : ℕ) : 2 * (n : ℤ) + 1 < Om n := by unfold Om; nlinarith [Int.natCast_nonneg n]

/-! ### What an item is -/

section
variable (W : Truth) (I : Place) (u d : ℕ) (τ : TermView) (q : ℕ)

/-- The version belongs to the weights. -/
def TermView.itemI : Ver → (ℤ → ℤ) → Prop := match τ.body with
  | .ord s => fun v w => Low.OneIs s.old (plainOf d τ.box s.old).slab (transAt W I u) v.one w
  | .high ls => match ls[q]? with
    | some l => fun v w => l.ps.size ≠ 0 → (l.rec' d τ.box).Is (l.at_ W I u).fl (l.at_ W I u).sl v w
    | none => fun _ _ => False

/-- The offers. -/
def TermView.itemCand : ℤ → ℤ → ℤ → Prop := match τ.body with
  | .ord s => (plainOf d τ.box s.old).Cand (transAt W I u)
  | .high ls => match ls[q]? with
    | some l => fun x j a => l.ps.size ≠ 0 ∧ (l.rec' d τ.box).Cand (l.at_ W I u).fl (l.at_ W I u).sl (fun p => (l.mk' p).2) x j a
    | none => fun _ _ _ => False

/-- The number of pivots. -/
def TermView.itemR : ℕ := match τ.body with
  | .ord _ => 0
  | .high ls => ((ls[q]?).map fun l => l.ps.size).getD 0
end

/-- A term of a view is fine for the library. -/
theorem term_fine {τ : TermView} (hI : I.Ok W) (h : τ.Good W I u D ω κ cφ cρ fin) {n₁ : ℕ} (hn : W.n ≤ n₁) : Fine n₁ (lg W.n) τ.box := by
  obtain ⟨-, r2, r3⟩ := place_range hI
  obtain ⟨⟨x0, x, x1, c0, c1⟩, c⟩ := h.box
  have k := h.kind
  have wide : ((W.n : ℕ) : ℤ) < 2 ^ lg W.n := by
    have : W.n < 2 ^ lg W.n := lt_trans (by omega) (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (W.n + 2))
    exact_mod_cast this
  refine ⟨⟨x, by omega, by omega⟩, ⟨?_, c, by omega⟩, (DynLIS.CubeBlock.K3.lg_mono hn).trans (Nat.le_succ _)⟩
  split_ifs at k <;> omega

/-- A layer with pivots fits. -/
theorem layer_rec {τ : TermView} (hW : W.Ok b) (hI : I.Ok W) (h : τ.Good W I u D ω κ cφ cρ fin) (hω : 1 ≤ ω) {n₁ : ℕ} (hn : W.n ≤ n₁) {ls : List LayerView} (e : τ.body = .high ls) {l : LayerView} (hl : l ∈ ls) (h0 : l.ps.size ≠ 0) :
    (l.rec' (lg W.n) τ.box).Fits (l.at_ W I u).fl (l.at_ W I u).sl (fun p => (l.mk' p).2) n₁ ω W.n := by
  obtain ⟨r1, r2, r3⟩ := place_range hI
  obtain ⟨z1, z2⟩ := pts_ok (I := I) (u := u) hW
  obtain ⟨⟨x0, x, x1, c0, c1⟩, c⟩ := h.box
  have g := (h.high ls e).2.2.2.1 l hl
  have up : ∀ p q : ℤ, 1 ≤ p → p ≤ q → q ≤ l.ps.size → (l.mk' p).2 ≤ (l.mk' q).2 := fun p q h1 h2 h3 => by
    rcases eq_or_lt_of_le h2 with h2 | h2
    · rw [h2]
    · exact (g.up p q h1 h2 h3).le
  have small : (l.ps.size : ℤ) ≤ W.n := by
    -- heights increase and lie in `(X₀, C₁]`
    have : ∀ k : ℕ, (k : ℤ) + 1 ≤ l.ps.size → τ.box.X₀ + k + 1 ≤ (l.mk' (k + 1)).2 := fun k => by
      induction k with
      | zero => intro hk; have := (g.inside 1 le_rfl (show (1 : ℤ) ≤ (l.ps.size : ℤ) by push_cast at hk; omega)).1; simp only [Nat.cast_zero, zero_add, add_zero]; omega
      | succ k ih => intro hk; push_cast at hk ⊢; have a := ih (by omega); have b := g.up (k + 1) (k + 1 + 1) (by omega) (by omega) (by show _ ≤ (l.ps.size : ℤ); omega); omega
    have a := this (l.ps.size - 1) (by omega)
    have b := (g.inside l.ps.size (by omega) le_rfl).2
    rw [show ((l.ps.size - 1 : ℕ) : ℤ) = l.ps.size - 1 by omega] at a
    rw [show (l.ps.size : ℤ) - 1 + 1 = l.ps.size by ring] at a
    omega
  exact layer_fits (h₀ := I.d) (h₁ := I.e) (w := l.ps.size) z1 z2 r1 (by have := Om_wide W.n; omega) (by omega) (term_fine hI h hn) x0 ⟨by omega, by omega⟩
    g.marks up (fun p p1 p2 => by have := g.inside p p1 p2; omega) (fun p _ _ => ⟨rfl, by show 1 + 0 ≤ ω; omega⟩) g.fst.old g.snd.old

/-- **An item is right.** -/
theorem item_good : ∃ P : Price, ∀ (b : ℕ) (W : Truth) (I : Place) (u D ω κ cφ cρ n₁ : ℕ) (fin : Prop) (τ : TermView), W.Ok b → I.Ok W → 1 ≤ ω → W.n ≤ n₁ → τ.Good W I u D ω κ cφ cρ fin →
    ∀ (q : ℕ) (O : TermOps Ver), (τ.items (lg W.n))[q]? = some O → O.Good (τ.itemI W I u (lg W.n) q) (τ.itemCand W I u (lg W.n) q) (P.unit n₁ ω) (τ.itemR q) W.n := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => Low.plainGood.1.unit n κ + Low.layerGood.1.unit n κ + vecGood.1.unit 0 0 + 1 := by cheap
  refine ⟨P, fun b W I u D ω κ cφ cρ n₁ fin τ hW hI hω hn h q O hq => ?_⟩
  have pr := hP n₁ ω
  beta_reduce at pr
  obtain ⟨r1, r2, r3⟩ := place_range hI
  obtain ⟨z1, z2⟩ := pts_ok (I := I) (u := u) hW
  have hO := Om_big W.n
  have dearer : ∀ {O : TermOps Ver} {J c κ₁ κ₂ r}, O.Good J c κ₁ r W.n → κ₁ ≤ κ₂ → O.Good J c κ₂ r W.n := fun g hκ =>
    { box := g.box, congr := g.congr, start := ⟨g.start.1, g.start.2.trans (Nat.mul_le_mul_right _ hκ)⟩, bump := fun s w x a b c => ⟨(g.bump s w x a b c).1, (g.bump s w x a b c).2.trans hκ⟩,
      offer := fun s w j a b c d => ⟨(g.offer s w j a b c d).1.trans hκ, (g.offer s w j a b c d).2⟩ }
  have fine := term_fine hI h hn
  unfold TermView.items at hq
  unfold TermView.itemI TermView.itemCand TermView.itemR
  cases e : τ.body with
  | ord s =>
    simp only [e] at hq ⊢
    obtain ⟨q0, hO'⟩ := List.getElem?_eq_some_iff.1 hq
    rw [List.length_singleton] at q0
    obtain rfl : q = 0 := by omega
    subst hO'
    exact dearer (Low.plainGood.2 n₁ ω (plainOf (lg W.n) τ.box s.old) (transAt W I u) W.n (plain_fits z1 z2 r1 (by omega) hO.1 fine (h.ord s e).old)) (by omega)
  | high ls =>
    simp only [e] at hq ⊢
    rw [List.getElem?_map] at hq
    cases e' : ls[q]? with
    | none => rw [e'] at hq; exact absurd hq (by simp)
    | some l =>
    rw [e'] at hq
    obtain rfl := Option.some.inj hq
    simp only [Option.map_some, Option.getD_some]
    have hl : l ∈ ls := List.mem_of_getElem? e'
    unfold LayerView.ops
    by_cases h0 : l.ps.size = 0
    · rw [if_pos h0]
      have v0 : (Vec.start 0 0).cost ≤ vecGood.1.unit 0 0 := (vecGood.2 0 0 0 0 zeroCold _ le_rfl (by simp) zero_reads).1.2
      exact
        { box := ⟨fine.sites.1, fine.ends.1, fine.ends.2.1⟩
          congr := fun _ _ _ _ _ h => absurd h0 h
          start := ⟨fun h => absurd h0 h, by
            have : (blankOps τ.box).start.cost = (Vec.start 0 0).cost := by simp only [blankOps, lineStart, cost_bind, cost_pure, add_zero]
            rw [this, h0]; omega⟩
          bump := fun _ _ _ _ _ _ => ⟨fun h => absurd h0 h, Nat.zero_le _⟩
          offer := fun _ _ _ _ _ _ _ => ⟨by show 1 + 0 ≤ _; omega, fun v hv => absurd hv (by simp [blankOps]), fun _ _ _ _ hc => absurd h0 hc.1⟩ }
    · rw [if_neg h0]
      have g := Low.layerGood.2 n₁ ω _ _ _ _ _ (layer_rec hW hI h hω hn e hl h0)
      have m : (l.rec' (lg W.n) τ.box).marks = l.ps.size := by show ((l.ps.size : ℤ) + 1 - 1).toNat = _; omega
      rw [m] at g
      refine dearer (κ₁ := Low.layerGood.1.unit n₁ ω) ?_ (by omega)
      exact
        { box := g.box
          congr := fun s w w' a b _ => g.congr s w w' (a h0) b
          start := ⟨fun _ => g.start.1, g.start.2⟩
          bump := fun s w x a b c => ⟨fun _ => (g.bump s w x (a h0) b c).1, (g.bump s w x (a h0) b c).2⟩
          offer := fun s w j a b c d => by
            obtain ⟨o1, o2, o3⟩ := g.offer s w j (a h0) b c d
            exact ⟨o1, fun v hv => by obtain ⟨x, a, hx, hc, r⟩ := o2 v hv; exact ⟨x, a, hx, ⟨h0, hc⟩, r⟩, fun x a x1 x2 hc => o3 x a x1 x2 hc.2⟩ }

/-! ### Offers and attainment -/

/-- "No result is too large, by lem:steep (b)." -/
theorem item_offer {τ : TermView} (hW : W.Ok b) (hI : I.Ok W) (h : τ.Good W I u D ω κ cφ cρ fin) {q : ℕ} {x z a : ℤ} (hc : τ.itemCand W I u (lg W.n) q x z a) : (τ.box.Site x ∧ τ.box.End z) ∧ x ≤ z ∧ a ≤ transAt W I u x z := by
  obtain ⟨r1, r2, r3⟩ := place_range hI
  obtain ⟨z1, z2⟩ := pts_ok (I := I) (u := u) hW
  obtain ⟨⟨x0, x', x1, c0, c1⟩, c⟩ := h.box
  unfold TermView.itemCand at hc
  cases e : τ.body with
  | ord s => simp only [e] at hc; exact ⟨⟨hc.1, hc.2.1⟩, hc.2.2.1, hc.2.2.2.le⟩
  | high ls =>
    simp only [e] at hc
    cases e' : ls[q]? with
    | none => simp only [e'] at hc
    | some l =>
      simp only [e'] at hc
      obtain ⟨h0, hx, hz, p, hp, ⟨p1, p2⟩, rfl⟩ := hc
      have g := (h.high ls e).2.2.2.1 l (List.mem_of_getElem? e')
      have hx : τ.box.Site x := hx
      have hz : τ.box.End z := hz
      have hp : 1 ≤ p ∧ p ≤ (l.ps.size : ℤ) := hp
      have i := g.inside p hp.1 hp.2
      have m := g.marks.col p hp.1 hp.2
      unfold Term.Site at hx; unfold Term.End at hz
      exact ⟨⟨hx, hz⟩, p1.trans p2, (steep_b z1 z2 (h₀ := I.d) (h₁ := I.e) (by have := Om_wide W.n; omega) m ⟨by omega, by omega⟩ (by omega) (p1.trans p2) (by omega)).1⟩

/-- "since high terms are dense, one of them is `F^f_i(z)`": one item attains the score. -/
theorem item_cover {τ : TermView} (hW : W.Ok b) (hI : I.Ok W) (h : τ.Good W I u D ω κ cφ cρ fin) {x z : ℤ} (hx : τ.box.Site x) (hz : τ.box.End z) (hxz : x ≤ z) :
    ∃ q < (τ.items (lg W.n)).length, τ.itemCand W I u (lg W.n) q x z (transAt W I u x z) := by
  obtain ⟨r1, r2, r3⟩ := place_range hI
  obtain ⟨z1, z2⟩ := pts_ok (I := I) (u := u) hW
  obtain ⟨⟨x0, x', x1, c0, c1⟩, c⟩ := h.box
  unfold TermView.items TermView.itemCand
  cases e : τ.body with
  | ord s => exact ⟨0, by simp, hx, hz, hxz, rfl⟩
  | high ls =>
    obtain ⟨-, l1, -, hl, dense, -⟩ := h.high ls e
    have hit : ∃ l ∈ ls, (l.at_ W I u).Hits (transAt W I u) x z := by
      by_contra hc
      push_neg at hc
      have := dense x z hx hz
      rw [List.countP_eq_length.2 fun l h => by simpa using hc l h] at this
      have : 6 ^ 3 ≤ Text.L W.n ^ 3 := Nat.pow_le_pow_left (Text.six_le _) 3
      nlinarith
    obtain ⟨l, l2, p, ⟨p1, p2⟩, p3⟩ := hit
    obtain ⟨q, q1, q2⟩ := List.getElem_of_mem l2
    have g := hl l l2
    have hp2 : p ≤ (l.ps.size : ℤ) := p2
    have i := g.inside p p1 hp2
    have m := g.marks.col p p1 hp2
    have hx' := hx; have hz' := hz
    unfold Term.Site at hx'; unfold Term.End at hz'
    have s := (steep_b z1 z2 (h₀ := I.d) (h₁ := I.e) (by have := Om_wide W.n; omega) m ⟨by omega, by omega⟩ (by omega) hxz (by omega)).2 p3
    refine ⟨q, by simpa using q1, ?_⟩
    simp only [List.getElem?_eq_getElem q1, q2]
    exact ⟨by omega, hx, hz, p, ⟨p1, hp2⟩, s, p3.symm⟩

end RangeLIS.Short
