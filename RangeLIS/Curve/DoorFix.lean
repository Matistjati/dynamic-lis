import RangeLIS.Curve.BSame
import RangeLIS.Curve.BGiven

/-!
# The small tool: what a stored solver of T3 and a standing cell must be for the contract

**Paper:** `lem:endpoints`.

* `Fixed.Good.at_n`: the only use of `n` in `Fixed.Good` is the depth of its search; `fixed_d`: it is the logarithm of the number of pivots, so at most that of the labels.
* **`Standing.carry`**: `Standing` for other names of the same legs, scores and events, and with larger prices.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open DynLIS.CubeOuter (lg)
open RangeLIS.BelowHalf.Meet (Mat)
open WaveLIS (Point)

theorem Fixed.Good.at_n {F : Fixed} {ht : ℤ → ℤ} {x₀ x₁ z₀ z₁ : ℤ} {A C : Mat} {κ κ' n n' : ℕ} (h : F.Good ht x₀ x₁ z₀ z₁ A C κ n) (hκ : κ ≤ κ') (hd : F.d ≤ lg n' + 1) : F.Good ht x₀ x₁ z₀ z₁ A C κ' n' :=
  ⟨h.axis, hd, fun x a b => let ⟨p, q, r⟩ := h.lo x a b; ⟨p, q, r.trans hκ⟩, fun x a b => let ⟨p, q, r⟩ := h.hi x a b; ⟨p, q, r.trans hκ⟩, fun x j l r a b c d e f g => let ⟨p, q⟩ := h.ask x j l r a b c d e f g; ⟨p, q.trans hκ⟩⟩

theorem fixed_d (a b d e x₀ x₁ z₀ z₁ : ℤ) (Z ps : List Point) : (fixedT a b d e x₀ x₁ z₀ z₁ Z ps).val.d = Nat.log 2 ps.length + 1 := by
  simp only [fixedT, Steps.val_bind, Steps.val_pure, Steps.val_lenL]

theorem depth_le {r n : ℕ} (h : r ≤ n) : Nat.log 2 r + 1 ≤ lg n + 1 := by
  have := Nat.log_mono_right (b := 2) (show r ≤ n + 2 by omega)
  change _ ≤ Nat.log 2 (n + 2) + 1 + 1
  omega

variable {z : Box} {E : List StandLayer} {T T' : ℕ → Mat} {A C A' C' : StandLayer → ℕ → Mat} {ht ht' : StandLayer → ℤ → ℤ} {ev ev' : ℕ → ℕ} {at_ at' : StandLayer → ℕ → ℕ} {birth now n n' κ κ' φ φ' Pa H η : ℕ} {Λ : ℤ}

/-- One leg with other names. -/
theorem Adopted.Good.carry {L : Adopted} {S : BelowHalf.Meet.Shape} {M M' : ℕ → Mat} {a a' : ℕ → ℕ} (h : L.Good S M ev a now κ φ Pa H) (h0 : a 0 = birth) (hM : ∀ s, birth ≤ s → s ≤ now → M' s = M s) (he : ∀ s, ev' s = ev s)
    (hm : StrictMono a') (ha : ∀ i, a i ≤ now ∨ a' i ≤ now → a' i = a i) (hκ : κ ≤ κ') (hφ : φ ≤ φ') : L.Good S M' ev' a' now κ' φ' Pa H := by
  obtain rfl : ev' = ev := funext he
  have lo : ∀ i, birth ≤ a i := fun i => h0 ▸ h.dates.monotone (Nat.zero_le i)
  have back : ∀ i, a' i ≤ now → a i ≤ now := fun i hi => ha i (.inr hi) ▸ hi
  have h0' : birth ≤ now → a' 0 = birth := fun hb => (ha 0 (.inl (h0 ▸ hb))).trans h0
  -- the next date is also after `s`
  have next : ∀ i s, s ≤ now → (s < a i ↔ s < a' i) := fun i s hs => by
    by_cases c : a i ≤ now ∨ a' i ≤ now
    · rw [ha i c]
    · rw [not_or, not_le, not_le] at c; exact ⟨fun _ => by omega, fun _ => by omega⟩
  have nx : ∀ i s, s ≤ now → (s ≤ a i ↔ s ≤ a' i) := fun i s hs => by
    by_cases c : a i ≤ now ∨ a' i ≤ now
    · rw [ha i c]
    · rw [not_or, not_le, not_le] at c; exact ⟨fun _ => by omega, fun _ => by omega⟩
  have st : ∀ s, a' 0 ≤ s → s ≤ now → a 0 ≤ s := fun s p q => by rwa [ha 0 (.inr (p.trans q))] at p
  refine ⟨hm, fun s p q => ?_, fun i hi => ?_, fun i hi => ?_, fun s p q L' x y => ?_, fun i u t p q r w L' x y => ?_, fun i t p q r => ?_, h.allow, fun u t p q r => ?_⟩
  · obtain ⟨g1, g2, g3⟩ := h.find s (st s p q) q
    exact ⟨by rw [ha _ (.inl (g1.trans q))]; exact g1, (next _ s q).1 g2, g3.trans hκ⟩
  · obtain ⟨g1, g2⟩ := h.date i (back i hi)
    exact ⟨g1.trans (ha i (.inr hi)).symm, g2.trans hκ⟩
  · have h1 := back _ hi
    have h2 : a i ≤ now := (h.dates (Nat.lt_succ_self i)).le.trans h1
    obtain ⟨g1, g2⟩ := h.index i h1
    rw [ha _ (.inl h1), ha _ (.inl h2), hM _ (lo _) h1, hM _ (lo _) h2]
    exact ⟨g1, fun b hb => ⟨(g2 b hb).1, (g2 b hb).2.trans hκ⟩⟩
  · obtain ⟨g1, g2⟩ := h.now_ s (st s p q) q L' x y
    rw [hM s (h0 ▸ st s p q) q]
    exact ⟨g1, g2.trans (Nat.mul_le_mul_right _ hκ)⟩
  · have h2 : a' i ≤ now := p.trans (q.trans w)
    rw [ha i (.inr h2)] at p
    obtain ⟨g1, g2, g3⟩ := h.near i u t p q ((nx _ t w).2 r) w L' x y
    rw [hM u ((lo i).trans p) (q.trans w), hM t ((lo i).trans (p.trans q)) w]
    exact ⟨g1, g2.trans (Nat.mul_le_mul_right _ hφ), g3.trans (Nat.mul_le_mul_right _ hκ)⟩
  · have e := ha i (.inr (p.trans r))
    rw [e] at p ⊢
    exact h.short i t p ((nx _ t r).2 q) r
  · have p' := st u p (q.trans r)
    rw [hM u (h0 ▸ p') (q.trans r), hM t (h0 ▸ p'.trans q) r]
    exact h.path u t p' q r

/-- **A standing cell with other names**, larger prices and more labels. -/
theorem Standing.carry (h : Standing z E T A C ht ev at_ birth now n κ φ Pa H η Λ) (hA : ∀ l ∈ E, ∀ s, birth ≤ s → s ≤ now → A' l s = A l s ∧ C' l s = C l s) (hh : ∀ l ∈ E, ∀ p, ht' l p = ht l p) (hT : ∀ s, birth ≤ s → s ≤ now → ∀ x j, z.r₁ ≤ x ∧ x ≤ z.r₂ → z.c₁ ≤ j ∧ j ≤ z.c₂ → T' s x j = T s x j)
    (he : ∀ s, ev' s = ev s) (ha : ∀ l ∈ E, StrictMono (at' l) ∧ ∀ i, at_ l i ≤ now ∨ at' l i ≤ now → at' l i = at_ l i) (hb : birth ≤ now) (hκ : κ ≤ κ') (hφ : φ ≤ φ') (hn : n ≤ n') : Standing z E T' A' C' ht' ev' at' birth now n' κ' φ' Pa H η Λ := by
  have lgm : lg n ≤ lg n' := DynLIS.CubeBlock.K3.lg_mono hn
  have lo : ∀ l ∈ E, ∀ i, birth ≤ at_ l i := fun l hl i => (h.legs l hl).1 ▸ (h.legs l hl).2.1.dates.monotone (Nat.zero_le i)
  have back : ∀ l ∈ E, ∀ i, at' l i ≤ now → at_ l i ≤ now ∧ at' l i = at_ l i := fun l hl i hi => ⟨(ha l hl).2 i (.inr hi) ▸ hi, (ha l hl).2 i (.inr hi)⟩
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.some
  refine ⟨⟨s1, s2, s3, by omega, by omega⟩, fun l hl => ?_, fun l hl => ?_, fun l hl i hi => ?_, fun l hl s p a b => ?_, h.bounds, fun l hl s i hi => ?_, fun l hl s x j p a b hx c d => ?_, ⟨h.slope.1, fun l hl s x p a b c d e f => ?_⟩, h.sample, fun s x j a b hx => ?_, fun u t a b c => ?_⟩
  · obtain ⟨⟨a1, a2, a3⟩, a4, a5, a6⟩ := h.axes l hl
    exact ⟨⟨a1, by omega, a3⟩, a4, a5, by omega⟩
  · obtain ⟨a, b, c⟩ := h.legs l hl
    exact ⟨((ha l hl).2 0 (.inl (a ▸ hb))).trans a, b.carry a (fun s p q => (hA l hl s p q).1) he (ha l hl).1 (ha l hl).2 hκ hφ, c.carry a (fun s p q => (hA l hl s p q).2) he (ha l hl).1 (ha l hl).2 hκ hφ⟩
  · obtain ⟨h1, h2⟩ := back l hl i hi
    obtain ⟨a, b⟩ := h.reads l hl i h1
    rw [h2, (hA l hl _ (lo l hl i) h1).1, (hA l hl _ (lo l hl i) h1).2]
    exact ⟨fun x p f => ⟨(a x p f).1, (a x p f).2.trans hκ⟩, fun x p f => ⟨(b x p f).1, (b x p f).2.trans hκ⟩⟩
  · rw [hh l hl]; exact h.first l hl s p a b
  · obtain ⟨h1, h2⟩ := back l hl i hi
    dsimp only
    rw [h2]; exact fun e he => ⟨(h.trees l hl s i h1 e he).1, (h.trees l hl s i h1 e he).2.trans hκ⟩
  · rw [(hA l hl s a b).1, (hA l hl s a b).2, hh l hl, hT s a b x j hx.1 hx.2]
    exact h.offer l hl s x j p a b hx c d
  · rw [(hA l hl s a b).1]; exact h.slope.2 l hl s x p a b c d e f
  · refine le_trans (le_of_eq ?_) (h.cover s x j a b hx)
    congr 1
    refine Nat.card_congr (Equiv.subtypeEquivRight fun γ => not_congr (exists_congr fun p => and_congr_right fun _ => ?_))
    have m := E.get_mem γ
    rw [(hA _ m s a b).1, (hA _ m s a b).2, hh _ m, hT s a b x j hx.1 hx.2]
  · obtain rfl : ev' = ev := funext he
    refine (h.masks u t a b c).congr fun x j f => ?_
    obtain ⟨f1, f2⟩ := feas_full.1 f
    rw [hT t (a.trans b) c x j f1 f2, hT u a (b.trans c) x j f1 f2]

end RangeLIS.Curve
