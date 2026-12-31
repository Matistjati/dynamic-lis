import RangeLIS.Short.VoteHigh
import RangeLIS.Short.ContactsPatch

/-!
# Short proof, §12.5: how many boxes one layer refuses

**Paper:** `lem:group-boxes`, "Counting": "For one layer these boxes are counted as before, by lem:refusal: the boxes for both products form ordered lists, so there are `≲ k_t + C_c + C_{c'}` of them for the helpers `c, c'` of the two legs."

`layer_count`: at most the flags of the two helpers and `8n + 12e` more, where `n` patches of `F^{f-1}` contain some but not all pairs of `N × Ξ`, and `e` events concern the term.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Mat Rising)

/-- `refused_le` of HullCount.lean, from the three sums of patches alone (each up to one constant). -/
theorem refused_masks {X : Axis} {F F' σ σ' g g' : Mat} {k m : ℕ} {ξ : ℤ} (mF : Masks X.left k fun i s => F' i s - F i s - ξ) (mσ : Masks X.right m fun s z => σ' s z - σ s z) (mg : Masks X.both (k + m) fun i z => g' i z - g i z - ξ)
    (P : Product X F σ g) (P' : Product X F' σ' g') {L : List Item} (o : Ordered (L.map Item.box)) (G : ∀ I ∈ L, I.Good X F σ g F' σ' g') :
    L.countP (fun I => I.accept.isNone) ≤ L.countP (fun I => I.tF.isNone) + L.countP (fun I => I.tσ.isNone) + 4 * (k + m) := by
  classical
  obtain ⟨⟨o1, i1⟩, o2, i2⟩ := hulls_ordered P o (fun I h => (G I h).box) fun I h => (G I h).old
  have n1 := nonflat_shift mg o (fun c hc => by obtain ⟨I, h, rfl⟩ := List.mem_map.1 hc; exact (G I h).box) (fun I => decide (¬Flat (fun i z => g' i z - g i z) I.box)) fun I _ h => of_decide_eq_true h
  have n2 := nonflat_shift mF o1 i1 (fun I => decide (¬Flat (fun i s => F' i s - F i s) (onRows I.box I.o₁ I.o₂))) fun I _ h => of_decide_eq_true h
  have n3 := nonflat_shift (ξ := 0) (mσ.congr fun s z _ => by ring) o2 i2 (fun I => decide (¬Flat (fun s z => σ' s z - σ s z) (rowsOn I.box I.o₁ I.o₂))) fun I _ h => of_decide_eq_true h
  have s1 := count_five L (fun I => I.accept.isNone) (fun I => I.tF.isNone) (fun I => I.tσ.isNone) (fun I => decide (¬Flat (fun i z => g' i z - g i z) I.box))
    (fun I => decide (¬Flat (fun i s => F' i s - F i s) (onRows I.box I.o₁ I.o₂))) (fun I => decide (¬Flat (fun s z => σ' s z - σ s z) (rowsOn I.box I.o₁ I.o₂))) fun I h a => by
      have := refused_why P P' (G I h) (Option.isNone_iff_eq_none.1 a)
      simpa only [Option.isNone_iff_eq_none, decide_eq_true_eq] using this
  omega

/-- A path to a state that is, up to one constant, the new one. -/
theorem masks_of_path {a b c d : ℤ} {k : ℕ} {M M' N : Mat} {ξ : ℤ} (p : Curve.Path (full a b c d) k M N) (e : ∀ i s, (a ≤ i ∧ i ≤ b) → (c ≤ s ∧ s ≤ d) → M' i s = N i s + ξ) : Masks (full a b c d) k fun i s => M' i s - M i s - ξ :=
  p.masks.congr fun i s f => by have f := feas_full.1 f; rw [e i s f.1 f.2]; ring

/-- The change of the weights on `N × Ξ`: `n` patches and a constant; of each leg: `e` patches. -/
structure Moves (t : Term) (a b : ℤ) (n e : ℕ) (Fo F : Mat) (lo l : Layer) : Prop where
  fam : ∃ (N : Mat) (ξ : ℤ), Curve.Path (full a b t.X₀ t.X₁) n Fo N ∧ ∀ i x, (a ≤ i ∧ i ≤ b) → (t.X₀ ≤ x ∧ x ≤ t.X₁) → F i x = N i x + ξ
  fst : Curve.Path (full t.X₀ t.X₁ 1 l.W) e lo.fl l.fl
  snd : Curve.Path (full 1 l.W t.C₀ t.C₁) e lo.sl l.sl

/-- "On the names `N` they change by at most `k_t` patches and one constant": `w` by `n + e`, `g` by `n + 2e`. -/
theorem Moves.masks {t : Term} {a b : ℤ} {n e : ℕ} {Fo F : Mat} {lo l : Layer} (M : Moves t a b n e Fo F lo l) (hab : a ≤ b) (hx : t.X₀ ≤ t.X₁) (hc : t.C₀ ≤ t.C₁) (hW : 1 ≤ l.W) (e' : lo.W = l.W) :
    ∃ ξ : ℤ, Masks (full a b t.X₀ t.X₁) n (fun i s => F i s - Fo i s - ξ) ∧ Masks (full a b 1 l.W) (n + e) (fun i p => l.w t.X₀ t.X₁ F i p - lo.w t.X₀ t.X₁ Fo i p - ξ) ∧
      Masks (full a b t.C₀ t.C₁) (n + e + e) fun i z => l.g t.X₀ t.X₁ F i z - lo.g t.X₀ t.X₁ Fo i z - ξ := by
  obtain ⟨N, ξ, p, h⟩ := M.fam
  obtain ⟨N₂, p₂, h₂⟩ := product_charge hab hx hW p h M.fst
  obtain ⟨N₃, p₃, h₃⟩ := product_charge (F' := l.w t.X₀ t.X₁ F) hab hW hc p₂ (fun i p hi _ => h₂ i p hi) M.snd
  refine ⟨ξ, masks_of_path p h, masks_of_path p₂ fun i s hi _ => h₂ i s hi, ?_⟩
  have := masks_of_path (M' := l.g t.X₀ t.X₁ F) p₃ fun i s hi _ => h₃ i s hi
  unfold Layer.g at this ⊢
  rw [e']
  exact this

/-- One box and one layer: the solved corners and the job. -/
structure Case where
  B : Box
  (x₁ x₂ ξ₁ : ℤ)
  j : Job

theorem countP_map' {α β : Type} (f : α → β) (p : β → Bool) (L : List α) : (L.map f).countP p = L.countP fun x => p (f x) := by rw [List.countP_map]; rfl

/-- **The boxes that one layer refuses**, of an ordered list of boxes in the term for which it has reported at both corners. -/
theorem layer_count {Go G : Group} {t : Term} {lo l : Layer} {a b : ℤ} {n e : ℕ} (hc : t.C₀ ≤ t.C₁) (oko : lo.Ok t Go.T) (ok : l.Ok t G.T) (hW : lo.W = l.W) (W1 : 1 ≤ l.W) (hab : a ≤ b)
    (hF : Ord a b t.X₀ t.X₁ Go.F) (hF' : Ord a b t.X₀ t.X₁ G.F) (M : Moves t a b n e Go.F G.F lo l) {L : List Case} (o : Ordered (L.map Case.B)) (names : ∀ q ∈ L, a ≤ q.B.r₁ ∧ q.B.r₂ ≤ b)
    (S : ∀ q ∈ L, Setup Go G t q.B q.x₁ q.x₂ q.ξ₁) (J : ∀ q ∈ L, q.j.Good t Go.F G.T lo l q.B q.x₁ q.x₂) :
    L.countP (fun q => (q.j.ret t Go.F G.F lo l q.B q.x₁ q.x₂ q.ξ₁).isNone) ≤ L.countP (fun q => q.j.ansA.isNone) + L.countP (fun q => q.j.ansC.isNone) + (8 * n + 12 * e) := by
  rcases L with _ | ⟨q₀, L₀⟩
  · simp
  have hx : t.X₀ ≤ t.X₁ := (S q₀ List.mem_cons_self).term.x
  generalize hL : q₀ :: L₀ = L at *
  obtain ⟨ξ, m1, m2, m3⟩ := M.masks hab hx hc W1 hW
  have P := layer_products_old (l := l) hx oko hW W1 hF
  have P' := layer_products hx ok W1 hF'
  have o' := List.pairwise_map.1 o
  -- "the boxes for both products form ordered lists": the contacts are in order
  have ord1 : Ordered ((L.map fun q => q.j.fstItem t Go.F G.F lo l q.B q.x₁ q.x₂ q.ξ₁).map Item.box) := by
    rw [List.map_map]
    refine List.pairwise_map.2 (o'.imp_of_mem fun {q r} hq hr h => ⟨h.1, ?_⟩)
    have Sq := S q hq; have Sr := S r hr
    have xx : q.x₂ ≤ r.x₁ := lbest_mono Sq.ok'.famF Sq.ok'.ordT (Sq.names.1.trans Sq.ne.1) h.1 (Sr.ne.1.trans Sr.names.2) (Sq.term.c₀.trans (Sq.ends.1.trans Sq.ne.2)) h.2 (Sr.ne.2.trans (Sr.ends.2.trans Sr.term.c₁)) Sq.site₂ Sr.site₁
    exact contact_order ok Sq.inX.2 Sr.inX.1 xx ⟨Sq.ends.1.trans Sq.ne.2, Sq.ends.2⟩ ⟨Sr.ends.1, Sr.ne.2.trans Sr.ends.2⟩ h.2 (J q hq).rep₂ (J r hr).rep₁
  have ord2 : Ordered ((L.map fun q => q.j.sndItem t Go.F G.F lo l q.B q.x₁ q.x₂ q.ξ₁).map Item.box) := by rw [List.map_map]; exact o
  have r1 := refused_masks (X := axis a b t.X₀ t.X₁ 1 l.W) m1 M.fst.masks m2 P.1 P'.1 ord1 fun I hI => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hI
    exact (J q hq).fst (S q hq) ok (names q hq)
  have r2 := refused_masks (X := axis a b 1 l.W t.C₀ t.C₁) m2 M.snd.masks m3 P.2 P'.2 ord2 fun I hI => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hI
    exact (J q hq).snd (S q hq) oko ok hW (names q hq) hF hF'
  simp only [countP_map'] at r1 r2
  have z : L.countP (fun q => (q.j.fstItem t Go.F G.F lo l q.B q.x₁ q.x₂ q.ξ₁).tF.isNone) = 0 := by
    simp [Job.fstItem]
  have e1 : L.countP (fun q => (q.j.fstItem t Go.F G.F lo l q.B q.x₁ q.x₂ q.ξ₁).tσ.isNone) = L.countP (fun q => q.j.ansA.isNone) := rfl
  have e2 : L.countP (fun q => (q.j.sndItem t Go.F G.F lo l q.B q.x₁ q.x₂ q.ξ₁).tσ.isNone) = L.countP (fun q => q.j.ansC.isNone) := rfl
  have e3 : L.countP (fun q => (q.j.sndItem t Go.F G.F lo l q.B q.x₁ q.x₂ q.ξ₁).tF.isNone) = L.countP (fun q => (q.j.fstItem t Go.F G.F lo l q.B q.x₁ q.x₂ q.ξ₁).accept.isNone) := rfl
  have e4 : L.countP (fun q => (q.j.ret t Go.F G.F lo l q.B q.x₁ q.x₂ q.ξ₁).isNone) = L.countP (fun q => (q.j.sndItem t Go.F G.F lo l q.B q.x₁ q.x₂ q.ξ₁).accept.isNone) := rfl
  omega

end RangeLIS.Short.Pass
