import RangeLIS.Curve.KSmTermFlat

/-!
# The small tool: a new reference of an ordinary term is paid by the events since the last one

**Paper:** `lem:small`, `lem:small-lists`.

* `band_grow`: the span gets at most one point at an event.  `score_grow`: a score of the span grows by at most the number of events.
* `low_score`, `leaf_len`: a low rectangle has a score `≤ 3 S`, and a leaf at most `2 S` points, through the whole life.
* **`flat_renews`**: `Renews` of the contract.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (band mem_band strip)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.BelowHalf.Meet (Shape Mat)
open Ind (Truth Meaning)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ v κ K' : ℕ} {e : Item} {f : SmallFlat σs} {date : ℕ → ℕ} {ver : ℕ → OrdVer σs}
  {W : Truth} {I : Ind.Place} {M : Meaning} {g : Gen} {D : ℕ} {shut : Bool} {C : Curve.Term}

/-- `k` masks change an entry by at most `k`. -/
theorem masks_le {S : Shape} {k : ℕ} {F : Mat} (h : Masks S k F) {p j : ℤ} (hf : S.Feas p j) : F p j ≤ k := by
  classical
  induction h with
  | zero h => rw [h p j hf]; exact le_rfl
  | @step k F F' _ o ih =>
    obtain ⟨A, a | a⟩ := o
    · by_cases c : A p j
      · have := a.gain p j c; push_cast; omega
      · have := a.same p j hf c; push_cast; omega
    · by_cases c : A p j
      · have := a.gain p j c; push_cast; omega
      · have := a.same p j hf c; push_cast; omega

/-- **The points of a span** become at most one more at an event. -/
theorem band_grow (h : Story q Z act s₀ v) (a b : ℤ) : ∀ {s : ℕ}, s₀ ≤ s → s ≤ v → (band (Z s) a b).length ≤ (band (Z s₀) a b).length + evs (evAll act) s₀ s := by
  intro s h0
  induction s, h0 using Nat.le_induction with
  | base => intro _; omega
  | succ s h0 ih =>
    intro hs
    have ih := ih (by omega)
    rw [evs_succ _ h0]
    cases ha : act s with
    | none => have tr := h.turn s h0 hs; rw [ha] at tr; rw [show Z (s + 1) = Z s from tr]; omega
    | some x =>
      have tr := h.at_ h0 hs ha
      have e1 : evAll act s = 1 := by unfold evAll; rw [ha]; rfl
      cases hx : x.1 with
      | true =>
        rw [hx] at tr
        have pm := (List.perm_cons_erase tr.1).filter fun z => decide (a < z.2 ∧ z.2 ≤ b)
        rw [← tr.2] at pm
        have l1 := pm.length_eq
        have l2 : ((x.2 :: Z s).filter fun z => decide (a < z.2 ∧ z.2 ≤ b)).length ≤ ((Z s).filter fun z => decide (a < z.2 ∧ z.2 ≤ b)).length + 1 := by
          rw [List.filter_cons]; split_ifs <;> simp
        unfold band at ih ⊢
        omega
      | false =>
        rw [hx] at tr
        have l1 := ((List.erase_sublist (a := x.2) (l := Z s)).filter fun z => decide (a < z.2 ∧ z.2 ≤ b)).length_le
        rw [← tr.2] at l1
        unfold band at ih ⊢
        omega

theorem few_all (hG : Given q Z act s₀ v) {t : ℕ} (h1 : s₀ ≤ t) (h2 : t ≤ v) : evs (evAll act) s₀ t ≤ q.quota := (evs_mono _ h1 h2).trans hG.lasts.few

/-- **A leaf stays short.** -/
theorem leaf_len (hG : Given q Z act s₀ v) (he : e ∈ terms q (Z s₀)) (hk : e.term.kind = .leaf) {t : ℕ} (h1 : s₀ ≤ t) (h2 : t ≤ v) : (band (Z t) e.term.l e.term.w).length ≤ 2 * q.S := by
  have T := term_in hG he
  have a := (T.leaf hk).1
  rw [T.pts] at a
  have b := band_grow hG.story e.term.l e.term.w h1 h2
  have c := few_all hG h1 h2
  have d := hG.site.quota_le.1
  omega

/-- **A low rectangle stays low**: its longest chain. -/
theorem low_score (hG : Given q Z act s₀ v) (he : e ∈ terms q (Z s₀)) (hk : e.term.kind = .low) {t : ℕ} (h1 : s₀ ≤ t) (h2 : t ≤ v) : Story.T q Z t e.term.l e.term.w ≤ 3 * q.S := by
  have T := term_in hG he
  have hw : e.term.l ≤ e.term.w := T.site.1.trans T.site.2.2.2
  have m := masks_le (score_masks hG.story hG.site e.term ⟨T.site.2.2.1, T.site.2.2.2⟩ le_rfl h1 h2) (feas_full.2 ⟨⟨le_rfl, T.site.1⟩, T.site.2.1, le_rfl⟩)
  beta_reduce at m
  have a := T.low hk
  have a' : Story.T q Z s₀ e.term.l e.term.w = strip (Z s₀) q.a q.b e.term.l e.term.w := by unfold Story.T trans; rw [if_pos hw]; rfl
  have b := hG.life e.term le_rfl h1 h2
  have c := hG.site.quota_le
  omega

/-- **`Renews`**: at an event a new reference costs `≲ S`, and there is an event since the last one. -/
theorem flat_renews {N : Ind.Num} (hN : q.S = N.S) (H : Host W I M g D v shut q Z act s₀) (h : FlatNow V κ q Z act s₀ v e f date ver) (hC : C.dom = boxOf e.term) (h4 : 4 ≤ K') : Ind.Renews N K' W I M (kitF K f W) D g C := by
  intro t t' ht hle ht' _ u u' hu
  have hG := H.given
  have T := term_in hG h.mem
  obtain ⟨t1, t2⟩ := H.serving.1 ht
  obtain ⟨t1', t2'⟩ := H.serving.1 ht'
  obtain ⟨⟨a1, -⟩, a3, a4, a5⟩ := last_at K h t1 t2
  obtain ⟨⟨b1, -⟩, b3, b4, b5⟩ := last_at K h t1' t2'
  have e1 : u = date (evs (evT e.term act) s₀ t) := a1
  have e2 : u' = date (evs (evT e.term act) s₀ t') := b1
  have S1 : 1 ≤ q.S := hG.site.spot.scale.1
  have w' : s₀ ≤ u' ∧ u' ≤ v := by rw [e2]; exact ⟨b3, b4.trans t2'⟩
  -- one event
  have one : 1 ≤ ∑ s ∈ Finset.Ico u u', I.seen W C.dom s := by
    have s1 : ∑ s ∈ Finset.Ico u u', I.seen W C.dom s = evs (evT e.term act) u u' := Finset.sum_congr rfl fun s _ => by rw [hC]; exact H.seen e.term T.labels.1 T.labels.2 s
    rw [s1]
    by_contra c
    have c0 : evs (evT e.term act) u u' = 0 := by omega
    have tr := h.cell.track
    rw [h.term] at tr
    have k1 := evs_add (evT e.term act) (show s₀ ≤ u by rw [e1]; exact a3) hu.le
    obtain ⟨-, -, -, m1⟩ := tr.quiet t1 t2
    obtain ⟨-, -, -, m2⟩ := tr.quiet t1' t2'
    rw [← e1] at m1; rw [← e2] at m2
    have : u = u' := by rw [e1, e2, ← m1, ← m2]; congr 1; omega
    omega
  -- the price
  have price : (if C.dom.r₂ ≤ C.dom.c₁ then (I.score W u' C.dom.r₁ C.dom.c₂).toNat else ((kitF K f W).pts C u').val.length) + 1 ≤ 4 * q.S := by
    have hw : e.term.l ≤ e.term.w := T.site.1.trans T.site.2.2.2
    have sc := flat_score H h.mem w'.1 w'.2 (x := e.term.l) (j := e.term.w) le_rfl le_rfl hw
    obtain ⟨d, w, p⟩ := h.tree
    have pt : ((kitF K f W).pts C u').val = band (Z u') e.term.l e.term.w := (pts_read p hG.site hG.story le_rfl w'.1 w'.2).1
    have len : e.term.kind = .leaf → (I.score W u' e.term.l e.term.w).toNat ≤ (band (Z u') e.term.l e.term.w).length := fun _ => by
      have l1 := lis_strip (hG.story.holds w'.1 w'.2) hw T.labels.1 T.labels.2
      have l2 := DynLIS.lis_le_length ((band (Z u') e.term.l e.term.w).map Prod.snd)
      rw [List.length_map] at l2
      have l3 : Story.T q Z u' e.term.l e.term.w = strip (Z u') q.a q.b e.term.l e.term.w := by unfold Story.T trans; rw [if_pos hw]; rfl
      rw [sc.2, l3, ← l1]; omega
    rw [pt, hC]
    change (if e.term.h ≤ e.term.v then (I.score W u' e.term.l e.term.w).toNat else _) + 1 ≤ _
    match hk : e.term.kind with
    | .high => exact absurd hk h.kind
    | .low =>
      rw [if_pos (T.cross (by rw [hk]; decide)).le, sc.2]
      have := low_score hG h.mem hk w'.1 w'.2
      omega
    | .leaf =>
      have := leaf_len hG h.mem hk w'.1 w'.2
      have := len hk
      split_ifs <;> omega
  refine price.trans ?_
  rw [← hN]
  calc 4 * q.S ≤ K' * q.S := Nat.mul_le_mul_right _ h4
    _ ≤ K' * q.S * _ := Nat.le_mul_of_pos_right _ one

end RangeLIS.Curve.Little
