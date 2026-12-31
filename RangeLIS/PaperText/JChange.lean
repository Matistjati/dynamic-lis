import RangeLIS.PaperText.JState

/-!
# One live maximum of the text: one change (`changeT`)

`finishT` is `changeT` after `J` and the new maxima: the slack, then the witness.  `finishT_spec`: it is right; `moveT`: the whole change, for weights and patches at once.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Dual
open RangeLIS.BelowHalf.Meet
open DynLIS.CubeOuter (Price lg)

variable {B : Base} {n κ K : ℕ} {S : Shape} {M M' M₀ : Mat} {b b' G G' g u p q p' q' α β b₀ G₀ g₀ u₀ : ℤ → ℤ} {E : Event} {A Q : ℤ → ℤ → Prop} {R : LiveT}
  {m m' : ℤ → ℤ → Steps ℤ} {J : ℤ × ℤ}

/-- `changeT` from the new maxima on. -/
def finishT (B : Base) (m' : ℤ → ℤ → Steps ℤ) (R : LiveT) (E : Event) (J : ℤ × ℤ) (old : ℤ → Steps (ℤ × ℤ)) (g : Vec) : Steps (LiveT × (ℤ × ℤ)) := do
  let new := newContactT B m' (g.get B.G) (R.u.get B.u) E J
  let e ← slackT B R.e E J (if E.up then old else new) (if E.up then new else old) (sign E.up)
  let e ← slackWT B e E (sign E.up)
  let u ← writeT B (nearestT new (R.u.get B.u)) (eightT E J) (if J.1 ≤ J.2 then [0, 1, 2, 3, 4, 5, 6, 7] else [4, 5, 6, 7]) R.u
  return (⟨g, e, u⟩, J)

theorem changeT_eq (B : Base) (m m' : ℤ → ℤ → Steps ℤ) (R : LiveT) (E : Event) :
    let J := intervalT B m R E
    let g := R.g.add B.G J.val.1 J.val.2 (sign E.up)
    let r := finishT B m' R E J.val (contactT B m R) g.val
    (changeT B m m' R E).val = r.val ∧ (changeT B m m' R E).cost = J.cost + g.cost + r.cost := by
  refine ⟨rfl, ?_⟩
  simp only [changeT, finishT, sign, val_bind, cost_bind, cost_pure]
  omega

/-! ### The slack -/

/-- **The new slack is right**: `e' = h' - b'`, for both signs. -/
theorem slack_right (F : Fr B n κ S) (St : StoresT B K g₀ u₀) (H : At B S κ K R.old M b G g u p q m) (he : Vec.Is True g₀ B.lo B.hi R.e g) (D : Marks E κ S A α β)
    (hM' : Rising S M') (side : SideT B E S M b G M' b' G' A α J) {new : ℤ → Steps (ℤ × ℤ)} {N : ℕ} (Hn : Rows S N M' G' p' q' new)
    (wt : (E.wt = none ∧ b' = b) ∨ ∃ w, E.wt = some w ∧ b' = fun z => if w.1 ≤ z ∧ z ≤ w.2 then b z + sign E.up else b z) (hG' : Top S b' M' G') :
    let e := slackT B R.e E J (if E.up then contactT B m R else new) (if E.up then new else contactT B m R) (sign E.up)
    let e' := slackWT B e.val E (sign E.up)
    (∃ H', Vec.Is True g₀ B.lo B.hi e'.val H' ∧ ∀ z x, Sits S M' G' z x → H' z = G' x - M' z x - b' z) ∧
      e.cost + e'.cost ≤ 4 * (two n (rowC n κ K + N + κ) + κ) + 5 * K := by
  have old : Rows S (rowC n κ K) M G p q (contactT B m R) := H.rows F
  have old' := old.mono (Nat.le_add_right _ N)
  have new' := Hn.mono (Nat.le_add_left _ (rowC n κ K))
  have first : (∃ H', Vec.Is True g₀ B.lo B.hi (slackT B R.e E J (if E.up then contactT B m R else new) (if E.up then new else contactT B m R) (sign E.up)).val H' ∧
      ∀ z x', Sits S M' G' z x' → H' z = G' x' - M' z x' - b z) ∧
      (slackT B R.e E J (if E.up then contactT B m R else new) (if E.up then new else contactT B m R) (sign E.up)).cost ≤ 4 * (two n (rowC n κ K + N + κ) + κ) + 4 * K := by
    rcases side with ⟨hs, hE, hJ, kd⟩ | ⟨hs, hE, hJ, kd⟩
    · obtain ⟨⟨H', h1, h2⟩, h3⟩ := slackT_spec F St.e he H.rising hM' H.top hE old' new' D hJ kd (sign E.up)
      simp only [hs, ↓reduceIte] at h1 h2 h3 ⊢
      refine ⟨⟨H', h1, fun z x' hx' => ?_⟩, h3⟩
      have hx := H.sit z hx'.1.1
      rw [h2 z _ x' hx'.1.1 hx hx', H.gap z _ hx]; simp only [sign, ↓reduceIte]; ring
    · obtain ⟨⟨H', h1, h2⟩, h3⟩ := slackT_spec F St.e he hM' H.rising hG' hE new' old' D hJ kd (sign E.up)
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 ⊢
      refine ⟨⟨H', h1, fun z x' hx' => ?_⟩, h3⟩
      have hx := H.sit z hx'.1.1
      rw [h2 z x' _ hx'.1.1 hx' hx, H.gap z _ hx]; simp only [sign, Bool.false_eq_true, ↓reduceIte]; ring
  revert first
  generalize slackT B R.e E J (if E.up then contactT B m R else new) (if E.up then new else contactT B m R) (sign E.up) = e
  rintro ⟨⟨H', h1, h2⟩, h3⟩
  rcases wt with ⟨hw, rfl⟩ | ⟨w, hw, rfl⟩
  · simp only [slackWT, hw, val_pure, cost_pure]
    exact ⟨⟨H', h1, h2⟩, by omega⟩
  · obtain ⟨b3, b4⟩ := St.e _ _ h1 w.1 w.2 (-sign E.up)
    simp only [slackWT, hw]
    refine ⟨⟨_, b3, fun z x hx => ?_⟩, by omega⟩
    have := h2 z x hx
    split_ifs <;> omega

/-! ### The witness -/

/-- The eight functions do not increase, and what they cost. -/
theorem eightT_down (D : Marks E κ S A α β) (k : ℕ) (hk : k ∈ [0, 1, 2, 3, 4, 5, 6, 7]) :
    (Down S fun z => (eightT E J k z).val) ∧ ∀ z, S.Row z → (eightT E J k z).cost ≤ κ := by
  have hα := D.ends.low
  have hβ := D.ends.high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 4 exact ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => Nat.zero_le _⟩
  all_goals
    refine ⟨fun s t hs ht h => ?_, fun z hz => ?_⟩
    · have := hα s t hs ht h; have := hβ s t hs ht h
      simp only [eightT, val_bind, val_pure, (D.rows s hs).1, (D.rows t ht).1, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]; omega
    · have := (D.rows z hz).2
      simp only [eightT, cost_bind, cost_pure, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]; omega

/-- **The new witness is right**: every row gets the element of `I'(s)` nearest to `u(s)`. -/
theorem wit_right (F : Fr B n κ S) (St : StoresT B K g₀ u₀) (H : At B S κ K R.old M b G g u p q m) (hu : Vec.Is False u₀ B.lo B.hi R.u u) (D : Marks E κ S A α β)
    (hM' : Rising S M') (hI' : SitEnds S M' G' p' q') (side : SideT B E S M b G M' b' G' A α J) {new : ℤ → Steps (ℤ × ℤ)} {N : ℕ} (Hn : Rows S N M' G' p' q' new) :
    let r := writeT B (nearestT new (R.u.get B.u)) (eightT E J) (if J.1 ≤ J.2 then [0, 1, 2, 3, 4, 5, 6, 7] else [4, 5, 6, 7]) R.u
    (∃ U, Vec.Is False u₀ B.lo B.hi r.val U ∧ (∀ z, S.Row z → Sits S M' G' z (U z)) ∧ Up S U) ∧ r.cost ≤ writeCT n (N + K + κ) K * 8 + 1 := by
  obtain ⟨up', uq'⟩ := ends_up F.good hM' hI'
  -- the difference `f'_s - f_s` is constant between the cuts, for every interval with the same columns as `J`
  have tame : ∀ l r, (∀ x, (l ≤ x ∧ x < r) ↔ (J.1 ≤ x ∧ x < J.2 + 1)) → Tame S M G M' G' l r α β := fun l r e => by
    rcases side with ⟨-, hE, hJ, -⟩ | ⟨-, hE, hJ, -⟩
    · exact tame_of_edit F.good hE D.ends fun x hx => by simp only [e]; exact hJ x hx
    · exact (tame_of_edit F.good hE D.ends fun x hx => by simp only [e]; exact hJ x hx).symm
  have sub : ∀ k ∈ (if J.1 ≤ J.2 then [0, 1, 2, 3, 4, 5, 6, 7] else [4, 5, 6, 7]), k ∈ [0, 1, 2, 3, 4, 5, 6, 7] := fun k hk => by
    split_ifs at hk
    · exact hk
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; omega
  obtain ⟨U, u1, u2, u3⟩ := writeT_spec (K := N + K + κ) (f := fun z => clamp (u z) (p' z) (q' z)) F
    (fun z hz => ⟨(nearestT_spec F.good Hn H.wit hz).1, (nearestT_spec F.good Hn H.wit hz).2.trans (Nat.le_add_right _ κ)⟩) (witness_up H.up up' uq') St.u
    (if J.1 ≤ J.2 then [0, 1, 2, 3, 4, 5, 6, 7] else [4, 5, 6, 7]) R.u u
    (fun k hk => ⟨(eightT_down D k (sub k hk)).1, fun z hz => ((eightT_down D k (sub k hk)).2 z hz).trans (Nat.le_add_left _ _)⟩) hu
  have wit : ∀ z, S.Row z → U z = clamp (u z) (p' z) (q' z) := fun z hz => by
    rcases u2 z hz with h | ⟨h, h'⟩
    · exact h
    · rw [h]
      by_contra move
      by_cases j : J.1 ≤ J.2
      · obtain ⟨e, he, h1⟩ := witness_eight F.good H.rising H.top (tame J.1 (J.2 + 1) fun _ => Iff.rfl) hI' (H.sit z hz) fun h => move h.symm
        simp only [ite_eq_left j, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, eightT, val_bind, val_pure, (D.rows z hz).1, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte] at h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h'
        rcases he with rfl | rfl | rfl | rfl <;> rcases h1 with h1 | h1 <;> first | contradiction | omega
      · obtain ⟨e, he, h1⟩ := witness_eight F.good H.rising H.top (tame (α z) (α z) fun x => by omega) hI' (H.sit z hz) fun h => move h.symm
        simp only [ite_eq_right j, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, eightT, val_bind, val_pure, (D.rows z hz).1, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte] at h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        obtain ⟨a5, a6, a7, a8⟩ := h'
        rcases he with rfl | rfl | rfl | rfl <;> rcases h1 with h1 | h1 <;> first | contradiction | omega
  refine ⟨⟨U, u1, fun z hz => by rw [wit z hz]; exact witness_sits F.good hI' hz _, fun s t hs ht h => by rw [wit s hs, wit t ht]; exact witness_up H.up up' uq' s t hs ht h⟩, ?_⟩
  refine u3.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) 1)
  split_ifs <;> simp

end RangeLIS.PaperText.Below
