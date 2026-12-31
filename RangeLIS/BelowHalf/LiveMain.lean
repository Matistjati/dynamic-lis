module

public import RangeLIS.BelowHalf.LiveGaps

/-!
# Part 5: one event (`edit` of `LiveDefs.lean`)

`edit` is `changed`, the new maxima, and then `finish`, which writes the gaps, the witness and the weights. `Side`: which of the two versions is the lower one.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Dual

open Steps Store
open Meet
open DynLIS.CubeOuter (Price lg)

variable {B : Base} {n κ K K' : ℕ} {S : Shape} {M M' : Mat} {b b' G G' g u p q p' q' α β b₀ G₀ g₀ u₀ : ℤ → ℤ} {E : Event} {A : ℤ → ℤ → Prop} {V : Roots}
  {m m' : ℤ → ℤ → Steps ℤ} {J : ℤ × ℤ} {I I' : ℤ → Steps (ℤ × ℤ)}

theorem Rows.mono (H : Rows S K M G p q I) (h : K ≤ K') : Rows S K' M G p q I := ⟨H.ends, fun z hz => ⟨(H.read z hz).1, (H.read z hz).2.trans h⟩⟩

/-! ### The parts of `edit` -/

/-- The new gaps, without the change of the weights. -/
def turnGaps (B : Base) (z : Vec) (E : Event) (J : ℤ × ℤ) (low high : ℤ → Steps (ℤ × ℤ)) (c : ℤ) : Steps Vec := do
  let d₁ ← meets B low E B.x0 (J.1 - 1)
  let d₂ ← meets B low E (J.2 + 1) B.x1
  let z ← addTwo B.z z d₁ d₂ (-c)
  let e₁ ← if J.1 ≤ J.2 then below B high E J.1 J.2 else pure (B.lo + 1, B.lo)
  let e₂ ← if J.1 ≤ J.2 then above B high E J.1 J.2 else pure (B.lo + 1, B.lo)
  addTwo B.z z e₁ e₂ c

def finish (B : Base) (R : Roots) (E : Event) (J : ℤ × ℤ) (old new : ℤ → Steps (ℤ × ℤ)) (G : Vec) : Steps (Roots × (ℤ × ℤ)) := do
  let z ← turnGaps B R.z E J (if E.up then old else new) (if E.up then new else old) (sign E.up)
  let u ← place B (moved new (R.u.get B.u)) (candidate E J) R.u [0, 1, 2, 3, 4, 5, 6, 7]
  match E.wt with
  | none => return (⟨R.b, G, u, z⟩, J)
  | some w =>
    let b ← R.b.add B.b w.1 w.2 (sign E.up)
    let z ← z.add B.z w.1 w.2 (-sign E.up)
    return (⟨b, G, u, z⟩, J)

theorem edit_eq (B : Base) (m m' : ℤ → ℤ → Steps ℤ) (R : Roots) (E : Event) :
    let J := changed B m R E
    let G := R.G.add B.G J.val.1 J.val.2 (sign E.up)
    let r := finish B R E J.val (ends B m R) (fresh B m' (G.val.get B.G) (R.u.get B.u) E J.val) G.val
    (edit B m m' R E).val = r.val ∧ (edit B m m' R E).cost = J.cost + G.cost + r.cost := by
  intro J G r
  by_cases c : J.val.1 ≤ J.val.2 <;> rcases h : E.wt with _ | w
  all_goals
    simp only [J] at c
    refine ⟨?_, ?_⟩
    · simp only [r, G, J, edit, finish, turnGaps, h, sign, val_bind, val_pure, c, ↓reduceIte]
    · simp only [r, G, J, edit, finish, turnGaps, h, sign, val_bind, val_pure, cost_bind, cost_pure, c, ↓reduceIte]
      omega

/-! ### The gaps -/

theorem turnGaps_eq (z : Vec) (low high : ℤ → Steps (ℤ × ℤ)) (c : ℤ) :
    let d₁ := meets B low E B.x0 (J.1 - 1)
    let d₂ := meets B low E (J.2 + 1) B.x1
    let e₁ := if J.1 ≤ J.2 then below B high E J.1 J.2 else pure (B.lo + 1, B.lo)
    let e₂ := if J.1 ≤ J.2 then above B high E J.1 J.2 else pure (B.lo + 1, B.lo)
    let y := addTwo B.z z d₁.val d₂.val (-c)
    (turnGaps B z E J low high c).val = (addTwo B.z y.val e₁.val e₂.val c).val ∧
      (turnGaps B z E J low high c).cost = d₁.cost + d₂.cost + y.cost + e₁.cost + e₂.cost + (addTwo B.z y.val e₁.val e₂.val c).cost := by
  by_cases h : J.1 ≤ J.2
  · simp only [turnGaps, ite_eq_left h, val_bind, cost_bind, true_and]; omega
  · simp only [turnGaps, ite_eq_right h, val_bind, cost_bind, val_pure, cost_pure, true_and]; omega

theorem turnGaps_spec (F : Fr B n κ S) {U : ℕ} (hU : Adds B g₀ U) {v : Vec} {H : ℤ → ℤ} (hv : Vec.Is True g₀ B.lo B.hi v H) (hM : Rising S M) (hM' : Rising S M')
    (hE : Edit S M M' A) (L : Rows S K M G p q I) (L' : Rows S K M' G' p' q' I') (D : Marks E κ S A α β)
    (hJ : Grows S G G' fun x => J.1 ≤ x ∧ x < J.2 + 1) (c : ℤ) : let r := turnGaps B v E J I I' c;
    (∃ H', Vec.Is True g₀ B.lo B.hi r.val H' ∧ ∀ z x x', S.Row z → Sits S M G z x → Sits S M' G' z x' →
      H' z = H z + c * ((G' x' - M' z x') - (G x - M z x))) ∧ r.cost ≤ 4 * (two n (K + κ) + κ) + 4 * U := by
  have T := turns F hM hM' hE L L' D J
  have c1 := (meets_spec F hM hM' hE L D B.x0 (J.1 - 1)).2.2
  have c2 := (meets_spec F hM hM' hE L D (J.2 + 1) B.x1).2.2
  have c3 : (if J.1 ≤ J.2 then below B I' E J.1 J.2 else pure (B.lo + 1, B.lo)).cost ≤ two n (K + κ) := by
    split_ifs with h
    · exact (below_spec F hM' L' D h).2.2
    · exact Nat.zero_le _
  have c4 : (if J.1 ≤ J.2 then above B I' E J.1 J.2 else pure (B.lo + 1, B.lo)).cost ≤ two n (K + κ) := by
    split_ifs with h
    · exact (above_spec F hM' L' D h).2.2
    · exact Nat.zero_le _
  obtain ⟨t1, t2⟩ := turnGaps_eq (B := B) (E := E) (J := J) v I I' c
  simp only
  rw [t1, t2]
  clear t1 t2
  revert T c1 c2 c3 c4
  generalize meets B I E B.x0 (J.1 - 1) = d₁
  generalize meets B I E (J.2 + 1) B.x1 = d₂
  generalize (if J.1 ≤ J.2 then below B I' E J.1 J.2 else pure (B.lo + 1, B.lo)) = e₁
  generalize (if J.1 ≤ J.2 then above B I' E J.1 J.2 else pure (B.lo + 1, B.lo)) = e₂
  intro T c1 c2 c3 c4
  obtain ⟨a1, a2⟩ := addTwo_spec hU hv d₁.val d₂.val (-c)
  obtain ⟨a3, a4⟩ := addTwo_spec hU a1 e₁.val e₂.val c
  refine ⟨⟨_, a3, fun z x x' hz hx hx' => ?_⟩, by omega⟩
  have := gaps_step F.good hE hJ T hz hx hx'
  rw [this]
  split_ifs <;> ring

/-! ### The whole event -/

/-- The old version is the lower one (`up`) or the higher one. -/
def Side (E : Event) (S : Shape) (M : Mat) (G : ℤ → ℤ) (M' : Mat) (G' : ℤ → ℤ) (A : ℤ → ℤ → Prop) (J : ℤ × ℤ) : Prop :=
  (E.up = true ∧ Edit S M M' A ∧ Grows S G G' fun x => J.1 ≤ x ∧ x < J.2 + 1) ∨ (E.up = false ∧ Edit S M' M A ∧ Grows S G' G fun x => J.1 ≤ x ∧ x < J.2 + 1)

/-- What an operation on the four stores costs, and what it does: `VecGood` for these stores. -/
structure Stores (B : Base) (K : ℕ) (b₀ G₀ g₀ u₀ : ℤ → ℤ) : Prop where
  b : ∀ v H, Vec.Is False b₀ B.lo B.hi v H → ∀ l h c, Vec.Is False b₀ B.lo B.hi (v.add B.b l h c).val (fun i => if l ≤ i ∧ i ≤ h then H i + c else H i) ∧
    (v.add B.b l h c).cost ≤ K
  z : Adds B g₀ K
  u : ∀ v H, Vec.Is False u₀ B.lo B.hi v H → ∀ l h c, Vec.Is False u₀ B.lo B.hi (v.set B.u l h c).val (fun i => if l ≤ i ∧ i ≤ h then c else H i) ∧
    (v.set B.u l h c).cost ≤ K

/-- The cost of `finish`. -/
def finishC (n κ K : ℕ) : ℕ := 4 * (two n (rowC n κ K + freshC n κ K + κ) + κ) + 6 * K + (placeC n (freshC n κ K + K + κ) K * 8 + 1)

theorem finish_spec (F : Fr B n κ S) (St : Stores B K b₀ G₀ g₀ u₀) (H : At B S κ K V M b G g u p q m) (hb : Vec.Is False b₀ B.lo B.hi V.b b)
    (hz : Vec.Is True g₀ B.lo B.hi V.z g) (hu : Vec.Is False u₀ B.lo B.hi V.u u) {W : Vec} (hW : Vec.Is False G₀ B.x0 B.x1 W G') (D : Marks E κ S A α β)
    (hM' : Rising S M') (hG' : Top S b' M' G') (see : Sees S κ K M' G' m' (W.get B.G)) (side : Side E S M G M' G' A J)
    (wt : (E.wt = none ∧ b' = b) ∨ ∃ w, E.wt = some w ∧ b' = fun z => if w.1 ≤ z ∧ z ≤ w.2 then b z + sign E.up else b z) :
    let r := finish B V E J (ends B m V) (fresh B m' (W.get B.G) (V.u.get B.u) E J) W
    (Is B S b₀ G₀ g₀ u₀ r.val.1 M' b' G' ∧ r.val.2 = J) ∧ r.cost ≤ finishC n κ K := by
  obtain ⟨p', q', hI'⟩ := exists_ends F.good hM' hG'
  have tame : Tame S M G M' G' J.1 (J.2 + 1) α β := by
    rcases side with ⟨-, hE, hJ⟩ | ⟨-, hE, hJ⟩
    · exact tame_of_edit F.good hE D.ends hJ
    · exact (tame_of_edit F.good hE D.ends hJ).symm
  have new := fresh_spec F H.rising H.top hM' hG' see hI' D tame H.wit H.sit
  have old : Rows S (rowC n κ K) M G p q (ends B m V) := H.rows F
  -- the gaps
  have gaps : ∃ H', Vec.Is True g₀ B.lo B.hi (turnGaps B V.z E J (if E.up then ends B m V else fresh B m' (W.get B.G) (V.u.get B.u) E J)
      (if E.up then fresh B m' (W.get B.G) (V.u.get B.u) E J else ends B m V) (sign E.up)).val H' ∧
      ∀ z x', Sits S M' G' z x' → H' z = G' x' - M' z x' - b z := by
    rcases side with ⟨hs, hE, hJ⟩ | ⟨hs, hE, hJ⟩
    · obtain ⟨H', h1, h2⟩ := (turnGaps_spec F St.z hz H.rising hM' hE (old.mono (Nat.le_add_right _ (freshC n κ K))) (new.mono (Nat.le_add_left _ (rowC n κ K))) D hJ (sign E.up)).1
      simp only [hs, ↓reduceIte] at h1 h2 ⊢
      refine ⟨H', h1, fun z x' hx' => ?_⟩
      have hx := H.sit z hx'.1.1
      rw [h2 z _ x' hx'.1.1 hx hx', H.gap z _ hx]; simp only [sign, ↓reduceIte]; ring
    · obtain ⟨H', h1, h2⟩ := (turnGaps_spec F St.z hz hM' H.rising hE (new.mono (Nat.le_add_left _ (rowC n κ K))) (old.mono (Nat.le_add_right _ (freshC n κ K))) D hJ (sign E.up)).1
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      refine ⟨H', h1, fun z x' hx' => ?_⟩
      have hx := H.sit z hx'.1.1
      rw [h2 z x' _ hx'.1.1 hx' hx, H.gap z _ hx]; simp only [sign, Bool.false_eq_true, ↓reduceIte]; ring
  have gapsC : (turnGaps B V.z E J (if E.up then ends B m V else fresh B m' (W.get B.G) (V.u.get B.u) E J)
      (if E.up then fresh B m' (W.get B.G) (V.u.get B.u) E J else ends B m V) (sign E.up)).cost ≤ 4 * (two n (rowC n κ K + freshC n κ K + κ) + κ) + 4 * K := by
    rcases side with ⟨hs, hE, hJ⟩ | ⟨hs, hE, hJ⟩
    · have := (turnGaps_spec F St.z hz H.rising hM' hE (old.mono (Nat.le_add_right _ (freshC n κ K))) (new.mono (Nat.le_add_left _ (rowC n κ K))) D hJ (sign E.up)).2
      simp only [hs, ↓reduceIte] at this ⊢; exact this
    · have := (turnGaps_spec F St.z hz hM' H.rising hE (new.mono (Nat.le_add_left _ (rowC n κ K))) (old.mono (Nat.le_add_right _ (freshC n κ K))) D hJ (sign E.up)).2
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at this ⊢; exact this
  -- the witness
  obtain ⟨up', uq'⟩ := ends_up F.good hM' hI'
  have down : ∀ k ∈ [0, 1, 2, 3, 4, 5, 6, 7], (Down S fun z => (candidate E J k z).val) ∧ ∀ z, S.Row z → (candidate E J k z).cost ≤ freshC n κ K + K + κ := by
    have hα := D.ends.low
    have hβ := D.ends.high
    intro k he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 4 exact ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => Nat.zero_le _⟩
    all_goals
      refine ⟨fun s t hs ht h => ?_, fun z hz => ?_⟩
      · have := hα s t hs ht h; have := hβ s t hs ht h
        simp only [candidate, val_bind, val_pure, (D.rows s hs).1, (D.rows t ht).1, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]; omega
      · have := (D.rows z hz).2
        simp only [candidate, cost_bind, cost_pure, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]; omega
  obtain ⟨U', u1, u2, u3⟩ := place_spec (f := fun z => clamp (u z) (p' z) (q' z)) F
    (fun z hz => ⟨(moved_spec new H.wit hz).1, (moved_spec new H.wit hz).2.trans (Nat.le_add_right _ κ)⟩) (witness_up H.up up' uq') St.u [0, 1, 2, 3, 4, 5, 6, 7] V.u u down hu
  have wit : ∀ z, S.Row z → U' z = clamp (u z) (p' z) (q' z) := fun z hz => by
    rcases u2 z hz with h | ⟨h, h'⟩
    · exact h
    · rw [h]
      by_contra move
      obtain ⟨e, he, h1⟩ := witness_eight F.good H.rising H.top tame hI' (H.sit z hz) fun h => move h.symm
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, candidate, val_bind, val_pure, (D.rows z hz).1, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte] at h'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h'
      rcases he with rfl | rfl | rfl | rfl <;> rcases h1 with h1 | h1 <;> first | contradiction | omega
  have wsit : ∀ z, S.Row z → Sits S M' G' z (U' z) := fun z hz => by rw [wit z hz]; exact witness_sits F.good hI' hz _
  have wup : Up S U' := fun s t hs ht h => by rw [wit s hs, wit t ht]; exact witness_up H.up up' uq' s t hs ht h
  have eightC : [0, 1, 2, 3, 4, 5, 6, 7].length = 8 := rfl
  rw [eightC] at u3
  obtain ⟨Z, z1, z2⟩ := gaps
  unfold finishC
  rcases wt with ⟨hw, rfl⟩ | ⟨w, hw, rfl⟩
  · simp only [finish, hw, val_bind, val_pure, cost_bind, cost_pure]
    exact ⟨⟨⟨hM', hG', hb, hW, ⟨U', u1, wsit, wup⟩, Z, z1, z2⟩, trivial⟩, by omega⟩
  · obtain ⟨b1, b2⟩ := St.b _ _ hb w.1 w.2 (sign E.up)
    obtain ⟨b3, b4⟩ := St.z _ _ z1 w.1 w.2 (-sign E.up)
    simp only [finish, hw, val_bind, val_pure, cost_bind, cost_pure]
    refine ⟨⟨⟨hM', hG', b1, hW, ⟨U', u1, wsit, wup⟩, _, b3, fun z x hx => ?_⟩, trivial⟩, by omega⟩
    have := z2 z x hx
    split_ifs <;> omega

end RangeLIS.BelowHalf.Dual
