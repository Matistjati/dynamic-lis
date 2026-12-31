import RangeLIS.Curve.USStory
import RangeLIS.Curve.USOwn
import RangeLIS.Curve.USPath
import RangeLIS.Curve.OAcross

/-!
# What one layer of a high cell answers at a date `t`

**Paper:** `lem:regions`.

P1: "For each term in use at that date have a restricted solver for `f_i^u + M_v` where `v` is its own direct matrix reference."

* `own_layer`: an own version with the reference `v` (a leg adoption, or the birth).
* `patch`: a matrix that is `M` on the shape and `N` elsewhere; so the legs of two states are one matrix.
* `lent_layer`: a version of the opening (O3), told by the state at the opening.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.Curve.Ind (Fam TermKit Meaning HighTerm)
open DynLIS.CubeOuter (Price)

variable {B K D κ κ' w m : ℕ} {N : Ind.Num} {W : Ind.Truth} {I : Ind.Place} {M : Meaning} {Y Y' : Ind.Depth} {T T' : TermKit} {g : Gen} {C : Term} {l l' : StandLayer} {Name : ℤ → Prop}

/-- The change of both legs of a layer between two dates of the life: screens, and paths of masks. -/
theorem leg_moves {P₁ : Price} (h₁ : AcrossGood P₁) (H : HighTerm N K W I M Y T D g C) (hl : l ∈ T.stand C) {v t : ℕ} (h1 : I.date W g.birth ≤ v) (h2 : v ≤ t) (h3 : t ≤ I.until_ W M.G g D)
    (hκ : P₁.unit W.n K + 1 ≤ κ') (hw : (K + 2) * evs (I.seen W C.dom) v t ≤ w ∧ P₁.unit W.n K * (M.PC C + 1 + evs (I.seen W C.dom) v t) ≤ w) (hm : evs (I.seen W C.dom) v t ≤ m) :
    ((legScreen l l.A v t).Good (full C.dom.r₁ C.dom.r₂ l.p₀ l.p₁) (fun x p => Y.A C l t x p - Y.A C l v x p) κ' w w ∧ (legScreen l l.C v t).Good (full l.p₀ l.p₁ C.dom.c₁ C.dom.c₂) (fun p j => Y.C C l t p j - Y.C C l v p j) κ' w w) ∧
      (∃ c ≤ w, c ≤ m ∧ Path (full C.dom.r₁ C.dom.r₂ l.p₀ l.p₁) c (Y.A C l v) (Y.A C l t)) ∧ ∃ c ≤ w, c ≤ m ∧ Path (full l.p₀ l.p₁ C.dom.c₁ C.dom.c₂) c (Y.C C l v) (Y.C C l t) := by
  obtain ⟨H₀, st⟩ := H.stand
  have a := st.first_screen h₁ hl ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩
  have b := st.last_screen h₁ hl ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩
  dsimp only at a b
  rw [min_eq_left h2, max_eq_right h2] at a b
  obtain ⟨e0, l1, l2⟩ := st.legs l hl
  have ev : evs (I.seen W C.dom) v t ≤ w := (Nat.le_mul_of_pos_left _ (by omega)).trans hw.1
  exact ⟨⟨a.up hκ hw.1 hw.2, b.up hκ hw.1 hw.2⟩, ⟨_, ev, hm, l1.path v t (e0 ▸ h1) h2 h3⟩, ⟨_, ev, hm, l2.path v t (e0 ▸ h1) h2 h3⟩⟩

/-- **A right own version of a layer** with the reference `x.v`, at the date `t`. -/
theorem own_layer {P P₁ : Price} (hP : OwnLayerTGood P) (h₁ : AcrossGood P₁) (H : HighTerm N K W I M Y T D g C) (hl : l ∈ T.stand C) {x : LayVer} {O : Origin} {f : Mat} {rf : Entry} {n₀ n₁ : ℤ} {d t num : ℕ}
    (hK : x.K.Good O W.n κ) (hx : x.Is O (rooted C.dom.r₁ f) (Y.A C l x.v) (Y.C C l x.v)) (ax : x.K.X = ⟨n₀, n₁, C.dom.r₁, C.dom.r₂, l.p₀, l.p₁, d⟩ ∧ x.K.z₀ = C.dom.c₁ ∧ x.K.z₁ = C.dom.c₂)
    (hv : ∃ i, x.v = Y.at_ C l i) (h2 : x.v ≤ t) (h3 : t ≤ I.until_ W M.G g D) (hN : ∀ i, Name i → n₀ ≤ i ∧ i ≤ n₁) (hrf : rf.Reads (full n₀ n₁ C.dom.r₁ C.dom.r₂) f κ) (hKκ : K ≤ κ)
    (hκ : P₁.unit W.n K + 1 ≤ κ' ∧ P.unit W.n κ ≤ κ') (hw : ∀ c, c = evs (I.seen W C.dom) x.v t → ((K + 2) * c ≤ w ∧ P₁.unit W.n K * (M.PC C + 1 + c) ≤ w) ∧ c ≤ m) :
    (ownLayerT num x rf (l.rA x.v) (l.rC x.v) (legScreen l l.A x.v t) (legScreen l l.C x.v t)).Good C.dom Name f ⟨Y.A C l t, Y.C C l t, Y.A C l x.v, Y.C C l x.v⟩ κ' w m := by
  obtain ⟨H₀, st⟩ := H.stand
  obtain ⟨i, hi⟩ := hv
  obtain ⟨e0, l1, -⟩ := st.legs l hl
  have h1 : I.date W g.birth ≤ x.v := by rw [hi, ← e0]; exact l1.dates.monotone (Nat.zero_le i)
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := leg_moves h₁ H hl h1 h2 h3 hκ.1 (hw _ rfl).1 (hw _ rfl).2
  obtain ⟨r1, r2⟩ := st.reads l hl i (by rw [← hi]; exact h2.trans h3)
  rw [← hi] at r1 r2
  obtain ⟨b1, b2, b3⟩ := ax
  have eL : x.K.X.left = full n₀ n₁ C.dom.r₁ C.dom.r₂ := by rw [b1]; rfl
  have eR : x.K.X.right = full C.dom.r₁ C.dom.r₂ l.p₀ l.p₁ := by rw [b1]; rfl
  have eS : x.K.right = full l.p₀ l.p₁ C.dom.c₁ C.dom.c₂ := by unfold Birth.right; rw [b1, b2, b3]
  have up : ∀ {r : Entry} {S : Shape} {A : Mat}, r.Reads S A K → r.Reads S A κ := fun h y p k => ⟨(h y p k).1, (h y p k).2.trans hKκ⟩
  refine hP W.n κ κ' w m num x O f _ _ _ _ rf _ _ _ _ C.dom Name hK (by rw [b1]; exact hx) (by rw [eL]; exact hrf) (by rw [eR]; exact up r1) (by rw [eS]; exact up r2) (by rw [b1, b2, b3]) (by rw [b1]; exact hN) hκ.2 ?_ ?_ ?_ ?_
  · rw [eR]; exact a1
  · rw [eS]; exact a2
  · rw [eR]; exact a3
  · rw [eS]; exact a4

/-! ### Two states -/

open Classical in
/-- `M` on the shape, `N` elsewhere. -/
noncomputable def patch (S : Shape) (M N : Mat) : Mat := fun x j => if S.Feas x j then M x j else N x j

theorem patch_on {S : Shape} {M N : Mat} {x j : ℤ} (h : S.Feas x j) : patch S M N x j = M x j := if_pos h

theorem patch_same {S : Shape} {M N : Mat} (h : ∀ x j, S.Feas x j → M x j = N x j) : patch S M N = N := by
  funext x j; unfold patch; split_ifs with c
  · exact h x j c
  · rfl

/-- A path does not read outside the shape. -/
theorem path_patch {r₀ r₁ c₀ c₁ : ℤ} {k : ℕ} {M M' : Mat} (h : Path (full r₀ r₁ c₀ c₁) k M M') (N : Mat) : Path (full r₀ r₁ c₀ c₁) k (patch (full r₀ r₁ c₀ c₁) M N) (patch (full r₀ r₁ c₀ c₁) M' N) := by
  have r : ∀ {A : Mat}, Rising (full r₀ r₁ c₀ c₁) A → Rising (full r₀ r₁ c₀ c₁) (patch (full r₀ r₁ c₀ c₁) A N) := fun h => rising_congr h fun x j f => patch_on f
  induction h with
  | refl h => exact .refl (r h)
  | step _ s h ih => exact .step ih (Low.OneStep.congr s (fun _ _ f => patch_on f) fun _ _ f => patch_on f) (r h)

/-- **A layer in the version of the opening** at the date `u`, told by the state `T'` of that time, at the date `t` of the state `T`. -/
theorem lent_layer {P P₁ : Price} (hP : LentLayerGood P) (h₁ : AcrossGood P₁) (H : HighTerm N K W I M Y T D g C) (hl : l ∈ T.stand C) {u t num : ℕ} {Q : Low.Layered} {V : ℤ → Steps Low.Ver} {f : Mat} {h : ℤ → ℤ} {rf : Entry} {Λ : ℤ}
    (hQ : Q.Fits (Y'.A C l' u) (Y'.C C l' u) h W.n κ Λ) (ax : (Q.x₀ = C.dom.r₁ ∧ Q.x₁ = C.dom.r₂ ∧ Q.z₀ = C.dom.c₁ ∧ Q.z₁ = C.dom.c₂) ∧ Q.p₀ = l.p₀ ∧ Q.p₁ = l.p₁)
    (same : (∀ x p, (full C.dom.r₁ C.dom.r₂ l.p₀ l.p₁).Feas x p → Y.A C l u x p = Y'.A C l' u x p) ∧ ∀ p j, (full l.p₀ l.p₁ C.dom.c₁ C.dom.c₂).Feas p j → Y.C C l u p j = Y'.C C l' u p j)
    (hV : ∀ i, Name i → Q.Is (Y'.A C l' u) (Y'.C C l' u) (V i).val (rooted C.dom.r₁ f i) ∧ (V i).cost ≤ κ) (hf : ∀ i x, Name i → C.dom.r₁ ≤ x → x ≤ C.dom.r₂ → (rf i x).val = f i x ∧ (rf i x).cost ≤ κ)
    (h1 : I.date W g.birth ≤ u) (h2 : u ≤ t) (h3 : t ≤ I.until_ W M.G g D) (hκ : P₁.unit W.n K + 1 ≤ κ' ∧ P.unit W.n κ ≤ κ')
    (hw : ∀ c, c = evs (I.seen W C.dom) u t → ((K + 2) * c ≤ w ∧ P₁.unit W.n K * (M.PC C + 1 + c) ≤ w) ∧ c ≤ m) :
    (lentLayer num Q V rf (legScreen l l.A u t) (legScreen l l.C u t)).Good C.dom Name f
      ⟨patch (full C.dom.r₁ C.dom.r₂ l.p₀ l.p₁) (Y.A C l t) (Y'.A C l' u), patch (full l.p₀ l.p₁ C.dom.c₁ C.dom.c₂) (Y.C C l t) (Y'.C C l' u), Y'.A C l' u, Y'.C C l' u⟩ κ' w m := by
  obtain ⟨⟨a1, a2⟩, ⟨c, c1, c2, a3⟩, c', c1', c2', a4⟩ := leg_moves h₁ H hl h1 h2 h3 hκ.1 (hw _ rfl).1 (hw _ rfl).2
  obtain ⟨⟨b1, b2, b3, b4⟩, b5, b6⟩ := ax
  have eR : Q.slab.right = full C.dom.r₁ C.dom.r₂ l.p₀ l.p₁ := by rw [← b1, ← b2, ← b5, ← b6]; rfl
  have eS : Q.right = full l.p₀ l.p₁ C.dom.c₁ C.dom.c₂ := by unfold Low.Layered.right; rw [b3, b4, b5, b6]
  have p3 := path_patch a3 (Y'.A C l' u)
  have p4 := path_patch a4 (Y'.C C l' u)
  rw [patch_same same.1] at p3
  rw [patch_same same.2] at p4
  refine hP W.n κ κ' w m num Q V f _ _ _ _ h Λ rf _ _ C.dom Name hQ (by rw [b1]; exact hV) (by rw [b1, b2]; exact hf) (by rw [b1, b2, b3, b4]) hκ.2 ?_ ?_ ?_ ?_
  · rw [eR]; exact a1.congr fun x p k => by rw [patch_on k, same.1 x p k]
  · rw [eS]; exact a2.congr fun p j k => by rw [patch_on k, same.2 p j k]
  · rw [eR]; exact ⟨c, c1, c2, p3⟩
  · rw [eS]; exact ⟨c', c1', c2', p4⟩

end RangeLIS.Curve.Quest
