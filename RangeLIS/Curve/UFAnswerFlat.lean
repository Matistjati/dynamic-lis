import RangeLIS.Curve.UFAnswerLayer

/-!
# What a term that is not a high cell answers at a date `t`

**Paper:** `lem:regions`.

* `own_flat`: an own version with the reference `v` ("the latest date with stored entries", or the birth).
* `lent_flat`: a version of the opening at `u` (O3).
The price of the raw screen (O4) is `K (P_C + c)` for `c` events since the reference.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.Curve.Ind (Fam TermKit Meaning FlatTerm Shows)
open DynLIS.CubeOuter (Price)

variable {B K D now κ κ' w m v t u : ℕ} {W : Ind.Truth} {I : Ind.Place} {M : Meaning} {T : TermKit} {g : Gen} {C : Term} {Name : ℤ → Prop} {f : Mat} {rf : Entry}

/-- The change of the raw scores of a term between two dates of its life. -/
theorem flat_moves (hW : W.Ok B) (hI : I.Ok W) (hS : Shows W I M.G now) (hG : M.G.Good K) (hb : I.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ I.e) (H : FlatTerm K W I M T D g C) (h0 : I.D₀ ≤ I.date W g.birth) (hD : I.until_ W M.G g D ≤ now)
    (h1 : I.date W g.birth ≤ v) (h2 : v ≤ t) (h3 : t ≤ I.until_ W M.G g D) (hκ : K ≤ κ') (hw : K * evs (I.seen W C.dom) v t ≤ w ∧ K * (M.PC C + evs (I.seen W C.dom) v t) ≤ w) (hv : evs (I.seen W C.dom) v t ≤ w) (hm : evs (I.seen W C.dom) v t ≤ m) :
    (T.across C v t).Good (One.half C.dom) (fun x j => I.score W t x j - refOf W I C.dom v t x j) κ' w w ∧ ∃ c ≤ w, c ≤ m ∧ Path (One.half C.dom) c (refOf W I C.dom v t) (I.score W t) :=
  ⟨half_screen (H.across v t ⟨h1, h2.trans h3⟩ h2 ⟨h1.trans h2, h3⟩) hκ hw.1 hw.2, _, hv, hm, flat_path hW hI hS hG hb (h0.trans h1) h2 (h3.trans hD)⟩

/-- **A right own version of a term** with the reference `x.v`. -/
theorem own_flat {P : Price} (hP : FlatSideGood P) (hW : W.Ok B) (hI : I.Ok W) (hS : Shows W I M.G now) (hG : M.G.Good K) (hb : I.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ I.e) (H : FlatTerm K W I M T D g C) (h0 : I.D₀ ≤ I.date W g.birth) (hD : I.until_ W M.G g D ≤ now)
    {x : FlatVer} {n₀ n₁ ext : ℤ} {d : ℕ} (hx : x.Is ⟨n₀, n₁, C.dom.r₁, C.dom.r₂, C.dom.c₁, C.dom.c₂, d⟩ ext (rooted C.dom.r₁ f) (I.score W x.v) W.n κ) (hN : ∀ i, Name i → n₀ ≤ i ∧ i ≤ n₁) (hrf : rf.Reads (full n₀ n₁ C.dom.r₁ C.dom.r₂) f κ)
    (h1 : I.date W g.birth ≤ x.v) (h2 : x.v ≤ t) (h3 : t ≤ I.until_ W M.G g D) (hκ : K ≤ κ' ∧ P.unit W.n κ ≤ κ')
    (hw : ∀ c, c = evs (I.seen W C.dom) x.v t → ((K * c ≤ w ∧ K * (M.PC C + c) ≤ w) ∧ c ≤ w) ∧ c ≤ m) :
    (ownSide x.pick x.X rf x.a x.J (T.across C x.v t)).Good (One.half C.dom) Name f (refOf W I C.dom x.v t) (I.score W t) κ' w m := by
  obtain ⟨a1, a2⟩ := flat_moves hW hI hS hG hb H h0 hD h1 h2 h3 hκ.1 (hw _ rfl).1.1 (hw _ rfl).1.2 (hw _ rfl).2
  exact hP W.n κ κ' w m x _ ext f (I.score W x.v) (refOf W I C.dom x.v t) (I.score W t) rf _ Name hx hrf (fun p j k => ref_on k) hN hκ.2 a1 a2

/-- **A term in the version of the opening** at the date `u`. -/
theorem lent_flat {P : Price} (hP : LentSideGood P) (hW : W.Ok B) (hI : I.Ok W) (hS : Shows W I M.G now) (hG : M.G.Good K) (hb : I.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ I.e) (H : FlatTerm K W I M T D g C) (h0 : I.D₀ ≤ I.date W g.birth) (hD : I.until_ W M.G g D ≤ now)
    {Q : Low.Plain} {V : ℤ → Steps (Vec × Sw)} {A : Mat} {Λ : ℤ} (hA : ∀ x j, (One.half C.dom).Feas x j → A x j = I.score W u x j) (hQ : Q.Fits A W.n κ Λ) (ax : Q.x₀ = C.dom.r₁ ∧ Q.x₁ = C.dom.r₂ ∧ Q.z₀ = C.dom.c₁ ∧ Q.z₁ = C.dom.c₂)
    (hV : ∀ i, Name i → Low.OneIs Q.a Q.slab A (V i).val (rooted C.dom.r₁ f i) ∧ (V i).cost ≤ κ) (hf : ∀ i x, Name i → C.dom.r₁ ≤ x → x ≤ C.dom.r₂ → (rf i x).val = f i x ∧ (rf i x).cost ≤ κ)
    (h1 : I.date W g.birth ≤ u) (h2 : u ≤ t) (h3 : t ≤ I.until_ W M.G g D) (hκ : K ≤ κ' ∧ P.unit W.n κ ≤ κ')
    (hw : ∀ c, c = evs (I.seen W C.dom) u t → ((K * c ≤ w ∧ K * (M.PC C + c) ≤ w) ∧ c ≤ w) ∧ c ≤ m) :
    (lentSide Q.slab V rf Q.a (T.across C u t)).Good (One.half C.dom) Name f (refOf W I C.dom u t) (I.score W t) κ' w m := by
  obtain ⟨a1, a2⟩ := flat_moves hW hI hS hG hb H h0 hD h1 h2 h3 hκ.1 (hw _ rfl).1.1 (hw _ rfl).1.2 (hw _ rfl).2
  obtain ⟨b1, b2, b3, b4⟩ := ax
  have e : Q.slab.x₀ = C.dom.r₁ := b1
  have eR : Q.slab.right = full C.dom.r₁ C.dom.r₂ C.dom.c₁ C.dom.c₂ := by rw [← b1, ← b2, ← b3, ← b4]; rfl
  exact hP W.n κ κ' w m Q.slab V f A (refOf W I C.dom u t) (I.score W t) rf Q.a _ (One.half C.dom) Name hQ.slab hQ.drops (by rw [e]; exact hV) (fun i x hi x1 x2 => hf i x hi (e ▸ x1) (x2.trans b2.le))
    (fun x q k => ⟨by rw [eR]; exact feas_full.2 (half_feas.1 k).1, by rw [hA x q k, ref_on k]⟩) hκ.2 a1 a2

end RangeLIS.Curve.Quest
