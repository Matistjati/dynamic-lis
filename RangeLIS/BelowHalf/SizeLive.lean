module

public import RangeLIS.BelowHalf.LiveDefs
public import RangeLIS.BelowHalf.SizeVec

/-!
# The size of the numbers in a private copy: weights, maxima, gaps, witnesses

`Dual.edit` (`LiveDefs.lean`) keeps four lazy stores for one name. **`edit_size`**: one event raises the bounds of all four by at most 5, **for any readers, any matrix, any mask and any event**.
So nothing here needs the certificate or an invariant of part 5: gaps may be wrong, even negative, on a bad tape, but after `k` events every number is at most `C₀ + 10 k` (`Reach.stored`), with a
bound `C₀` for the initial functions and the coordinates. The reason: weights, maxima and gaps are only changed by adding 1 or -1 on an interval, at most five times in an event, and a
witness is the old one moved to the end of an interval that two searches have found.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Dual

open Steps Store
open DynLIS.CubeBlock.K3 (first last)

/-! ### Searches return places next to their interval -/

theorem first_near (p : ℤ → Steps Bool) (lo hi : ℤ) : min lo (hi + 1) ≤ (first lo hi p).val ∧ (first lo hi p).val ≤ hi + 1 := by
  by_cases h : lo ≤ hi + 1
  · have := DynLIS.CubeBlock.K3.first_range p h; omega
  · rw [DynLIS.CubeBlock.K3.first_empty p (by omega)]; omega

theorem last_near (p : ℤ → Steps Bool) (lo hi : ℤ) : min lo (hi + 1) - 1 ≤ (last lo hi p).val ∧ (last lo hi p).val ≤ hi := by
  have := first_near (fun i => do let b ← p i; return !b) lo hi
  simp only [last, val_bind, val_pure]; omega

variable {B : Base} {C₀ O V : ℤ} {R : Roots} {E : Event} {M M' : ℤ → ℤ → Steps ℤ}

/-! ### What is bounded -/

/-- The initial functions and the last argument are at most `C₀`, and no row begins before `-C₀`. -/
structure Base.Small (B : Base) (C₀ : ℤ) : Prop where
  b : B.b.Small C₀
  G : B.G.Small C₀
  u : B.u.Small C₀
  z : B.z.Small C₀
  pos : 0 ≤ C₀
  x1 : |B.x1| ≤ C₀
  adm : ∀ z, -C₀ ≤ (B.adm z).val

/-- All four stores: sums of tags at most `O`, values at most `V`. -/
structure Roots.Fits (O V : ℤ) (R : Roots) : Prop where
  b : R.b.Fits O V
  G : R.G.Fits O V
  u : R.u.Fits O V
  z : R.z.Fits O V

theorem Roots.Fits.mono {O' V' : ℤ} (h : R.Fits O V) (h1 : O ≤ O') (h2 : V ≤ V') : R.Fits O' V' := ⟨h.b.mono h1 h2, h.G.mono h1 h2, h.u.mono h1 h2, h.z.mono h1 h2⟩

theorem start_size (B : Base) (hO : 0 ≤ O) : (start B).val.Fits O V := ⟨Vec.start_size _ _ hO, Vec.start_size _ _ hO, Vec.start_size _ _ hO, Vec.start_size _ _ hO⟩

/-! ### The witness -/

theorem pick_size (f : ℤ → Steps ℤ) (a e : ℤ) (ha : -V ≤ a) (he : |e| ≤ V) : ∀ (cs : List ℤ) (w v : ℤ), |w| ≤ V → |(pick f a e w v cs).val| ≤ V
  | [], w, v, h => h
  | c :: cs, w, v, h => by
    simp only [pick, val_bind, val_ite]
    split_ifs with h1 h2
    · exact pick_size f a e ha he cs _ _ (by rw [abs_le] at *; omega)
    · exact pick_size f a e ha he cs _ _ h
    · exact pick_size f a e ha he cs _ _ h

/-- Both ends of an interval of minimizers. -/
theorem span_size (hB : B.Small C₀) (hV : C₀ ≤ V) (g : ℤ → Steps ℤ) (z : ℤ) {w : ℤ} (hw : |w| ≤ V) :
    |(span B M g z w).val.1| ≤ V + 1 ∧ |(span B M g z w).val.2 - 1| ≤ V + 1 := by
  have h1 := hB.adm z; have h2 := hB.x1
  have key : ∀ p : ℤ → Steps Bool, |(around (B.adm z).val B.x1 w p).val.1| ≤ V + 1 ∧ |(around (B.adm z).val B.x1 w p).val.2 + 1 - 1| ≤ V + 1 := fun p => by
    have a := first_near p (B.adm z).val w
    have b := last_near p w B.x1
    simp only [around, val_bind, val_pure]
    constructor <;> (rw [abs_le] at *; constructor <;> omega)
  simp only [span, val_bind, val_pure]
  exact key _

theorem fresh_size (hB : B.Small C₀) (hV : C₀ ≤ V) (g u : ℤ → Steps ℤ) (J : ℤ × ℤ) (z : ℤ) (hu : |(u z).val| ≤ V) :
    |(fresh B M g u E J z).val.1| ≤ V + 1 ∧ |(fresh B M g u E J z).val.2 - 1| ≤ V + 1 := by
  simp only [fresh, val_bind]
  exact span_size hB hV g z (pick_size _ _ _ (by have := hB.adm z; omega) (hB.x1.trans hV) _ _ _ hu)

theorem place_size {w : ℤ → Steps ℤ} {e : ℕ → ℤ → Steps ℤ} (hC : B.u.Small C₀) (hV : C₀ + O ≤ V) (hw : ∀ z, |(w z).val| ≤ V) : ∀ (ks : List ℕ) (u : Vec), u.Fits O V →
    (place B w e u ks).val.Fits O V
  | [], _, h => h
  | k :: ks, u, h => by
    simp only [place, val_bind, val_ite]
    split_ifs
    · exact place_size hC hV hw ks _ (Vec.set_size hC hV h _ _ (hw _))
    · exact place_size hC hV hw ks _ h

/-! ### One event -/

theorem addTwo_size {C : Cold} {v : Vec} (hC : C.Small C₀) (hV : C₀ + O ≤ V) (h : v.Fits O V) (r s : ℤ × ℤ) {c : ℤ} (hc : |c| ≤ 1) : (addTwo C v r s c).val.Fits (O + 2) (V + 2) := by
  simp only [addTwo, val_ite, val_bind]
  split_ifs
  · exact (Vec.add_one hC hV h _ _ hc).mono (by omega) (by omega)
  · exact (Vec.add_one hC (by omega) (Vec.add_one hC hV h _ _ hc) _ _ hc).mono (by omega) (by omega)

/-- **One event**, whatever it is and whatever the readers return. -/
theorem edit_size (hB : B.Small C₀) (hV : C₀ + O ≤ V) (h : R.Fits O V) : (edit B M M' R E).val.1.Fits (O + 5) (V + 5) := by
  have O0 := h.b.pos
  have hc : |(if E.up then 1 else -1 : ℤ)| ≤ 1 := by split_ifs <;> simp
  have hc' : |(-(if E.up then 1 else -1) : ℤ)| ≤ 1 := by rwa [abs_neg]
  simp only [edit, val_bind]
  generalize (if E.up then 1 else -1 : ℤ) = c at hc hc' ⊢
  generalize (changed B M R E).val = J
  have hG := Vec.add_one hB.G hV h.G J.1 J.2 hc
  generalize (R.G.add B.G J.1 J.2 c).val = G at hG ⊢
  have hu : ∀ e es, (place B (moved (fresh B M' (G.get B.G) (R.u.get B.u) E J) (R.u.get B.u)) e R.u es).val.Fits O (V + 1) := fun e es => by
    refine place_size hB.u (by omega) (fun z => ?_) es R.u (h.u.mono le_rfl (by omega))
    have hw := Vec.get_size hB.u hV h.u z
    have f := fresh_size (M := M') (E := E) hB (by omega : C₀ ≤ V) (G.get B.G) (R.u.get B.u) J z hw
    simp only [moved, val_bind, val_pure]
    rw [abs_le] at *; omega
  have hz : ∀ r s r' s', (addTwo B.z (addTwo B.z R.z r s (-c)).val r' s' c).val.Fits (O + 2 + 2) (V + 2 + 2) := fun r s r' s' =>
    addTwo_size hB.z (by omega) (addTwo_size hB.z hV h.z r s hc') r' s' hc
  have u0 : ∀ {v : Vec}, v.Fits O V → v.Fits (O + 5) (V + 5) := fun h => h.mono (by omega) (by omega)
  have u1 : ∀ {v : Vec}, v.Fits (O + 1) (V + 1) → v.Fits (O + 5) (V + 5) := fun h => h.mono (by omega) (by omega)
  have u2 : ∀ {v : Vec}, v.Fits O (V + 1) → v.Fits (O + 5) (V + 5) := fun h => h.mono (by omega) (by omega)
  have u4 : ∀ {v : Vec}, v.Fits (O + 2 + 2) (V + 2 + 2) → v.Fits (O + 5) (V + 5) := fun h => h.mono (by omega) (by omega)
  have u5 : ∀ {v : Vec}, v.Fits (O + 2 + 2 + 1) (V + 2 + 2 + 1) → v.Fits (O + 5) (V + 5) := fun h => h.mono (by omega) (by omega)
  cases E.wt with
  | none =>
    simp only [val_ite, val_bind, val_pure]
    split_ifs <;> exact ⟨u0 h.b, u1 hG, u2 (hu _ _), u4 (hz _ _ _ _)⟩
  | some w =>
    simp only [val_ite, val_bind, val_pure]
    split_ifs <;> exact ⟨u1 (Vec.add_one hB.b hV h.b _ _ hc), u1 hG, u2 (hu _ _), u5 (Vec.add_one hB.z (by omega) (hz _ _ _ _) _ _ hc')⟩

end RangeLIS.BelowHalf.Dual
