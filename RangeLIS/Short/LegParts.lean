import RangeLIS.Short.LegHere
import RangeLIS.Short.BottomFacts
import RangeLIS.Short.LeafSide

/-!
# Short proof, leg calculations, 12: the parts of a leg calculation, for thm:calc and lem:advance

* `sorts_of`: `cutT` sorts the sources as def:calculation wants.
* **`leg_parts`**: the views and the starting legs of the groups are right parts (`Parts.Good`) between the last save and the present date.
* `leg_last`: the last profiles are the legs of the calculation, on its shape; `leg_path`: they change by one patch for each event.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Curve (Path full legSecond)
open RangeLIS.Curve.Ind (Truth Place)

theorem Side.Good.more {s : Side} {S : Shape} {A B : Mat} {k k' ω κ φ ρ : ℕ} {fin : Prop} (h : s.Good S A B k ω κ φ ρ fin) (hk : k ≤ k') : s.Good S A B k' ω κ φ ρ fin := ⟨h.old, h.path.more hk, h.diff, h.new, h.flat⟩

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {ω K h k b : ℕ} {C : CalcData} {Zs : List (List PaperText.Below.Pt)}

/-- The calculation. -/
noncomputable abbrev legQ (W : Truth) (r : Life) (C : CalcData) : Calc := legCalc W r.G.I C (source' r.G.src r.G.i₀)

theorem sources_of (R : r.Right W) (ne : r.G.src ≠ []) : Sources r.G.I r.G.src := ⟨ne, R.srcs⟩

theorem sorts_of (R : r.Right W) (ne : r.G.src ≠ []) (H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ (r.G.i₀ + r.G.src.length - 1) true C Zs) : C.Sorts (source' r.G.src r.G.i₀) r.G.i₀ := by
  obtain ⟨S0, S⟩ := H.sorts rfl
  have pos : 0 < r.G.src.length := List.length_pos_iff.2 ne
  refine ⟨by rw [S0, H.last], ?_, fun f hf => ?_, fun f h1 h2 i i1 i2 => ?_⟩
  · obtain ⟨⟨a1, -⟩, a3⟩ := S C.t H.cuts.1.1 le_rfl
    refine le_antisymm ?_ a1
    have := (a3 0 pos).2 (by
      rw [H.cuts.2.1.2, List.getD_eq_getElem _ _ pos]; exact (R.srcs.1 _ (List.getElem_mem pos)).1.2)
    simpa using this
  · rw [H.last]
    rcases Nat.eq_zero_or_pos f with rfl | f1
    · omega
    · have := (S f f1 hf).1; omega
  · rw [H.last] at i2
    have := (S f h1 h2).2 (i - r.G.i₀).toNat (by omega)
    rw [show r.G.i₀ + ((i - r.G.i₀).toNat : ℤ) = i by omega] at this
    exact this

theorem leg_kind (R : r.Right W) (ne : r.G.src ≠ []) (H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ (r.G.i₀ + r.G.src.length - 1) true C Zs) : OfKind (legQ W r C) W false r.G.src r.G.i₀ :=
  ⟨sources_of R ne, rfl, H.last, sorts_of R ne H⟩

theorem leg_shape (R : r.Right W) (ne : r.G.src ≠ []) (H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ (r.G.i₀ + r.G.src.length - 1) true C Zs) : C.shape r.G.I C.t = legShape r.G.I r.G.src r.G.i₀ := by
  unfold CalcData.shape legShape; rw [(sorts_of R ne H).2.1, H.last]

theorem leg_last (H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ (r.G.i₀ + r.G.src.length - 1) true C Zs) (D : ℕ) : (legQ W r C).F D C.t = legsAt W r.G.I r.G.src r.G.i₀ D := by
  show legSecond (ptsOf W r.G.I D) (C.cut C.t) _ _ = _; rw [H.cuts.2.1.2]; rfl

theorem leg_path (R : r.Right W) (hW : W.Ok b) (ne : r.G.src ≠ []) (H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ (r.G.i₀ + r.G.src.length - 1) true C Zs) {u D : ℕ} (h : u ≤ D) :
    Path (C.shape r.G.I C.t) (r.G.I.own W u D).length ((legQ W r C).F u C.t) ((legQ W r C).F D C.t) := by
  rw [leg_shape R ne H, leg_last H, leg_last H]
  exact Bottom.legs_path hW R.place R.srcs h

/-- What the parts of the program are. -/
def partsOf (xs : Array (Seat A)) : Parts := ⟨viewAt xs, fun f => if f = 0 then idleSide else (viewAt xs f).legs⟩

open Classical in
/-- **The parts of a leg calculation are right.** -/
theorem leg_parts (hW : W.Ok b) (ne : r.G.src ≠ []) (X : Here W r E A ω K h C Zs (r.G.i₀ + r.G.src.length - 1) true) (hk : k ≤ r.cs.length) (ok : (legQ W r C).Ok W r.now)
    (start : ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → ∀ f < C.t, ∀ i z, (C.newShape r.G.I (f + 1)).Feas i z →
      (legQ W r C).F D (f + 1) i z = legSecond (ptsOf W (C.slab r.G.I (f + 1)) D) (C.cut (f + 1)) (source' r.G.src r.G.i₀) (Om W.n) i z) :
    (partsOf (fan A W r C true k).toArray).Good (legQ W r C) W (r.saved k) (r.date k) ω (if r.fin k then ω else K) (if r.fin k then ω else K * r.G.N.g) (if r.fin k then ω else K * K * r.G.N.g ^ 2) (r.fin k)
      (fun f => (partG W r C true (f - 1)).src) where
  group f h1 h2 := X.view_good hk h1 h2
  enter f hf := by
    have sv := saved_le X.R.right hk
    have dn := (Clock.date_now X.R.right hk).2
    cases f with
    | zero =>
      show idleSide.Good _ _ _ _ _ _ _ _ _
      have e : ∀ i z, ¬ (C.newShape r.G.I 0).Feas i z := fun i z q => by
        have := (sorts_of X.R.right ne X.H).1
        have a := q.1.1; have a' := q.1.2
        have a : C.fst 0 ≤ i := a
        have a' : i < C.i₁ + 1 := a'
        omega
      refine idle_good e ((Curve.Path.near (Curve.Low.Path.more (Curve.Path.refl (M := (legQ W r C).F (r.saved k) 0) ?_) (Nat.zero_le _))).imp fun N q => ⟨q.1, fun p j f => (e p j f).elim⟩) (by split_ifs; exacts [X.w1, X.K1])
      exact fun s t j k a b c d e' => (e _ _ c).elim
    | succ f =>
      show (viewAt (fan A W r C true k).toArray (f + 1)).legs.Good _ _ _ _ _ _ _ _ _
      have g := (X.view_good hk (Nat.succ_pos f) hf).legs
      have st := fst_step X.H X.hi hf rfl
      have len := src_len X.H X.hi hf rfl
      have shp : legShape (C.slab r.G.I (f + 1)) (partG W r C true f).src (C.fst (f + 1)) = C.newShape r.G.I (f + 1) := by
        unfold legShape CalcData.newShape; rw [len]; congr 1; ring
      have g : (viewAt (fan A W r C true k).toArray (f + 1)).legs.Good (legShape (C.slab r.G.I (f + 1)) (partG W r C true f).src (C.fst (f + 1))) _ _ _ _ _ _ _ _ := g
      have mats : ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → ∀ p j, (C.newShape r.G.I (f + 1)).Feas p j → (legQ W r C).F D (f + 1) p j = legsAt W (C.slab r.G.I (f + 1)) (partG W r C true f).src (C.fst (f + 1)) D p j := fun D d1 d2 p j q => by
        rw [start D d1 d2 f hf p j q]
        have p1 : C.fst (f + 1) ≤ p := q.1.1
        have p2 : p < C.fst f - 1 + 1 := q.1.2
        have src : source' (partG W r C true f).src (C.fst (f + 1)) p = source' r.G.src r.G.i₀ p := by
          unfold source'
          rw [partG_eq]
          simp only [ite_true]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop]
          congr 2; omega
        unfold legsAt legSecond
        beta_reduce
        rw [src]; rfl
      rw [shp] at g
      exact ((g.congr' (mats _ sv.1 (sv.2.trans dn)) (mats _ (sv.1.trans sv.2) dn)).more (Nat.le_mul_of_pos_left _ (by norm_num)))

end RangeLIS.Short
