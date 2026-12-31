import RangeLIS.Short.FixedParts

/-!
# lem:fixed, part 15: the state for many points

`grpAt k f`: the group `f + 1` after `k` commands: its parts live as `Life.child` says.  **`many_state`**: this is the state of the body `many`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Store (Vec)

variable {leg : Bool} {W : Truth} {E : Env} {h : ℕ} {r : Life} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {k : ℕ} {T G : SMaker} {V : Solvers}

/-- The live maxima of the group `f + 1`. -/
noncomputable def coldAt (T : SMaker) (leg : Bool) (W : Truth) (r : Life) (C : CalcData) (f : ℕ) : Steps (OldRow.Old (Vec × Sw)) :=
  coldOneT r.G.sd.n r.G.I.d r.G.I.e (C.fst f) C.i₁ (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀) ((baseOf leg W r.G).read (C.cut f)) (T.side (T.birth (partG W r C false f)).val).old

noncomputable def grpAt (T G : SMaker) (leg : Bool) (W : Truth) (r : Life) (C : CalcData) (k f : ℕ) : Grp T G :=
  ⟨chairAt T W r (partG W r C false f) k, if leg then some (chairAt G W r (partG W r C true f) k) else none, (coldAt T leg W r C f).val, (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀).length⟩

theorem grpT_val (f : ℕ) : (grpT T G leg (baseOf leg W r.G) C f (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀)).val = grpAt T G leg W r C 0 f := by cases leg <;> rfl

theorem grpsT_spec : ∀ (Zs : List (List PaperText.Below.Pt)) (f : ℕ), (∀ j p, Zs[j]? = some p → p = ptsOf W (C.slab r.G.I (f + j + 1)) r.G.I.D₀) →
    (grpsT T G leg (baseOf leg W r.G) C f Zs).val = (List.range Zs.length).map (fun j => grpAt T G leg W r C 0 (f + j)) ∧
      (grpsT T G leg (baseOf leg W r.G) C f Zs).cost = ∑ j ∈ Finset.range Zs.length, (grpT T G leg (baseOf leg W r.G) C (f + j) (ptsOf W (C.slab r.G.I (f + j + 1)) r.G.I.D₀)).cost + 1
  | [], f, _ => ⟨rfl, rfl⟩
  | Z :: Zs, f, H => by
    obtain ⟨h1, h2⟩ := grpsT_spec Zs (f + 1) fun j p e => by rw [H (j + 1) p (by simpa using e)]; congr 2; omega
    have z := H 0 Z rfl
    rw [Nat.add_zero] at z
    subst z
    constructor
    · have ev : (grpsT T G leg (baseOf leg W r.G) C f (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀ :: Zs)).val = (grpT T G leg (baseOf leg W r.G) C f (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀)).val :: (grpsT T G leg (baseOf leg W r.G) C (f + 1) Zs).val := rfl
      rw [ev, grpT_val, h1, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp]; congr 1; omega
    · have ec : (grpsT T G leg (baseOf leg W r.G) C f (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀ :: Zs)).cost = (grpT T G leg (baseOf leg W r.G) C f (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀)).cost + (grpsT T G leg (baseOf leg W r.G) C (f + 1) Zs).cost := by
        simp only [grpsT, cost_bind, cost_pure, Nat.add_zero]
      rw [ec, h2, List.length_cons, Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have : ∀ j, f + 1 + j = f + (j + 1) := fun j => by omega
      simp only [this]; omega

/-- One command. -/
theorem grp_step {D : ℕ} {c : Cmd} (hs : r.G.sd = W.seed) (e : r.cs[k]? = some (D, c)) (f : ℕ) : let x := Grp.step (baseOf leg W r.G) D c (grpAt T G leg W r C k f)
    x.val = grpAt T G leg W r C (k + 1) f ∧ x.cost = chairPrice T W r (partG W r C false f) k + if leg then chairPrice G W r (partG W r C true f) k else 1 := by
  have a := chairAt_succ (A := T) (G := partG W r C false f) (W := W) e
  have b := chairAt_succ (A := G) (G := partG W r C true f) (W := W) e
  have a' : chairPrice T W r (partG W r C false f) k = ((chairAt T W r (partG W r C false f) k).step W.seed r.G.I.g D c).cost := by unfold chairPrice; rw [e]
  have b' : chairPrice G W r (partG W r C true f) k = ((chairAt G W r (partG W r C true f) k).step W.seed r.G.I.g D c).cost := by unfold chairPrice; rw [e]
  rw [a', b']
  unfold grpAt
  rw [a, b]
  dsimp only
  unfold Grp.step
  cases leg with
  | true => constructor <;> simp [baseOf, hs]
  | false => constructor <;> simp [baseOf, hs]

/-- **The state for many points**, as long as `finish` has not come. -/
theorem many_state (H : Setup leg W E h r C Zs) (hc : (cutT r.G.N.g r.G.I r.G.Z leg r.G.src (r₀Of leg r.G) (r₁Of leg r.G)).val = (C, Zs)) : ∀ k ≤ r.cs.length, ¬ r.fin k →
    bst leg (many V leg T G) r k = (⟨C, ((List.range C.t).map (grpAt T G leg W r C k)).toArray⟩ : MSt T G)
  | 0, _, _ => by
    have R := H.ok.right
    rw [bst_zero R H.ok.truth H.lv.1 H.right]
    have c : (cutT (baseOf leg W r.G).G.N.g (baseOf leg W r.G).G.I (baseOf leg W r.G).G.Z leg (baseOf leg W r.G).G.src (baseOf leg W r.G).r₀ (baseOf leg W r.G).r₁).val = (C, Zs) := hc
    simp only [many, val_bind, val_pure, val_toArrayL, c]
    rw [(grpsT_spec Zs 0 fun j p e => by rw [H.cut.pieces j p e, Nat.zero_add]).1, H.cut.len]
    simp only [Nat.zero_add]
  | k + 1, hk, nf => by
    have R := H.ok.right
    have e : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    have ih := many_state H hc k (by omega) (fin_last R H.lv.1 e)
    generalize r.cs[k] = c at e
    obtain ⟨D, c⟩ := c
    cases c with
    | event v =>
      rw [bst_event R H.ok.truth H.lv.1 H.right e, ih]
      simp only [many, val_bind, val_pure, val_toArrayL, steps_val, List.map_map]
      congr 2
      exact List.map_congr_left fun f _ => (grp_step H.right.seed e f).1
    | finish => exact (nf ((Life.fin_succ e).2 rfl)).elim
    | renew => exact (H.lv.1 _ (List.mem_of_getElem? e) rfl).elim

theorem many_view (I : Place) {f : ℕ} (hf : f < C.t) : (⟨C, ((List.range C.t).map (grpAt T G leg W r C k)).toArray⟩ : MSt T G).view I (f + 1) = (grpAt T G leg W r C k f).view I := by
  unfold MSt.view
  rw [Nat.add_sub_cancel, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hf]; rfl

end RangeLIS.Short.Fixed
