import RangeLIS.Curve.KSizeFindSelLife

/-!
# The size of the stored numbers, the versions of the small terms (5): the programs of paper 2, and the theorem

**Paper:** `sec:formal`, "The size of the numbers".

`kit_in`: the inner structures `innerT` of paper 2 have what is asked (`KitIn`), by the library's size theorems for one index (`short_new`, `short_change`, `leg_newT`, `leg_changeT`).
**`small_vers_in`**: the gaps `_ver` and `_turned` of `DoorSizeSmall.lean`, under the hypotheses of `small_life_in`: every version in every log of a small triangle and of its terms.  With `C` the bound of the site and of the number of points:

* places, pivots, breakpoints, changes, R1 indices, masks: at most `14 C + 47`;
* inside of an index of paper 2: `Nums.whole`, `Nums.face` with the bounds `K9.cap (2 C + 4) C` and `K9.grown (2 C + 4) C k` after `k` events; both at most `versM C k` (`cap_le`, `grown_le`).

Not covered: the solvers of T3 (`Lay.fix`, `SmallHigh.fin`), which are functions.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev innerT leg_newT leg_changeT leg_build_fewT leg_event_fewT)
open RangeLIS.Curve.Little
open RangeLIS.Curve.Ind (Plot)
open RangeLIS.Curve.Ind.Comp (runT storeL smallLife)
open DynLIS.CubeBlock.K9 (cap grown)

variable {C : ℤ} {m : ℕ}

/-- The state of a short index after at most `k` events. -/
abbrev ShortK (P : ℤ) (m k : ℕ) (s : BelowHalf.Piece.ShortX) : Prop := DynLIS.CubeBlock.K9.Short P m k s
/-- The state of the legs of a layer after at most `k` events. -/
abbrev LegK (P : ℤ) (m k : ℕ) (s : BelowHalf.Piece.LegX) : Prop := DynLIS.CubeBlock.K9.Leg P m k s ∧ DynLIS.CubeBlock.K9.Few m s

/-- **The programs of paper 2.** -/
theorem kit_in {q : Site} {P : ℤ} (h1 : (q.n : ℤ) + 1 ≤ P) (h2 : |q.a| ≤ C) (h3 : |q.b| ≤ C) (hP : 2 * C ≤ P) : KitIn innerT q C m (ShortK P m) (LegK P m) := by
  have c0 : 0 ≤ C := (abs_nonneg _).trans h2
  have room : DynLIS.CubeBlock.K9.Room P q.n q.a q.b := ⟨h1, by omega, by rw [abs_le] at *; omega⟩
  have pt : ∀ {z : Point}, PtIn C z → DynLIS.CubeBlock.Nums.pt P z := fun h => ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  exact {
    short_new := fun t Z ht hl => DynLIS.CubeBlock.K9.short_new room (fun x e => by obtain rfl := Option.some.inj e; exact ht.trans (by omega)) hl
    short_event := fun z up h => (DynLIS.CubeBlock.K9.short_change (n := q.n) (l := q.a) (r := q.b) h z up).2
    leg_new := fun W Z ps hZ hp l1 l2 => ⟨leg_newT q.S room W (fun z h => pt (hZ z h)) (fun z h => pt (hp z h)) l1 l2, leg_build_fewT W Z l2⟩
    leg_event := fun z up h => ⟨⟨(leg_changeT (T := q.S) (n := q.n) (l := q.a) (r := q.b) h.1 z up).2, (leg_event_fewT (T := q.S) (n := q.n) (l := q.a) (r := q.b) h.2 z up).1⟩, (leg_event_fewT (T := q.S) (n := q.n) (l := q.a) (r := q.b) h.2 z up).2⟩
    short_mono := fun h a => a.mono h
    leg_mono := fun h a => ⟨a.1.mono h, a.2⟩ }

/-! ### One bound for the numbers inside of the indices -/

/-- For `k` events. -/
def versM (C : ℤ) (k : ℕ) : ℤ := 17920 * (C + 2) ^ 3 * (k + 1)

theorem cap_le (h0 : 0 ≤ C) (hm : (m : ℤ) ≤ C) (k : ℕ) : cap (2 * C + 4) m ≤ versM C k ∧ grown (2 * C + 4) m k ≤ versM C k := by
  have c2 : (0 : ℤ) ≤ (C + 2) ^ 2 := by positivity
  have c3 : (0 : ℤ) ≤ (C + 2) ^ 3 := by positivity
  have k0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have a : cap (2 * C + 4) m ≤ 1120 * (C + 2) ^ 3 := by
    unfold cap
    have : ((m : ℤ) + 1) * (C + 2) ^ 2 ≤ (C + 2) * (C + 2) ^ 2 := mul_le_mul_of_nonneg_right (by omega) c2
    nlinarith
  have e : C + 2 ≤ (C + 2) ^ 3 := le_self_pow₀ (by omega) (by norm_num)
  have s : DynLIS.CubeBlock.K8.step (cap (2 * C + 4) m) m ≤ 4488 * (C + 2) ^ 3 := by unfold DynLIS.CubeBlock.K8.step; omega
  have g : (k : ℤ) * DynLIS.CubeBlock.K8.step (cap (2 * C + 4) m) m ≤ k * (4488 * (C + 2) ^ 3) := mul_le_mul_of_nonneg_left s k0
  have kc : 0 ≤ (k : ℤ) * (C + 2) ^ 3 := mul_nonneg k0 c3
  have ev : versM C k = 17920 * (k * (C + 2) ^ 3) + 17920 * (C + 2) ^ 3 := by unfold versM; ring
  have eg : (k : ℤ) * (4488 * (C + 2) ^ 3) = 4488 * (k * (C + 2) ^ 3) := by ring
  refine ⟨by omega, ?_⟩
  unfold grown
  omega

/-! ### The whole life -/

/-- **Every version in the logs of a small term**, after at most `k` events; `n`: the number of the site. -/
abbrev smallVers (n : ℕ) (C : ℤ) (k : ℕ) : Small BelowHalf.Piece.ShortX BelowHalf.Piece.LegX → Prop := smallV n (C + 3) (14 * C + 47) (ShortK (2 * C + 4) C.toNat k) (LegK (2 * C + 4) C.toNat k)

/-- **Every version in the logs of a small triangle.** -/
abbrev stVers (n : ℕ) (C : ℤ) (k : ℕ) : SmallSt BelowHalf.Piece.ShortX BelowHalf.Piece.LegX → Prop := stV n (C + 3) (14 * C + 47) (ShortK (2 * C + 4) C.toNat k) (LegK (2 * C + 4) C.toNat k)

/-- **The versions of a small triangle through its life**, under the hypotheses of `small_life_in`, with nothing asked of the events. -/
theorem small_vers_in {p : Plot} (hq : siteIn C (siteAt p)) (hZ : Pts p.pts p.fx.I.a p.fx.I.b p.dom.r₁ p.dom.c₂) (hl : (p.pts.length : ℤ) ≤ C) (hC : 0 ≤ C)
    (evs : List (ℕ × Ev)) (shut : Option ℕ) : let r := (smallLife (smallTool innerT) p evs shut).val
    stVers (siteAt p).n C (evs.length * termsAt p) r.1 ∧ ∀ x ∈ r.2, smallVers (siteAt p).n C (evs.length * termsAt p) x := by
  obtain ⟨⟨q1, q2, q3⟩, q4, ⟨q5, q6, q7, q8, q9⟩, q10, q11, q12⟩ := id hq
  have a1 : |p.fx.I.a| ≤ C := q5
  have a2 : |p.fx.I.b| ≤ C := q6
  have a3 : |p.dom.r₁| ≤ C := q7
  have a4 : |p.dom.c₂| ≤ C := q8
  have hn : (((siteAt p).n : ℕ) : ℤ) ≤ C := q1
  have mC : ((C.toNat : ℕ) : ℤ) = C := Int.toNat_of_nonneg hC
  have hK : KitIn innerT (siteAt p) (C + 2) C.toNat (ShortK (2 * C + 4) C.toNat) (LegK (2 * C + 4) C.toNat) := kit_in (by omega) (a1.trans (by omega)) (a2.trans (by omega)) (by omega)
  rw [abs_le] at a1 a2 a3 a4
  have pt : ∀ z ∈ p.pts, PtIn C z := fun z hz => by
    have := hZ.inside z hz
    exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩
  have ps := RangeLIS.BelowHalf.part_size (H := C) (siteAt p).M (siteAt p).quota (siteAt p).S ((p.dom.c₂ - p.dom.r₁).toNat + 1) p.dom.r₁ p.dom.c₂ 0 p.pts (by omega) (by omega) fun z hz => (pt z hz).2
  have ent : ∀ e ∈ (partOf (siteAt p) p.pts).entries, entIn (C + 2) e ∧ e.pts.length ≤ C.toNat := fun e he => by
    obtain ⟨⟨t1, t2, t3, t4⟩, s, -⟩ := ps.2.2 e he
    have len := s.length_le
    exact ⟨⟨⟨t1, t2, t3, t4⟩, fun z hz => ⟨(pt z (s.subset hz)).1.trans (by omega), (pt z (s.subset hz)).2.trans (by omega)⟩⟩, by omega⟩
  have hmY : ((C.toNat : ℕ) : ℤ) + 1 ≤ C + 3 := by omega
  obtain ⟨b1, b2, b3, b4⟩ := stV_birth (n := (siteAt p).n) (V := 14 * C + 47) hK (show C + 2 ≤ C + 3 by omega) hmY (by omega) ent
  set f : ℕ → Ev → (SmallSt _ _ × List (Small _ _)) → Steps (SmallSt BelowHalf.Piece.ShortX BelowHalf.Piece.LegX × List (Small BelowHalf.Piece.ShortX BelowHalf.Piece.LegX)) :=
    fun D e x => do let r ← smallEventT innerT D e x.1; let l ← storeL r.2 x.2; return (r.1, l) with hf
  have run : ∀ (evs : List (ℕ × Ev)) (k : ℕ) (x : SmallSt BelowHalf.Piece.ShortX BelowHalf.Piece.LegX × List (Small BelowHalf.Piece.ShortX BelowHalf.Piece.LegX)), stVers (siteAt p).n C k x.1 → (∀ y ∈ x.2, smallVers (siteAt p).n C k y) →
      x.1.D.tri.part = partOf (siteAt p) p.pts → x.1.q = siteAt p → stVers (siteAt p).n C (k + evs.length * termsAt p) (runT f evs x).val.1 ∧ ∀ y ∈ (runT f evs x).val.2, smallVers (siteAt p).n C (k + evs.length * termsAt p) y := fun evs => by
    induction evs with
    | nil => intro k x h1 h2 _ _; rw [List.length_nil, Nat.zero_mul, Nat.add_zero]; exact ⟨h1, h2⟩
    | cons v evs ih =>
      intro k x h1 h2 h3 h4
      have ev := stV_event (X := x.1) (Y := C + 3) (V := 14 * C + 47) (k := k) (by rw [h4]; exact hK) (by omega) hmY (by rw [h4]; omega) (by omega) v.1 v.2 (by rw [h4]; exact h1)
      rw [h4] at ev
      obtain ⟨a, b, c, d⟩ := ev
      rw [h3] at a b c
      have := ih (k + termsAt p) (f v.1 v.2 x).val a (fun y hy => by
        rcases store_mem _ _ y hy with h | ⟨z, hz, rfl⟩
        · exact smallV.up hK (Nat.le_add_right _ _) (h2 y h)
        · exact b z hz) c d
      rw [List.length_cons, show k + (evs.length + 1) * termsAt p = k + termsAt p + evs.length * termsAt p by ring]
      exact this
  have done := run evs 0 ((smallBuildT innerT p).val.1, (smallBuildT innerT p).val.2.map Prod.snd) b1 (fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact b2 z hz) b3 b4
  rw [Nat.zero_add] at done
  rcases shut with _ | D
  · exact done
  · refine ⟨done.1, fun y hy => ?_⟩
    rcases store_mem _ _ y hy with h | ⟨z, hz, rfl⟩
    · exact done.2 y h
    · exact shutV _ _ done.1.2.2 z hz

end RangeLIS.Curve.Size
