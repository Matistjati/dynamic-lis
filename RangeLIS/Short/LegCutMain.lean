import RangeLIS.Short.LegCut
import RangeLIS.Short.LegSeat

/-!
# Short proof, leg calculations, 5: the groups of a calculation at the birth

**Paper:** `sec:sizes`.  **`cut_ok`**: `cutT` gives right cuts and first names (`CutsOk`, `Sorts` or `AllFirst`), at most `g` groups, each with its points, in `≲ 1 + m + g (p + 1)` time.
**`given_ok`**: what is given to each group fits (`Given.Fits`), and its sources have the names of the calculation.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.Curve.Ind (Truth Place)

variable {W : Truth} {I : Place} {b g : ℕ} {src : List PaperText.Below.Pt} {i₀ i₁ : ℤ} {leg : Bool}

/-- What `cutT` gives. -/
structure CutDone (W : Truth) (I : Place) (g : ℕ) (src : List PaperText.Below.Pt) (i₀ i₁ : ℤ) (leg : Bool) (C : CalcData) (Zs : List (List PaperText.Below.Pt)) : Prop where
  cuts : C.CutsOk I
  last : C.i₁ = i₁
  few : C.t ≤ g
  len : Zs.length = C.t
  pieces : ∀ f p, Zs[f]? = some p → p = ptsOf W (C.slab I (f + 1)) I.D₀
  small : ∀ p ∈ Zs, p.length ≤ ((ptsOf W I I.D₀).length + g - 1) / g
  sorts : leg = true → C.fst 0 = i₁ + 1 ∧ ∀ f, 1 ≤ f → f ≤ C.t → (i₀ ≤ C.fst f ∧ C.fst f ≤ i₀ + src.length) ∧ ∀ j : ℕ, j < src.length → (C.fst f ≤ i₀ + j ↔ (src.getD j (0, 0)).1 ≤ C.cut f)
  all : leg = false → ∀ f ≤ C.t, C.fst f = i₀

theorem slab_pts (hW : W.Ok b) {a' b' : ℤ} (h : I.a ≤ a') (h' : b' ≤ I.b) (D D' : ℕ) : between (ptsOf W I D) a' b' = ptsOf W ⟨I.g, a', b', I.d, I.e, D'⟩ D := by
  refine Clock.rise_eq ((Clock.pts_rise hW).filter _) (Clock.pts_rise hW) fun c => ?_
  unfold between
  rw [List.mem_filter, Clock.mem_pts, Clock.mem_pts, decide_eq_true_eq]
  unfold Place.pop Place.file
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h4, h3⟩
  · rintro ⟨h1, h4, h3⟩; exact ⟨⟨h1, ⟨by omega, by omega⟩, h3⟩, h4⟩

theorem cut_ok (hW : W.Ok b) (hI : I.a ≤ I.b) (hg : 1 ≤ g) (hs : src.Pairwise fun v v' => v'.1 ≤ v.1) : let r := cutT g I (ptsOf W I I.D₀) leg src i₀ i₁
    CutDone W I g src i₀ i₁ leg r.val.1 r.val.2 ∧ r.cost ≤ 20 * (1 + (ptsOf W I I.D₀).length + g * (src.length + 1)) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ptsOf W I I.D₀ := ⟨_, rfl⟩
  have rise : Z.Pairwise fun c c' => c.1 < c'.1 := hZ ▸ Clock.pts_rise hW
  have inI : ∀ c ∈ Z, I.a < c.1 ∧ c.1 ≤ I.b := fun c hc => by
    rw [hZ, Clock.mem_pts] at hc
    exact (Finset.mem_filter.1 hc).2.1
  obtain ⟨q, hq⟩ : ∃ q, q = (Z.length + g - 1) / g := ⟨_, rfl⟩
  have qg : Z.length ≤ q * g := by
    have := Nat.lt_mul_div_succ (Z.length + g - 1) hg
    rw [← hq, Nat.mul_add, Nat.mul_one, Nat.mul_comm] at this; omega
  have qm : q ≤ Z.length := by
    rw [hq]
    rcases Nat.eq_zero_or_pos Z.length with e | e
    · rw [e, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    · rw [Nat.div_le_iff_le_mul_add_pred hg]
      have : Z.length + g ≤ g * Z.length + 1 := by nlinarith
      omega
  -- the pieces
  obtain ⟨Zs, hZs⟩ : ∃ Zs, Zs = oneAtLeast (chunksT q Z.length Z).val := ⟨_, rfl⟩
  have P : Zs.flatten = Z ∧ Zs ≠ [] ∧ (2 ≤ Zs.length → ∀ p ∈ Zs, p ≠ []) ∧ (∀ p ∈ Zs, p.length ≤ q) ∧ Zs.length ≤ g ∧ (chunksT q Z.length Z).cost ≤ 2 * q + 5 * Z.length + 1 := by
    rcases Nat.eq_zero_or_pos Z.length with e | e
    · have z := List.eq_nil_of_length_eq_zero e
      have : Zs = [[]] := by rw [hZs, z]; rfl
      rw [this, z]
      exact ⟨rfl, by simp, by simp, by simp, by simpa using hg, by simp [chunksT]⟩
    · have q1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with e' | e'
        · rw [e'] at qg; omega
        · exact e'
      obtain ⟨h1, h2, h3, h4⟩ := chunks_ok q1 Z.length Z le_rfl
      have ne : (chunksT q Z.length Z).val ≠ [] := fun e' => by rw [e'] at h1; rw [← h1] at e; simp at e
      have : Zs = (chunksT q Z.length Z).val := by
        rw [hZs]
        cases e' : (chunksT q Z.length Z).val with
        | nil => exact (ne e').elim
        | cons p l => rfl
      rw [this]
      refine ⟨h1, ne, fun _ p hp => (h2 p hp).1, fun p hp => (h2 p hp).2, ?_, h4⟩
      by_contra n
      have : (g + 1) * q ≤ (chunksT q Z.length Z).val.length * q := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul, Nat.mul_comm g q] at this; omega
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := P
  -- the cuts
  obtain ⟨c1, c2, c3, c4, c5⟩ := cutsOf_ok I.b Zs I.a p2 p3 hI (by rw [p1]; exact inI) (by rw [p1]; exact rise)
  obtain ⟨cs, hcs⟩ : ∃ cs, cs = (cutsOf I.b Zs).val := ⟨_, rfl⟩
  rw [← hcs] at c1 c2 c3 c4
  obtain ⟨fsT, hfsT⟩ : ∃ fsT : Steps (List ℤ), fsT = (if leg then stepsT (fun c => firstT c src i₀) cs else stepsT (fun _ => do tick; return i₀) cs) := ⟨_, rfl⟩
  intro r
  have val : r.val = (⟨cs.length, (I.a :: cs).toArray, ((if leg then i₁ + 1 else i₀) :: fsT.val).toArray, i₁⟩, Zs) := by rw [hfsT, hcs, hZs, hq, hZ]; cases leg <;> rfl
  have cost : r.cost = (Z.length + 1) + ((chunksT q Z.length Z).cost + ((cutsOf I.b Zs).cost + (fsT.cost + ((cs.length + 1) + (((I.a :: cs).length + 1) + ((((if leg then i₁ + 1 else i₀) :: fsT.val).length + 1) + 0)))))) := by
    rw [hfsT, hcs, hZs, hq, hZ]; cases leg <;> rfl
  have fl : fsT.val.length = cs.length ∧ fsT.cost ≤ cs.length * (src.length + 1) + 1 := by
    rw [hfsT]
    cases leg with
    | true =>
      simp only [ite_true]
      rw [steps_val, steps_cost, List.length_map]
      refine ⟨rfl, Nat.add_le_add_right ?_ 1⟩
      have := List.sum_le_card_nsmul (cs.map fun x => (firstT x src i₀).cost) (src.length + 1) fun y hy => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
        exact (first_ok x src i₀ hs).2.2
      simpa using this
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [steps_val, steps_cost, List.length_map]
      refine ⟨rfl, Nat.add_le_add_right ?_ 1⟩
      have := List.sum_le_card_nsmul (cs.map fun _ => ((do tick; return i₀ : Steps ℤ)).cost) (src.length + 1) fun y hy => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
        show 1 + 0 ≤ _; omega
      simpa using this
  have ct : ∀ f, (r.val.1).cut f = (I.a :: cs).getD f 0 := fun f => by rw [val]; simp [CalcData.cut]
  have cf : ∀ f, (r.val.1).fst f = ((if leg then i₁ + 1 else i₀) :: fsT.val).getD f 0 := fun f => by rw [val]; simp [CalcData.fst]
  have tt : (r.val.1).t = cs.length := by rw [val]
  have mono : ∀ i j, i ≤ j → j ≤ cs.length → (I.a :: cs).getD i 0 ≤ (I.a :: cs).getD j 0 := fun i j h h' => by
    rw [List.getD_eq_getElem _ _ (show i < (I.a :: cs).length by simp; omega), List.getD_eq_getElem _ _ (show j < (I.a :: cs).length by simp; omega)]
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact le_rfl
    · exact List.pairwise_iff_getElem.1 c3 i j _ _ h
  have end_ : (I.a :: cs).getD cs.length 0 = I.b := by
    have l0 : cs ≠ [] := fun e => by rw [e] at c2; cases c2
    obtain ⟨l', hl⟩ := List.getLast?_eq_some_iff.1 c2
    rw [hl]; simp [List.getD, List.getElem?_cons]
  have t1 : 1 ≤ cs.length := by rw [c1]; exact List.length_pos_iff.2 p2
  refine ⟨⟨⟨⟨by rw [tt]; exact t1, by rw [val]; simp, by rw [val]; simp [fl.1]⟩, ⟨by rw [ct]; rfl, by rw [ct, tt]; exact end_⟩, fun f hf => by rw [ct, ct]; exact mono _ _ (Nat.le_succ f) (by rw [tt] at hf; omega)⟩, by rw [val], by rw [tt, c1]; exact p5, by rw [tt, c1, val],
      fun f p hp => ?_, by rw [val, ← hZ, ← hq]; exact p4, fun e => ⟨by rw [cf, e]; rfl, fun f h1 h2 => ?_⟩, fun e f hf => ?_⟩, ?_⟩
  · rw [val] at hp
    have hf : f < Zs.length := (List.getElem?_eq_some_iff.1 hp).1
    have := c4 f p hp
    rw [p1, hZ] at this
    rw [this]
    have lo : I.a ≤ (I.a :: cs).getD f 0 := mono 0 f (Nat.zero_le _) (by omega)
    have hi : (I.a :: cs).getD (f + 1) 0 ≤ I.b := by rw [← end_]; exact mono _ _ (by omega) le_rfl
    unfold CalcData.slab
    rw [ct, ct, Nat.add_sub_cancel]
    exact slab_pts hW lo hi _ _
  · obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have fc : f < cs.length := by rw [tt] at h2; omega
    have v : (r.val.1).fst (f + 1) = (firstT ((r.val.1).cut (f + 1)) src i₀).val := by
      rw [cf, ct, List.getD_cons_succ, List.getD_cons_succ, hfsT, e]
      simp only [ite_true]
      rw [steps_val, List.getD_eq_getElem _ _ (by simpa using fc), List.getElem_map, List.getD_eq_getElem _ _ fc]
    rw [v]
    obtain ⟨a1, a2, -⟩ := first_ok ((r.val.1).cut (f + 1)) src i₀ hs
    exact ⟨a1, a2⟩
  · rw [cf, e]
    cases f with
    | zero => rfl
    | succ f =>
      have fc : f < cs.length := by rw [tt] at hf; omega
      rw [List.getD_cons_succ, hfsT, e]
      simp only [Bool.false_eq_true, ite_false]
      rw [steps_val, List.getD_eq_getElem _ _ (by simpa using fc), List.getElem_map]; rfl
  · rw [cost, ← hZ]
    rw [p1] at c5
    have e1 := fl.2
    have cg : cs.length ≤ g := by omega
    have e2 : cs.length * (src.length + 1) ≤ g * (src.length + 1) := Nat.mul_le_mul_right _ cg
    have e3 : g ≤ g * (src.length + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp only [List.length_cons, fl.1]
    omega

end RangeLIS.Short
