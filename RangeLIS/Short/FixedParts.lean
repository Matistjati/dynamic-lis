import RangeLIS.Short.FixedChoose
import RangeLIS.Short.FixedCalc
import RangeLIS.Short.LegSum
import RangeLIS.Short.CrossChair

/-!
# lem:fixed, part 14: the groups and their lives

**Paper:** `lem:fixed`, "Sum": "In each step `m` becomes `⌈m/g⌉`, so there are at most `h + 1` steps"; "In one step a point, an event and a source belong to at most one group".

`Lv h leg`: the lives of the level `h`.  `Setup`: a life with many points, and its cuts.  **`grp_sits`**: the parts of a group are right lives of the level below.  `events_le`, `points_le`, `sources_le`: the three sums.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place)

/-- **The lives of the level `h`**: at most `g^h` points at the birth. -/
def Lv (h : ℕ) (leg : Bool) (_ : Truth) (r : Life) : Prop := Once r ∧ (leg = false → r.G.src = []) ∧ r.G.Z.length ≤ r.G.N.g ^ h

/-- A life with many points. -/
structure Setup (leg : Bool) (W : Truth) (E : Env) (h : ℕ) (r : Life) (C : CalcData) (Zs : List (List PaperText.Below.Pt)) : Prop where
  ok : r.Ok W E
  lv : Lv (h + 1) leg W r
  right : Right leg W r.G
  big : r.G.N.S < r.G.Z.length
  cut : CutDone W r.G.I r.G.N.g r.G.src (r₀Of leg r.G) (r₁Of leg r.G) leg C Zs

variable {leg l : Bool} {W : Truth} {E : Env} {h : ℕ} {r : Life} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {f k : ℕ}

theorem Setup.g16 (H : Setup leg W E h r C Zs) : 16 ≤ r.G.N.g := H.ok.nums.2.g16

theorem thin_once (F : Ev → Option Ev) : ∀ (l : List (ℕ × Cmd)) (b : Bool), (∀ c ∈ l, c.2 ≠ .renew) → ∀ c ∈ thin F b l, c.2 ≠ .renew
  | [], _, _, c, hc => by cases hc
  | (D, .event v) :: l, b, h, c, hc => by
    have h' : ∀ c ∈ l, c.2 ≠ .renew := fun c hc => h c (List.mem_cons_of_mem _ hc)
    cases e : F v with
    | none => simp only [thin, e] at hc; exact thin_once F l b h' c hc
    | some w =>
      simp only [thin, e] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact fun q => by cases q
      · exact thin_once F l true h' c hc
  | (D, .finish) :: l, b, h, c, hc => by
    have h' : ∀ c ∈ l, c.2 ≠ .renew := fun c hc => h c (List.mem_cons_of_mem _ hc)
    cases b with
    | false => simp only [thin, Bool.false_eq_true, if_false] at hc; exact thin_once F l false h' c hc
    | true =>
      simp only [thin, if_true] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact fun q => by cases q
      · exact thin_once F l true h' c hc
  | (D, .renew) :: l, b, h, c, hc => (h _ List.mem_cons_self rfl).elim

/-- The sources of a group are some of those of the calculation, and they lie in its closed slab. -/
theorem grp_src (H : Setup leg W E h r C Zs) (hl : l = true → leg = true) (hf : f < C.t) : (partG W r C l f).src.Sublist r.G.src ∧ ∀ v ∈ (partG W r C l f).src, C.cut f ≤ v.1 ∧ v.1 ≤ C.cut (f + 1) := by
  cases l with
  | false => rw [partG_eq]; exact ⟨List.nil_sublist _, fun v hv => by cases hv⟩
  | true =>
    obtain rfl := hl rfl
    have srcs : (partG W r C true f).src.Sublist r.G.src := by rw [partG_eq]; exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
    refine ⟨srcs, fun v hv => ?_⟩
    rw [partG_eq] at hv
    simp only [ite_true] at hv
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hv
    rw [List.length_take, List.length_drop] at hj
    rw [List.getElem_take, List.getElem_drop] at e
    have S : ∀ f, 1 ≤ f → f ≤ C.t → (r.G.i₀ ≤ C.fst f ∧ C.fst f ≤ r.G.i₀ + r.G.src.length) ∧ ∀ j : ℕ, j < r.G.src.length → (C.fst f ≤ r.G.i₀ + j ↔ (r.G.src.getD j (0, 0)).1 ≤ C.cut f) := (H.cut.sorts rfl).2
    obtain ⟨⟨b1, b2⟩, b3⟩ := S (f + 1) (by omega) hf
    have jl : (C.fst (f + 1) - r.G.i₀).toNat + j < r.G.src.length := by omega
    have e' : r.G.src.getD ((C.fst (f + 1) - r.G.i₀).toNat + j) (0, 0) = v := by rw [List.getD_eq_getElem _ _ jl]; exact e
    refine ⟨?_, by rw [← e']; exact (b3 _ jl).1 (by push_cast; omega)⟩
    rcases Nat.eq_zero_or_pos f with rfl | f1
    · rw [H.cut.cuts.2.1.1, ← e', List.getD_eq_getElem _ _ jl]; exact (H.right.srcs.1 _ (List.getElem_mem jl)).1.1
    · obtain ⟨-, b4⟩ := S f f1 hf.le
      have := (b4 _ jl).not.1 (by push_cast; omega)
      rw [e'] at this; omega

theorem grp_fits (H : Setup leg W E h r C Zs) (hl : l = true → leg = true) (hf : f < C.t) : (partG W r C l f).Fits W r.G.I.D₀ r.G := by
  obtain ⟨s1, s2, s3⟩ := slab_in H.cut hf
  have pl := H.right.place
  have R := H.ok.right
  obtain ⟨srcs, where_⟩ := grp_src (W := W) H hl hf
  refine ⟨by rw [partG_eq], by rw [partG_eq]; exact R.seed, by rw [partG_eq]; rfl, ?_, by rw [partG_eq], ⟨fun v hv => ⟨?_, ?_⟩, R.srcs.2.sublist srcs⟩, ?_, fun v hv => ?_⟩
  · rw [partG_eq]; exact ⟨⟨pl.slab.1.trans s1, s3, s2.trans pl.slab.2.2⟩, pl.labels, pl.birth⟩
  · have := where_ v hv; rw [partG_eq]; exact this
  · have := (R.srcs.1 v (srcs.subset hv)).2; rw [partG_eq]; exact this
  · have e : (partG W r C l f).N = r.G.N := by rw [partG_eq]
    rw [e]; exact (Nat.mul_le_mul_left _ srcs.length_le).trans R.few
  · rw [partG_eq] at hv
    unfold toward CalcData.slab at hv
    simp only [ite_true] at hv
    split_ifs at hv with q
    · exact ⟨lt_of_le_of_lt s1 q.1, q.2.1.trans s2, q.2.2⟩
    · cases hv

theorem piece_eq (H : Setup leg W E h r C Zs) (hf : f < C.t) : Zs[f]? = some (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀) := by
  have hz := List.getElem?_eq_getElem (show f < Zs.length by rw [H.cut.len]; exact hf)
  rw [hz, H.cut.pieces f _ hz]

/-- **The parts of a group are right lives of the level below.** -/
theorem grp_sits (H : Setup leg W E h r C Zs) (hl : l = true → leg = true) (hf : f < C.t) : Sits W E (Lv h l) r (partG W r C l f) := by
  refine ⟨H.ok, grp_fits H hl hf, fun k _ => ⟨thin_once _ _ _ fun c hc => H.lv.1 c (List.mem_of_mem_take hc), fun e => ?_, ?_⟩⟩
  · subst e; show (partG W r C false f).src = []; rw [partG_eq]; rfl
  · show (partG W r C l f).Z.length ≤ (partG W r C l f).N.g ^ h
    have s := H.cut.small _ (List.mem_of_getElem? (piece_eq H hf))
    rw [partG_eq]
    refine s.trans ?_
    have g := H.g16
    have m := H.lv.2.2
    rw [H.ok.right.list] at m
    refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
    rw [Nat.succ_mul, ← pow_succ]; dsimp only; omega

/-! ### Sums -/

/-- The events of a part. -/
theorem part_events (H : Setup leg W E h r C Zs) (hl : l = true → leg = true) (hf : f < C.t) (hk : k ≤ r.cs.length) :
    (partLife W r (partG W r C l f) k).events (partCs W r (partG W r C l f) k).length ≤ ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length := by
  have F := grp_fits H hl hf
  have R := part_right H.ok.right F k
  have a := events_own R (k := (partCs W r (partG W r C l f) k).length) le_rfl
  have b := child_date H.ok.right F k
  have q := Place.own_split (W := W) (I := (partG W r C l f).I) (Clock.date_now R (k := (partCs W r (partG W r C l f) k).length) le_rfl).1 b.1
  have e : ((partG W r C l f).I.own W (partG W r C l f).I.D₀ (r.date k)).length = ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length := by rw [partG_eq]; rfl
  rw [a, ← e, show (partG W r C l f).I.own W (partG W r C l f).I.D₀ (r.date k) = _ from q, List.length_append]
  exact Nat.le_add_right _ _

theorem events_le (H : Setup leg W E h r C Zs) (hk : k ≤ r.cs.length) : ∑ f ∈ Finset.range C.t, ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length ≤ r.events k := by
  rw [events_own H.ok.right hk]; exact own_sum H.cut.cuts _

theorem points_le (H : Setup leg W E h r C Zs) : ∑ f ∈ Finset.range C.t, (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀).length ≤ r.G.Z.length := by
  rw [H.ok.right.list, Clock.pts_len]
  simp only [Clock.pts_len]
  exact pop_sum H.cut.cuts _

/-- A source belongs to one group. -/
theorem sources_le (H : Setup true W E h r C Zs) : ∀ s ≤ C.t, ∑ f ∈ Finset.range s, (partG W r C true f).src.length ≤ (C.fst 0 - C.fst s).toNat := by
  have so := (cut_names H.right H.cut).2
  have down : ∀ f < C.t, C.fst (f + 1) ≤ C.fst f := fun f hf => by
    have r1 := so.2.2.1 (f + 1) hf
    have r0 := so.2.2.1 f hf.le
    rcases Nat.eq_zero_or_pos f with rfl | p
    · have := so.1; omega
    · by_contra c
      have x := (so.2.2.2 f p hf.le (C.fst f) r0.1 (by omega)).1 le_rfl
      have y := (so.2.2.2 (f + 1) (by omega) hf (C.fst f) r0.1 (by omega)).2 (x.trans (H.cut.cuts.2.2 f hf))
      omega
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    have ih := ih (by omega)
    have d := down s (by omega)
    have d' := firsts_mono down (Nat.zero_le s) (show s ≤ C.t by omega)
    rw [Finset.sum_range_succ]
    have : (partG W r C true s).src.length ≤ (C.fst s - C.fst (s + 1)).toNat := by rw [partG_eq]; simp only [ite_true, List.length_take]; exact Nat.min_le_left _ _
    omega

end RangeLIS.Short.Fixed
