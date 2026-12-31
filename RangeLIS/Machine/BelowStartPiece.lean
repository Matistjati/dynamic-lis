import RangeLIS.Machine.BelowStartMake
import RangeLIS.Machine.BelowStartPart

/-!
# Start of the n^(4/9) structure: a new small piece, at any moment

* `make_safe`: indices and selectors of one term (`Piece.make`): a high term has its layers, a leg index for each, and the two trees; a short one has a short index and one tree.
* `piece_build`: **a small piece at any spot** (`SpotOk`), with any readers of names (`InkOk`), from any points in the box, in any order. It does not matter when it is built: at the start, for a new epoch, when the clock of a leaf ends, or when a route is cut again.

NOT said: anything about the points in the piece afterwards; the invariants for the later events are in `SizeInside.lean` (`build_aged`), `SizeHighBirth.lean` (`build_near`), `SizePlaced.lean` (`build_small`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowStart

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece Steps WaveLIS BlocksSafe
open DynLIS.CubeBlock (Nums.pt)

variable {σ : Setting} {H : ℕ} {q : Spot} {I : Ink} {D0 : ℤ → ℤ → Prop} {D1 : ℤ → Prop}

/-- The points of a term. -/
def InBox (H : ℕ) (Z : List Point) : Prop := ∀ p ∈ Z, |p.1| ≤ 2 * (H : ℤ) + 2 ∧ |p.2| ≤ 2 * (H : ℤ) + 2

theorem InBox.pt {Z : List Point} (h : InBox H Z) (n : ℕ) : ∀ p ∈ Z, Nums.pt (span H n) p := fun p hp => by
  have := h p hp; have := Int.natCast_nonneg n; unfold span; exact ⟨by omega, by omega⟩

/-- The index of one layer. -/
theorem leg_make (h : SpotOk σ H q) {e : RangeLIS.BelowHalf.Entry} (hl : e.pts.length ≤ 2 * H + 1) (hp : InBox H e.pts) (k : ℕ) {ps : List Point} (l1 : ps.length ≤ 2 * H + 1) (h1 : InBox H ps) :
    C.RangeLIS.BelowHalf.Piece.buildLeg.Safe σ _ _ innerK q e k ps (Own.geo0 σ) (Own.geo1 σ) (Own.geo2 σ) (Own.geo3 σ) (Own.geo4 σ) (Own.geo5 σ) (Own.geo6 σ) (Own.geo7 σ) (Own.geo8 σ) :=
  ⟨fun _ _ _ => setup_ok h, fun _ _ _ => leg_build h.room h.strip (winOf e.term k) (hp.pt _) (h1.pt _) hl l1 h.scale⟩

/-- The selectors of one layer. -/
theorem sel_make (h : SpotOk σ H q) (hI : InkOk σ H I D0 D1) {e : RangeLIS.BelowHalf.Entry} (ht : e.term.In (2 * H + 2)) (hl : e.pts.length ≤ 2 * H + 1) {G : TermGeo ShortX LegX} (hG : IndexSize H q.n 0 G)
    {Ps : Array (List Point)} (hP : ∀ ps ∈ Ps, ps.length ≤ 2 * H + 1 ∧ InBox H ps) (k : ℕ) :
    C.RangeLIS.BelowHalf.Piece.buildSel.Safe σ _ _ innerK q I e G Ps k (Own.geo0 σ) (Own.geo1 σ) (Own.geo2 σ) (Own.geo3 σ) (Own.geo4 σ) (Own.geo5 σ) (Own.geo6 σ) (Own.geo7 σ) (Own.geo8 σ) D0 D1 := by
  obtain ⟨a1, a2⟩ := h.args
  have far := far_pos (σ := σ)
  have b : ∀ p l, Ps.getD k [] = p :: l → (p :: l).length ≤ 2 * H + 1 ∧ InBox H (p :: l) := fun p l e' => by
    rw [Array.getD_eq_getD_getElem?] at e'
    cases o : Ps[k]? with
    | none => rw [o] at e'; simp at e'
    | some x => rw [o] at e'; obtain rfl : x = p :: l := e'; exact hP _ (Array.mem_of_getElem? o)
  have sz : ∀ p l, Ps.getD k [] = p :: l → σ.fits (((toArrayL (p :: l)).val.size : ℤ) - 1) = true := fun p l e' => by
    have := (b p l e').1
    rw [val_toArrayL, List.size_toArray]
    exact wd_fit (by rw [abs_le]; omega)
  refine ⟨?_, ?_, ?_⟩
  · rintro p l e' _ rfl; exact sz p l e'
  · rintro p l e' _ rfl; exact sz p l e'
  · rintro p l e' _ rfl
    obtain ⟨b1, b2⟩ := b p l e'
    have b3 : 1 ≤ (p :: l).length := by simp
    have s : (toArrayL (p :: l)).val.size = (p :: l).length := by rw [val_toArrayL, List.size_toArray]
    generalize ha : (toArrayL (p :: l)).val = ps at s
    have mem : ∀ x ∈ ps, x ∈ p :: l := fun x hx => by rw [← ha, val_toArrayL] at hx; simpa using hx
    obtain ⟨t1, t2, t3, t4⟩ := ht
    have n0 := h.n0; have n1 := h.n1
    refine legs_build (srcL_ok h hI ⟨t1, t2, t3, t4⟩ hG k (by omega) fun x hx => (b2 x (mem x hx)).2) a1 (by omega) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ (by omega) <;> simp only [Spot.frame2, abs_zero]
    · omega
    · omega
    · omega
    · omega
    · omega
    · have : |(ps.size : ℤ) - 1| ≤ 2 * H := by rw [abs_le]; omega
      omega
    · omega
    · omega

/-- **Indices and selectors of one term.** -/
theorem make_safe (h : SpotOk σ H q) (hI : InkOk σ H I D0 D1) {d : ℕ} (hd : (d : ℤ) ≤ Far σ) {e : RangeLIS.BelowHalf.Entry} (ht : e.term.In (2 * H + 2)) (hl : e.pts.length ≤ 2 * H + 1) (hp : InBox H e.pts) :
    C.RangeLIS.BelowHalf.Piece.make.Safe σ _ _ innerK q I d e (Own.geo0 σ) (Own.geo1 σ) (Own.geo2 σ) (Own.geo3 σ) (Own.geo4 σ) (Own.geo5 σ) (Own.geo6 σ) (Own.geo7 σ) (Own.geo8 σ) D0 D1 := by
  obtain ⟨a1, a2⟩ := h.args
  have far := far_pos (σ := σ)
  obtain ⟨f1, f2, -, -, -, f6⟩ := h.facts
  have hs := h.scale
  have ins := make_inside h.strip I d (e := e) (by have := ht.1; have := Int.natCast_nonneg q.n; unfold span; omega) hl (fun p hp' => hp.pt q.n p hp')
  have lay : ∀ ps ∈ (layersS q.B q.ws e.pts).val.2, ps.length ≤ 2 * H + 1 ∧ InBox H ps := fun ps hps =>
    ⟨(layer_length _ _ _ ps hps).trans hl, fun p hp' => hp p (layers_subset hps p hp')⟩
  have top := (layers_count q.B q.ws e.pts).2
  refine ⟨fun _ => ?_, fun _ => nat_fit (by push_cast; omega), ?_, ?_, ?_, fun _ => setup_ok h, fun _ => BlocksSafe.short_build h.room h.strip _ (hp.pt _) hl, ?_⟩
  · exact layers_safe (m := 2 * H + 1) h.bins.2 h.words.2 hl (by push_cast; nlinarith) fun z hz => by have := (hp z hz).2; omega
  · rintro _ _ rfl; exact climb_safe' (by omega) (by push_cast; omega) (by omega)
  · rintro _ _ rfl _ rfl
    exact traverseL_safe σ fun ps hps => leg_make h hl hp _ (lay ps hps).1 (lay ps hps).2
  · rintro hh _ rfl _ rfl _ rfl _ rfl _ rfl
    refine each_safe hd fun k _ => sel_make h hI ht hl ?_ (fun ps hps => lay ps (by rw [val_toArrayL] at hps; simpa using hps)) k
    unfold Piece.make at ins
    rw [if_pos hh] at ins
    exact ins
  · rintro hh _ rfl
    unfold Piece.make at ins
    rw [if_neg hh] at ins
    have n0 := h.n0; have n1 := h.n1
    obtain ⟨t1, t2, t3, t4⟩ := ht
    refine BelowStart.short_build (srcS_ok h hI ⟨t1, t2, t3, t4⟩ ins) a1 (by omega) ⟨?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ (by omega) <;> simp only [Spot.frame] <;> omega

/-- **A new small piece**, at any spot, from any points. -/
theorem piece_build (h : SpotOk σ H q) (hI : InkOk σ H I D0 D1) {Z : List Point} (hz : ∀ z ∈ Z, |z.1| ≤ 2 * (H : ℤ) + 2 ∧ |z.2| ≤ H) (hl : Z.length ≤ 2 * H + 1) :
    C.RangeLIS.BelowHalf.Piece.build.Safe σ _ _ innerK q I Z (Own.geo0 σ) (Own.geo1 σ) (Own.geo2 σ) (Own.geo3 σ) (Own.geo4 σ) (Own.geo5 σ) (Own.geo6 σ) (Own.geo7 σ) (Own.geo8 σ) D0 D1 := by
  obtain ⟨a1, a2⟩ := h.args
  have far := far_pos (σ := σ)
  obtain ⟨f1, f2, -, f4, f5, f6⟩ := h.facts
  have a := abs_le.1 h.a; have b := abs_le.1 h.b
  have hs := h.scale
  -- the count of the terms
  have cnt : 1 + 6 * ((q.b - q.a).toNat + 1) * (2 * H + 1) ^ 2 ≤ 7 * (2 * H + 2) ^ 3 := by
    have : 6 * ((q.b - q.a).toNat + 1) * (2 * H + 1) ^ 2 ≤ 6 * (2 * H + 2) * (2 * H + 2) ^ 2 := by gcongr <;> omega
    have e : 6 * (2 * H + 2) * (2 * H + 2) ^ 2 = 6 * (2 * H + 2) ^ 3 := by ring
    have : 1 ≤ (2 * H + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have cnt' : ((1 + 6 * ((q.b - q.a).toNat + 1) * (2 * H + 1) ^ 2 : ℕ) : ℤ) ≤ Far σ := by
    have : ((_ : ℕ) : ℤ) ≤ _ := Int.ofNat_le.2 cnt
    push_cast at this ⊢
    omega
  obtain ⟨p1, p2, p3⟩ := part_size (H := (H : ℤ)) q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z (by omega) (by omega) fun z hz' => (hz z hz').2
  have p2' : (((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℕ) : ℤ) ≤ Far σ := by
    refine le_trans (Int.ofNat_le.2 (p2.trans ?_)) cnt'
    rw [zero_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)) _
  have w0 : Wd σ (0 : ℤ) := Wd.of (by simp; omega)
  have w1 : Wd σ (((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℕ) : ℤ) := Wd.of (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact p2')
  have w2 : Wd σ (((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℕ) + 1 : ℤ) := by unfold Wd; rw [abs_of_nonneg (by positivity)]; omega
  refine ⟨wd_fit (by rw [abs_le]; omega), nat_fit (by push_cast; omega), ?_, len_ok (by have := h.words.1; omega), ?_, ?_, ?_⟩
  · exact part_safe (m := 2 * H + 1) (H := (H : ℤ)) h.bins.1 h.bins.2 (by omega) (by push_cast; omega) (by omega) (by omega) (by omega) (fun z hz' => ⟨by have := (hz z hz').1; omega, (hz z hz').2⟩) hl (by rw [zero_add]; exact cnt')
  · rintro _ rfl; exact table_start w0 w1
  · rintro _ rfl _ rfl _ rfl
    refine fillAll_safe (table_new w0 w2) fun e he => ?_
    obtain ⟨⟨t1, t2, t3, t4⟩, s, -, -⟩ := p3 e he
    exact make_safe h hI (by rw [val_lenL]; exact h.words.1) ⟨by omega, by omega, by omega, by omega⟩ (s.length_le.trans hl) fun p hp => by have := hz p (s.subset hp); omega
  · rintro _ rfl; exact table_start w0 w1

end RangeLIS.Machine.BelowStart
