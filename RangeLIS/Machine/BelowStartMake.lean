import RangeLIS.Machine.BelowStartTwo
import RangeLIS.Machine.BelowStartLayers

/-!
# Start of the n^(4/9) structure: indices and selectors of one term of a small piece

`SpotOk σ H q`: a place for a small piece of the lower level, with coordinates up to `H` (`2 H + 2` for the columns) and at most `2 H + 1` points. The machine is asked for a room for the indices of the pieces K8 and K9 (`BlocksClaims.lean`), and the random words have to fit.
`InkOk σ H I D0 D1`: the readers of the names of the piece: their values are at most `Far σ`, and they may be asked at names and thresholds up to `2 H + 4`. A leaf has readers without conditions, the piece of a route reads vectors.

`make_safe`: the condition of `Piece.make` (indices and selectors of one term) for any such spot, readers and entry: a high term (layers, a leg index for each, its two trees) and a short one.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowStart

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece Steps WaveLIS BlocksSafe
open DynLIS.CubeBlock (Nums.pt)
open DynLIS.CubeBlock.K9 (grown)

/-- The bound for the numbers of an index (`SizeFace.lean`). -/
local notation "capK" => DynLIS.CubeBlock.K9.cap

variable {σ : Setting} {H : ℕ} {q : Spot} {I : Ink} {D0 : ℤ → ℤ → Prop} {D1 : ℤ → Prop} {G : TermGeo ShortX LegX}

/-- **A place for a small piece.** -/
structure SpotOk (σ : Setting) (H : ℕ) (q : Spot) : Prop where
  room : Room σ (capK (span H q.n) (2 * H + 1)) (4 * ((2 * H + 1 : ℕ) : ℤ))
  strip : DynLIS.CubeBlock.K9.Room (span H q.n) q.n q.x₀ q.x₁
  a : |q.a| ≤ H
  b : |q.b| ≤ H
  n0 : |q.n0| ≤ 2 * H + 2
  n1 : |q.n1| ≤ 2 * H + 2
  bins : 1 ≤ q.B ∧ q.B ≤ 2 ^ 10
  scale : (q.T : ℤ) ≤ capK (span H q.n) (2 * H + 1)
  words : (q.ws.length : ℤ) ≤ Far σ ∧ ∀ w ∈ q.ws, (w : ℤ) ≤ Far σ

/-- The readers of the names. -/
structure InkOk (σ : Setting) (H : ℕ) (I : Ink) (D0 : ℤ → ℤ → Prop) (D1 : ℤ → Prop) : Prop where
  near : ∀ i t : ℤ, |(I.wt i t).val| ≤ Far σ
  wt : ∀ i t : ℤ, |i| ≤ 2 * H + 4 → |t| ≤ 2 * H + 4 → D0 i t
  low : ∀ i : ℤ, |i| ≤ 2 * H + 4 → D1 i

/-- What `omega` needs. -/
theorem SpotOk.facts (h : SpotOk σ H q) : 280 * (2 * (H : ℤ) + 2) ^ 3 ≤ capK (span H q.n) (2 * H + 1) ∧ 2 ^ 20 * capK (span H q.n) (2 * H + 1) ≤ Far σ ∧
    40 * (capK (span H q.n) (2 * H + 1) + 1) ^ 2 * (grown (span H q.n) (2 * H + 1) 0 + 1) ≤ Far σ ∧ 2 * (H : ℤ) + 2 ≤ (2 * (H : ℤ) + 2) ^ 3 ∧ (2 * (H : ℤ) + 2) ^ 2 ≤ (2 * (H : ℤ) + 2) ^ 3 ∧
    span H q.n ≤ capK (span H q.n) (2 * H + 1) := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.room.lin
  have h0 : (0 : ℤ) ≤ H := Int.natCast_nonneg H
  have h1 : 2 * (H : ℤ) + 2 ≤ span H q.n := by have := Int.natCast_nonneg q.n; unfold span; omega
  have h2 : (2 * (H : ℤ) + 2) ^ 2 ≤ span H q.n ^ 2 := pow_le_pow_left₀ (by omega) h1 2
  have h3 : grown (span H q.n) (2 * H + 1) 0 = 4 * ((2 * H + 1 : ℕ) : ℤ) := by simp [grown]
  have h4 : (1 : ℤ) ≤ 2 * H + 2 := by omega
  refine ⟨?_, by omega, ?_, ?_, ?_, ?_⟩
  · unfold DynLIS.CubeBlock.K9.cap
    calc 280 * (2 * (H : ℤ) + 2) ^ 3 = 280 * (2 * (H : ℤ) + 2) * (2 * (H : ℤ) + 2) ^ 2 := by ring
      _ ≤ 280 * (2 * (H : ℤ) + 2) * span H q.n ^ 2 := by gcongr
      _ = _ := by push_cast; ring
  · rw [h3]
    have : (0 : ℤ) ≤ (capK (span H q.n) (2 * H + 1) + 1) ^ 2 * (4 * ((2 * H + 1 : ℕ) : ℤ) + 1) := by positivity
    linarith
  · nlinarith [mul_le_mul h4 h4 (by omega) (by omega)]
  · nlinarith [mul_le_mul h4 h4 (by omega) (by omega), sq_nonneg (2 * (H : ℤ) + 2)]
  · unfold DynLIS.CubeBlock.K9.cap
    have p : span H q.n ≤ span H q.n ^ 2 := by nlinarith
    have : (0 : ℤ) ≤ ((2 * H + 1 : ℕ) : ℤ) * span H q.n ^ 2 := by positivity
    nlinarith

/-- The domains of the indices, and the frame of the strip. -/
theorem setup_ok (h : SpotOk σ H q) : σ.fits (q.x₁ - q.x₀) = true ∧ σ.fits ((q.n + 1 : ℕ) : ℤ) = true := by
  have h1 := h.strip.wide; have h2 := h.strip.num
  have f := h.facts.2.1
  have c := h.facts.2.2.2.2.2
  have := far_pos (σ := σ)
  exact ⟨wd_fit (by omega), nat_fit (by push_cast; omega)⟩

/-! ### Reading a new index -/

/-- The room of a new index. -/
theorem SpotOk.new (h : SpotOk σ H q) : Room σ (capK (span H q.n) (2 * H + 1)) (grown (span H q.n) (2 * H + 1) 0) := by
  have h3 : grown (span H q.n) (2 * H + 1) 0 = 4 * ((2 * H + 1 : ℕ) : ℤ) := by simp [grown]
  rw [h3]; exact h.room

theorem leg_far (h : SpotOk σ H q) {s : LegX} (hs : DynLIS.CubeBlock.K9.Leg (span H q.n) (2 * H + 1) 0 s) (t : ℕ) (i : ℤ) : |((innerK.legs q).readF s t i).val| ≤ Far σ ∧ |((innerK.legs q).readB s t i).val| ≤ Far σ := by
  obtain ⟨h1, h2⟩ := leg_near (T := q.T) (n := q.n) (l := q.x₀) (r := q.x₁) hs t i
  have f := h.facts.2.2.1
  have : (0 : ℤ) ≤ (capK (span H q.n) (2 * H + 1) + 1) ^ 2 * (grown (span H q.n) (2 * H + 1) 0 + 1) := (abs_nonneg _).trans h1
  exact ⟨h1.trans (by linarith), h2.trans (by linarith)⟩

theorem eyeS_ok (h : SpotOk σ H q) (hG : IndexSize H q.n 0 G) (z x : ℤ) : C.RangeLIS.BelowHalf.Piece.TermGeo.eyeS.Safe σ _ _ innerK q G z x (Own.geo0 σ) (Own.geo1 σ) (Own.geo2 σ) (Own.geo3 σ) (Own.geo4 σ) (Own.geo5 σ) (Own.geo6 σ) (Own.geo7 σ) (Own.geo8 σ) ∧
    |(G.eyeS innerK q z x).val| ≤ Far σ := by
  refine ⟨⟨fun _ _ => setup_ok h, ?_⟩, ?_⟩
  · rintro s rfl; exact short_read h.new h.strip hG z x
  · cases G with
    | high Ls => simp only [TermGeo.eyeS, val_pure, abs_zero]; have := far_pos (σ := σ); omega
    | short s => exact (short_near h.strip hG z x).trans h.facts.2.2.1

theorem eyeA_ok (h : SpotOk σ H q) (hG : IndexSize H q.n 0 G) (k : ℕ) (z p : ℤ) : C.RangeLIS.BelowHalf.Piece.TermGeo.eyeA.Safe σ _ _ innerK q G k z p (Own.geo0 σ) (Own.geo1 σ) (Own.geo2 σ) (Own.geo3 σ) (Own.geo4 σ) (Own.geo5 σ) (Own.geo6 σ) (Own.geo7 σ) (Own.geo8 σ) ∧
    |(G.eyeA innerK q k z p).val| ≤ Far σ := by
  refine ⟨⟨fun _ _ _ _ _ _ => setup_ok h, ?_⟩, ?_⟩
  · rintro Ls rfl _ hk s rfl; exact leg_front (T := q.T) h.new h.strip (hG k s (by simp [Array.getD_eq_getD_getElem?, hk])) _ _
  · have := far_pos (σ := σ)
    cases G with
    | short s => simp only [TermGeo.eyeA, val_pure, abs_zero]; omega
    | high Ls =>
      simp only [TermGeo.eyeA]
      split
      · rename_i s hk; exact (leg_far h (hG k s (by simp [Array.getD_eq_getD_getElem?, hk])) _ _).1
      · simp only [val_pure, abs_zero]; omega

theorem eyeB_ok (h : SpotOk σ H q) (hG : IndexSize H q.n 0 G) (k : ℕ) {p : ℤ} (hp : |p| ≤ Far σ) (x : ℤ) : C.RangeLIS.BelowHalf.Piece.TermGeo.eyeB.Safe σ _ _ innerK q G k p x (Own.geo0 σ) (Own.geo1 σ) (Own.geo2 σ) (Own.geo3 σ) (Own.geo4 σ) (Own.geo5 σ) (Own.geo6 σ) (Own.geo7 σ) (Own.geo8 σ) := by
  refine ⟨fun _ _ _ _ _ _ => setup_ok h, ?_⟩
  rintro Ls rfl _ hk s rfl
  exact leg_back (T := q.T) h.new h.strip (hG k s (by simp [Array.getD_eq_getD_getElem?, hk])) (by have := far_pos (σ := σ); rw [abs_le] at hp; omega) _

theorem eyeB_near (h : SpotOk σ H q) (hG : IndexSize H q.n 0 G) (k : ℕ) (p x : ℤ) : |(G.eyeB innerK q k p x).val| ≤ Far σ := by
  have := far_pos (σ := σ)
  cases G with
  | short s => simp only [TermGeo.eyeB, val_pure, abs_zero]; omega
  | high Ls =>
    simp only [TermGeo.eyeB]
    split
    · rename_i s hk; exact (leg_far h (hG k s (by simp [Array.getD_eq_getD_getElem?, hk])) _ _).2
    · simp only [val_pure, abs_zero]; omega

/-! ### The readers of the selectors -/

/-- The bound for the arguments of all readers. -/
theorem SpotOk.args (h : SpotOk σ H q) : 2 * (H : ℤ) + 4 ≤ Far σ ∧ (2 * (H : ℤ) + 2) ^ 2 ≤ Far σ := by
  obtain ⟨f1, f2, -, f4, f5, -⟩ := h.facts
  constructor <;> omega

theorem term_near {t : Term} (ht : t.In (2 * H + 2)) (z : ℤ) : -(2 * (H : ℤ) + 4) ≤ max t.v z ∧ (|z| ≤ 2 * H + 4 → max t.v z ≤ 2 * H + 4) := by
  have := abs_le.1 ht.2.2.1
  exact ⟨by omega, fun h => by have := abs_le.1 h; omega⟩

/-- The readers of a short term. -/
theorem srcS_ok (h : SpotOk σ H q) (hI : InkOk σ H I D0 D1) {t : Term} (ht : t.In (2 * H + 2)) (hG : IndexSize H q.n 0 G) :
    SrcOk (srcS innerK q I t G) (2 * H + 4) (Far σ) (Far σ) D0 D1 (fun z x => True → C.RangeLIS.BelowHalf.Piece.TermGeo.eyeS.Safe σ _ _ innerK q G z x (Own.geo0 σ) (Own.geo1 σ) (Own.geo2 σ) (Own.geo3 σ) (Own.geo4 σ) (Own.geo5 σ) (Own.geo6 σ) (Own.geo7 σ) (Own.geo8 σ))
      (fun _ => True) where
  small := ⟨fun i z => hI.near i z, fun z x => (eyeS_ok h hG z x).2, fun z => (term_near ht z).1⟩
  adm z := (term_near ht z).2
  dF i z hi hz := hI.wt i z hi hz
  dl i hi := hI.low i hi
  dM z x _ _ _ := (eyeS_ok h hG z x).1
  da _ _ := trivial

/-- The readers of a layer with the marks `ps`. -/
theorem srcL_ok (h : SpotOk σ H q) (hI : InkOk σ H I D0 D1) {t : Term} (ht : t.In (2 * H + 2)) (hG : IndexSize H q.n 0 G) (k : ℕ) {ps : Array Point} (hs : ps.size ≤ 2 * H + 1) (hp : ∀ p ∈ ps, |p.2| ≤ 2 * H + 2) :
    LayOk (srcL innerK q I t G k ps) (2 * H + 4) (Far σ) (Far σ) (Far σ) D0 D1
      (fun z p => True → C.RangeLIS.BelowHalf.Piece.TermGeo.eyeA.Safe σ _ _ innerK q G k z p (Own.geo0 σ) (Own.geo1 σ) (Own.geo2 σ) (Own.geo3 σ) (Own.geo4 σ) (Own.geo5 σ) (Own.geo6 σ) (Own.geo7 σ) (Own.geo8 σ))
      (fun x => C.DynLIS.CubeBlock.K3.first.Safe σ 0 ((ps.size : ℤ) - 1) (fun p => do let y ← (return (ps.getD p.toNat (0, 0)).2); return decide (x ≤ y)) fun _ => True)
      (fun p x => True → C.RangeLIS.BelowHalf.Piece.TermGeo.eyeB.Safe σ _ _ innerK q G k p x (Own.geo0 σ) (Own.geo1 σ) (Own.geo2 σ) (Own.geo3 σ) (Own.geo4 σ) (Own.geo5 σ) (Own.geo6 σ) (Own.geo7 σ) (Own.geo8 σ))
      (fun _ => True) := by
  obtain ⟨a1, a2⟩ := h.args
  have far := far_pos (σ := σ); have top := far_top σ
  have up : ∀ z, 0 ≤ ((srcL innerK q I t G k ps).up z).val ∧ ((srcL innerK q I t G k ps).up z).val ≤ ps.size := fun z => by
    have := DynLIS.CubeBlock.K3.first_near (fun p => do let y ← (return (ps.getD p.toNat (0, 0)).2); return decide (z ≤ y)) 0 ((ps.size : ℤ) - 1)
    simp only [srcL, Sel.legSrc]
    omega
  have mark : ∀ k, |(ps.getD k (0, 0)).2| ≤ 2 * (H : ℤ) + 2 := fun k => by
    rw [Array.getD_eq_getD_getElem?]
    cases e : ps[k]? with
    | none => simp; omega
    | some p => exact hp p (Array.mem_of_getElem? e)
  refine ⟨⟨⟨fun i z => hI.near i z, fun z x => (eyeA_ok h hG k z x).2, fun z => ?_⟩, fun z _ => ?_, fun i z hi hz => hI.wt i z hi hz, fun i hi => hI.low i hi, fun z x _ _ _ => (eyeA_ok h hG k z x).1, fun z _ => ?_⟩,
    fun z x => eyeB_near h hG k z x, fun z => ?_, fun z x hz _ _ => eyeB_ok h hG k (hz.trans a1) x, fun _ _ => trivial⟩
  · have := (up z).1; simp only [Sel.Layer.src1]; omega
  · have := (up z).2; simp only [Sel.Layer.src1]; omega
  · exact first_safe (B := Far σ) (by omega) (by simp; omega) (by rw [abs_le]; omega) fun _ _ _ => trivial
  · have m := abs_le.1 (mark z.toNat); have v := abs_le.1 ht.2.2.1
    simp only [srcL, Sel.legSrc, val_bind, val_pure]
    rw [abs_le]; omega

end RangeLIS.Machine.BelowStart
