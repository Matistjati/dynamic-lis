import RangeLIS.PaperText.QSpec
import RangeLIS.PaperText.LHigh

/-!
# The small pieces for the outer rectangles, with free sizes, and what is known at a birth

* `kitU O env`: `kitE` (`LOps.lean`) with pieces of `S²` slots and `Õ(S)` steps for an event, where `S` is the given number (`env.R` in `C.par`), and not `R⁴`.
* `kitU_eq`: it is the kit of the contract `kitO_good` (`LRow.lean`), for `C.S` and the random numbers of the run.  `S_grid`, `xP_free`: the other two conditions on the sizes of a route.
* `Born.ok`, `.view`, `.span`, `.size`, `.top`: the facts of the library about a term at its birth, for the scale `H = S R²` and the cutoff `S²`.
* **`Born.many`, `Born.two`**: a rectangle belongs to a node with more than `S²` points; so `S² < n` and **`R ≥ 2`** if there is a rectangle at all.  (`Sized` has only `1 ≤ R`.)
* `Born.pts`: the points that a rectangle gets, with slots in steps of one (`LHist.lean`).
-/

namespace RangeLIS.PaperText.Below.Trade
open Finset RangeLIS.Steps RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf (Entry Kind Part IsPart TermOk strip wide band perNode)
open RangeLIS.BelowHalf.Piece (PieceOps PieceInv PieceGood)
open RangeLIS.BelowHalf.Frame (Env Ctx)
open RangeLIS.BelowHalf.Odds (gridN)

variable {ι γ τ ν : Type} {a c : ℕ} {C : Run a c} {s : ℕ} {en : Entry}

/-- The small pieces of the text, with at most `S²` slots; `S` is the given number, the field `R` of `env`. -/
def kitU (O : PieceOps ι γ τ ν) (env : Env) := kitG O (gridN env.n) env.R env.ws

theorem kitU_eq (O : PieceOps ι γ τ ν) (C : Run a c) : kitU O C.par = kitO O (gridN C.n) C.S (chiOf C.ws) := by
  unfold kitU
  rw [ofFn_chi]; rfl

theorem lastS_par (C : Run a c) : lastS C.par = (xP C.toCtx : ℕ) := by
  unfold lastS xP
  exact congrArg Nat.cast (Nat.mul_div_cancel_left C.f.length (by norm_num))

/-! ### Sizes -/

theorem S_one (C : Run a c) : 1 ≤ C.S := by have := C.fit.two; omega

theorem S_grid (C : Run a c) : C.S ≤ gridN C.n := by have := C.fit.le; unfold gridN; omega

/-- **`X ≤ 12 R S²`** ("Since `X ≤ 12n`"). -/
theorem xP_free (C : Run a c) : ((xP C.toCtx : ℕ) : ℤ) ≤ 12 * (sizeR C.n C.S * C.S ^ 2 : ℕ) := by
  have h1 := C.width
  have h2 := C.sized.wide
  unfold xP
  exact_mod_cast (by omega : C.f.length ≤ 12 * (sizeR C.n C.S * C.S ^ 2))

/-! ### At a birth -/

theorem Born.ok (h : Born C s en) : TermOk (strip (C.pts s) 0 (wide C.f)) 256 (sizeH C.n C.S) (C.S * C.S) 0 (2 * C.n) (C.pts s) en := by
  obtain ⟨p, hp, he⟩ := h
  exact hp.entry en he

theorem Born.view (h : Born C s en) : en.pts = C.view false en.term.l en.term.w s := by rw [h.ok.pts, C.view_band]

theorem Born.span (h : Born C s en) : 0 ≤ en.term.l ∧ en.term.l ≤ en.term.w ∧ en.term.w ≤ 2 * C.n := by
  have := h.ok.bounds; omega

theorem Born.top (h : Born C s en) : en.term.w ≤ (nY C.toCtx : ℕ) := by rw [nY_eq]; exact h.span.2.2

theorem Born.size (h : Born C s en) : en.pts.length ≤ C.n := by
  rw [h.ok.pts]; exact (List.length_filter_le _ _).trans (C.size s)

/-- A term that is not a leaf belongs to a node with more than `P` points. -/
theorem part_many {Z : List WaveLIS.Point} {x₀ x₁ : ℤ} {B V P Q : ℕ} {l r : ℤ} {p : Part} (h : IsPart Z x₀ x₁ B V P Q l r p) : ∀ e ∈ p.entries, e.term.kind ≠ .leaf → P < Z.length := by
  induction h with
  | leaf _ h1 _ _ => intro e he hk; rw [List.mem_singleton.1 he, h1] at hk; exact absurd rfl hk
  | node _ h1 _ _ _ _ _ _ _ => intro e _ _; exact h1.trans_le (List.length_filter_le _ _)

theorem Born.many (h : Born C s en) (hk : en.term.kind ≠ .leaf) : C.S * C.S < (C.pts s).length := by
  obtain ⟨p, hp, he⟩ := h
  exact part_many hp en he hk

/-- **If there is a rectangle then `R ≥ 2`.** -/
theorem Born.two (h : Born C s en) (hk : en.term.kind ≠ .leaf) : 2 ≤ sizeR C.n C.S := by
  have h1 := (h.many hk).trans_le (C.size s)
  have h2 := C.sized.wide
  by_contra hR
  have : sizeR C.n C.S * C.S ^ 2 ≤ 1 * C.S ^ 2 := Nat.mul_le_mul_right _ (by omega)
  rw [pow_two] at this h2
  omega

theorem Born.wide_pos (h : Born C s en) (hk : en.term.kind ≠ .leaf) : 0 < wide C.f := by
  obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt (h.many hk))
  have := (C.inside s z hz).1; omega

/-- There is a slot. -/
theorem Born.slot (h : Born C s en) (hk : en.term.kind ≠ .leaf) : (0 : ℤ) < (xP C.toCtx : ℕ) := by
  have wp := h.wide_pos hk
  rw [← wX_eq, wX_two] at wp; push_cast at wp; omega

/-- The points that the partition hands to a term: those of its span, by slots. -/
theorem Born.ptsF (h : Born C s en) : en.pts = pl ((ptsF C.toCtx s).filter fun p => en.term.l < p.2 ∧ p.2 ≤ en.term.w) := by
  rw [h.ok.pts]
  refine sorted_ext ((C.sorted s).filter _) (pl_sorted ((ptsF_one C.toCtx s).slotInj.subset (filter_subset _ _))) fun p => ?_
  rw [band, List.mem_filter, mem_pl, mem_filter, Below.ptsF, List.mem_toFinset, decide_eq_true_eq]

/-- The points that a rectangle gets, with halved slots. -/
theorem Born.pts (h : Born C s en) : en.pts.map half = pl ((ptsP C.toCtx s).filter fun p => en.term.l < p.2 ∧ p.2 ≤ en.term.w) := by
  have e := h.ptsF
  have ev : ∀ p ∈ en.pts, 2 ∣ p.1 := fun p hp => by rw [e, mem_pl] at hp; exact even_pts C.toCtx s (mem_filter.1 hp).1
  have srt : WaveLIS.Sorted en.pts := by rw [e]; exact pl_sorted ((ptsF_one C.toCtx s).slotInj.subset (filter_subset _ _))
  refine sorted_ext ?_ (pl_sorted ((ptsP_one C.toCtx s).slotInj.subset (filter_subset _ _))) fun p => ?_
  · unfold WaveLIS.Sorted at srt ⊢
    rw [List.pairwise_map]
    refine srt.imp_of_mem fun {p q} hp hq h => ?_
    have a1 := ev p hp; have a2 := ev q hq
    change p.1 / 2 < q.1 / 2; omega
  · rw [List.mem_map, mem_pl, mem_filter]
    simp only [e, mem_pl, mem_filter, ptsP, mem_image]
    constructor
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨q, h1, rfl⟩, h2⟩
    · rintro ⟨⟨q, h1, rfl⟩, h2⟩; exact ⟨q, ⟨h1, h2⟩, rfl⟩

end RangeLIS.PaperText.Below.Trade
