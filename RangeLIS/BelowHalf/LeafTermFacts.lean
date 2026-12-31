module

public import RangeLIS.BelowHalf.LeafTermDefs
public import RangeLIS.BelowHalf.FrameCover

/-!
# Range LIS with both operations below `√n`: a leaf during its epoch (facts about the run, without programs)

`C.own en t`: the points of the leaf at the date `t`. `C.calls en r t`: its own phases since `r`.

* `own_turns`, `own_off`: an own phase changes one point, another phase none. `own_slow`: the leaf grows by at most one point in a phase. `calls_next`, `calls_off`.
* `own_holds`: they are the points of a piece. `leafSpot_good`: the numbers of the piece are right.
* **`leaf_covered`**: the certificate of the piece that was installed at `r`, at every date with at most `T` own phases since.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps WaveLIS
open Piece (Spot Covered Turns)
open Odds (gridAt)
open Scale (side)

variable {a c : ℕ}

/-! ### Points of the leaf -/

theorem own_sorted (C : Ctx a c) (en : Entry) (t : ℕ) : Sorted (C.own en t) := sorted_band (C.sorted t) _ _

theorem own_le (C : Ctx a c) (en : Entry) (t : ℕ) : (C.own en t).length ≤ C.n := (List.length_filter_le _ _).trans (C.size t)

theorem mem_own {C : Ctx a c} {en : Entry} {t : ℕ} {z : Point} : z ∈ C.own en t ↔ z ∈ C.pts t ∧ en.term.Sees z.2 := mem_band

theorem own_erase {C : Ctx a c} {en : Entry} {t : ℕ} (z : Point) : band ((C.pts t).erase z) en.term.l en.term.w = (C.own en t).erase z := by
  have nd : ∀ {Z : List Point}, Sorted Z → Z.Nodup := fun h => List.Pairwise.imp (fun h e => by rw [e] at h; exact lt_irrefl _ h) h
  rw [(nd (C.sorted t)).erase_eq_filter, (nd (own_sorted C en t)).erase_eq_filter]
  unfold Ctx.own band
  rw [List.filter_filter, List.filter_filter]
  exact List.filter_congr fun _ _ => Bool.and_comm _ _

/-- **An own phase** changes one point. -/
theorem own_turns {C : Ctx a c} {en : Entry} {t : ℕ} (h : t < C.zs.length) (see : en.term.Sees C.zs[t].head.2) :
    Turns C.zs[t].fill C.zs[t].head (C.own en t) (C.own en (t + 1)) := by
  have nx := C.next h
  unfold Turns
  split_ifs at nx ⊢ with hf
  · exact ⟨mem_own.2 ⟨nx.1, see⟩, by rw [← own_erase, ← nx.2]; rfl⟩
  · exact ⟨mem_own.2 ⟨nx.1, see⟩, by rw [← own_erase, ← nx.2]; rfl⟩

/-- Another phase changes nothing. -/
theorem own_off {C : Ctx a c} {en : Entry} {t : ℕ} (h : t < C.zs.length) (see : ¬ en.term.Sees C.zs[t].head.2) : C.own en (t + 1) = C.own en t := by
  have nx := C.next h
  split_ifs at nx with hf
  · have := own_erase (C := C) (en := en) (t := t + 1) C.zs[t].head
    rw [← nx.2, List.erase_of_not_mem fun m => see (mem_own.1 m).2] at this
    exact this.symm
  · have := own_erase (C := C) (en := en) (t := t) C.zs[t].head
    rw [← nx.2, List.erase_of_not_mem fun m => see (mem_own.1 m).2] at this
    exact this

theorem own_step {C : Ctx a c} {en : Entry} {t : ℕ} (h : t < C.zs.length) : (C.own en (t + 1)).length ≤ (C.own en t).length + 1 := by
  by_cases see : en.term.Sees C.zs[t].head.2
  · have := own_turns h see
    unfold Turns at this
    split_ifs at this
    · rw [this.2, List.length_erase_of_mem this.1]; omega
    · rw [this.2, List.length_erase_of_mem this.1]; omega
  · rw [own_off h see]; omega

/-- **The leaf grows slowly.** -/
theorem own_slow {C : Ctx a c} {en : Entry} {s t : ℕ} (hs : s ≤ t) (ht : t ≤ C.zs.length) : (C.own en t).length ≤ (C.own en s).length + (t - s) := by
  induction t, hs using Nat.le_induction with
  | base => omega
  | succ t hs ih =>
    have := ih (by omega)
    have := own_step (en := en) (show t < C.zs.length by omega)
    omega

/-! ### Own phases -/

theorem calls_zero (C : Ctx a c) (en : Entry) (r : ℕ) : (C.calls en r r).length = 0 := by
  unfold Ctx.calls Odds.between
  rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
  rfl

theorem calls_cut {C : Ctx a c} (en : Entry) {r t : ℕ} (hr : r ≤ t) (h : t < C.zs.length) :
    C.calls en r (t + 1) = C.calls en r t ++ [C.zs[t]].filter fun z => interior (0, en.term.l) (wide C.f, en.term.w) z.head := by
  unfold Ctx.calls Odds.between
  rw [List.take_succ_eq_append_getElem h, List.drop_append_of_le_length (by rw [List.length_take]; omega), List.filter_append]
  rfl

theorem calls_next {C : Ctx a c} (en : Entry) {r t : ℕ} (hr : r ≤ t) (h : t < C.zs.length) : (C.calls en r (t + 1)).length ≤ (C.calls en r t).length + 1 := by
  rw [calls_cut en hr h, List.length_append]
  exact Nat.add_le_add_left (List.length_filter_le _ _) _

theorem calls_off {C : Ctx a c} {en : Entry} {r t : ℕ} (hr : r ≤ t) (h : t < C.zs.length) (see : ¬ en.term.Sees C.zs[t].head.2) : C.calls en r (t + 1) = C.calls en r t := by
  rw [calls_cut en hr h, List.filter_cons_of_neg, List.filter_nil, List.append_nil]
  simp only [WaveLIS.interior, decide_eq_true_eq]
  exact fun hh => see ⟨hh.2.1, hh.2.2.2⟩

/-! ### The piece -/

variable {C : Ctx a c} {s : ℕ} {en : Entry}

/-- What is known about a leaf at its birth. -/
theorem Born.leaf (h : Born C s en) (hk : en.term.kind = .leaf) :
    (0 ≤ en.term.l ∧ en.term.l ≤ en.term.w ∧ en.term.w ≤ 2 * C.n) ∧ en.pts = C.own en s ∧ (C.own en s).length ≤ T⟮side C.n⟯ ^ 2 := by
  obtain ⟨p, hp, he⟩ := h
  have ok := hp.entry en he
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ok.bounds
  exact ⟨⟨b1, by omega, b4⟩, ok.pts, by have := (ok.leaf hk).1; rw [ok.pts] at this; exact this⟩

theorem wide_eq (C : Ctx a c) : wide C.f = ((2 * C.f.length : ℕ) : ℤ) := by unfold wide; push_cast; rfl

theorem leafSpot_good (h : Born C s en) (hk : en.term.kind = .leaf) : (leafSpot C.env en.term).Good := by
  obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := h.leaf hk
  have p : 0 < T⟮side C.n⟯ := by have := Scale.two_le_side C.n; positivity
  constructor <;> simp only [leafSpot_eq, Ctx.env, Env.std]
  · omega
  · omega
  · push_cast; exact ⟨by positivity, by have : (0 : ℤ) ≤ T⟮(side C.n : ℤ)⟯ := by positivity
                                        omega⟩
  · push_cast; exact ⟨h1, h2, by have : (0 : ℤ) ≤ T⟮(side C.n : ℤ)⟯ := by positivity
                                 omega⟩
  · push_cast; positivity

theorem own_holds (t : ℕ) : (leafSpot C.env en.term).Holds (C.own en t) where
  sorted := own_sorted C en t
  heights := (heights_nodup (C.legal.proper C.proper t)).sublist (List.filter_sublist.map _)
  inside z hz := by
    obtain ⟨h1, h2⟩ := mem_own.1 hz
    have := (C.inside t z h1).1
    rw [wide_eq] at this
    exact ⟨this, h2⟩
  size := by
    have := own_le C en t
    simp only [leafSpot_eq, Ctx.env, Env.std]
    omega

theorem span_own (t : ℕ) : Odds.span (gridAt C.n C.f C.zs false t) 0 (wide C.f) en.term.l en.term.w = C.own en t := by
  refine List.filter_congr fun z hz => decide_eq_decide.2 ?_
  have := (C.inside t z hz).1
  constructor
  · exact fun h => ⟨h.2.1, h.2.2.2⟩
  · exact fun h => ⟨this.1, h.1, this.2, h.2⟩

/-- **The certificate**, as long as there were at most `T` own phases since the installation. -/
theorem leaf_covered (h : Born C s en) (hk : en.term.kind = .leaf) {r t : ℕ} (hr : r ≤ t) (ht : t ≤ C.zs.length) (calm : (C.calls en r t).length ≤ T⟮side C.n⟯) :
    Covered (leafSpot C.env en.term) (C.own en r) (C.own en t) := by
  obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := h.leaf hk
  have p : 0 < T⟮side C.n⟯ := by have := Scale.two_le_side C.n; positivity
  have w : ((leafSpot C.env en.term).x₁) = wide C.f := (wide_eq C).symm
  have := C.covered false hr ht (q := leafSpot C.env en.term) rfl (by rw [leafSpot_eq]; exact p) rfl ⟨le_rfl, by rw [w, wide_eq]; exact Int.natCast_nonneg _, w.le⟩ ⟨h1, h2, h3⟩ (by rw [w, leafSpot_eq]; exact calm)
  rw [w] at this
  change Covered _ (Odds.span _ 0 (wide C.f) en.term.l en.term.w) (Odds.span _ 0 (wide C.f) en.term.l en.term.w) at this
  rwa [span_own, span_own] at this

/-- The score of a pair of the leaf is the one of its points. -/
theorem own_score (t : ℕ) {i j : ℤ} (hi : en.term.l ≤ i) (hj : j ≤ en.term.w) : strip (C.own en t) 0 (wide C.f) i j = C.H t i j := strip_band hi hj

end RangeLIS.BelowHalf.Frame
