import RangeLIS.PaperText.EScores
import RangeLIS.PaperText.EMaxima

/-!
# `E*.lean`, part 4: `lem:event-mask` (a section of an earlier version of the text, "Patches")

All three cases of `eq:cases` are one lemma, `byPatch_of`: rows and columns are vertices that go from south-east to north-west, and a pair is feasible if the first vertex is `≤` the
second one. The proof uses `ch_box`, which is the library theorem `WaveLIS.point_box`; the text uses `lem:one-point` for the staircases instead.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

open WaveLIS (NW)

theorem byPatch_of {F : Frame} {U V : ℤ → Pt} (hU : ∀ s s', F.Row s → F.Row s' → s ≤ s' → NW (U s) (U s')) (hV : ∀ z z', F.Col z → F.Col z' → z ≤ z' → NW (V z) (V z'))
    (hf : ∀ s z, F.Feas s z ↔ F.Row s ∧ F.Col z ∧ U s ≤ V z) {P : Finset Pt} (hP : OnePer P) (cs : Pt) :
    F.ByPatch (fun s z => (ch P (U s) (V z) : ℤ)) fun s z => (ch (P.erase cs) (U s) (V z) : ℤ) := by
  have cross : ∀ Q : Finset Pt, OnePer Q → F.Crossing fun s z => (ch Q (U s) (V z) : ℤ) := by
    intro Q hQ i i' j j' hi hj h1 h2
    have r1 := hU i i' h1.1 h2.1 hi.le
    have r2 := hV j j' h2.2.1 h1.2.1 hj.le
    obtain ⟨⟨a, b⟩, c⟩ := ch_monge hQ r1.1 r1.2 r2.1 r2.2 ((hf i' j).1 h2).2.2 ((hf i j').1 h1).2.2
    exact ⟨(hf i j).2 ⟨h1.1, h2.2.1, a⟩, (hf i' j').2 ⟨h2.1, h1.2.1, b⟩, by beta_reduce; exact_mod_cast c⟩
  refine ⟨fun s z _ => ?_, cross P hP, cross _ (hP.erase cs), ?_⟩
  · have := ch_erase hP cs (U s) (V z)
    omega
  · rintro s z s' z' ⟨f1, h1⟩ ⟨f2, h2⟩ hs hz x y x1 x2 y1 y2
    have hx : F.Row x := ⟨f1.1.1.trans x1, x2.trans f2.1.2⟩
    have hy : F.Col y := ⟨f1.2.1.1.trans y1, y2.trans f2.2.1.2⟩
    have g := ch_box hP (Int.ofNat_lt.1 h1) (Int.ofNat_lt.1 h2) (hU s x f1.1 hx x1) (hU x s' hx f2.1 x2) (hV z y f1.2.1 hy y1) (hV y z' hy f2.2.1 y2)
    have c := ch_gain hP g
    exact ⟨(hf x y).2 ⟨hx, hy, ⟨c.1.1.le.trans c.2.1, c.1.2.le.trans c.2.2⟩⟩, Int.ofNat_lt.2 g⟩

/-! ### The three frames -/

theorem mono_transfer (n : ℤ) : (fTransfer n).Mono := fun _ _ _ _ h => h

theorem full_transfer (n : ℤ) : (fTransfer n).Full :=
  ⟨fun s hs => ⟨n, hs, ⟨hs.1.trans hs.2, le_rfl⟩, hs.2⟩, fun z hz => ⟨z, hz, hz, le_rfl⟩⟩

theorem mono_second {n r : ℤ} {p : ℤ → Pt} (hp : Anti r p) : (fSecond n r p).Mono := fun s s' h h' hs => by
  rcases hs.eq_or_lt with rfl | hs
  · exact le_rfl
  · exact (hp.up s s' h.1 hs h'.2).le

private theorem first_mem (r : ℤ) (p : ℤ → Pt) (s : ℤ) : let S := {i | 1 ≤ i ∧ i ≤ r ∧ s ≤ (p i).2} ∪ {r + 1}
    sInf S ∈ S ∧ BddBelow S := by
  intro S
  have b : BddBelow S := ⟨min 1 (r + 1), by
    rintro i (h | h)
    · exact (min_le_left _ _).trans h.1
    · rw [Set.mem_singleton_iff.1 h]; exact min_le_right _ _⟩
  exact ⟨Int.csInf_mem ⟨r + 1, Or.inr rfl⟩ b, b⟩

theorem mono_first (n r : ℤ) (p : ℤ → Pt) : (fFirst n r p).Mono := fun s s' _ _ hs => by
  refine csInf_le_csInf (first_mem r p s).2 ⟨r + 1, Or.inr rfl⟩ (Set.union_subset_union_left _ ?_)
  exact fun i hi => ⟨hi.1, hi.2.1, hs.trans hi.2.2⟩

/-- "feasible if `s ≤ (p_i)₂`": the frame of the first legs is the one of the text. -/
theorem feas_first {n r : ℤ} {p : ℤ → Pt} (hp : Anti r p) (s i : ℤ) : (fFirst n r p).Feas s i ↔ (0 ≤ s ∧ s ≤ n) ∧ (1 ≤ i ∧ i ≤ r) ∧ s ≤ (p i).2 := by
  refine and_congr_right fun _ => and_congr_right fun hi => ⟨fun h => ?_, fun h => ?_⟩
  · have h : sInf ({i | 1 ≤ i ∧ i ≤ r ∧ s ≤ (p i).2} ∪ {r + 1}) ≤ i := h
    have hi : 1 ≤ i ∧ i ≤ r := hi
    rcases (first_mem r p s).1 with m | m
    · obtain ⟨m1, _, m3⟩ := m
      rcases h.eq_or_lt with e | l
      · rw [e] at m3; exact m3
      · exact m3.trans (hp.up _ _ m1 l hi.2).le
    · rw [Set.mem_singleton_iff.1 m] at h
      omega
  · exact csInf_le (first_mem r p s).2 (Or.inl ⟨hi.1, hi.2, h⟩)

/-! ### `lem:event-mask` -/

/-- **`lem:event-mask`**, transfer (a section of an earlier version of the text, "Patches"): "If a point `c*` appears or disappears, then the scores of `eq:cases` change by a patch, with `↑` for the state with `c*`."
`P` is the state with `c*`, `P.erase c*` the one without. Difference: none. (`a ≤ b`: the slab may be empty. The heights of the points need not be in `1 … n`.) -/
theorem _root_.RangeLIS.PaperText.lem_event_mask_a {n a b : ℤ} (hab : a ≤ b) {P : Finset Pt} (hP : OnePer P) {cs : Pt} (_ : cs ∈ P) :
    (fTransfer n).ByPatch (sTransfer P a b) (sTransfer (P.erase cs) a b) :=
  byPatch_of (U := fun s => (a, s)) (V := fun z => (b, z)) (fun _ _ _ _ h => ⟨le_rfl, h⟩) (fun _ _ _ _ h => ⟨le_rfl, h⟩)
    (fun _ _ => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ⟨hab, h⟩, fun h => h.2⟩) hP cs

/-- **`lem:event-mask`**, first legs. The pivots are vertices of the slab, an antichain by increasing heights. They need not be points of `P`. Difference: none. -/
theorem _root_.RangeLIS.PaperText.lem_event_mask_b {n a r : ℤ} {p : ℤ → Pt} (hp : Anti r p) (hs : ∀ i, 1 ≤ i → i ≤ r → a ≤ (p i).1) {P : Finset Pt} (hP : OnePer P)
    {cs : Pt} (_ : cs ∈ P) : (fFirst n r p).ByPatch (sFirst P a p) (sFirst (P.erase cs) a p) :=
  byPatch_of (U := fun s => (a, s)) (V := p) (fun _ _ _ _ h => ⟨le_rfl, h⟩)
    (fun _ _ h h' hz => ⟨hp.west h.1 hz h'.2, (hz.eq_or_lt).elim (fun e => e ▸ le_rfl) fun l => (hp.up _ _ h.1 l h'.2).le⟩)
    (fun s i => (feas_first hp s i).trans (and_congr_right fun _ => and_congr_right fun hi => ⟨fun h => ⟨hs i hi.1 hi.2, h⟩, fun h => h.2⟩)) hP cs

/-- **`lem:event-mask`**, second legs. Difference: none. -/
theorem _root_.RangeLIS.PaperText.lem_event_mask_c {n b r : ℤ} {p : ℤ → Pt} (hp : Anti r p) (hs : ∀ i, 1 ≤ i → i ≤ r → (p i).1 ≤ b) {P : Finset Pt} (hP : OnePer P)
    {cs : Pt} (_ : cs ∈ P) : (fSecond n r p).ByPatch (sSecond P b p) (sSecond (P.erase cs) b p) :=
  byPatch_of (U := p) (V := fun z => (b, z))
    (fun _ _ h h' hz => ⟨hp.west h.1 hz h'.2, (hz.eq_or_lt).elim (fun e => e ▸ le_rfl) fun l => (hp.up _ _ h.1 l h'.2).le⟩) (fun _ _ _ _ h => ⟨le_rfl, h⟩)
    (fun i _ => and_congr_right fun hi => and_congr_right fun _ => ⟨fun h => ⟨hs i hi.1 hi.2, h⟩, fun h => h.2⟩) hP cs

/-- the hypotheses are possible: two pivots, three points -/
example : Anti 2 (fun i => if i = 1 then (3, 1) else (1, 2)) ∧ OnePer {(1, 2), (2, 3), (3, 1)} := by
  refine ⟨⟨fun i j h1 h2 h3 => ?_, fun i j h1 h2 h3 h4 => ?_⟩, by unfold OnePer; decide⟩
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = 2 := by omega
    decide
  · rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> decide

end E
end RangeLIS.PaperText
