import RangeLIS.PaperText.CCounts
import RangeLIS.PaperText.CRun

/-! # §"The chain of blocks": `thm:block`, the results of the operations -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {S M Y Q : ℕ}

/-- "Let `K` be the set of the keys of all points that have been in the block since the build." -/
def Hist.keys (H : Hist) : Finset ℕ := H.toFinset.biUnion fun P => P.image Prod.snd

/-- What a probe reads when the copy has seen the sets `H`, the present set is `P` and the profile is `f`. -/
def viewOf (S M Y : ℕ) (χ : Fin Q → ℕ) (H : Hist) (P : Finset (ℕ × ℕ)) (f : ℕ → ℕ) : View Q := ⟨S, M, Y, Hist.base H, χ, P, Hist.keys H, f⟩

open Classical in
/-- **`Local` and `External` of the text: all their choices and searches**, on trees that are right by definition (see the head of `CAlg.lean`).
The text passes the interval `I` to `External`; here it is found from the two profiles. "We always change the structure first and search afterwards: in the new version if a point appears or `f`
increases, and in the old version if a point disappears or `f` decreases." In both states `K` contains the key of the point. -/
noncomputable def textOps (S M Y Q : ℕ) : Ops Q where
  loc χ H f := match H with
    | P' :: P :: _ =>
      if h : (P' \ P).Nonempty then localI ((viewOf S M Y χ H P f).add h.choose) (viewOf S M Y χ H P f) h.choose.2
      else if h : (P \ P').Nonempty then localI ((viewOf S M Y χ H P' f).add h.choose) (viewOf S M Y χ H P' f) h.choose.2
      else none
    | _ => none
  ext χ H f f' :=
    if h : ∃ x : ℕ × ℕ, x.1 ≤ x.2 ∧ ∀ y ≤ Y, f' y = f y + if x.1 ≤ y ∧ y ≤ x.2 then 1 else 0 then
      external (viewOf S M Y χ H (H.headD ∅) f') h.choose.1 h.choose.2
    else if h : ∃ x : ℕ × ℕ, x.1 ≤ x.2 ∧ ∀ y ≤ Y, f y = f' y + if x.1 ≤ y ∧ y ≤ x.2 then 1 else 0 then
      external (viewOf S M Y χ H (H.headD ∅) f) h.choose.1 h.choose.2
    else none

theorem base_mem {H : Hist} (h : H ≠ []) : Hist.base H ∈ H := by
  unfold Hist.base; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil h]; exact List.getLast_mem h

theorem mem_keys {H : Hist} {P : Finset (ℕ × ℕ)} (hP : P ∈ H) {c : ℕ × ℕ} (hc : c ∈ P) : c.2 ∈ Hist.keys H :=
  mem_biUnion.2 ⟨P, List.mem_toFinset.2 hP, mem_image_of_mem _ hc⟩

theorem GoodHist.view {χ : Fin Q → ℕ} {H : Hist} (h : GoodHist S M Y χ H) (hS : 1 ≤ S) (hSM : S ≤ M) (hY : 1 ≤ Y) {P : Finset (ℕ × ℕ)} (hP : P ∈ H)
    {f : ℕ → ℕ} (hf : IsProf Y f) : IsView (viewOf S M Y χ H P f) :=
  ⟨hS, hSM, hY, h.pts _ (base_mem h.ne), h.pts P hP, fun _ hc => mem_keys (base_mem h.ne) hc, fun _ hc => mem_keys hP hc, hf⟩

theorem GoodHist.pair {χ : Fin Q → ℕ} {H : Hist} (h : GoodHist S M Y χ H) (hS : 1 ≤ S) (hSM : S ≤ M) (hY : 1 ≤ Y) {P : Finset (ℕ × ℕ)} {c : ℕ × ℕ}
    (hP : P ∈ H) (hc : c ∉ P) (hP' : insert c P ∈ H) {f : ℕ → ℕ} (hf : IsProf Y f) : IsPair (viewOf S M Y χ H P f) c :=
  ⟨h.view hS hSM hY hP hf, h.view hS hSM hY hP' hf, hc, h.cov P hP, h.cov _ hP'⟩

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- **`thm:block`, the results** (§"The chain of blocks"): "Let a copy be built from `P₀`, and let at most `S` local events and any number of external events
follow. Suppose that all sets of points since the build, with `P₀`, are covered. Then all operations return the right results." `GoodHist` is this
hypothesis. (1) `Local` and `External` of the text (`textOps`) return the intervals on which `f̂` changes. (2) `Probe(z)` returns `f̂(z)`, `λ(z)`, `ρ(z)`.
The external events do not occur in the hypothesis, because "covered" does not depend on `f`: every operation gets the present profile. The bounds for
the time are not part of this theorem: `loc_counts` and `ext_counts` (`CCountCalls.lean`) bound the numbers of probes, seams and rebuilt rows of one call by
`Õ(S+M/S)` and `Õ(1)`, and the library has step counts for its variant (`block_good` in `RangeLIS/CubeOuter/Final.lean`). `probe` is one
fixed choice among the results that the text allows; the proof uses only `probe_spec`. Differences: no time bounds; and the values that the operations
read are those of the present sets by definition. That the stored trees still have them after a change is §"Changing the copy", the repairs in `External`,
(F1) and (F2): not part of this theorem. -/
theorem thm_block {S M Y Q : ℕ} (hS : 2 ≤ S) (hM : M = S ^ 2) (hY : 1 ≤ Y) :
    Right S M Y (textOps S M Y Q) ∧
    ∀ (χ : Fin Q → ℕ) (H : Hist), GoodHist S M Y χ H → ∀ P, H.head? = some P → ∀ f, IsProf Y f → ∀ z ≤ Y,
      (probe (viewOf S M Y χ H P f) z).val = fo M P f z ∧ (probe (viewOf S M Y χ H P f) z).lo = lam M P (Hist.keys H) f z ∧
      (probe (viewOf S M Y χ H P f) z).hi = rho M P (Hist.keys H) f z := by
  classical
  have hSM : S ≤ M := by rw [hM, pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨⟨fun χ H P' P r f hH e hf => ?_, fun χ H P r f f' hH e hf hf' hx => ?_⟩, fun χ H hH P hP f hf z hz => ?_⟩
  · subst e
    have hP' : P' ∈ P' :: P :: r := by simp
    have hP : P ∈ P' :: P :: r := by simp
    obtain ⟨c, hc⟩ := (List.isChain_cons_cons.1 hH.ev).1
    rcases hc with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
    · have hd : (insert c P \ P).Nonempty := ⟨c, by simp [hc]⟩
      have hch : hd.choose = c := by have := hd.choose_spec; simp only [mem_sdiff, mem_insert] at this; tauto
      have e : (textOps S M Y Q).loc χ (insert c P :: P :: r) f = localI ((viewOf S M Y χ (insert c P :: P :: r) P f).add c)
          (viewOf S M Y χ (insert c P :: P :: r) P f) c.2 := by simp only [textOps]; rw [dite_eq_left hd, hch]
      have h := local_spec (hH.pair (by omega) hSM hY hP hc hP' hf)
      rw [e]
      refine ⟨h.1, fun z hz => (h.2 z hz).trans ?_⟩
      have := fo_insert (M := M) (P := P) (c := c) (f := f) z
      unfold InJ; exact ⟨fun h => ne_of_gt h, fun h => lt_of_le_of_ne this.1 fun e => h e.symm⟩
    · have hd0 : ¬ (P.erase c \ P).Nonempty := by
        rw [sdiff_eq_empty_iff_subset.2 (erase_subset _ _)]; simp
      have hd : (P \ P.erase c).Nonempty := ⟨c, by simp [hc]⟩
      have hch : hd.choose = c := by have := hd.choose_spec; simp only [mem_sdiff, mem_erase] at this; tauto
      have hi : insert c (P.erase c) = P := insert_erase hc
      have e : (textOps S M Y Q).loc χ (P.erase c :: P :: r) f = localI ((viewOf S M Y χ (P.erase c :: P :: r) (P.erase c) f).add c)
          (viewOf S M Y χ (P.erase c :: P :: r) (P.erase c) f) c.2 := by simp only [textOps]; rw [dite_eq_right hd0, dite_eq_left hd, hch]
      have h := local_spec (hH.pair (by omega) hSM hY hP' (notMem_erase c P) (by rw [hi]; exact hP) hf)
      rw [e]
      refine ⟨h.1, fun z hz => (h.2 z hz).trans ?_⟩
      have := fo_insert (M := M) (P := P.erase c) (c := c) (f := f) z
      unfold InJ; change fo M (P.erase c) f z < fo M (insert c (P.erase c)) f z ↔ _
      rw [hi] at this ⊢
      exact ⟨fun h => ne_of_lt h, fun h => lt_of_le_of_ne this.1 h⟩
  · subst e
    have hP : P ∈ P :: r := by simp
    simp only [textOps, List.headD_cons]
    split_ifs with h1 h2
    · have h := external_spec (hH.view (by omega) hSM hY hP hf') (hH.cov P hP) hf h1.choose_spec.2
      exact ⟨h.1, h.2⟩
    · have h := external_spec (hH.view (by omega) hSM hY hP hf) (hH.cov P hP) hf' h2.choose_spec.2
      exact ⟨h.1, fun z hz => (h.2 z hz).trans ne_comm⟩
    · have he : ∀ x ≤ Y, f' x = f x := by
        obtain ⟨x1, x2, hx | hx⟩ := hx
        · have : ¬ x1 ≤ x2 := fun h => h1 ⟨(x1, x2), h, hx⟩
          intro x hxY; rw [hx x hxY, ite_eq_right (by omega), add_zero]
        · have : ¬ x1 ≤ x2 := fun h => h2 ⟨(x1, x2), h, hx⟩
          intro x hxY; rw [hx x hxY, ite_eq_right (by omega), add_zero]
      refine ⟨fun a b h => by simp at h, fun z hz => ⟨fun ⟨a, b, h, _⟩ => by simp at h, fun h => absurd (fo_congr fun x hx => ?_) h⟩⟩
      rw [he x (hx.trans hz)]
  · have hPm : P ∈ H := List.mem_of_mem_head? hP
    have h := probe_spec (hH.view (by omega) hSM hY hPm hf) (hH.cov P hPm) hz
    exact ⟨h.1, h.2.1, h.2.2.1⟩

end RangeLIS.PaperText
