import RangeLIS.Curve.USScript

/-!
# The tale of a generation is a true one, and every earlier state tells it

**Paper:** `lem:joint`, `lem:layer-solvers`.

* `alive`: a generation is in use at every date from its birth to `useOf`.
* `lab_ok`: `labOf … k D g` satisfies `Lab.Ok`.
* `lab_desk`, `lab_finds`, `lab_lends`, `lab_turns`: what a state at an earlier date `D'`, at which `g` is in use, says of it: these are the hypotheses of `start_spec`, `move_spec`, `set_spec` (USGen.lean).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open RangeLIS.PaperText.Below (Ev bits NN)
open RangeLIS.Curve.Ind
open DynLIS.CubeOuter (Price)

variable {Φ : Step} {Ψ : Sense Φ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (Φ.make N A A')} {B κ₀ K : ℕ} {P : Price} {k k' D D' s t : ℕ} {g : Gen}

/-! ### Dates -/

theorem useOf_le {I : Ind.Place} {G : History} : useOf W I G g D ≤ I.until_ W G g D := by
  classical
  unfold useOf Ind.Place.until_
  split_ifs <;> omega

theorem useOf_in {I : Ind.Place} {G : History} (h : g ∈ G.V (I.loc W D)) : useOf W I G g D = D := by classical unfold useOf; exact if_pos h

/-- **In use at every date from the birth to the last one.** -/
theorem alive {I : Ind.Place} {G : History} {w : ℕ} (h : G.Good w) (hD : I.D₀ ≤ D) (hs : s ≤ I.loc W D) (hg : g ∈ G.V s) (h1 : I.date W g.birth ≤ t) (h2 : t ≤ useOf W I G g D) (h3 : t ≤ D) : g ∈ G.V (I.loc W t) := by
  obtain ⟨⟨a1, a2⟩, -, -, -⟩ := life_ends (I := I) (W := W) h hD hs hg
  have ht : I.D₀ ≤ t := a1.trans h1
  have b1 : g.birth ≤ I.loc W t := by rw [← a2]; exact Ind.Place.loc_mono a1 h1
  by_cases c : g ∈ G.V (I.loc W D)
  · exact h.since c b1 (Ind.Place.loc_mono ht h3)
  · obtain ⟨v, e, v1, v2⟩ := h.ends_exists hs hg c
    unfold useOf at h2
    rw [if_neg c] at h2
    unfold Ind.Place.until_ at h2
    rw [if_neg c, h.last_ends e v2] at h2
    obtain ⟨c1, c2, c3⟩ := Ind.Place.date_spec (I := I) (W := W) hD v2
    have lt : I.loc W t < v := by
      by_contra q
      have d1 := Ind.Place.date_le (I := I) (W := W) ht (not_lt.1 q)
      have d2 : I.D₀ < I.date W v := by
        rcases c1.eq_or_lt with q | q
        · exfalso
          rw [← q] at c3
          have := Ind.Place.loc_mono (I := I) (W := W) le_rfl a1
          have := (h.birth_le hg)
          omega
        · exact q
      omega
    obtain ⟨u, rfl, u1, -⟩ := e
    exact h.since u1 b1 (by omega)

/-- A generation in use at the date `D'` is in use until then, in the eyes of a later state too. -/
theorem le_useOf {I : Ind.Place} {G : History} {w : ℕ} (h : G.Good w) (hD' : I.D₀ ≤ D') (hD : D' ≤ D) (hg : g ∈ G.V (I.loc W D')) : D' ≤ useOf W I G g D := by
  classical
  have h1 := (serves_at (D := D) h hD' hD hg).2
  unfold useOf
  split_ifs with c
  · exact hD
  · obtain ⟨v, e, v1, v2⟩ := h.ends_exists (Ind.Place.loc_mono (W := W) hD' hD) hg c
    have e1 : I.until_ W G g D = I.date W v := by unfold Ind.Place.until_; rw [if_neg c, h.last_ends e v2]
    obtain ⟨-, -, c3⟩ := Ind.Place.date_spec (I := I) (W := W) (hD'.trans hD) v2
    rcases h1.eq_or_lt with q | q
    · rw [e1] at q; rw [← q] at c3; omega
    · omega

theorem evs_le_all {I : Ind.Place} (b : Box) (u t : ℕ) : evs (I.seen W b) u t ≤ W.es.length := by
  rcases le_or_gt u t with h | h
  · rw [Ind.Place.evs_seen b h]
    refine (List.length_filter_le _ _).trans ?_
    unfold Ind.Place.own
    refine (List.length_filter_le _ _).trans ?_
    unfold RangeLIS.PaperText.Below.evsAt
    split_ifs <;> simp only [List.length_map, List.length_drop, List.length_take] <;> omega
  · unfold evs; rw [Finset.Ico_eq_empty (by omega)]; simp

/-! ### The tale -/

/-- What `Frame.same` says of a high cell. -/
theorem alike_of (h : Frame Ψ N K Z Z' W r) (hk : k' ≤ k) (h' : r.Upto k' D') (h₀ : r.Upto k D) (hs : s ≤ r.I.loc W D') (hg : g ∈ (Ψ.m N Z Z' W r).G.V s) {C : Term} (hC : C ∈ g.terms) :
    Alike (r.kit W k') (r.kit W k) (Ψ.depth N Z Z' W r k') (Ψ.depth N Z Z' W r k) C D' := by
  obtain ⟨⟨a, -⟩, b, c, -⟩ := h.same k' k D' D hk h' h₀ s hs g hg C hC
  exact ⟨a, b, c⟩

/-- **The tale is a true one.** -/
theorem lab_ok (h : Body Ψ N K Z Z' W r) (hr : r.Right (Ψ.of N Z Z') W N.S κ₀) (hW : W.Ok B) (hk : r.Upto k D) (hs : s ≤ r.I.loc W D) (hg : g ∈ (Ψ.m N Z Z' W r).G.V s) : (labOf Ψ Z Z' W r B κ₀ K P k D g).Ok g P := by
  have F := h.frame
  have G := F.good
  have hD := hk.le.2.1
  obtain ⟨⟨a1, a2⟩, a3, a4, -⟩ := life_ends (I := r.I) (W := W) G hD hs hg
  obtain ⟨-, -, x1, -⟩ := F.slopes k D hk
  have hi := h.high
  have gd : (Ψ.m N Z Z' W r).G.d = r.I.d ∧ (Ψ.m N Z Z' W r).G.e = r.I.e := F.shows.ends
  have box : ∀ C ∈ g.terms, C.dom.Proper ∧ r.I.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ r.I.e := fun C hC => by
    obtain ⟨b1, -, b2, b3⟩ := in_group G hg hC
    rw [gd.1] at b2; rw [gd.2] at b3
    exact ⟨b1, b2, b3⟩
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨a3, ?_, useOf_le⟩, fun C hC hh => ?_, fun C hC hh => ?_, fun C hC s t => evs_le_all C.dom s t, fun C hC hh γ hγ i hi => ?_⟩
  · show 2 * (W.n : ℤ) < 4 * W.n + 4; omega
  · show (4 * W.n + 4 : ℤ) + W.n < 8 * W.n + 8; omega
  · show K ≤ K + 4 * κ₀; omega
  · show 4 * κ₀ ≤ K + 4 * κ₀; omega
  · show K + 4 * κ₀ ≤ K + 4 * κ₀ + _; omega
  · show _ ≤ K + 4 * κ₀ + _; exact Nat.le_add_left _ _
  · show 2 * r.I.until_ W _ g D + 1 < 2 * W.n ^ B + 2
    have := hW.short; have := hr.span.2; have := hk.le.2.2; omega
  · have H := h.term hk hs hg hC
    rw [show (r.kit W k).high C = true from hh, if_pos rfl] at H
    obtain ⟨b1, b2⟩ := box C hC
    exact ⟨high_tale hW hr.place b2 H, rfl, x1, rfl, by have := H.few.1; show ((r.kit W k).stand C).length ≤ K; omega⟩
  · have H := h.term hk hs hg hC
    rw [show (r.kit W k).high C = false from hh, if_neg (by simp)] at H
    obtain ⟨b1, b2⟩ := box C hC
    exact ⟨flat_tale hW hr.place b2 b1 H, rfl, rfl⟩
  · have hi : (taleOf W r.I (r.kit W k) (Ψ.depth N Z Z' W r k) (r.I.date W g.birth) C).ad γ (i + 1) ≤ useOf W r.I (Ψ.m N Z Z' W r).G g D := hi
    have hγ : γ < ((r.kit W k).stand C).length := hγ
    have H := h.term hk hs hg hC
    rw [show (r.kit W k).high C = true from hh, if_pos rfl] at H
    obtain ⟨l, hl⟩ : ∃ l, ((r.kit W k).stand C)[γ]? = some l := ⟨_, List.getElem?_eq_getElem hγ⟩
    obtain ⟨H₀, st⟩ := H.stand
    obtain ⟨e0, l1, -⟩ := st.legs l (List.mem_of_getElem? hl)
    show 1 ≤ r.I.seen W C.dom ((taleOf W r.I (r.kit W k) (Ψ.depth N Z Z' W r k) (r.I.date W g.birth) C).ad γ (i + 1) - 1)
    have ead : (taleOf W r.I (r.kit W k) (Ψ.depth N Z Z' W r k) (r.I.date W g.birth) C).ad γ = (Ψ.depth N Z Z' W r k).at_ C l := by simp only [taleOf, onLay_eq hl]
    rw [ead] at hi ⊢
    have lt : (Ψ.depth N Z Z' W r k).at_ C l i < (Ψ.depth N Z Z' W r k).at_ C l (i + 1) := l1.dates (Nat.lt_succ_self i)
    have b0 : r.I.date W g.birth ≤ (Ψ.depth N Z Z' W r k).at_ C l i := by rw [← e0]; exact l1.dates.monotone (Nat.zero_le i)
    generalize hDD : (Ψ.depth N Z Z' W r k).at_ C l (i + 1) = D' at hi lt ⊢
    have hle : D' ≤ D := hi.trans (useOf_le.trans a4)
    have al := alive G hD hs hg (by omega) hi hle
    obtain ⟨k', c1, c2⟩ := upto_mid hr hk (show r.I.D₀ ≤ D' by omega) hle
    have H' := h.term c2 le_rfl al hC
    have Al := alike_of F c1 c2 hk le_rfl al hC
    rw [← Al.high, show (r.kit W k).high C = true from hh, if_pos rfl] at H'
    obtain ⟨l', hl'⟩ : ∃ l', ((r.kit W k').stand C)[γ]? = some l' := ⟨_, List.getElem?_eq_getElem (by rw [← Al.size]; exact hγ)⟩
    have e1 := (Al.lay γ l' l hl' hl).2 i (Or.inr lt.le)
    have e2 := (Al.lay γ l' l hl' hl).2 (i + 1) (Or.inr hDD.le)
    obtain ⟨⟨u, u1, u2⟩, -⟩ := H'.turned al γ l' i hl' (by omega) (by omega)
    rw [show D' - 1 = u by omega]; exact u2

end RangeLIS.Curve.Quest
