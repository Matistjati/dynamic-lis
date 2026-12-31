import RangeLIS.Curve.DoorHost

/-!
# The small tool: `HighTerm`, the changes of the last event

**Paper:** `lem:query`, `lem:assignments`.

* `told_few`: one interval for each pivot.
* **`high_turned`**: D4, "move the actual profiles from the preceding adoption to this date": `turned` has the changes of the last event, from `HighIs.move`.
* **`high_quiet`**: every event on the span is an adoption.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (band)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.PaperText.Below (bits)
open Ind (Truth Meaning)
open Ind.Comp (adoptAt depthOf)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ v : ℕ}
  {W : Truth} {I : Ind.Place} {M : Meaning} {g : Gen} {D k κ K' : ℕ} {shut : Bool} {e : Item} {x : SmallHigh σs σl} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)} {C : Curve.Term}

theorem told_few {r : ℕ} {U : List Shift} {m : ℤ → ℤ → Prop} (h : Told r U m) : U.length ≤ r := by
  have n : (U.map fun v => v.1).Nodup := List.pairwise_map.2 (h.sorted.imp fun a => ne_of_lt a)
  have s : (U.map fun v => v.1).toFinset ⊆ Finset.Ico (0 : ℤ) r := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    exact Finset.mem_Ico.2 (h.inside w hw)
  have c := Finset.card_le_card s
  rw [List.toFinset_card_of_nodup n, List.length_map, Int.card_Ico] at c
  omega

/-- The changes in the last version. -/
theorem turned_at (h : HighNow K V κ q Z act s₀ v W.es.length e x k date ver) (hs : x.c.log.size ≠ 0) : x.turned = some ((ver x.c.log.size).map fun w => (w.VA, w.VC)) := by
  obtain ⟨-, -, ⟨l1, -⟩, -⟩ := (Log.price₂.2 (List (LayVer σl)) q.n).2 x.c.log date ver h.cell.track.is
  rw [h.turned, if_neg hs]
  simp only [turnedT, val_bind, l1, val_mapL, val_pure]

/-- **The changes of the last event.** -/
theorem high_turned (H : Host W I M g D v shut q Z act s₀) (h : HighNow K V κ q Z act s₀ v W.es.length e x k date ver) (hC : C.dom = boxOf e.term) (hu : 2 ≤ K') : let T := kitOf K x W; let Y := depthOf T I W.es.length
    g ∈ M.G.V (I.loc W D) → ∀ (γ : ℕ) (l : StandLayer) (i : ℕ), (T.stand C)[γ]? = some l → Y.at_ C l i < D → D = Y.at_ C l (i + 1) → (∃ s, s + 1 = D ∧ 1 ≤ I.seen W C.dom s) ∧ ∃ (L : List (List Shift × List Shift)) (VA VC : List Shift), T.turned C = some L ∧ L[γ]? = some (VA, VC) ∧
    ((∀ v ∈ VA, (l.p₀ ≤ v.1 ∧ v.1 ≤ l.p₁) ∧ v.2.1 ≤ v.2.2.1) ∧ ∀ v ∈ VC, (l.p₀ ≤ v.1 ∧ v.1 ≤ l.p₁) ∧ v.2.1 ≤ v.2.2.1) ∧
    (∀ x p, (full C.dom.r₁ C.dom.r₂ l.p₀ l.p₁).Feas x p → Y.A C l D x p = Y.A C l (Y.at_ C l i) x p + nameLine VA p x) ∧
    (∀ p j, (full l.p₀ l.p₁ C.dom.c₁ C.dom.c₂).Feas p j → Y.C C l D p j = Y.C C l (Y.at_ C l i) p j + nameLine VC p j) ∧
    VA.length + VC.length ≤ K' * ((l.p₁ + 1 - l.p₀).toNat * ∑ u ∈ Finset.Ico (Y.at_ C l i) D, I.seen W C.dom u) := by
  intro T Y hg γ L i hL h1 h2
  obtain ⟨-, rfl⟩ := H.open_ hg
  obtain ⟨l, hγ, rfl⟩ := stand_mem h hL
  have e1 : ∀ i, Y.at_ C (x.c.stand K q γ l) i = date i := h.dates γ l
  rw [e1] at h1 h2 ⊢
  have tr := h.cell.track
  have lb := (term_in H.given h.mem).labels
  have hn := H.given.story.span
  -- the last version
  have le : i + 1 ≤ x.c.log.size := by
    by_contra c
    have := h.far (i + 1) (by omega); have := H.late; omega
  have ei : i + 1 = x.c.log.size := by
    by_contra c
    have a := tr.is.mono (show i + 1 < x.c.log.size by omega)
    have := tr.past _ le_rfl; omega
  obtain ⟨cur, a, mv⟩ := h.cell.move i (by omega)
  obtain ⟨d1, d2⟩ := mv.date
  have hcur : cur + 1 = v := by omega
  have d0 : s₀ ≤ date i := tr.zero ▸ tr.is.mono.monotone (Nat.zero_le i)
  have sees : I.seen W C.dom cur = 1 := by
    rw [hC, H.seen e.term lb.1 lb.2 cur]
    exact evT_eq_one.2 ⟨a, mv.act.1, h.term ▸ mv.act.2⟩
  obtain ⟨w, w1, st⟩ := layer_at mv.step hγ
  rw [ei] at w1
  obtain ⟨-, legs⟩ := legs_at H h hγ C
  have hx : (∀ x' p, l.one q x.c.t (Z cur) x' p = l.one q x.c.t (Z (date i)) x' p) ∧ ∀ p j, l.two q x.c.t (Z cur) p j = l.two q x.c.t (Z (date i)) p j := by
    unfold Lay.one Lay.two; rw [mv.same]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have fa := told_few st.one
  have fc := told_few st.two
  refine ⟨⟨cur, hcur, sees.ge⟩, _, w.VA, w.VC, turned_at h (by omega), by rw [List.getElem?_map, w1]; rfl, ⟨fun u hu => ?_, fun u hu => ?_⟩, fun x' p f => ?_, fun p j f => ?_, ?_⟩
  · have := st.one.inside u hu
    exact ⟨⟨this.1, Int.le_sub_one_of_lt this.2⟩, (st.signs u (List.mem_append_left _ hu)).1⟩
  · have := st.two.inside u hu
    exact ⟨⟨this.1, Int.le_sub_one_of_lt this.2⟩, (st.signs u (List.mem_append_right _ hu)).1⟩
  · rw [(legs v hn le_rfl).1, (legs (date i) d0 h1.le).1, ← h.term, ← hcur, st.sums.1 x' p (by rw [h.term]; rw [hC] at f; exact f), hx.1]
  · rw [(legs v hn le_rfl).2, (legs (date i) d0 h1.le).2, ← h.term, ← hcur, st.sums.2 p j (by rw [h.term]; rw [hC] at f; exact f), hx.2]
  · have s1 : 1 ≤ ∑ u ∈ Finset.Ico (date i) v, I.seen W C.dom u := sees.ge.trans (Finset.single_le_sum (f := fun u => I.seen W C.dom u) (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
    have r : ((x.c.stand K q γ l).p₁ + 1 - (x.c.stand K q γ l).p₀).toNat = l.ps.size := by change ((l.ps.size : ℤ) - 1 + 1 - 0).toNat = _; omega
    rw [r]
    calc _ ≤ 2 * (l.ps.size * 1) := by omega
      _ ≤ _ := Nat.mul_le_mul hu (Nat.mul_le_mul_left _ s1)

/-- **Every event on the span is an adoption.** -/
theorem high_quiet (H : Host W I M g D v shut q Z act s₀) (h : HighNow K V κ q Z act s₀ v W.es.length e x k date ver) (hC : C.dom = boxOf e.term) : let T := kitOf K x W; let Y := depthOf T I W.es.length
    g ∈ M.G.V (I.loc W D) → ∀ s, s + 1 = D → 1 ≤ I.seen W C.dom s → T.turned C = none ∨ ∀ (γ : ℕ) (l : StandLayer), (T.stand C)[γ]? = some l → ∃ i, Y.at_ C l i < D ∧ D = Y.at_ C l (i + 1) := by
  intro T Y hg s hs h1
  obtain ⟨-, rfl⟩ := H.open_ hg
  have tr := h.cell.track
  have lb := (term_in H.given h.mem).labels
  rw [hC, H.seen e.term lb.1 lb.2 s, ← h.term] at h1
  by_cases c : x.c.log.size = 0
  · left; change x.turned = none; rw [h.turned, if_pos c]
  · right
    intro γ L hL
    obtain ⟨l, hγ, rfl⟩ := stand_mem h hL
    have e1 : ∀ i, Y.at_ C (x.c.stand K q γ l) i = date i := h.dates γ l
    refine ⟨x.c.log.size - 1, ?_⟩
    rw [e1, e1, show x.c.log.size - 1 + 1 = x.c.log.size by omega]
    have p := tr.past _ le_rfl
    have lt : date (x.c.log.size - 1) < date x.c.log.size := tr.is.mono (by omega)
    have d0 : s₀ ≤ date (x.c.log.size - 1) := tr.zero ▸ tr.is.mono.monotone (Nat.zero_le _)
    have last : date x.c.log.size = v := by
      by_contra n
      have a := (tr.when _ le_rfl s (by omega) (by omega)).1 (by omega)
      have b := evs_succ (evT x.c.t act) (show s₀ ≤ s by omega)
      rw [hs, ← tr.size] at b
      omega
    exact ⟨by omega, last.symm⟩

end RangeLIS.Curve.Little
