import RangeLIS.PaperText.DSelReadings
import RangeLIS.PaperText.DLayerSteps

/-!
# The time part of `lem:strip-selector`: the library's program `selOps` computes the objects of the text

`K5.selGood` (`CubeBlock/SelMain.lean`) counts the steps of the program, which stores the functions `θ_κ` in a tree over the
rows as in the text.  What the three operations have to compute is in the files `DSelector` and `DSelPoint`.
-/

namespace RangeLIS.PaperText

open Legs DynLIS DynLIS.CubeOuter DynLIS.CubeBlock

/-- **lem:strip-selector**, the times, for the library's program `selOps`.  There are constants `c₀,e₀` such that for every
strip `ν ≥ 2` of a layer, with `u = c₀·(lg(M+Y+1))^e₀·(κ+1)`, where `κ = Õ(1)` bounds the steps for one reading of a
staircase, of `d(i,s)` or of `K(s,t)`:
* *Build*: at most `u·(2m_ν+r+1)` steps, from the list `cs` of the pairs `(ξ,π(ξ))` for the marked steps;
* the structure "finds, for given `i` and `t`, the maximum in (step), also if `s` is restricted to an interval": `u` steps;
* *One source*: "if `d(i,·)` changes by `±1` on one interval for one `i`, it can be repaired in `Õ(1)` time": `u` steps
  (for a change by any `δ`);
* *One point*: "if a point appears in the strip or disappears, it can be repaired in `Õ(S+r)` time": at most
  `u·(4Λ+r+5)` steps, where `Λ` (`≤ 2S`, `strip_len_now`) bounds the length of the strip.  `mv` and `box` are the lists that
  the program of Lemma "Strip" returns (`stripGood`): the changed values, and the pairs `(ξ,π(ξ))` near the box of `c`.
`Stands σ Q B`: `σ` is a structure for the strip with the points `B`, where source `i` sees the points `Q i`.
Differences: the build has the term `r`, because the program writes `θ_κ` for all sources; in `lem:layer` this is
`Õ(rg)` in total and is contained in the bound there. -/
theorem lem_strip_selector_steps : ∃ c₀ e₀ : ℕ, ∀ (κ M Y r : ℕ) (p : Fin r → Pair) (P₀ : Finset Pair) (S g : ℕ)
    (Γ : ℕ → Staircase M Y) (ν : ℕ), Pivots M Y p → PointSet M Y P₀ → 1 ≤ S → LayerStairs p P₀ S g Γ → 2 ≤ ν → ν ≤ g →
    ∃ Stands : K5.Sel SegMap → (Fin r → Finset Pair) → Finset Pair → Prop,
      (∀ o cs, Sees p Γ ν (fun _ => P₀) (strip p Γ P₀ ν) o κ →
        IsCells M Y (cutOf (Γ (ν - 1))) (cutOf (Γ ν)) (gridOf (strip p Γ P₀ ν)) cs →
        let out := (K5.selOps mapOps).build (M + Y + 1) M Y o (List.ofFn p) cs
        Stands out.val (fun _ => P₀) (strip p Γ P₀ ν) ∧
          out.cost ≤ c₀ * lg (M + Y + 1) ^ e₀ * (κ + 1) * (2 * (strip p Γ P₀ ν).card + r + 1)) ∧
      ∀ σ Q B, Stands σ Q B →
        (∀ o, Sees p Γ ν Q B o κ → ∀ (i : Fin r) (t a b : ℕ), t ≤ M + Y →
          let out := (K5.selOps mapOps).probe o σ i ((t : ℤ) - M) ((a : ℤ) - M) ((b : ℤ) - M)
          Answer (Γ (ν - 1)) (Γ ν) (p i) (fun s => dd p Γ (Q i) (ν - 1) i s + KM B (Γ (ν - 1)) (Γ ν) s t) t a b out.val ∧
            out.cost ≤ c₀ * lg (M + Y + 1) ^ e₀ * (κ + 1)) ∧
        (∀ o (i : Fin r) (Q' : Fin r → Finset Pair) (δ : ℤ) (a b : ℕ), Sees p Γ ν Q' B o κ →
          (∀ j, PointSet M Y (Q' j) ∧ strip p Γ (Q' j) ν = B) → (∀ j, j ≠ i → Q' j = Q j) → a ≤ b → b ≤ M + Y →
          (∀ s ≤ M + Y, p i ≤ Γ (ν - 1) s →
            dd p Γ (Q' i) (ν - 1) i s = dd p Γ (Q i) (ν - 1) i s + if a ≤ s ∧ s ≤ b then δ else 0) →
          let out := (K5.selOps mapOps).source o σ i ((a : ℤ) - M) ((b : ℤ) - M)
          Stands out.val Q' B ∧ out.cost ≤ c₀ * lg (M + Y + 1) ^ e₀ * (κ + 1)) ∧
        ∀ o A c R R' Λ mv box, Event A c R R' → PointSet M Y (insert c A) → c ∈ strip p Γ (insert c A) ν →
          len (strip p Γ (insert c A) ν) ≤ Λ → Q = (fun _ => R) → B = strip p Γ R ν →
          Sees p Γ ν (fun _ => R') (strip p Γ R' ν) o κ →
          IsMoves M Y (cutOf (Γ (ν - 1))) (cutOf (Γ ν)) (gridOf (strip p Γ R ν)) (gridOf (strip p Γ R' ν)) mv →
          IsBox M Y (cutOf (Γ (ν - 1))) (cutOf (Γ ν)) (gridOf (strip p Γ R' ν)) c box →
          let out := (K5.selOps mapOps).strip o σ c mv box
          Stands out.val (fun _ => R') (strip p Γ R' ν) ∧
            out.cost ≤ c₀ * lg (M + Y + 1) ^ e₀ * (κ + 1) * (4 * Λ + r + 5) := by
  classical
  obtain ⟨PM, hM⟩ := mapGood
  obtain ⟨⟨c₀, e₀⟩, h⟩ := K5.selGood hM cornerStmt laterStmt eventStmt (toggleStmt unitStmt) unitStmt labelStmt
  refine ⟨c₀, e₀, fun κ M Y r p P₀ S g Γ ν hp h₀ hS hΓ h1 h2 => ?_⟩
  have hr := pivots_card hp
  have hle : StLe (Γ (ν - 1)) (Γ ν) := stairs_mono hp h₀ hΓ (by omega) h2
  have good : ∀ {Q B f}, Weights p Γ ν Q B f → (shelf p Γ P₀ ν B f).Good (M + Y + 1) := fun hf =>
    shelf_good hp h₀ hS hΓ h1 h2 hr hf
  have hsrc : (List.ofFn p).length = r := List.length_ofFn
  have rowV : ∀ s : ℕ, s ≤ M + Y → IsV (M : ℤ) Y ((s : ℤ) - M) := fun s hs => ⟨by omega, by omega⟩
  -- the same points for all sources
  have coh : ∀ {R : Finset Pair} {f}, PointSet M Y R → Weights p Γ ν (fun _ => R) (strip p Γ R ν) f →
      (shelf p Γ P₀ ν (strip p Γ R ν) f).Coherent := fun {R f} _ hf =>
    ⟨gridOf (rel p R), fun i hi => shelf_from hf ⟨i, by change i < (List.ofFn p).length at hi; rwa [hsrc] at hi⟩⟩
  refine ⟨fun σ Q B => ∃ f, Weights p Γ ν Q B f ∧ IsStrip (Γ (ν - 1)) (Γ ν) B ∧
    K5.selInv mapInv σ (shelf p Γ P₀ ν B f), fun o cs ho hcs => ?_, ?_⟩
  · let f : ℕ → ℤ → ℤ := fun i w => if hi : i < r then dd p Γ P₀ (ν - 1) ⟨i, hi⟩ (w + M).toNat else 0
    have hf : Weights p Γ ν (fun _ => P₀) (strip p Γ P₀ ν) f := by
      refine ⟨fun _ => h₀, fun _ => rfl, fun i s _ _ => ?_⟩
      simp only [f, dif_pos i.2]
      congr 1; omega
    have hB := isStrip_strip (p := p) (Γ := Γ) (ν := ν) h₀
    obtain ⟨a, b⟩ := (h (M + Y + 1) κ _ o (good hf) (ho.see hf hB)).1 cs (coh h₀ hf) rfl hcs
    refine ⟨⟨f, hf, hB, a⟩, b.trans (Nat.mul_le_mul_left _ ?_)⟩
    change cs.length + (List.ofFn p).length + 1 ≤ _
    have := cells_length hB hle hcs
    rw [hsrc]; omega
  · rintro σ Q B ⟨f, hf, hB, hσ⟩
    refine ⟨fun o ho i t a b ht => ?_, fun o i Q' δ a b ho hQ hj hab hb hd => ?_, ?_⟩
    · obtain ⟨x, y⟩ := (h (M + Y + 1) κ _ o (good hf) (ho.see hf hB)).2.1 σ i ((t : ℤ) - M) ((a : ℤ) - M) ((b : ℤ) - M) hσ
        (by change (i : ℕ) < (List.ofFn p).length; rw [hsrc]; exact i.2) (rowV t ht)
      exact ⟨answer_of_best hf hB i ht a b x, y⟩
    · let f' : ℕ → ℤ → ℤ := fun j w => f j w + if j = i ∧ (a : ℤ) - M ≤ w ∧ w ≤ (b : ℤ) - M then δ else 0
      have hf' : Weights p Γ ν Q' B f' := by
        refine ⟨fun j => (hQ j).1, fun j => (hQ j).2, fun j s hs hle' => ?_⟩
        change f j _ + _ = _
        rw [hf.val j s hs hle']
        by_cases e : j = i
        · subst e
          rw [hd s hs hle']
          congr 1
          by_cases h' : a ≤ s ∧ s ≤ b
          · rw [ite_eq_left h', ite_eq_left ⟨rfl, by omega, by omega⟩]
          · rw [ite_eq_right h', ite_eq_right fun x => h' ⟨by omega, by omega⟩]
        · rw [hj j e, ite_eq_right fun x => e (Fin.ext x.1), add_zero]
      obtain ⟨x, y⟩ := (h (M + Y + 1) κ _ o (good hf') (ho.see hf' hB)).2.2.1 σ (shelf p Γ P₀ ν B f) i ((a : ℤ) - M)
        ((b : ℤ) - M) δ hσ (good hf) (by change (i : ℕ) < (List.ofFn p).length; rw [hsrc]; exact i.2)
        (rowV a (by omega)) (rowV b hb) (by omega) rfl
      exact ⟨⟨f', hf', hB, x⟩, y⟩
    · rintro o A c R R' Λ mv box hev hI hc hΛ rfl rfl ho hmv hbox
      have hA : PointSet M Y A := hI.mono (Finset.subset_insert _ _)
      have hRR : PointSet M Y R ∧ PointSet M Y R' := by
        rcases hev.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hA, hI⟩
        · exact ⟨hI, hA⟩
      have hst := strip_insert hc
      have hcA : c ∉ strip p Γ A ν := fun h' => hev.1 (Finset.mem_filter.mp h').1
      have hev' : Event (strip p Γ A ν) c (strip p Γ R ν) (strip p Γ R' ν) := by
        rcases hev.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hcA, Or.inl ⟨rfl, hst⟩⟩
        · exact ⟨hcA, Or.inr ⟨hst, rfl⟩⟩
      have hIs := isStrip_strip (p := p) (Γ := Γ) (ν := ν) hI
      rw [hst] at hIs hΛ
      have hf' : Weights p Γ ν (fun _ => R') (strip p Γ R' ν) f := by
        refine ⟨fun _ => hRR.2, fun _ => rfl, fun i s hs hle' => (hf.val i s hs hle').trans ?_⟩
        have e := dd_insert (p := p) (P := A) (Finset.mem_filter.mp hc).2.2.1 i hs
        rcases hev.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e.symm
        · exact e
      have hB' := isStrip_strip (p := p) (Γ := Γ) (ν := ν) hRR.2
      have hfl : Flip (gridOf (strip p Γ R ν)) (gridOf (strip p Γ R' ν)) c := by
        rcases hev'.2 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
        · exact flip_insert hcA hIs.pts.injPos
        · exact flip_erase hcA hIs.pts.injPos
      obtain ⟨x, y⟩ := (h (M + Y + 1) κ _ o (good hf') (ho.see hf' hB')).2.2.2 σ (shelf p Γ P₀ ν (strip p Γ R ν) f) c mv
        box hσ (good hf) (coh hRR.1 hf) (coh hRR.2 hf') rfl hfl hmv hbox
      refine ⟨⟨f, hf', hB', x⟩, y.trans (Nat.mul_le_mul_left _ ?_)⟩
      change mv.length + box.length + (List.ofFn p).length + 1 ≤ _
      have := moves_length hle hIs hΛ hev' hmv hbox
      rw [hsrc]; omega

end RangeLIS.PaperText
