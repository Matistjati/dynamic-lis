module

public import RangeLIS.Corridor.SizeWords
public import RangeLIS.Corridor.FrozenKer
public import RangeLIS.TreeAlgNodeSide
public import RangeLIS.BlockCapTree

/-!
# The size of the numbers in a kernel and in a selector

`kerBuild_small`: a kernel of a word of `m` heights at most `B` has only numbers at most `B`, if `m + 1 ≤ B`. `splitBuild_small`: the same for the selector of two words with `m` heights together.
The words may be any words (equal heights are allowed), so the lemmas hold also for the kernels that a query makes. All lemmas about the parts are here too: `wavBuild_small`, `wBuild_small`,
`mkWin_small`, `swLink_small`, `swBuild_small`, `swRepair_small`, `swVersions_small`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Corridor

open Steps

variable {B : ℕ}

/-! ### Kernels -/

theorem lowS_small (mid : ℕ) : ∀ (L : List ℕ) (c : ℕ), ∀ x ∈ (lowS mid L c).val, x ≤ c + L.length
  | [], c => fun x hx => by
    simp only [lowS, val_bind, val_pure, List.mem_singleton] at hx; omega
  | y :: L, c => fun x hx => by
    simp only [lowS, val_bind, val_pure, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · have := lowS_small mid L _ x hx
      rw [List.length_cons]; split_ifs at this <;> omega

/-- The tree of a list of at most `B` numbers in `[lo, lo + w)`. -/
theorem wavBuild_small : ∀ (w lo : ℕ) (L : List ℕ), lo ≤ B → lo + w ≤ B + 1 → L.length ≤ B → Words.wav B (wavBuild lo w L).val := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro lo L hl hw hL
    rw [wavBuild]
    simp only [val_bind, val_ite, val_pure]
    split_ifs with h1 h2
    · trivial
    · exact hl
    · refine ⟨by omega, fun x hx => ?_, ih _ (by omega) _ _ hl (by omega) ((List.length_filter_le _ _).trans hL), ih _ (by omega) _ _ (by omega) (by omega) ((List.length_filter_le _ _).trans hL)⟩
      have := lowS_small _ L 0 x (by simpa using hx)
      omega

/-- The oracle of an array of `n` cells: numbers at most `n + 1`. -/
theorem wBuild_small (a : Arr) (h : a.length + 1 ≤ B) : Words.oracle B (wBuild a).val := by
  rw [wBuild_val]
  exact ⟨by omega, wavBuild_small _ _ _ (Nat.zero_le _) (by omega) (by rw [(Wav.fillS_cost _ _ _ _).2]; omega)⟩

theorem mkWin_small (A : Array (Option ℤ)) (len : ℕ) (hv : ∀ v : ℤ, some v ∈ A → |v| ≤ B) (h : len + 1 ≤ B) : Words.ker B (mkWin A 0 len).val := by
  obtain ⟨a, rfl⟩ : ∃ a : Arr, A = a.toArray := ⟨A.toList, by simp⟩
  have hp := msort_perm keyLe (cellPts a.toArray 0 len).val.length (cellPts a.toArray 0 len).val
  simp only [mkWin, val_bind, val_pure, val_lenL, val_ofPair, val_mapL, val_toArrayL]
  rw [cellPts_val] at hp ⊢
  generalize (msort keyLe (cellList a 0 len).length (cellList a 0 len)).1 = S at hp ⊢
  have hl : S.length ≤ len := by
    rw [hp.length_eq]
    exact (List.length_filterMap_le _ _).trans (by rw [List.length_range'])
  refine ⟨fun k hk => ?_, wBuild_small _ (by rw [List.length_map]; omega)⟩
  obtain ⟨p, hpS, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hk)
  obtain ⟨h1, h2⟩ := mem_cellList.1 (hp.mem_iff.1 hpS)
  refine ⟨hv _ (List.mem_toArray.2 (List.mem_of_getElem? (Option.join_eq_some_iff.1 h2))), ?_⟩
  change |-(p.1 : ℤ)| ≤ B
  rw [abs_neg, Nat.abs_cast]
  exact_mod_cast (by omega : p.1 ≤ B)

/-- **The kernel of a word.** -/
theorem kerBuild_small {w : Word} (hw : Words.word B w) (h : w.length + 1 ≤ B) : Words.ker B (kerBuild w).val := by
  rw [kerBuild_eq]
  refine mkWin_small _ _ (fun v hv => ?_) h
  obtain ⟨x, hx, e⟩ := List.mem_map.1 (List.mem_toArray.1 hv)
  rw [← Option.some.inj e, Nat.abs_cast]
  exact_mod_cast hw x hx

/-! ### Switch trees -/

/-- A binary search stays in its interval, whatever the test. -/
theorem bsearch_le (P : ℕ → Bool) : ∀ m lo hi : ℕ, hi - lo ≤ m → (bsearch P lo hi).1 ≤ hi := by
  intro m
  induction m with
  | zero => intro lo hi h; rw [bsearch_empty P (by omega)]
  | succ m ih =>
    intro lo hi h
    rw [bsearch]
    split_ifs
    · exact (ih lo ((lo + hi) / 2) (by omega)).trans (by omega)
    · exact ih _ hi (by omega)
    · exact le_rfl

theorem searchS_le (P : ℕ → Steps Bool) (lo hi : ℕ) : (TreeAlg.searchS P lo hi).val ≤ hi := by
  rw [TreeAlg.Node.searchS_val]; exact bsearch_le _ _ _ _ le_rfl

section
variable (cs : Array ℕ) (K K' : Ker)

theorem swLink_small {l r : SwTree} {a b j : ℕ} (hl : Words.switch B l) (hr : Words.switch B r) (h : a + 1 ≤ B) : Words.switch B (swLink cs K K' l r a b j).val :=
  ⟨(searchS_le _ _ _).trans h, hl, hr⟩

theorem swBuild_small (j : ℕ) : ∀ m a b : ℕ, b - a ≤ m → b ≤ B → Words.switch B (swBuild cs K K' j a b).val := by
  intro m
  induction m with
  | zero => intro a b h hb; rw [swBuild]; simp only [val_bind, show ¬ a < b by omega, ite_false, val_pure]; trivial
  | succ m ih =>
    intro a b h hb
    rw [swBuild]
    simp only [val_bind, val_ite, val_pure]
    split_ifs with h1
    · exact swLink_small cs K K' (ih _ _ (by omega) (by omega)) (ih _ _ (by omega) hb) (by omega)
    · trivial

theorem swRepair_small (j s e : ℕ) : ∀ (t : SwTree) (a b : ℕ), Words.switch B t → b ≤ B → Words.switch B (swRepair cs K K' j s e t a b).val
  | .leaf, _, _, _, _ => trivial
  | .node cut l r, a, b, ht, hb => by
    simp only [swRepair, val_bind, val_ite, val_pure]
    split_ifs with h1
    · exact swLink_small cs K K' (swRepair_small j s e l _ _ ht.2.1 (by omega)) (swRepair_small j s e r _ _ ht.2.2 hb) (by omega)
    · exact ht

theorem swVersions_small {M : ℕ} (hM : M ≤ B) : ∀ (cnt j : ℕ) (t : SwTree), Words.switch B t → ∀ t' ∈ (swVersions cs K K' M cnt j t).val, Words.switch B t'
  | 0, _, _, _ => fun t' h => absurd h List.not_mem_nil
  | cnt + 1, j, t, ht => fun t' h => by
    simp only [swVersions, val_bind, val_pure, List.mem_cons] at h
    have h1 := swRepair_small cs K K' (j + 1) (TreeAlg.searchS (swRise cs K' j) 0 (j + 1)).val (j + 1) t 0 M ht hM
    rcases h with rfl | h
    · exact h1
    · exact swVersions_small hM cnt (j + 1) _ h1 t' h

end

/-- **The selector of two words.** -/
theorem splitBuild_small {u v : Word} (hu : Words.word B u) (hv : Words.word B v) (h : u.length + v.length + 1 ≤ B) : Words.split B (splitBuild u v).val := by
  have hp := msort_perm (fun x y : ℕ => decide (x ≤ y)) (u ++ v).length (u ++ v)
  simp only [splitBuild, val_bind, val_pure, val_appendL, val_lenL, val_ofPair, val_toArrayL]
  have hM : (u ++ v).length ≤ B := by rw [List.length_append]; omega
  have h0 := fun cs => swBuild_small cs (kerBuild u).val (kerBuild v).val 0 _ 0 _ le_rfl hM
  refine ⟨fun c hc => ?_, kerBuild_small hu (by omega), kerBuild_small hv (by omega), fun t ht => ?_⟩
  · rcases List.mem_cons.1 (List.mem_toArray.1 hc) with rfl | hc
    · exact Nat.zero_le _
    · rcases List.mem_append.1 (hp.mem_iff.1 hc) with hc | hc
      · exact hu c hc
      · exact hv c hc
  · rcases List.mem_cons.1 (List.mem_toArray.1 ht) with rfl | ht
    · exact h0 _
    · exact swVersions_small _ _ _ hM _ _ _ (h0 _) t ht

end RangeLIS.Corridor
