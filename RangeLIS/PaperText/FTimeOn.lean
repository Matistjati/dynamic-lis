import RangeLIS.PaperText.FTimeMain

/-!
# "Is this piece on the path of this source?", for the division of `lem:tiling`: one binary search among the main cuts
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open DynLIS.CubeBlock.K5 (last_does)
open DynLIS.CubeOuter (lg)

variable {R S : ℕ} {X s : ℤ} {T K : Finset ℤ} {p : ℤ × ℤ}

theorem zip_tail_mem : ∀ {l : List ℤ}, l.Pairwise (· < ·) → p.1 ∈ l → p.2 ∈ l → p.1 < p.2 → (∀ c ∈ l, c ≤ p.1 ∨ p.2 ≤ c) → p ∈ l.zip l.tail
  | [], _, h, _, _, _ => absurd h List.not_mem_nil
  | [a], _, h1, h2, h, _ => by rw [List.mem_singleton] at h1 h2; omega
  | a :: b :: l, hs, h1, h2, h, hc => by
    rw [List.tail_cons, List.zip_cons_cons, List.mem_cons]
    rw [List.pairwise_cons] at hs
    have ab := hs.1 b List.mem_cons_self
    have p2 : p.2 ∈ b :: l := (List.mem_cons.1 h2).resolve_left fun e => by
      rcases List.mem_cons.1 h1 with e1 | e1
      · omega
      · have := hs.1 _ e1; omega
    have b2 : b ≤ p.2 := (List.mem_cons.1 p2).elim (fun e => e.ge) fun e => ((List.pairwise_cons.1 hs.2).1 _ e).le
    by_cases c : p.1 = a
    · refine .inl (Prod.ext c ?_)
      rcases hc b (List.mem_cons_of_mem _ List.mem_cons_self) with k | k
      · omega
      · exact le_antisymm k b2
    · exact .inr (zip_tail_mem hs.2 ((List.mem_cons.1 h1).resolve_left c) p2 h fun c' hc' => hc c' (List.mem_cons_of_mem _ hc'))

/-- The path of a set of cuts consists of *all* slabs between neighbouring cuts. -/
theorem mem_pathOf : p ∈ pathOf K ↔ p ∈ slabs K := by
  refine ⟨pathOf_slab, fun h => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := mem_slabs.1 h
  exact zip_tail_mem (sort_lt K) ((mem_sort _).2 h1) ((mem_sort _).2 h2) h3 fun c hc => h4 c ((mem_sort _).1 hc)

/-- A piece of the division is on the path of the source in slot `s` if and only if it begins at `s` or later, and it is a main piece or `s` lies in the same main piece.  `m` is the greatest main cut that is not
to the right of the left end of the piece; so the piece is a main piece if and only if it begins at `m`. -/
theorem mem_divide (hp : p ∈ slabs (mainCuts R S X T) ∪ finePieces R S X T) {m : ℤ} (m1 : m ∈ mainCuts R S X T) (m2 : m ≤ p.1) (m3 : ∀ c ∈ mainCuts R S X T, c ≤ p.1 → c ≤ m) :
    p ∈ divide R S X T s ↔ s ≤ p.1 ∧ (m = p.1 ∨ m < s) := by
  constructor
  · intro h
    rcases divide_piece h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨h2, .inl (le_antisymm m2 (m3 _ (mem_slabs.1 h1).1 le_rfl))⟩
    · refine ⟨h2, .inr (not_le.1 fun k => ?_)⟩
      have := h3 m m1 k
      have := (mem_slabs.1 (mem_filter.1 h1).1).2.2.1
      omega
  · rintro ⟨h1, h2⟩
    have u : ∀ c ∈ cutsFrom R S X T s, c ∈ mainCuts R S X T ∪ T := fun c h => (mem_filter.1 h).1
    refine mem_pathOf.2 (mem_slabs.2 ?_)
    rcases mem_union.1 hp with h | h
    · obtain ⟨a1, a2, a3, a4⟩ := mem_slabs.1 h
      refine ⟨mem_filter.2 ⟨mem_union_left _ a1, h1, .inl a1⟩, mem_filter.2 ⟨mem_union_left _ a2, h1.trans a3.le, .inl a2⟩, a3, fun c hc => ?_⟩
      rcases (mem_filter.1 hc).2.2 with k | k
      · exact a4 c k
      · exact .inl (k _ a1 h1)
    · obtain ⟨h, no⟩ := mem_filter.1 h
      obtain ⟨a1, a2, a3, a4⟩ := mem_slabs.1 h
      have ms : m < s := h2.resolve_left fun e => no (e ▸ m1)
      have far : ∀ c' ∈ mainCuts R S X T, s ≤ c' → p.2 ≤ c' := fun c' hc' k =>
        (a4 c' (mem_union_left _ hc')).resolve_left fun e => by have := m3 c' hc' e; omega
      exact ⟨mem_filter.2 ⟨a1, h1, .inr fun c' hc' k => a3.le.trans (far c' hc' k)⟩, mem_filter.2 ⟨a2, h1.trans a3.le, .inr far⟩, a3, fun c hc => a4 c (u c hc)⟩

/-- **The test**, for the array `A` of the main cuts and the array `V` of the slots of the sources. -/
def onT (A V : Array ℤ) (i : ℕ) (L : ℤ × ℤ) : Steps Bool := do
  let k ← DynLIS.CubeBlock.K3.last 0 ((A.size : ℤ) - 1) fun j => return decide (A.getD j.toNat 0 ≤ L.1)
  tick
  let m := A.getD k.toNat 0
  let s := V.getD i 0
  return decide (s ≤ L.1 ∧ (m = L.1 ∨ m < s))

/-- The two arrays are the main cuts and the slots of the sources; `divideT` (`FTimeCuts.lean`) makes them once at the birth, with their steps. -/
theorem onT_spec {r n : ℕ} {D : RouteData r} {Ps : List (ℤ × ℤ)} (hX : 0 ≤ X) (hn : X ≤ n) (hT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ X) (hpath : ∀ i, D.path i = divide R S X T (D.v i).1)
    (hp : ∀ L ∈ Ps, L ∈ slabs (mainCuts R S X T) ∪ finePieces R S X T) : 
    Knows D Ps (2 * lg n + 3) (onT ((mainCuts R S X T).sort (· ≤ ·)).toArray ((nums r).map fun i => (D.v i).1).toArray) := by
  intro i L hL
  have hL' := hp L hL
  set l := (mainCuts R S X T).sort (· ≤ ·) with hl
  have srt : l.Pairwise (· < ·) := sort_lt _
  have mem : ∀ c, c ∈ l ↔ c ∈ mainCuts R S X T := fun c => mem_sort _
  have len : l.length ≤ n + 1 := by
    rw [hl, length_sort]
    refine (card_le_card (t := Icc 0 X) fun c hc => mem_Icc.2 (main_range hX hT hc)).trans ?_
    rw [Int.card_Icc]; omega
  have get : ∀ j : ℤ, 0 ≤ j → j ≤ (l.toArray.size : ℤ) - 1 → ∃ h : j.toNat < l.length, l.toArray.getD j.toNat 0 = l[j.toNat] := fun j h1 h2 => by
    have h : j.toNat < l.length := by rw [List.size_toArray] at h2; omega
    exact ⟨h, by simp [Array.getD, h]⟩
  obtain ⟨⟨q1, q2, q3⟩, q4⟩ := last_does (p := fun j => (return decide (l.toArray.getD j.toNat 0 ≤ L.1) : Steps Bool)) (lo := 0) (hi := (l.toArray.size : ℤ) - 1) (κ := 0) (N := n)
    (G := fun j => l.toArray.getD j.toNat 0 ≤ L.1) (by rw [List.size_toArray]; omega) (by omega) (fun j _ _ => ⟨by simp, le_rfl⟩)
    (fun a b i1 ij j2 h => by
      obtain ⟨a1, a2⟩ := get a i1 (ij.trans j2)
      obtain ⟨b1, b2⟩ := get b (i1.trans ij) j2
      rw [b2] at h; rw [a2]
      rcases ij.eq_or_lt with rfl | ij
      · exact h
      · exact (List.pairwise_iff_getElem.1 srt _ _ a1 b1 (by omega)).le.trans h)
  have ev : (onT ((mainCuts R S X T).sort (· ≤ ·)).toArray ((nums r).map fun i => (D.v i).1).toArray i L).val = decide ((D.v i).1 ≤ L.1 ∧ (l.toArray.getD (DynLIS.CubeBlock.K3.last 0 ((l.toArray.size : ℤ) - 1) fun j => return decide (l.toArray.getD j.toNat 0 ≤ L.1)).val.toNat 0 = L.1 ∨
      l.toArray.getD (DynLIS.CubeBlock.K3.last 0 ((l.toArray.size : ℤ) - 1) fun j => return decide (l.toArray.getD j.toNat 0 ≤ L.1)).val.toNat 0 < (D.v i).1)) := by
    have e : (((nums r).map fun i => (D.v i).1).toArray).getD (i : ℕ) 0 = (D.v i).1 := by simp [Array.getD, nums]
    simp only [onT, val_bind, val_pure, e, ← hl]
  have ec : (onT ((mainCuts R S X T).sort (· ≤ ·)).toArray ((nums r).map fun i => (D.v i).1).toArray i L).cost = (DynLIS.CubeBlock.K3.last 0 ((l.toArray.size : ℤ) - 1) fun j => return decide (l.toArray.getD j.toNat 0 ≤ L.1)).cost + 1 := by
    simp only [onT, cost_bind, cost_tick, cost_pure, ← hl]
  rw [ev, ec]
  set k := (DynLIS.CubeBlock.K3.last 0 ((l.toArray.size : ℤ) - 1) fun j => return decide (l.toArray.getD j.toNat 0 ≤ L.1)).val with hk
  change 0 ≤ k + 1 at q1
  change k ≤ _ at q2
  change ∀ j, 0 ≤ j → j ≤ _ → (j ≤ k ↔ _) at q3
  have L0 : 0 ≤ L.1 := by
    rcases mem_union.1 hL' with h | h
    · exact (main_range hX hT (mem_slabs.1 h).1).1
    · rcases mem_union.1 (mem_slabs.1 (mem_filter.1 h).1).1 with h | h
      · exact (main_range hX hT h).1
      · exact (hT _ h).1
  have find : ∀ c ∈ mainCuts R S X T, c ≤ L.1 → ∃ j : ℤ, 0 ≤ j ∧ j ≤ k ∧ j ≤ (l.toArray.size : ℤ) - 1 ∧ ∃ h : j.toNat < l.length, l[j.toNat] = c := fun c hc h => by
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem ((mem c).2 hc)
    have b : (j : ℤ) ≤ (l.toArray.size : ℤ) - 1 := by rw [List.size_toArray]; omega
    obtain ⟨a1, a2⟩ := get j (by omega) b
    refine ⟨j, by omega, (q3 j (by omega) b).2 ?_, b, a1, by simpa using e⟩
    rw [a2]; simp only [Int.toNat_natCast]; omega
  have k0 : 0 ≤ k := by obtain ⟨j, j0, jk, -⟩ := find 0 zero_mem L0; omega
  obtain ⟨b1, b2⟩ := get k k0 q2
  have m2 := (q3 k k0 q2).1 le_rfl
  rw [b2] at m2 ⊢
  refine ⟨?_, by change _ ≤ lg n * (0 + 1) + 1 at q4; omega⟩
  rw [hpath i, decide_eq_decide]
  refine (mem_divide hL' ((mem _).1 (List.getElem_mem b1)) m2 fun c hc h => ?_).symm
  obtain ⟨j, j0, jk, -, h', rfl⟩ := find c hc h
  rcases jk.eq_or_lt with rfl | jk
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.1 srt _ _ h' b1 (by omega)).le

end RangeLIS.PaperText.Below
