import RangeLIS.PaperText.ATransfer

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 12 of paper 1: (eq:answer), paths, `lem:uncross`, (eq:reverse)
-/

namespace RangeLIS.PaperText
open Finset

variable {W : ℕ → List ℕ} {k : ℕ} {p q : ℕ → ℕ} {x z x' z' : ℕ}

/-! ### (eq:answer) -/

theorem keyLT_iff {A : Arr} {h h' : ℕ} {a a' : ℤ} (ha : A h = some a) (ha' : A h' = some a') (hh : h < h') :
    (keyLT A h h' ↔ a < a') ∧ (keyLT A h' h ↔ a' ≤ a) := by
  simp only [keyLT, ha, ha', Option.mem_def, Option.some.injEq, exists_eq_left', Prod.Lex.toLex_lt_toLex]
  omega

/-- "So a set of cells is a strictly increasing subsequence of the array if and only if position and key increase together along
it." For two cells at `h < h'`: "key of `h` < key of `h'` ⟺ `A[h] < A[h']`". -/
theorem key_iff {A : Arr} {h h' : ℕ} {a a' : ℤ} (ha : A h = some a) (ha' : A h' = some a') (hh : h < h') :
    keyLT A h h' ↔ a < a' := (keyLT_iff ha ha' hh).1

/-- A set of positions that increase, with increasing keys, is a subsequence of the word, and conversely. -/
theorem incSub_iff_incSubArr {A : Arr} {n : ℕ} {w : List ℕ} (hw : IsWordOf A n w) {l r : ℕ} (hl : 1 ≤ l) (hr : r ≤ n)
    (s : List ℕ) : IncSub w (l - 1) r s ↔ IncSubArr A l r s := by
  have hnd : ∀ a b, keyLT A a b → keyLT A b a → False := by
    rintro a b ⟨u, hu, v, hv, h1⟩ ⟨v', hv', u', hu', h2⟩
    simp only [Option.mem_def] at hu hv hu' hv'
    rw [hv] at hv'; rw [hu] at hu'
    cases hv'; cases hu'
    exact lt_asymm h1 h2
  constructor
  · intro h
    have hm : ∀ a ∈ s, (A a).isSome := fun a ha => ((hw.mem a).1 (h.sub.subset ha)).2.2
    refine ⟨h.inc, fun a ha => by have := h.win a ha; omega, hm, ?_⟩
    have h2 := hw.sorted.sublist h.sub
    refine (h.inc.and h2).imp fun {a b} hab u hu v hv => ?_
    exact (key_iff hu hv hab.1).1 hab.2
  · intro h
    have hkey : s.Pairwise (keyLT A) := by
      refine (h.left.and h.inc).imp_of_mem fun {a b} ha hb hab => ?_
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (h.cell a ha)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h.cell b hb)
      exact (key_iff hu hv hab.1).2 (hab.2 u hu v hv)
    refine ⟨?_, h.left, fun a ha => by have := h.range a ha; omega⟩
    have hsub : s ⊆ w := fun a ha => (hw.mem a).2 ⟨by have := h.range a ha; omega, by have := h.range a ha; omega, h.cell a ha⟩
    have hsn : s.Nodup := h.left.imp fun h => ne_of_lt h
    have : Std.Antisymm (keyLT A) := ⟨fun a b h1 h2 => (hnd a b h1 h2).elim⟩
    exact List.sublist_of_subperm_of_pairwise (hsn.subperm hsub) hkey hw.sorted

/-- **(eq:answer)** (Section "The index of a snapshot"): `LIS(A[l..r]) = T_{w(A)}(l-1, r)`. Difference: none. -/
theorem eq_answer (A : Arr) (n : ℕ) (w : List ℕ) (hw : IsWordOf A n w) (l r : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ n) : LISr A l r = transfer w (l - 1) r := by
  unfold LISr transfer
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, incSub_iff_incSubArr hw hl hr]

/-- The example of the text: `A = (5, 2, 5, empty, 3)` "has the word `w(A) = 2 5 3 1`". -/
example : IsWordOf (fun h => ([none, some 5, some 2, some 5, none, some 3] : List (Option ℤ)).getD h none) 5 [2, 5, 3, 1] := by
  constructor
  · intro h
    rcases Nat.lt_or_ge h 6 with h1 | h1
    · interval_cases h <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  · simp [keyLT, Prod.Lex.toLex_lt_toLex]

/-! ### Paths -/

theorem IsPath.mono_le (h : IsPath k p x z) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ k) : p s ≤ p t :=
  Corridor.IsPath.mono (isPath_iff.1 h) hst ht

theorem IsPath.le (h : IsPath k p x z) : x ≤ z := (isPath_iff.1 h).le

/-- "By `lem:transfer` (b), `T_w(x,z)` is the largest value of a path from `x` to `z`" (`k ≥ 1` words). From the library:
`Corridor.joinsStmt`. -/
theorem path_max (hk : 1 ≤ k) (hW : IsWord (concatW W k)) (hxz : x ≤ z) :
    IsGreatest {v | ∃ p, IsPath k p x z ∧ pathVal W k p = v} (transfer (concatW W k) x z : ℤ) := by
  obtain ⟨h1, p, h2, h3⟩ := joins_concatW W hk x z hxz
  refine ⟨⟨p, isPath_iff.2 h2, by rw [pathVal_eq, h3, transfer_eq_T]⟩, ?_⟩
  rintro v ⟨r, hr, rfl⟩
  rw [pathVal_eq, transfer_eq_T]
  exact h1 r (isPath_iff.1 hr)

/-- **`lem:uncross`** (Section "Paths"). "If `p` and `q` are paths, then so are `min(p,q)` and `max(p,q)`, and
`val(p) + val(q) ≤ val(min(p,q)) + val(max(p,q))`." Difference: none; the ends of the two paths are given, too. From the
library: `Corridor.Cert.path_min`, `path_max`, `pathVal_min_max`. -/
theorem lem_uncross (hk : 1 ≤ k) (hW : IsWord (concatW W k)) (hp : IsPath k p x z) (hq : IsPath k q x' z') :
    IsPath k (fun t => min (p t) (q t)) (min x x') (min z z') ∧
    IsPath k (fun t => max (p t) (q t)) (max x x') (max z z') ∧
    pathVal W k p + pathVal W k q ≤
      pathVal W k (fun t => min (p t) (q t)) + pathVal W k (fun t => max (p t) (q t)) := by
  refine ⟨isPath_iff.2 (Corridor.Cert.path_min (isPath_iff.1 hp) (isPath_iff.1 hq)),
    isPath_iff.2 (Corridor.Cert.path_max (isPath_iff.1 hp) (isPath_iff.1 hq)), ?_⟩
  simp only [pathVal_eq]
  exact Corridor.Cert.pathVal_min_max (fun t _ => trs_isTransfer W t) (isPath_iff.1 hp) (isPath_iff.1 hq)

/-! ### The other direction -/

/-- `w̄`: "the word `w` read backwards, with every height `h` replaced by `n + 1 - h`". -/
def revW (n : ℕ) (w : List ℕ) : List ℕ := (w.map fun h => n + 1 - h).reverse

/-- **(eq:reverse)**: `T_{w̄}(n-z, n-x) = T_w(x,z)`, for heights at most `n` and `0 ≤ x ≤ z ≤ n`. From the library:
`Corridor.flipStmt`. -/
theorem eq_reverse (n : ℕ) (w : List ℕ) (hw : IsWord w) (hn : ∀ h ∈ w, h ≤ n) (hxz : x ≤ z) (hz : z ≤ n) :
    transfer (revW n w) (n - z) (n - x) = transfer w x z := by
  have h : (transfer (revW n w) (n - z) (n - x) : ℤ) = transfer w x z := by
    rw [transfer_eq_T, transfer_eq_T]
    exact Corridor.flipStmt n w (fun h hh => ⟨hw.pos h hh, hn h hh⟩) x z (hxz.trans hz) hz
  exact_mod_cast h

/-- "and `(w₁w₂)‾ = w̄₂ w̄₁`" -/
theorem revW_append (n : ℕ) (w₁ w₂ : List ℕ) : revW n (w₁ ++ w₂) = revW n w₂ ++ revW n w₁ := by
  simp [revW]

/-- `w̄` is a word again, and its heights are at most `n`. -/
theorem revW_isWord (n : ℕ) (w : List ℕ) (hw : IsWord w) (hn : ∀ h ∈ w, h ≤ n) :
    IsWord (revW n w) ∧ ∀ h ∈ revW n w, h ≤ n := by
  have h1 : ∀ h ∈ w, 1 ≤ h ∧ h ≤ n := fun h hh => ⟨hw.pos h hh, hn h hh⟩
  have h2 := Corridor.mem_flip h1
  exact ⟨⟨Corridor.nodup_flip h1 hw.nodup, fun h hh => (h2 h hh).1⟩, fun h hh => (h2 h hh).2⟩

end RangeLIS.PaperText
