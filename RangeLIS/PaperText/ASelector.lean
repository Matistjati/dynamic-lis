import RangeLIS.PaperText.AStatic
import RangeLIS.PaperText.AIndex
import RangeLIS.Corridor.FrozenCostMain

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 12 of paper 1, "Selectors": `lem:selector`
-/

namespace RangeLIS.PaperText

/-- The interval `I = [lo, hi]` cut with `[x, y]`. -/
def cutI (lo hi x y : ℕ) : Set ℕ := {s | (lo ≤ s ∧ s ≤ hi) ∧ x ≤ s ∧ s ≤ y}

theorem cutI_iff {lo hi x y s : ℕ} : s ∈ cutI lo hi x y ↔ max lo x ≤ s ∧ s ≤ min hi y := by
  unfold cutI; simp only [Set.mem_ofPred_eq]; omega

/-- **`lem:selector`** (Section "Selectors"). "Let `w₁` and `w₂` be words with `m` heights together, all distinct, and with transfers
`T₁` and `T₂`. In `O((m+1)L³)` time we can build a structure that does the following in `O(L²)` time. Given `x ≤ y` and an interval
`I` with `I ∩ [x,y] ≠ ∅`, it returns `max_{s ∈ I∩[x,y]} (T₁(x,s) + T₂(s,y))` and the least `s ∈ I ∩ [x,y]` for which the maximum is
attained."

Difference: the constant is explicit (`300`), a time is a number of steps of the library's cost model. As everywhere, the heights
are at most `n`. Proved from `Corridor.splitBest_val'`, `Corridor.splitBuild_cost`, `Corridor.splitBest_cost`. The formal procedure
is that of the text (Appendix A of paper 1): candidates, one version of a switch tree for every candidate end; it stores one switch per
inner node instead of two, as only the least best row is asked for. -/
theorem lem_selector (w₁ w₂ : List ℕ) (hw : IsWord (w₁ ++ w₂)) (n : ℕ) (hn : ∀ h ∈ w₁ ++ w₂, h ≤ n) :
    (Corridor.splitBuild w₁ w₂).cost ≤ 300 * ((w₁ ++ w₂).length + 1) * LL n ^ 3 ∧
    ∀ x y lo hi, x ≤ y → (cutI lo hi x y).Nonempty →
      let r := Corridor.splitBest (Corridor.splitBuild w₁ w₂).val x y lo hi
      IsGreatest {v : ℤ | ∃ s ∈ cutI lo hi x y, (transfer w₁ x s : ℤ) + transfer w₂ s y = v} r.val.1 ∧
      IsLeast {s | s ∈ cutI lo hi x y ∧ (transfer w₁ x s : ℤ) + transfer w₂ s y = r.val.1} r.val.2 ∧
      r.cost ≤ 300 * LL n ^ 2 := by
  have hm : w₁.length + w₂.length = (w₁ ++ w₂).length := List.length_append.symm
  have hl : Corridor.lg (w₁.length + w₂.length) ≤ LL n := hm ▸ Corridor.lg_mono (hw.length_le hn)
  refine ⟨?_, fun x y lo hi hxy hne => ?_⟩
  · refine (Corridor.splitBuild_cost w₁ w₂).trans ?_
    rw [hm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hm ▸ hl) 3)
  · intro r
    obtain ⟨s₀, hs₀⟩ := hne
    have h0 := cutI_iff.1 hs₀
    obtain ⟨h1, h2⟩ := Corridor.splitBest_val' (u := w₁) (v := w₂) (Corridor.isTransfer_T _) (Corridor.isTransfer_T _)
      (h0.1.trans h0.2)
    have h3 := h2.opt_val
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h2
    have e : ∀ s, (transfer w₁ x s : ℤ) + transfer w₂ s y = Corridor.T w₁ x s + Corridor.T w₂ s y := fun s => by
      rw [transfer_eq_T, transfer_eq_T]
    have hv : r.val.1 = Corridor.T w₁ x r.val.2 + Corridor.T w₂ r.val.2 y := h1.trans h3
    refine ⟨⟨⟨r.val.2, cutI_iff.2 ⟨a1, a2⟩, by rw [e, hv]⟩, ?_⟩, ⟨⟨cutI_iff.2 ⟨a1, a2⟩, by rw [e, hv]⟩, ?_⟩, ?_⟩
    · rintro v ⟨s, hs, rfl⟩
      obtain ⟨b1, b2⟩ := cutI_iff.1 hs
      rw [e, hv]; exact a3 s b1 b2
    · rintro s ⟨hs, he⟩
      obtain ⟨b1, b2⟩ := cutI_iff.1 hs
      by_contra hlt
      have := a4 s b1 (not_le.1 hlt)
      rw [e, hv] at he
      exact absurd he (by simpa using this.ne)
    · exact (Corridor.splitBest_cost w₁ w₂ x y lo hi).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2))

/-- "The selector in the other direction, for `w̄₂` and `w̄₁`, returns the greatest such `s`, by (eq:reverse)": the ends `x, y` become
`n-y, n-x`, the interval `[lo,hi]` becomes `[n-hi, n-lo]`, and the returned `s'` stands for `s = n - s'`. The times are those of
`lem_selector`. -/
theorem lem_selector_reverse (w₁ w₂ : List ℕ) (hw : IsWord (w₁ ++ w₂)) (n : ℕ) (hn : ∀ h ∈ w₁ ++ w₂, h ≤ n)
    (x y lo hi : ℕ) (hxy : x ≤ y) (hy : y ≤ n) (hh : hi ≤ n) (hne : (cutI lo hi x y).Nonempty) :
    let r := Corridor.splitBest (Corridor.splitBuild (revW n w₂) (revW n w₁)).val (n - y) (n - x) (n - hi) (n - lo)
    IsGreatest {v : ℤ | ∃ s ∈ cutI lo hi x y, (transfer w₁ x s : ℤ) + transfer w₂ s y = v} r.val.1 ∧
      IsGreatest {s | s ∈ cutI lo hi x y ∧ (transfer w₁ x s : ℤ) + transfer w₂ s y = r.val.1} (n - r.val.2) ∧
      r.cost ≤ 300 * LL n ^ 2 ∧ (Corridor.splitBuild (revW n w₂) (revW n w₁)).cost ≤ 300 * ((w₁ ++ w₂).length + 1) * LL n ^ 3 := by
  intro r
  have hw₁ : IsWord w₁ := ⟨(List.nodup_append.1 hw.nodup).1, fun h hh => hw.pos h (List.mem_append_left _ hh)⟩
  have hw₂ : IsWord w₂ := ⟨(List.nodup_append.1 hw.nodup).2.1, fun h hh => hw.pos h (List.mem_append_right _ hh)⟩
  have hr : IsWord (revW n w₂ ++ revW n w₁) := by rw [← revW_append]; exact (revW_isWord n _ hw hn).1
  have hrn : ∀ h ∈ revW n w₂ ++ revW n w₁, h ≤ n := by
    rw [← revW_append]; exact (revW_isWord n _ hw hn).2
  have hlo : ∀ {s}, s ∈ cutI lo hi x y → n - s ∈ cutI (n - hi) (n - lo) (n - y) (n - x) := fun {s} hs => by
    unfold cutI at *; simp only [Set.mem_ofPred_eq] at *; omega
  have hol : ∀ {s}, s ∈ cutI (n - hi) (n - lo) (n - y) (n - x) → n - s ∈ cutI lo hi x y ∧ n - (n - s) = s := fun {s} hs => by
    obtain ⟨s₀, h0⟩ := hne
    unfold cutI at *; simp only [Set.mem_ofPred_eq] at *; omega
  have ev : ∀ {s}, s ∈ cutI lo hi x y → (transfer (revW n w₂) (n - y) (n - s) : ℤ) + transfer (revW n w₁) (n - s) (n - x) =
      transfer w₁ x s + transfer w₂ s y := fun {s} hs => by
    obtain ⟨-, h1, h2⟩ := hs
    rw [eq_reverse n w₂ hw₂ (fun h hh => hn h (List.mem_append_right _ hh)) h2 hy,
      eq_reverse n w₁ hw₁ (fun h hh => hn h (List.mem_append_left _ hh)) h1 (h2.trans hy)]
    ring
  obtain ⟨⟨⟨s, hs, hv⟩, h2⟩, ⟨h3, h4⟩, h6⟩ := (lem_selector (revW n w₂) (revW n w₁) hr n hrn).2 (n - y) (n - x) (n - hi) (n - lo)
    (by omega) (hne.elim fun s hs => ⟨_, hlo hs⟩)
  have hlen : (revW n w₂ ++ revW n w₁).length = (w₁ ++ w₂).length := by simp [revW, Nat.add_comm]
  have hb := (lem_selector (revW n w₂) (revW n w₁) hr n hrn).1
  rw [hlen] at hb
  refine ⟨⟨⟨n - s, (hol hs).1, ?_⟩, ?_⟩, ⟨⟨(hol h3.1).1, ?_⟩, ?_⟩, h6, hb⟩
  · rw [← ev (hol hs).1, (hol hs).2]; exact hv
  · rintro v ⟨t, ht, rfl⟩
    exact h2 ⟨n - t, hlo ht, ev ht⟩
  · rw [← ev (hol h3.1).1, (hol h3.1).2]; exact h3.2
  · rintro t ⟨ht, hv'⟩
    have := h4 ⟨hlo ht, (ev ht).trans hv'⟩
    have h5 : t ≤ n := ht.2.2.trans hy
    change r.val.2 ≤ n - t at this
    omega

/-- From the proof in Appendix A of paper 1: only `0` and the heights of `w₁` and `w₂` matter as starts, ends and cuts ("candidates");
`κ(s)` is the largest candidate `≤ s`. -/
theorem lem_selector_candidates (w₁ w₂ : List ℕ) (hw : IsWord (w₁ ++ w₂)) (κ : ℕ → ℕ)
    (hκ : ∀ s, IsGreatest {c | (c = 0 ∨ c ∈ w₁ ++ w₂) ∧ c ≤ s} (κ s)) (x s y : ℕ) :
    (transfer w₁ x s : ℤ) + transfer w₂ s y = transfer w₁ (κ x) (κ s) + transfer w₂ (κ s) (κ y) := by
  have key : ∀ h ∈ w₁ ++ w₂, ∀ t, h ≤ t ↔ h ≤ κ t := fun h hh t =>
    ⟨fun h1 => (hκ t).2 ⟨Or.inr hh, h1⟩, fun h1 => h1.trans (hκ t).1.2⟩
  simp only [transfer_eq_T]
  rw [Corridor.T_congr (w := w₁) (fun h hh => key h (List.mem_append_left _ hh) x) fun h hh => key h (List.mem_append_left _ hh) s,
    Corridor.T_congr (w := w₂) (fun h hh => key h (List.mem_append_right _ hh) s) fun h hh => key h (List.mem_append_right _ hh) y]

/-- From the same proof: `b_{j+1}(k) - b_j(k) = [θ ≤ c_k < c_{j+1}]`. Here `c = c_j` and `c' = c_{j+1}` are neighbouring candidates (no
height of `w₂` lies between them), `a = c_k` is a candidate, and `b_j(k)` is `T₂(c_k,c_j)` for `c_k ≤ c_j` and `0` otherwise. So from one
candidate end to the next the weights of the rows in one interval increase by `1`. -/
theorem lem_selector_rise (w₂ : List ℕ) (hw : IsWord w₂) (n : ℕ) (hn : ∀ h ∈ w₂, h ≤ n) (c c' : ℕ) (hc : c < c') (hc' : c' ≤ n)
    (hno : ∀ h ∈ w₂, ¬ (c < h ∧ h < c')) :
    ∃ θ ≤ c', ∀ a, a ≤ c ∨ c' ≤ a →
      (if a ≤ c' then (transfer w₂ a c' : ℤ) else 0) - (if a ≤ c then (transfer w₂ a c : ℤ) else 0) =
        if θ ≤ a ∧ a < c' then 1 else 0 := by
  obtain ⟨θ, h1, h2⟩ := lem_jump w₂ hw n hn c' (by omega) hc'
  refine ⟨θ, h1, fun a ha => ?_⟩
  rcases ha with ha | ha
  · have h3 := h2 a (by omega)
    have h4 : (transfer w₂ a (c' - 1) : ℤ) = transfer w₂ a c := by
      rw [transfer_eq_T, transfer_eq_T]
      refine Corridor.T_congr (fun _ _ => Iff.rfl) fun h hh => ?_
      have := hno h hh; omega
    rw [ite_eq_left (by omega), ite_eq_left ha, ← h4, h3]
    simp only [show a < c' by omega, and_true]
  · rw [ite_eq_right (by omega : ¬ a ≤ c), ite_eq_right (by omega : ¬ (θ ≤ a ∧ a < c'))]
    split_ifs with h
    · have : a = c' := by omega
      subst this
      have h0 := transfer_le (w := w₂) (x := a) (z := a) (m := 0) fun s hs => by
        rcases s with _ | ⟨b, s⟩
        · exact le_rfl
        · have := hs.win b (by simp); omega
      omega
    · rfl

end RangeLIS.PaperText
