import RangeLIS.PaperText.BContract

set_option linter.style.longLine false

/-!
# lem:conversion, lem:gain-runs (Section 17 of paper 1), lem:reqsel (Section 15 of paper 1)

`C⁰ = T u` for the snapshot word `u` of the node, `B = T w` for the snapshot word `w` that follows. The request selector is `mkJob` of the library, its query
`Job.best`; the lists for `g⁰ - free` are made by `Job.convert`.
-/

namespace RangeLIS.PaperText.B

open RangeLIS.Corridor RangeLIS.Corridor.Alg

/-- `G(x,z) = C⁰(x,z) + B(z,y)`. -/
def G (u w : Word) (y x z : ℕ) : ℤ := T u x z + T w z y
/-- `Ψ_I(x) = max_{z ∈ I, z ≥ x} G(x,z) - max_{x ≤ z ≤ y} G(x,z)` for `I = [l₁, l₂]`. -/
def Psi (u w : Word) (y l₁ l₂ x : ℕ) : ℤ := opt (G u w y x) (max x l₁) l₂ - opt (G u w y x) x y

theorem sum_map_le {α : Type} {f g : α → ℕ} : ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | a :: l, h => by
    have := sum_map_le (l := l) fun b hb => h b (by simp [hb])
    have := h a (by simp)
    simp only [List.map_cons, List.sum_cons]; omega
theorem sum_map_lin {α : Type} (c c' : ℕ) (f g : α → ℕ) : ∀ l : List α, (l.map fun a => c * f a + c' * g a).sum = c * (l.map f).sum + c' * (l.map g).sum
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.sum_cons, sum_map_lin c c' f g l]; ring

/-- A list of runs of `f` has more runs than `f` has breaks. -/
theorem breaks_lt_length : ∀ (rs : List Run) (f : ℕ → ℤ) (lo hi : ℕ), Shows rs f lo hi → breaks f lo hi < rs.length
  | [], _, _, _, h => h.1.elim
  | r :: l, f, lo, hi, ⟨h1, h2⟩ => by
    obtain ⟨-, a2, a3, a4⟩ := V9.covers_cons h1
    have hc : breaks f lo r.hi = 0 := EditsAux.breaks_const (c := r.val) fun x b1 b2 => by
      rw [← h2 x b1 (b2.trans a3), V9.runAt_le b2]
    rcases a4 with ⟨rfl, rfl⟩ | ⟨-, a4⟩
    · rw [hc]; simp
    · have := breaks_lt_length l f (r.hi + 1) hi ⟨a4, fun x b1 b2 => (V9.runAt_gt (by omega)).symm.trans (h2 x (by omega) b2)⟩
      have := W6.breaks_split f lo r.hi hi
      rw [List.length_cons]; omega
/-- The number of maximal runs is the number of breaks plus one. -/
theorem runs_eq_breaks {rs : List Run} {f : ℕ → ℤ} {lo hi : ℕ} (h : Shows rs f lo hi) (hc : rs.IsChain fun r s => r.val ≠ s.val) :
    rs.length = breaks f lo hi + 1 := le_antisymm (V9.length_le_breaks h hc) (breaks_lt_length rs f lo hi h)

/-- The numbers of the running time with `D = 6L`: the unit `D · sig n` of the library is `6 cF L³`. -/
theorem parOK6 (n : ℕ) : ParOK n 1 0 (6 * L n) := by
  have hL := lg_bounds n
  rw [← L_eq] at hL
  refine ⟨le_rfl, by omega, by rw [← L_eq], ?_⟩
  have : 2 ^ L n ≤ 2 ^ (6 * L n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem unit6 (n : ℕ) : 6 * L n * sig n = 6 * cF * L n ^ 3 := by unfold sig; rw [← L_eq]; ring

end RangeLIS.PaperText.B

namespace RangeLIS.PaperText

open RangeLIS.Corridor RangeLIS.Corridor.Alg B

/-! ### lem:conversion -/

/-- lem:conversion. "Let `x < x'` be starts for which `I` contains an allowed end. (a) If `ζ*(x') < λ₁`, then `Ψ_I(x) ≤ Ψ_I(x')`. (b) If `ζ*(x) ∈ I`, then
`Ψ_I(x) = 0`. (c) If `ζ*(x) > λ₂`, then `Ψ_I(x) ≥ Ψ_I(x')`." Here `I = [l₁,l₂]` with `l₂ ≤ y`, as `I ⊆ Z` and `y ≥ max Z`; `I` contains an allowed end for
`x` and for `x'` means `x' ≤ l₂`. `ζ` is `ζ*(x)` and `ζ'` is `ζ*(x')`, the least best end in `[x,y]`, in `[x',y]`. Difference: none. -/
theorem lem_conversion (u w : Word) {y l₁ l₂ x x' ζ ζ' : ℕ} (hI : l₁ ≤ l₂) (hy : l₂ ≤ y) (hx : x < x') (hx' : x' ≤ l₂)
    (hζ : LeastBest (Set.Icc x y) (G u w y x) ζ) (hζ' : LeastBest (Set.Icc x' y) (G u w y x') ζ') :
    (ζ' < l₁ → Psi u w y l₁ l₂ x ≤ Psi u w y l₁ l₂ x') ∧ (ζ ∈ Set.Icc l₁ l₂ → Psi u w y l₁ l₂ x = 0) ∧
      (l₂ < ζ → Psi u w y l₁ l₂ x' ≤ Psi u w y l₁ l₂ x) := by
  rw [leastBest_iff] at hζ hζ'
  have h := convertStmt (T u) (T w) l₁ l₂ y x x' ζ ζ' (isTransfer_T u) (isTransfer_T w) hI hy hx.le hx' hζ hζ'
  refine ⟨h.2.1, fun hm => ?_, fun hc => h.2.2 (hI.trans hc.le)⟩
  have h1 : opt (G u w y x) x y = G u w y x ζ := hζ.opt_eq
  have h2 : opt (G u w y x) (max x l₁) l₂ = G u w y x ζ :=
    opt_eq (max_le hζ.1.1 hm.1) hm.2 fun s s1 s2 => hζ.2.1 s ((le_max_left _ _).trans s1) (s2.trans hy)
  rw [Psi, h1, h2, sub_self]

/-- "`Ψ_I(x) ≤ 0`", and "`ζ*` does not decrease". -/
theorem conversion_facts (u w : Word) {y l₁ l₂ x : ℕ} (hI : l₁ ≤ l₂) (hy : l₂ ≤ y) (hx : x ≤ l₂) :
    Psi u w y l₁ l₂ x ≤ 0 ∧ ∀ x' ζ ζ', x ≤ x' → LeastBest (Set.Icc x y) (G u w y x) ζ → LeastBest (Set.Icc x' y) (G u w y x') ζ' → ζ ≤ ζ' := by
  constructor
  · obtain ⟨t, h1, h2, h3⟩ := exists_eq_opt (G u w y x) (max_le hx hI)
    have h4 := le_opt (G u w y x) ((le_max_left _ _).trans h1) (h2.trans hy)
    rw [Psi, ← h3]; linarith
  · intro x' ζ ζ' hx' h h'
    rw [leastBest_iff] at h h'
    exact h.mono_start (isTransfer_T u) (w := fun z => T w z y) hx' hx' le_rfl le_rfl h'

/-- "For `x ∈ X_I` we have `g⁰(x) - free(x) = δ_I + Ψ_I(x)`": `r` is a run of `δ`, `z = ζ(x)` the least best end for `g⁰(x)`, and `z` lies in the run. -/
theorem conversion_value {n : ℕ} (u w : Word) {q : Req} (hq : ReqOK n q) {r : Run} (hr : r ∈ q.runs) {x z : ℕ}
    (hz : Corridor.IsLeast (fun z => T u x z + wt w q z) (max x q.box.z0) q.box.z1 z) (h1 : r.lo ≤ z) (h2 : z ≤ r.hi) :
    gain (T u) (wt w q) q.box x - opt (G u w q.y x) x q.y = r.val + Psi u w q.y r.lo r.hi x := by
  have c := V9.covers_mem hq.2.2.2 r hr
  have e1 := V9.convVal_eq (isTransfer_T u) (isTransfer_T w) hq hr hz h1 h2
  have e2 := V9.convVal_val (u := u) (w := w) (y := q.y) (i := x) (isTransfer_T u) (isTransfer_T w) c.2.1 (c.2.2.trans hq.2.1)
    (((le_max_left _ _).trans hz.1.1).trans h2)
  rw [e1, V9.chg] at e2
  unfold Psi G at *
  linarith

/-! ### lem:gain-runs -/

/-- The list that is made for `g⁰ - free` of the request `q`. -/
def freeRuns {j : ℕ} (b : Blk j) (rev : Bool) (q : Req) : Steps (List Run) := (mkJob (b.selD rev) q).val.convert (b.selD rev)

/-- lem:gain-runs. "For a list of `N` requests let `H` be the number of runs of all functions `δ` and of all returned functions `g-free` together. Then the
lists for `g⁰-free` have at most `3H+4d` runs, and they are computed in `O((N+H+d)L⁴)` time when the request selectors are known." The returned functions
are what Gains returns, `(ops n j).profiles`. Also: the lists are right. Difference: the program makes two pieces for every run of `δ` where the text
makes three (it takes the piece where `Ψ = 0` and the piece where `Ψ` falls together, as one falling piece). The proof gives a bit more: at most `2H+4d` runs, and `L³` in
place of `L⁴`. -/
theorem lem_gain_runs {n j : ℕ} {b : Blk j} {v : Alg.View} (h : Is n j b v) (rev : Bool) (qs : List Req) (ho : OrderedBoxes (qs.map Req.box))
    (hq : ∀ q ∈ qs, ReqOK n q) :
    let H := (qs.map fun q => q.runs.length).sum + (((ops n j).profiles b rev qs).val.map List.length).sum
    (∀ q ∈ qs, Covers (freeRuns b rev q).val q.box.x0 q.box.x1 ∧
      ∀ x, q.box.x0 ≤ x → x ≤ q.box.x1 → runAt (freeRuns b rev q).val x = gS n v rev q x - freeV n v rev q x) ∧
    (qs.map fun q => (freeRuns b rev q).val.length).sum ≤ 3 * H + 4 * v.d ∧
    (qs.map fun q => (freeRuns b rev q).cost).sum ≤ 72 * cF * ((qs.length + H + v.d) * L n ^ 4) := by
  intro H
  have hf := is_frame h
  have hs := ho.pairwise fun q hq' => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq'; exact (hq a ha).1
  have hc := fun q hq' => W6.job_cost jobCostStmt (parOK6 n) hf rev (hq q hq')
  have hb := W6.convB_sum hf (rev := rev) hq hs ((opsStmt n j).profiles b v h rev qs hq hs)
  have h1 : (qs.map fun q => (freeRuns b rev q).val.length).sum ≤ 2 * (qs.map fun q => q.runs.length).sum + 1 * (qs.map (W6.convB n v rev)).sum := by
    rw [← sum_map_lin]
    exact sum_map_le fun q hq' => by have := (hc q hq').2.2.2; unfold freeRuns; omega
  have h2 : (qs.map fun q => (freeRuns b rev q).cost).sum ≤ 8 * (6 * L n * sig n) * (qs.map fun q => q.runs.length).sum +
      3 * (6 * L n * sig n) * (qs.map (W6.convB n v rev)).sum := by
    rw [← sum_map_lin]
    exact sum_map_le fun q hq' => (hc q hq').2.2.1
  unfold returned at hb
  refine ⟨fun q hq' => ?_, by omega, h2.trans ?_⟩
  · have hN := (factsStmt _ n b v hf rev).2.2.2.2.2.1
    have hs := convStmt runsAlgStmt jobStmt n _ _ q hN.1 hN.2 (hq q hq')
    unfold freeRuns
    rw [hf.sel rev]
    exact hs
  · rw [unit6]
    have hL : 1 ≤ L n := by unfold L; omega
    calc 8 * (6 * cF * L n ^ 3) * (qs.map fun q => q.runs.length).sum + 3 * (6 * cF * L n ^ 3) * (qs.map (W6.convB n v rev)).sum
        ≤ 8 * (6 * cF * L n ^ 3) * (qs.map fun q => q.runs.length).sum +
          3 * (6 * cF * L n ^ 3) * ((((ops n j).profiles b rev qs).val.map List.length).sum + 4 * v.d) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
      _ = 6 * cF * L n ^ 3 * (8 * (qs.map fun q => q.runs.length).sum + 3 * (((ops n j).profiles b rev qs).val.map List.length).sum + 12 * v.d) := by ring
      _ ≤ 6 * cF * L n ^ 3 * (12 * (qs.length + H + v.d) * L n) := by
          refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.le_mul_of_pos_right _ hL)); omega
      _ = _ := by ring

/-- Proof of lem:gain-runs: "A break of `g⁰-free` is a break of `g-free` or of `g-g⁰`." And "the breaks of the first kind are fewer than the returned runs"
(for the maximal runs `rs` of `g - free`; the number of runs is the number of breaks plus one). -/
theorem gain_runs_breaks (n : ℕ) (v : Alg.View) (rev : Bool) (q : Req) :
    breaks (fun x => gS n v rev q x - freeV n v rev q x) q.box.x0 q.box.x1 ≤
      breaks (fun x => gP n v rev q x - freeV n v rev q x) q.box.x0 q.box.x1 +
        breaks (fun x => gP n v rev q x - gS n v rev q x) q.box.x0 q.box.x1 ∧
    ∀ rs, Covers rs q.box.x0 q.box.x1 → (∀ x, q.box.x0 ≤ x → x ≤ q.box.x1 → runAt rs x = gP n v rev q x - freeV n v rev q x) →
      breaks (fun x => gP n v rev q x - freeV n v rev q x) q.box.x0 q.box.x1 < rs.length := by
  refine ⟨W6.convB_le q, ?_⟩
  exact fun rs h1 h2 => breaks_lt_length rs _ _ _ ⟨h1, h2⟩

/-! ### lem:reqsel -/

/-- lem:reqsel. "Let a request be given whose function `δ` has `H` runs. In `O(H L³)` time we can build a structure that does the following in `O(L³)` time.
Given `x ∈ X` and an interval `I ⊆ Z` with `I ∩ [x,n] ≠ ∅`, it returns the maximum of `C⁰(x,z) + ω(z)` over all `z ∈ I` with `z ≥ x`, and the least `z` where
it is attained." The structure is `(mkJob (b.selD rev) q).val`, built from the selector `b.selD rev` that is stored at the node, for each of the two
directions; `I = [i₁,i₂]`. It is a switch tree over the runs of `δ`, as in the appendix of the text. One constant for all `n`, nodes and requests.
Difference: none. -/
theorem lem_reqsel : ∃ c : ℕ, ∀ (n j : ℕ) (b : Blk j) (v : Alg.View), Is n j b v → ∀ (rev : Bool) (q : Req), ReqOK n q →
    (mkJob (b.selD rev) q).cost ≤ c * (q.runs.length * L n ^ 3) ∧
    ∀ x i₁ i₂, q.box.x0 ≤ x → x ≤ q.box.x1 → q.box.z0 ≤ i₁ → i₁ ≤ i₂ → i₂ ≤ q.box.z1 → (Set.Icc i₁ i₂ ∩ Set.Icc x n).Nonempty →
      ((mkJob (b.selD rev) q).val.best (b.selD rev) x i₁ i₂).cost ≤ c * L n ^ 3 ∧
      ∃ m z, ((mkJob (b.selD rev) q).val.best (b.selD rev) x i₁ i₂).val = some (m, z) ∧
        LeastBest (Set.Icc i₁ i₂ ∩ Set.Icc x n) (fun z => v.C₀ n rev x z + wt (v.next n rev) q z) z ∧
        m = v.C₀ n rev x z + wt (v.next n rev) q z := by
  refine ⟨24 * cF, fun n j b v h rev q hq => ?_⟩
  have hf := is_frame h
  have hN := (factsStmt _ n b v hf rev).2.2.2.2.2.1
  have hc := jobCostStmt n 1 0 _ (parOK6 n) _ _ q (W1.frame_grid hf rev) hq
  have hv := (jobStmt n _ _ q hN.1 hN.2 hq).2.1
  rw [← hf.sel rev] at hc hv
  refine ⟨hc.1.trans (le_of_eq (by rw [unit6]; ring)), fun x i₁ i₂ h1 h2 h3 h4 h5 hne => ⟨(hc.2.1 x i₁ i₂).trans (le_of_eq (by rw [unit6]; ring)), ?_⟩⟩
  have h6 : i₂ ≤ n := h5.trans (hq.2.1.trans hq.2.2.1)
  have h7 : x ≤ i₂ := by obtain ⟨s, s1, s2⟩ := hne; exact s2.1.trans s1.2
  have hp := hv x i₁ i₂ h1 h2
  rw [min_eq_left h5, max_eq_left (h3.trans (le_max_right _ _))] at hp
  have e : Set.Icc i₁ i₂ ∩ Set.Icc x n = Set.Icc (max x i₁) i₂ := by rw [Set.Icc_inter_Icc, min_eq_left h6, max_comm]
  cases hr : ((mkJob (b.selD rev) q).val.best (b.selD rev) x i₁ i₂).val with
  | none => rw [hr] at hp; exact absurd hp (not_lt.2 (max_le h7 h4))
  | some r =>
    rw [hr] at hp
    refine ⟨r.1, r.2, rfl, ?_, hp.2⟩
    rw [e, leastBest_iff]; exact hp.1

end RangeLIS.PaperText
