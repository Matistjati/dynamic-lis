import RangeLIS.Short.ClaimsLeg

/-!
# Short proof, leg calculations, 4: cutting a calculation into groups

**Paper:** `sec:sizes`: "Each calculation is cut into groups after every `⌈m'/g⌉` of its `m'` points at birth, so into `t ≤ g` groups. (If `m' = 0`, there is one group.)"

`chunks_ok`: the pieces.  `cuts_ok`: the cuts, and each piece is the list of points between two cuts.  `first_ok`: the first name at a cut.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps

/-! ### Pieces -/

theorem chunks_ok {α : Type} {q : ℕ} (hq : 1 ≤ q) : ∀ (fuel : ℕ) (l : List α), l.length ≤ fuel → let r := chunksT q fuel l
    r.val.flatten = l ∧ (∀ p ∈ r.val, p ≠ [] ∧ p.length ≤ q) ∧ r.val.length * q < l.length + q ∧ r.cost ≤ 2 * q + 5 * l.length + 1
  | 0, l, h => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨rfl, by simp [chunksT], by simp [chunksT]; omega, by simp [chunksT]⟩
  | fuel + 1, [], _ => ⟨rfl, by simp [chunksT], by simp [chunksT]; omega, by simp [chunksT]⟩
  | fuel + 1, x :: l, h => by
    have ld : ((x :: l).drop q).length = (x :: l).length - q := List.length_drop
    obtain ⟨h1, h2, h3, h4⟩ := chunks_ok hq fuel ((x :: l).drop q) (by rw [ld]; simp only [List.length_cons] at h ⊢; omega)
    have v : (chunksT q (fuel + 1) (x :: l)).val = (x :: l).take q :: (chunksT q fuel ((x :: l).drop q)).val := rfl
    have c : (chunksT q (fuel + 1) (x :: l)).cost = 1 + ((q + 1) + ((q + 1) + ((chunksT q fuel ((x :: l).drop q)).cost + 0))) := rfl
    intro r
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (chunksT q (fuel + 1) (x :: l)).val.flatten = _
      rw [v, List.flatten_cons, h1, List.take_append_drop]
    · intro p hp
      rw [show r.val = _ from v] at hp
      rcases List.mem_cons.1 hp with rfl | hp
      · refine ⟨fun e => ?_, by rw [List.length_take]; omega⟩
        have := congrArg List.length e
        rw [List.length_take] at this; simp only [List.length_cons, List.length_nil] at this; omega
      · exact h2 p hp
    · rw [show r.val = _ from v, List.length_cons, Nat.succ_mul]
      rw [ld] at h3
      by_cases g : q ≤ (x :: l).length
      · omega
      · have : (x :: l).length - q = 0 := by omega
        rw [this] at h3
        have : (chunksT q fuel ((x :: l).drop q)).val.length = 0 := by
          by_contra n
          have := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero n)
          omega
        rw [this]; simp only [List.length_cons]; omega
    · rw [show r.cost = _ from c]
      rw [ld] at h4
      simp only [List.length_cons] at h4 ⊢
      by_cases g : q ≤ l.length + 1
      · omega
      · have : (x :: l).drop q = [] := List.drop_eq_nil_of_le (by simp only [List.length_cons]; omega)
        rw [this]
        have : (chunksT q fuel ([] : List α)).cost ≤ 1 := by cases fuel <;> simp [chunksT]
        omega

/-! ### Cuts -/

/-- The points of a sorted list between two slots. -/
def between (Z : List PaperText.Below.Pt) (a b : ℤ) : List PaperText.Below.Pt := Z.filter fun c => decide (a < c.1 ∧ c.1 ≤ b)

theorem cutsOf_ok (b : ℤ) : ∀ (Zs : List (List PaperText.Below.Pt)) (a : ℤ), Zs ≠ [] → (2 ≤ Zs.length → ∀ p ∈ Zs, p ≠ []) → a ≤ b → (∀ c ∈ Zs.flatten, a < c.1 ∧ c.1 ≤ b) → (Zs.flatten.Pairwise fun c c' => c.1 < c'.1) →
    let r := cutsOf b Zs
    r.val.length = Zs.length ∧ r.val.getLast? = some b ∧ (a :: r.val).Pairwise (· ≤ ·) ∧ (∀ f p, Zs[f]? = some p → p = between Zs.flatten ((a :: r.val).getD f 0) ((a :: r.val).getD (f + 1) 0)) ∧ r.cost ≤ 2 * Zs.flatten.length + 2 * Zs.length
  | [], _, h, _, _, _, _ => (h rfl).elim
  | [p], a, _, _, hab, hin, _ => by
    refine ⟨rfl, rfl, by simp [cutsOf, hab], fun f p' h => ?_, by simp [cutsOf]⟩
    match f, h with
    | 0, h =>
      obtain rfl : p = p' := by simpa using h
      show p = between ([p].flatten) a b
      unfold between
      rw [List.filter_eq_self.2 fun c hc => decide_eq_true (hin c hc)]; simp
    | f + 1, h => simp at h
  | p :: q :: l, a, _, hne, hab, hin, hs => by
    have pn : p ≠ [] := hne (by simp) p (by simp)
    obtain ⟨p₀, z, rfl⟩ : ∃ p₀ z, p = p₀ ++ [z] := ⟨p.dropLast, p.getLast pn, (List.dropLast_append_getLast pn).symm⟩
    rw [List.flatten_cons, List.pairwise_append] at hs
    obtain ⟨s1, s2, s3⟩ := hs
    have zin := hin z (by simp)
    have big : ∀ c ∈ (q :: l).flatten, z.1 < c.1 ∧ c.1 ≤ b := fun c hc => ⟨s3 z (by simp) c hc, (hin c (by rw [List.flatten_cons]; exact List.mem_append_right _ hc)).2⟩
    have small : ∀ c ∈ p₀ ++ [z], a < c.1 ∧ c.1 ≤ z.1 := fun c hc => by
      refine ⟨(hin c (by rw [List.flatten_cons]; exact List.mem_append_left _ hc)).1, ?_⟩
      rcases List.mem_append.1 hc with m | m
      · exact ((List.pairwise_append.1 s1).2.2 c m z (by simp)).le
      · rw [List.mem_singleton.1 m]
    obtain ⟨h1, h2, h3, h4, h5⟩ := cutsOf_ok b (q :: l) z.1 (by simp) (fun h p hp => hne (by simp) p (List.mem_cons_of_mem _ hp)) zin.2 big s2
    have last : (((p₀ ++ [z]).drop ((p₀ ++ [z]).length - 1)).headD (0, 0)).1 = z.1 := by simp
    have v : (cutsOf b ((p₀ ++ [z]) :: q :: l)).val = z.1 :: (cutsOf b (q :: l)).val := by
      show ((((p₀ ++ [z]).drop ((p₀ ++ [z]).length - 1)).headD (0, 0)).1 :: _) = _
      rw [last]
    intro r
    rw [show r.val = _ from v]
    refine ⟨by simp [h1], ?_, ?_, fun f p' hf => ?_, ?_⟩
    · rw [List.getLast?_cons, h2]; rfl
    · refine List.pairwise_cons.2 ⟨fun c hc => ?_, h3⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact zin.1.le
      · exact zin.1.le.trans ((List.pairwise_cons.1 h3).1 c hc)
    · unfold between
      rw [List.flatten_cons, List.filter_append]
      cases f with
      | zero =>
        obtain rfl : p₀ ++ [z] = p' := by simpa using hf
        show p₀ ++ [z] = List.filter (fun c => decide (a < c.1 ∧ c.1 ≤ z.1)) (p₀ ++ [z]) ++ List.filter (fun c => decide (a < c.1 ∧ c.1 ≤ z.1)) (q :: l).flatten
        rw [List.filter_eq_self.2 fun c hc => decide_eq_true (small c hc), List.filter_eq_nil_iff.2 fun c hc => ?_, List.append_nil]
        have := (big c hc).1
        rw [decide_eq_true_eq]; show ¬ (a < c.1 ∧ c.1 ≤ z.1); omega
      | succ f =>
        have := h4 f p' (by simpa using hf)
        rw [List.filter_eq_nil_iff.2 fun c hc => ?_, List.nil_append]
        · exact this
        have lo : z.1 ≤ (z.1 :: (cutsOf b (q :: l)).val).getD f 0 := by
          cases f with
          | zero => exact le_rfl
          | succ f =>
            have fl : f < (cutsOf b (q :: l)).val.length := by
              rw [h1]
              have := (List.getElem?_eq_some_iff.1 (show (q :: l)[f + 1]? = some p' by simpa using hf)).1
              omega
            rw [List.getD_cons_succ, List.getD_eq_getElem _ _ fl]
            exact (List.pairwise_cons.1 h3).1 _ (List.getElem_mem fl)
        have := (small c hc).2
        rw [decide_eq_true_eq, List.getD_cons_succ]; omega
    · have c : r.cost = (p₀ ++ [z]).length + 1 + (((p₀ ++ [z]).length - 1 + 1) + ((cutsOf b (q :: l)).cost + 0)) := rfl
      rw [c, List.flatten_cons, List.length_append (as := p₀ ++ [z])]
      simp only [List.length_cons (a := p₀ ++ [z])]
      omega

/-! ### First names -/

theorem first_ok (c : ℤ) : ∀ (src : List PaperText.Below.Pt) (i : ℤ), (src.Pairwise fun v v' => v'.1 ≤ v.1) → let r := firstT c src i
    (i ≤ r.val ∧ r.val ≤ i + src.length) ∧ (∀ j : ℕ, j < src.length → (r.val ≤ i + j ↔ (src.getD j (0, 0)).1 ≤ c)) ∧ r.cost ≤ src.length + 1
  | [], i, _ => ⟨⟨le_rfl, by simp [firstT]⟩, fun j h => by simp at h, by simp [firstT]⟩
  | v :: l, i, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    by_cases e : v.1 ≤ c
    · have v1 : (firstT c (v :: l) i).val = i := by simp [firstT, e]
      intro r
      rw [show r.val = _ from v1]
      refine ⟨⟨le_rfl, by simp only [List.length_cons]; push_cast; omega⟩, fun j hj => ⟨fun _ => ?_, fun _ => by omega⟩, by show (firstT c (v :: l) i).cost ≤ _; simp [firstT, e]⟩
      cases j with
      | zero => exact e
      | succ j =>
        have jl : j < l.length := by simpa using hj
        rw [List.getD_cons_succ, List.getD_eq_getElem _ _ jl]
        exact (h1 _ (List.getElem_mem jl)).trans e
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := first_ok c l (i + 1) h2
      have v1 : (firstT c (v :: l) i).val = (firstT c l (i + 1)).val := by simp [firstT, e]
      have c1 : (firstT c (v :: l) i).cost = 1 + (firstT c l (i + 1)).cost := by simp [firstT, e]
      intro r
      rw [show r.val = _ from v1, show r.cost = _ from c1]
      refine ⟨⟨by omega, by simp only [List.length_cons]; push_cast; omega⟩, fun j hj => ?_, by simp only [List.length_cons]; omega⟩
      cases j with
      | zero => simp only [List.getD_cons_zero, e, iff_false]; push_cast; omega
      | succ j =>
        rw [List.getD_cons_succ, ← a3 j (by simpa using hj)]
        push_cast; constructor <;> intro h <;> omega

/-! ### Lists of steps -/

theorem steps_val {α β : Type} (f : α → Steps β) : ∀ l : List α, (stepsT f l).val = l.map fun x => (f x).val
  | [] => rfl
  | x :: l => by show (f x).val :: (stepsT f l).val = _; rw [steps_val f l]; rfl

theorem steps_cost {α β : Type} (f : α → Steps β) : ∀ l : List α, (stepsT f l).cost = (l.map fun x => (f x).cost).sum + 1
  | [] => rfl
  | x :: l => by
    show (f x).cost + ((stepsT f l).cost + 0) = _
    rw [steps_cost f l, List.map_cons, List.sum_cons]; omega

end RangeLIS.Short
