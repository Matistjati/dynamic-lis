import RangeLIS.PaperText.XGrowRun

/-!
# Lists of any length: a build, and what a run costs

* `start_grow`: the state and the steps of a build.
* **`turn_run`**: the `(⌊ℓ/2⌋ + 1)`-th insertion or deletion: after it the run is that of a new structure for the list of this moment, with the random bits that are left.
* `Cheap p FU FQ L`: what is said about the steps of a run `L`: every query, and every update without the mark `p`, keeps the bound for the length of the list at that moment; the updates with the mark `p` take "at most the sum of their bounds together".
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)

variable {W : ℕ → Dyn (List Bool) Arr (ℕ × Option ℤ)} {bits : ℕ → Steps ℕ} {n : ℕ} {ok : ℤ → Prop}

/-! ### A build -/

theorem start_grow (hn : 1 ≤ n) (w : List Bool) {xs : Arr} (hv : Vals ok xs) : let ℓ := max n xs.length; let u := w.take (bits ℓ).val
    ((growV W bits n).start w xs).val = ⟨ℓ, ℓ / 2, ((innerV W ℓ).start u xs).val.1, ((innerV W ℓ).start u xs).val.2, w.drop (bits ℓ).val⟩ ∧
      ((growV W bits n).start w xs).cost = ((innerV W ℓ).start u xs).cost + (xs.length + (bits ℓ).cost + 2 * (bits ℓ).val + 4) ∧ Between n ok ℓ (ℓ / 2) ((innerV W ℓ).start u xs).val.1 xs := by
  intro ℓ u
  have l1 : 1 ≤ ℓ := hn.trans (le_max_left _ _)
  have l2 : xs.length ≤ 2 * ℓ := (le_max_right n xs.length).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · simp only [growV, buildV, val_bind, val_pure, val_lenL, val_takeL, val_dropL]; rfl
  · simp only [growV, buildV, val_bind, cost_bind, cost_tick, cost_pure, val_lenL, val_takeL, cost_takeL, cost_dropL, cost_lenL]
    change 1 + (xs.length + 1 + ((bits ℓ).cost + ((bits ℓ).val + 1 + ((bits ℓ).val + 1 + (((innerV W ℓ).start u xs).cost + 0))))) = _
    omega
  · have e : ((innerV W ℓ).start u xs).val.1 = (startG (2 * ℓ) xs).val := by simp only [innerV, gapV, val_bind, val_pure]
    rw [e]
    exact ⟨(startG_spec (by omega) l2).1, hv, by omega, le_max_left _ _, by omega⟩

theorem length_data : ∀ (qs : List (Op Edit)) (xs : Arr), (dataOn freeW xs qs).length ≤ xs.length + qs.length
  | [], _ => le_rfl
  | .ask _ _ :: qs, xs => (length_data qs xs).trans (by rw [List.length_cons]; omega)
  | .edit e :: qs, xs => by
    have h := length_data qs (e.free xs)
    have : (e.free xs).length ≤ xs.length + 1 := by
      cases e with
      | ins i v => simp only [Edit.free]; rw [List.length_insertIdx]; split_ifs <;> omega
      | del i => simp only [Edit.free]; rw [List.length_eraseIdx]; split_ifs <;> omega
      | set i v => simp [Edit.free]
    change (dataOn freeW (e.free xs) qs).length ≤ _
    rw [List.length_cons]; omega

/-- **The operation that builds anew.** -/
theorem turn_run (hn : 1 ≤ n) (w : List Bool) {xs : Arr} (hv : Vals ok xs) {q₁ q₂ : List (Op Edit)} {e : Edit} (hq : ∀ q ∈ q₁, ListOk ok q) (he : ListOk ok (.edit e)) (hm : e.moves = true) :
    let ℓ := max n xs.length; let σ := ((innerV W ℓ).start (w.take (bits ℓ).val) xs).val; let v := w.drop (bits ℓ).val; let y₁ := dataOn freeW xs q₁; let y₂ := e.free y₁
    movesIn q₁ = ℓ / 2 → ∃ c c₀ : ℕ,
      playOn (growV W bits n) freeW ((growV W bits n).start w xs).val xs (q₁ ++ .edit e :: q₂) = (playOn (innerV W ℓ) (listW (2 * ℓ)) σ xs q₁).map bump ++ ⟨.edit e, y₁, none, c⟩ :: playOn (growV W bits n) freeW ((growV W bits n).start v y₂).val y₂ q₂ ∧
      playOn (innerV W ℓ) (listW (2 * ℓ)) σ xs (q₁ ++ [.edit e]) = playOn (innerV W ℓ) (listW (2 * ℓ)) σ xs q₁ ++ [⟨.edit e, y₁, none, c₀⟩] ∧
      c ≤ c₀ + 1 + 120 * ℓ + ((growV W bits n).start v y₂).cost ∧ (∀ d ∈ playOn (innerV W ℓ) (listW (2 * ℓ)) σ xs (q₁ ++ [.edit e]), Near n ℓ d.arr.length) ∧ y₂.length ≤ 2 * ℓ ∧ Vals ok y₂ := by
  intro ℓ σ v y₁ y₂ hj
  obtain ⟨s1, -, s3⟩ := start_grow (W := W) (bits := bits) hn w hv
  obtain ⟨h1, h2, G', s', h3, h4, h5, h6⟩ := quiet_run (bits := bits) (v := v) q₁ (ℓ / 2) σ.1 σ.2 xs s3 hq hj.le
  rw [hj, Nat.sub_self] at h3 h6
  obtain ⟨f1, f2, f3, -⟩ := free_facts (c := 2 * ℓ) e h6.vals he (Or.inl (by have := h6.room; omega))
  have g := (editG_cells h6.holds e).1
  rw [f1] at g
  have l1 : 1 ≤ 2 * ℓ := by have : n ≤ ℓ := le_max_left _ _
                            omega
  have iv : ((innerV W ℓ).edit (G', s') e).val.1 = (editG G' e).val.1 := rfl
  obtain ⟨r1, r2⟩ := listG_spec l1 (iv ▸ g : Holds (2 * ℓ) y₂ ((innerV W ℓ).edit (G', s') e).val.1)
  refine ⟨((growV W bits n).edit ⟨ℓ, 0, G', s', v⟩ e).cost, ((innerV W ℓ).edit (G', s') e).cost, ?_, ?_, ?_, ?_, ?_, f2⟩
  · rw [playOn_append, s1]
    change playOn (growV W bits n) freeW ⟨ℓ, ℓ / 2, σ.1, σ.2, v⟩ xs q₁ ++ playOn (growV W bits n) freeW (stateOn (growV W bits n) ⟨ℓ, ℓ / 2, σ.1, σ.2, v⟩ q₁) y₁ (.edit e :: q₂) = _
    rw [h1, h3]
    have st : ((growV W bits n).edit ⟨ℓ, 0, G', s', v⟩ e).val = ((growV W bits n).start v y₂).val := by
      simp only [growV, val_bind, hm]
      rw [show (listG ((gapV (W ℓ) (2 * ℓ)).edit (G', s') e).val.1).val = y₂ from r1]
    exact congrArg (_ ++ ·) (congrArg (List.cons _) (congrArg (fun x => playOn (growV W bits n) freeW x y₂ q₂) st))
  · rw [playOn_append]
    have : stateOn (innerV W ℓ) σ q₁ = (G', s') := h4
    rw [this, h5]; rfl
  · simp only [growV, cost_bind, cost_tick, hm]
    rw [show (listG ((gapV (W ℓ) (2 * ℓ)).edit (G', s') e).val.1).val = y₂ from r1]
    have r2' : (listG ((gapV (W ℓ) (2 * ℓ)).edit (G', s') e).val.1).cost ≤ 60 * (2 * ℓ) := r2
    change 1 + (((innerV W ℓ).edit (G', s') e).cost + ((listG ((gapV (W ℓ) (2 * ℓ)).edit (G', s') e).val.1).cost + (buildV W bits n v y₂).cost)) ≤ _
    omega
  · intro d hd
    have : playOn (innerV W ℓ) (listW (2 * ℓ)) σ xs (q₁ ++ [.edit e]) = playOn (innerV W ℓ) (listW (2 * ℓ)) σ xs q₁ ++ [⟨.edit e, y₁, none, ((innerV W ℓ).edit (G', s') e).cost⟩] := by
      rw [playOn_append, show stateOn (innerV W ℓ) σ q₁ = (G', s') from h4, h5]; rfl
    rw [this] at hd
    rcases List.mem_append.1 hd with c | c
    · exact h2 d c
    · rw [List.mem_singleton.1 c]; exact ⟨h6.size, h6.near.trans (by change 2 * max n (y₁.length - 0) ≤ 2 * max n y₁.length; omega)⟩
  · have := h6.room
    rw [hm] at f3
    simp only [ite_true] at f3
    change (e.free y₁).length ≤ 2 * ℓ
    change y₁.length + 0 + 1 ≤ 2 * ℓ at this
    change (e.free y₁).length ≤ y₁.length + 1 at f3
    omega

/-! ### What a run costs -/

/-- The updates with the mark `p`. -/
def marked (p : Edit → Bool) (d : Done Arr Edit) : Bool := match d.op with
  | .edit e => p e
  | .ask _ _ => false

/-- The sum of `f` over the marked updates. -/
noncomputable def psum (p : Edit → Bool) (f : Done Arr Edit → ℝ) (L : List (Done Arr Edit)) : ℝ := ((L.filter (marked p)).map f).sum

structure Cheap (p : Edit → Bool) (FU FQ : ℕ → ℝ) (L : List (Done Arr Edit)) : Prop where
  asks : ∀ d ∈ L, ∀ l r, d.op = .ask l r → (d.steps : ℝ) ≤ FQ d.arr.length
  rest : ∀ d ∈ L, ∀ e, d.op = .edit e → p e = false → (d.steps : ℝ) ≤ FU d.arr.length
  sum : psum p (fun d => (d.steps : ℝ)) L ≤ psum p (fun d => FU d.arr.length) L

section sums
variable {p : Edit → Bool} {f g : Done Arr Edit → ℝ}

theorem psum_append (L L' : List (Done Arr Edit)) : psum p f (L ++ L') = psum p f L + psum p f L' := by
  rw [psum, List.filter_append, List.map_append, List.sum_append]; rfl

theorem psum_cons (d : Done Arr Edit) (L : List (Done Arr Edit)) : psum p f (d :: L) = (if marked p d then f d else 0) + psum p f L := by
  rw [psum, List.filter_cons]
  split_ifs with h
  · rw [List.map_cons, List.sum_cons]; rfl
  · rw [zero_add]; rfl

theorem psum_mono : ∀ {L : List (Done Arr Edit)}, (∀ d ∈ L, f d ≤ g d) → psum p f L ≤ psum p g L
  | [], _ => le_rfl
  | d :: L, h => by
    rw [psum_cons, psum_cons]
    have h1 := psum_mono (L := L) fun e he => h e (List.mem_cons_of_mem _ he)
    have h2 := h d List.mem_cons_self
    split_ifs <;> linarith

theorem psum_bump : ∀ L : List (Done Arr Edit), psum p (fun d => (d.steps : ℝ)) (L.map bump) = psum p (fun d => (d.steps : ℝ)) L + psum p (fun _ => 1) L
  | [] => by simp [psum]
  | d :: L => by
    rw [List.map_cons, psum_cons, psum_cons, psum_cons, psum_bump L]
    have : marked p (bump d) = marked p d := rfl
    rw [this]
    split_ifs
    · simp only [bump]; push_cast; ring
    · ring

theorem psum_arr (F : ℕ → ℝ) : ∀ L : List (Done Arr Edit), psum p (fun d => F d.arr.length) (L.map bump) = psum p (fun d => F d.arr.length) L
  | [] => rfl
  | d :: L => by rw [List.map_cons, psum_cons, psum_cons, psum_arr F L]; rfl

theorem psum_const (c : ℝ) : ∀ L : List (Done Arr Edit), psum p (fun _ => c) L = c * psum p (fun _ => 1) L
  | [] => by simp [psum]
  | d :: L => by
    rw [psum_cons, psum_cons, psum_const c L]
    split_ifs <;> ring

theorem Cheap.append {FU FQ : ℕ → ℝ} {L L' : List (Done Arr Edit)} (h : Cheap p FU FQ L) (h' : Cheap p FU FQ L') : Cheap p FU FQ (L ++ L') where
  asks d hd := (List.mem_append.1 hd).elim (h.asks d) (h'.asks d)
  rest d hd := (List.mem_append.1 hd).elim (h.rest d) (h'.rest d)
  sum := by rw [psum_append, psum_append]; exact add_le_add h.sum h'.sum

/-- At least the insertions and deletions are marked. -/
theorem moves_marked {τ : Type} (V : Dyn τ Arr Edit) (W : World Arr Edit) (hp : ∀ e : Edit, e.moves = true → p e = true) : ∀ (qs : List (Op Edit)) (σ : V.State) (a : Arr), (movesIn qs : ℝ) ≤ psum p (fun _ => 1) (playOn V W σ a qs)
  | [], _, _ => by simp [movesIn, psum, playOn]
  | .ask l r :: qs, σ, a => by
    have := moves_marked V W hp qs σ a
    rw [playOn_ask, psum_cons, movesIn_cons]
    simpa [isMove, marked] using this
  | .edit e :: qs, σ, a => by
    have := moves_marked V W hp qs (V.edit σ e).val (W.after a e)
    rw [playOn_edit, psum_cons, movesIn_cons]
    change (((if e.moves then 1 else 0) + movesIn qs : ℕ) : ℝ) ≤ (if p e then 1 else 0) + _
    cases k : e.moves with
    | true => rw [hp e k]; simp only [ite_true]; push_cast; linarith
    | false =>
      have : (0 : ℝ) ≤ if p e then 1 else 0 := by split_ifs <;> norm_num
      simp only [Bool.false_eq_true, ite_false, Nat.zero_add]; linarith

end sums

end RangeLIS.PaperText.XGap
