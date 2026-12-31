import RangeLIS.PaperText.XGrowDefs
import RangeLIS.PaperText.XGapMain

/-!
# Lists of any length: the run between two builds

* **`quiet_run`**: without a build the run is that of the structure of the last build, with one step more for each request; all lists have at least `ℓ/2` or at most `n` places (`Near`): "so `ℓ` is always at most a constant times `max(n, m)`".
* **`turn_run`**: the `(⌊ℓ/2⌋ + 1)`-th insertion or deletion builds anew.
* `cut`: every list of requests is quiet, or has a first part that ends with such an operation.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)

/-! ### Reading the list -/

theorem readL_spec : ∀ a : Arr, (readL a).val = (vals a).map decode ∧ (readL a).cost ≤ 2 * a.length + 1
  | [] => ⟨rfl, by simp [readL]⟩
  | none :: a => by
    obtain ⟨h1, h2⟩ := readL_spec a
    simp only [readL, val_bind, cost_bind, cost_tick, List.length_cons]
    exact ⟨h1, by omega⟩
  | some x :: a => by
    obtain ⟨h1, h2⟩ := readL_spec a
    simp only [readL, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons, h1]
    exact ⟨rfl, by omega⟩

theorem listG_spec {k : ℕ} {xs : Arr} {G : GapSt} (hk : 1 ≤ k) (h : Holds k xs G) : (listG G).val = xs ∧ (listG G).cost ≤ 60 * k := by
  obtain ⟨a1, a2⟩ := cellsLay_spec [] h.good
  obtain ⟨b1, b2⟩ := readL_spec (cellsLay G.s G.lay []).val
  rw [h.s_eq] at b1 b2
  rw [a1, List.append_nil] at b1 b2
  have e : vals (slots (slotS k) G.lay) = xs.map code := by rw [vals_slots, h.elems_eq]
  have len : (slots (slotS k) G.lay).length = slotN k := slotLen h
  constructor
  · simp only [listG, val_bind, h.s_eq]
    rw [a1, List.append_nil, b1, e, List.map_map]
    conv_rhs => rw [← List.map_id xs]
    exact List.map_congr_left fun c _ => decode_code c
  · simp only [listG, cost_bind, cost_tick, h.s_eq]
    rw [a1, List.append_nil]
    have c1 := slotN_le' hk
    have c2 : (slotS k + 3) * 2 ^ slotH k ≤ 2 * slotN k := by
      rw [slotN, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by have := two_le_lg k; unfold slotS; omega)
    omega

/-! ### Runs in parts -/

section parts
variable {τ α ε : Type} (V : Dyn τ α ε) (W : World α ε)

/-- The state and the data after the requests. -/
def stateOn : V.State → List (Op ε) → V.State
  | σ, [] => σ
  | σ, .edit e :: qs => stateOn (V.edit σ e).val qs
  | σ, .ask _ _ :: qs => stateOn σ qs

def dataOn : α → List (Op ε) → α
  | a, [] => a
  | a, .edit e :: qs => dataOn (W.after a e) qs
  | a, .ask _ _ :: qs => dataOn a qs

theorem playOn_append (qs' : List (Op ε)) : ∀ (qs : List (Op ε)) (σ : V.State) (a : α), playOn V W σ a (qs ++ qs') = playOn V W σ a qs ++ playOn V W (stateOn V σ qs) (dataOn W a qs) qs'
  | [], _, _ => rfl
  | .edit e :: qs, σ, a => congrArg (List.cons _) (playOn_append qs' qs (V.edit σ e).val (W.after a e))
  | .ask l r :: qs, σ, a => congrArg (List.cons _) (playOn_append qs' qs σ a)

end parts

/-! ### Insertions and deletions in a list of requests -/

def isMove : Op Edit → Bool
  | .edit e => e.moves
  | .ask .. => false

/-- How many insertions and deletions. -/
def movesIn (qs : List (Op Edit)) : ℕ := (qs.filter isMove).length

theorem movesIn_cons (q : Op Edit) (qs : List (Op Edit)) : movesIn (q :: qs) = (if isMove q then 1 else 0) + movesIn qs := by
  rw [movesIn, List.filter_cons]
  cases isMove q with
  | true => simp only [ite_true, List.length_cons]; exact Nat.add_comm _ _
  | false => simp [movesIn]

theorem cut : ∀ (j : ℕ) (qs : List (Op Edit)), movesIn qs ≤ j ∨ ∃ q₁ e q₂, qs = q₁ ++ .edit e :: q₂ ∧ e.moves = true ∧ movesIn q₁ = j
  | _, [] => Or.inl (Nat.zero_le _)
  | j, q :: qs => by
    rw [movesIn_cons]
    cases k : isMove q with
    | false =>
      rcases cut j qs with h | ⟨q₁, e, q₂, h1, h2, h3⟩
      · exact Or.inl (by simpa using h)
      · exact Or.inr ⟨q :: q₁, e, q₂, by rw [h1]; rfl, h2, by rw [movesIn_cons, k]; simpa using h3⟩
    | true =>
      cases q with
      | ask l r => cases k
      | edit e =>
        cases j with
        | zero => exact Or.inr ⟨[], e, qs, rfl, k, rfl⟩
        | succ j =>
          rcases cut j qs with h | ⟨q₁, e', q₂, h1, h2, h3⟩
          · exact Or.inl (by simp only [ite_true]; omega)
          · exact Or.inr ⟨.edit e :: q₁, e', q₂, by rw [h1]; rfl, h2, by rw [movesIn_cons, k]; simp only [ite_true]; omega⟩

/-! ### Between two builds -/

theorem free_facts {ok : ℤ → Prop} {xs : Arr} {c : ℕ} (e : Edit) (hx : Vals ok xs) (he : ListOk ok (.edit e)) (hc : xs.length < c ∨ e.moves = false) :
    e.after c xs = e.free xs ∧ Vals ok (e.free xs) ∧ (e.free xs).length ≤ xs.length + (if e.moves then 1 else 0) ∧ xs.length ≤ (e.free xs).length + (if e.moves then 1 else 0) := by
  have same : e.after c xs = e.free xs := by
    cases e with
    | ins i v => exact ite_eq_left (hc.resolve_right (by simp [Edit.moves]))
    | del i => rfl
    | set i v => rfl
  refine ⟨same, same ▸ vals_after hx he, ?_⟩
  cases e with
  | ins i v =>
    simp only [Edit.free, Edit.moves, ite_true]
    rw [List.length_insertIdx]; split_ifs <;> omega
  | del i =>
    simp only [Edit.free, Edit.moves, ite_true]
    rw [List.length_eraseIdx]; split_ifs <;> omega
  | set i v => simp [Edit.free]

/-- "`ℓ` is always at most a constant times `max(n, m)`." -/
def Near (n ℓ m : ℕ) : Prop := n ≤ ℓ ∧ ℓ ≤ 2 * max n m

/-- One step more. -/
def bump (d : Done Arr Edit) : Done Arr Edit := ⟨d.op, d.arr, d.ans, d.steps + 1⟩

variable {W : ℕ → Dyn (List Bool) Arr (ℕ × Option ℤ)} {bits : ℕ → Steps ℕ} {n : ℕ} {ok : ℤ → Prop}

/-- What holds between two builds: `ℓ`, `j` operations until the next one, the layout `G`, the list `xs`. -/
structure Between (n : ℕ) (ok : ℤ → Prop) (ℓ j : ℕ) (G : GapSt) (xs : Arr) : Prop where
  holds : Holds (2 * ℓ) xs G
  vals : Vals ok xs
  room : xs.length + j + 1 ≤ 2 * ℓ
  size : n ≤ ℓ
  near : ℓ ≤ 2 * max n (xs.length - j)

/-- The inner structure. -/
abbrev innerV (W : ℕ → Dyn (List Bool) Arr (ℕ × Option ℤ)) (ℓ : ℕ) : Dyn (List Bool) Arr Edit := gapV (W ℓ) (2 * ℓ)

theorem quiet_run {ℓ : ℕ} {v : List Bool} : ∀ (qs : List (Op Edit)) (j : ℕ) (G : GapSt) (s : (W ℓ).State) (xs : Arr), Between n ok ℓ j G xs → (∀ q ∈ qs, ListOk ok q) → movesIn qs ≤ j →
    playOn (growV W bits n) freeW ⟨ℓ, j, G, s, v⟩ xs qs = (playOn (innerV W ℓ) (listW (2 * ℓ)) (G, s) xs qs).map bump ∧
    (∀ d ∈ playOn (innerV W ℓ) (listW (2 * ℓ)) (G, s) xs qs, Near n ℓ d.arr.length) ∧
    ∃ G' s', stateOn (growV W bits n) ⟨ℓ, j, G, s, v⟩ qs = ⟨ℓ, j - movesIn qs, G', s', v⟩ ∧ stateOn (innerV W ℓ) (G, s) qs = (G', s') ∧ dataOn (listW (2 * ℓ)) xs qs = dataOn freeW xs qs ∧ Between n ok ℓ (j - movesIn qs) G' (dataOn freeW xs qs)
  | [], j, G, s, xs, b, _, _ => ⟨rfl, fun d hd => by (cases hd), G, s, rfl, rfl, rfl, b⟩
  | .ask l r :: qs, j, G, s, xs, b, hq, hj => by
    obtain ⟨h1, h2, h3⟩ := quiet_run qs j G s xs b (fun q h => hq q (List.mem_cons_of_mem _ h)) hj
    refine ⟨?_, fun d hd => ?_, h3⟩
    · have e : playOn (growV W bits n) freeW ⟨ℓ, j, G, s, v⟩ xs (.ask l r :: qs) = ⟨.ask l r, xs, some ((innerV W ℓ).ask (G, s) l r).val, 1 + ((innerV W ℓ).ask (G, s) l r).cost⟩ :: playOn (growV W bits n) freeW ⟨ℓ, j, G, s, v⟩ xs qs := rfl
      rw [e, h1, Nat.add_comm 1]; rfl
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨b.size, b.near.trans (by change 2 * max n (xs.length - j) ≤ 2 * max n xs.length; omega)⟩
      · exact h2 d hd
  | .edit e :: qs, j, G, s, xs, b, hq, hj => by
    have he := hq _ List.mem_cons_self
    obtain ⟨f1, f2, f3, f4⟩ := free_facts (c := 2 * ℓ) e b.vals he (Or.inl (by have := b.room; omega))
    have g := (editG_cells b.holds e).1
    rw [f1] at g
    rw [movesIn_cons, show isMove (.edit e) = e.moves from rfl] at hj ⊢
    -- the next state
    have step : ∃ j', ((growV W bits n).edit ⟨ℓ, j, G, s, v⟩ e).val = ⟨ℓ, j', ((innerV W ℓ).edit (G, s) e).val.1, ((innerV W ℓ).edit (G, s) e).val.2, v⟩ ∧ ((growV W bits n).edit ⟨ℓ, j, G, s, v⟩ e).cost = ((innerV W ℓ).edit (G, s) e).cost + 1 ∧
        j' + (if e.moves then 1 else 0) = j := by
      simp only [growV, val_bind, cost_bind, cost_tick]
      cases k : e.moves with
      | false => exact ⟨j, rfl, Nat.add_comm 1 _, by simp⟩
      | true =>
        rw [k] at hj
        cases j with
        | zero => simp at hj
        | succ j => exact ⟨j, rfl, Nat.add_comm 1 _, by simp⟩
    obtain ⟨j', s1, s2, s3⟩ := step
    have iv : ((innerV W ℓ).edit (G, s) e).val.1 = (editG G e).val.1 := rfl
    have nb : Between n ok ℓ j' ((innerV W ℓ).edit (G, s) e).val.1 (e.free xs) := ⟨iv ▸ g, f2, by have := b.room; omega, b.size, b.near.trans (by omega)⟩
    obtain ⟨h1, h2, G', s', h3, h4, h5, h6⟩ := quiet_run qs j' _ ((innerV W ℓ).edit (G, s) e).val.2 (e.free xs) nb (fun q h => hq q (List.mem_cons_of_mem _ h)) (by omega)
    have e1 : playOn (growV W bits n) freeW ⟨ℓ, j, G, s, v⟩ xs (.edit e :: qs) = ⟨.edit e, xs, none, ((growV W bits n).edit ⟨ℓ, j, G, s, v⟩ e).cost⟩ :: playOn (growV W bits n) freeW ((growV W bits n).edit ⟨ℓ, j, G, s, v⟩ e).val (e.free xs) qs := rfl
    have e2 : playOn (innerV W ℓ) (listW (2 * ℓ)) (G, s) xs (.edit e :: qs) = ⟨.edit e, xs, none, ((innerV W ℓ).edit (G, s) e).cost⟩ :: playOn (innerV W ℓ) (listW (2 * ℓ)) ((innerV W ℓ).edit (G, s) e).val (e.after (2 * ℓ) xs) qs := rfl
    have jj : j - ((if e.moves then 1 else 0) + movesIn qs) = j' - movesIn qs := by omega
    refine ⟨?_, fun d hd => ?_, G', s', ?_, h4, ?_, ?_⟩
    · rw [e1, e2, s1, s2, f1, h1]; rfl
    · rw [e2, f1] at hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨b.size, b.near.trans (by change 2 * max n (xs.length - j) ≤ 2 * max n xs.length; omega)⟩
      · exact h2 d hd
    · rw [jj, ← h3, ← s1]; rfl
    · change dataOn (listW (2 * ℓ)) (e.after (2 * ℓ) xs) qs = dataOn freeW (e.free xs) qs
      rw [f1]; exact h5
    · rw [jj]; exact h6

end RangeLIS.PaperText.XGap
