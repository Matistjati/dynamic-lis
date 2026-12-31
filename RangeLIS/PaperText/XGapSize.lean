import RangeLIS.PaperText.XGapTradeMain
import RangeLIS.PaperText.XGrowMem
import RangeLIS.PaperText.QWholeSize

/-!
# The numbers that the programs for lists store

* **The layout** (`LayoutSmall`): its four numbers and the number of places in every node are at most `12 n`; the leaves hold the codes of the contents of the places, in order, and nothing else.  A code is at most `|v| + 1` for the value `v` (`code_le`).  For the first program the hypotheses do not ask that values are small: a value is an input, and it is only compared and copied.
* **`list_sized`** (paper 2, the program of `list_trade`): the structure below stores numbers of at most `(N+2)^c`, `N = 2 slotN n ≤ 24 n`, by `trade_sized`: after any requests, for **every** outcome of the random bits, and also after every single event of every assignment that the next operation makes.
* `cor_indel_sized` (paper 1, the program of `cor_indel`) is in `XGapSizeLine.lean`.

"After any requests `qs`" covers every adversary: its run is the run on the requests that it makes (`play_eq`).  Not in the statements, as in `trade_sized` and `stored_poly`: numbers that exist only while something is computed, and lengths of lists.
For `cor_indel_sized` also not: what a snapshot that is not finished has made so far.  It is **stored between two operations** (`Corridor/SizeMain.lean`, "What this does not say"); `trade_sized` and `list_sized` have nothing of this kind.  The assignments that an operation makes go to positions below `slotN n` (`editG_cells`).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.BelowHalf (Policy Req Reply arrayRun reach_some)
open RangeLIS.PaperText.Below.Trade (Fit tradeText trade_sized stateQ leafN rowWords lowWords highWords indexQ epochQ leafText lowText highText)

/-! ### The layout -/

def TreeSmall (X : ℕ) : Lay → Prop
  | .leaf m _ => m ≤ X
  | .node m l r => m ≤ X ∧ TreeSmall X l ∧ TreeSmall X r

/-- **All numbers of a layout** for the list `ys`. -/
def LayoutSmall (X : ℕ) (ys : Arr) (G : GapSt) : Prop := G.n ≤ X ∧ G.s ≤ X ∧ G.H ≤ X ∧ G.w ≤ X ∧ TreeSmall X G.lay ∧ elems G.lay = ys.map code

theorem code_le (c : Option ℤ) : |code c| ≤ |c.getD 0| + 1 := by
  cases c with
  | none => simp [code]
  | some v =>
    rw [code, Option.getD_some]
    split_ifs with h
    · rw [abs_of_nonneg h, abs_of_nonneg (by omega)]
    · omega

theorem tree_small {X s : ℕ} : ∀ {j : ℕ} {t : Lay}, Good s j t → t.cnt ≤ X → TreeSmall X t
  | 0, .leaf _ _, _, h => h
  | j + 1, .node m l r, h, h1 => by
    have h3 : m = l.cnt + r.cnt := h.1
    have h1 : m ≤ X := h1
    exact ⟨h1, tree_small h.2.2.1 (by omega), tree_small h.2.2.2 (by omega)⟩
  | _ + 1, .leaf _ _, h, _ => h.elim
  | 0, .node _ _ _, h, _ => h.elim

theorem layout_small {n : ℕ} (hn : 1 ≤ n) {ys : Arr} {G : GapSt} (h : Holds n ys G) : LayoutSmall (12 * n) ys G := by
  have h1 := lg_le n
  have h2 := slotH_le n
  have h3 := slotN_le' hn
  have h4 := two_le_lg n
  have h6 : 2 ^ slotH n ≤ slotN n := Nat.le_mul_of_pos_left _ (by unfold slotS; omega)
  have h7 : slotS n ≤ slotN n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h8 := h.len_le
  exact ⟨by rw [h.n_eq]; omega, by rw [h.s_eq]; omega, by rw [h.H_eq]; omega, by rw [h.w_eq]; omega, tree_small h.good (by rw [h.cnt, List.length_map]; omega), h.elems_eq⟩

/-! ### The state below -/

section below
variable {τ : Type} (V : Dyn τ Arr (ℕ × Option ℤ))

theorem state_sends : ∀ (ms : Moves) (σ : V.State), stateOn V σ (sends ms) = (movesV V σ ms).val
  | [], _ => rfl
  | m :: ms, σ => state_sends ms (V.edit σ (readM m)).val

theorem state_asks (G : GapSt) (l r : ℕ) (σ : V.State) : stateOn V σ (asks G l r) = σ := by
  rw [asks]
  cases (gapRange G l r).val <;> rfl

/-- The state of the list is the layout and the state of the array after the requests to the array. -/
theorem state_gap {n : ℕ} : ∀ (qs : List (Op Edit)) (G : GapSt) (σ : V.State), stateOn (gapV V n) (G, σ) qs = (layG G qs, stateOn V σ (downs G qs))
  | [], _, _ => rfl
  | .ask l r :: qs, G, σ => by
    have h : stateOn (gapV V n) (G, σ) (.ask l r :: qs) = stateOn (gapV V n) (G, σ) qs := rfl
    rw [h, state_gap qs, downs, stateOn_append, state_asks]; rfl
  | .edit e :: qs, G, σ => by
    have h : stateOn (gapV V n) (G, σ) (.edit e :: qs) = stateOn (gapV V n) ((editG G e).val.1, (movesV V σ (editG G e).val.2).val) qs := rfl
    rw [h, state_gap qs, downs, stateOn_append, state_sends]; rfl

theorem data_sends : ∀ (ms : Moves) (a : Arr), dataOn cellsW a (sends ms) = opsApply a (ms.map readM)
  | [], _ => rfl
  | m :: ms, a => data_sends ms (a.set (readM m).1 (readM m).2)

theorem data_asks (G : GapSt) (l r : ℕ) (a : Arr) : dataOn cellsW a (asks G l r) = a := by
  rw [asks]
  cases (gapRange G l r).val <;> rfl

/-- The array holds the cells of the layout. -/
theorem data_gap {n : ℕ} : ∀ (qs : List (Op Edit)) (G : GapSt) (xs : Arr), Holds n xs G → Holds n (dataOn (listW n) xs qs) (layG G qs) ∧ dataOn cellsW (cellsOf G) (downs G qs) = cellsOf (layG G qs)
  | [], _, _, h => ⟨h, rfl⟩
  | .ask l r :: qs, G, xs, h => by
    obtain ⟨h1, h2⟩ := data_gap qs G xs h
    rw [downs, dataOn_append, data_asks]; exact ⟨h1, h2⟩
  | .edit e :: qs, G, xs, h => by
    obtain ⟨a1, a2, -⟩ := editG_cells h e
    obtain ⟨h1, h2⟩ := data_gap qs (editG G e).val.1 (e.after n xs) a1
    rw [downs, dataOn_append, data_sends, a2]; exact ⟨h1, h2⟩

variable (b : ℤ)

theorem state_bot {V : Dyn τ (List ℤ) (ℕ × ℤ)} : ∀ (rs : List (Op (ℕ × Option ℤ))) (σ : V.State), stateOn (botV V b) σ rs = stateOn V σ (rs.map (downB b))
  | [], _ => rfl
  | .edit e :: rs, σ => state_bot rs (V.edit σ (2 * e.1 + 1, low b e.2)).val
  | .ask _ _ :: rs, σ => state_bot rs σ

theorem data_bot : ∀ (rs : List (Op (ℕ × Option ℤ))) (a : Arr), dataOn intsW (twice b a) (rs.map (downB b)) = twice b (dataOn cellsW a rs)
  | [], _ => rfl
  | .edit e :: rs, a => by
    have h : dataOn intsW (twice b a) ((Op.edit e :: rs).map (downB b)) = dataOn intsW ((twice b a).set (2 * e.1 + 1) (low b e.2)) (rs.map (downB b)) := rfl
    rw [h, set_twice, data_bot rs]; rfl
  | .ask _ _ :: rs, a => data_bot rs a

end below

/-! ### Fixed requests as a policy -/

def toReq : Op (ℕ × ℤ) → Req
  | .edit e => .assign e.1 e.2
  | .ask l r => .ask l r

def policyOf (all : List (Op (ℕ × ℤ))) : Policy := fun seen => all[seen.length]?.map toReq

theorem policy_valid {N : ℕ} {all : List (Op (ℕ × ℤ))} (h : ∀ q ∈ all, IntsOk N q) : (policyOf all).Valid N := by
  intro seen q hq
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hq
  have := h o (List.mem_of_getElem? ho)
  cases o with
  | edit e => exact this
  | ask l r => exact ⟨this.1.trans this.2.le, this.2⟩

theorem reach_fixed (S : RangeLIS.BelowHalf.Service (List Bool)) (all : List (Op (ℕ × ℤ))) : ∀ (qs : List (Op (ℕ × ℤ))) (σ : S.State) (seen : List Reply), all.drop seen.length = qs →
    S.reach (policyOf all) qs.length σ seen = (stateOn (ofService S) σ qs, editsOf qs)
  | [], _, _, _ => rfl
  | q :: qs, σ, seen, h => by
    have h1 : policyOf all seen = some (toReq q) := by rw [policyOf, ← List.head?_drop, h]; rfl
    have h2 : all.drop (seen.length + 1) = qs := by rw [← List.drop_drop, h]; rfl
    rw [List.length_cons, reach_some S h1, reach_fixed S all qs _ (_ :: seen) h2]
    cases q <;> rfl

theorem array_edits : ∀ (qs : List (Op (ℕ × ℤ))) (A : List ℤ), arrayRun A (editsOf qs) = dataOn intsW A qs
  | [], _ => rfl
  | .edit e :: qs, A => array_edits qs (A.set e.1 e.2)
  | .ask _ _ :: qs, A => array_edits qs A

/-- The values stay those that were given. -/
theorem gap_run_vals {n : ℕ} {ok : ℤ → Prop} : ∀ (qs : List (Op Edit)) {G : GapSt} {xs : Arr}, Holds n xs G → Vals ok xs → (∀ q ∈ qs, ListOk ok q) → Vals ok (dataOn (listW n) xs qs)
  | [], _, _, _, hv, _ => hv
  | .ask _ _ :: qs, _, _, h, hv, hq => gap_run_vals qs h hv fun q c => hq q (List.mem_cons_of_mem _ c)
  | .edit e :: qs, _, _, h, hv, hq => gap_run_vals qs (editG_cells h e).1 (vals_after hv (hq _ List.mem_cons_self)) fun q c => hq q (List.mem_cons_of_mem _ c)

/-! ### Paper 2 -/

/-- All numbers in a state of `tradeText` for `N` positions: `stateQ` (`USizeGoal.lean`) with the bounds of `trade_sized`. -/
def ArraySmall (d K e a c S N : ℕ) (σ : (tradeText K e a c S).State) : Prop := stateQ (leafN rowWords) lowWords highWords (((N : ℤ) + 2) ^ d) (2 ^ 9 * (K * lg N ^ e * N)) σ

/-- The same after every single event of the assignment `A[p] := v` in the state `σ`. -/
def EventsSmall (d K e a c S N : ℕ) (σ : (tradeText K e a c S).State) (p : ℕ) (v : ℤ) : Prop :=
  let R := (Below.TextFile.assignT σ.1 p v).val
  let I := indexQ (epochQ leafText lowText highText) K e a c S
  ((tradeText K e a c S).assign σ p v).val = (R.1, (I.pushS σ.2 R.2).val) ∧ (∀ z ∈ R.2, Below.Small.event (((N : ℤ) + 2) ^ d) z) ∧ ∀ zs, zs <+: R.2 → ArraySmall d K e a c S N (R.1, (I.pushS σ.2 zs).val)

/-- **The numbers of the program of `list_trade`**: after any requests `qs`, and during the next operation `e'`.  `keys` is the array that the structure below holds: two cells for each cell of the layout, so its values are `b` and the values of the list. -/
theorem list_sized : ∃ d : ℕ, ∀ (K e a c S n : ℕ) (b : ℤ), Fit n S → ∀ (w : List Bool) (xs : Arr), xs.length ≤ n → Vals (b < ·) xs → ∀ qs : List (Op Edit), (∀ q ∈ qs, ListOk (b < ·) q) →
    let V := listTrade K e a c S n b; let N := 2 * slotN n
    let σ : GapSt × (tradeText K e a c (4 * S)).State := stateOn V (V.start w xs).val qs
    N ≤ 24 * n ∧ LayoutSmall (12 * n) (dataOn (listW n) xs qs) σ.1 ∧ ArraySmall d K e a c (4 * S) N σ.2 ∧ σ.2.1.keys = (twice b (cellsOf σ.1)).toArray ∧
    ∀ e' : Edit, ListOk (b < ·) (.edit e') → ∀ ms₁ m ms₂, (editG σ.1 e').val.2 = ms₁ ++ m :: ms₂ → let τ : (tradeText K e a c (4 * S)).State := (movesV (botV (ofService (tradeText K e a c (4 * S))) b) σ.2 ms₁).val
      ArraySmall d K e a c (4 * S) N τ ∧ EventsSmall d K e a c (4 * S) N τ (2 * (readM m).1 + 1) (low b (readM m).2) := by
  obtain ⟨d, h1, h2⟩ := trade_sized
  refine ⟨d, fun K e a c S n b fit w xs hx hv qs hq => ?_⟩
  intro V N σ
  have hn : 1 ≤ n := by have := fit.two; have := fit.le; omega
  have g := (startG_spec hn hx).1
  set G₀ := (startG n xs).val
  set A := twice b (cellsOf G₀)
  have hA : A.length = N := by rw [length_twice, g.length_cells]
  have fit' : Fit A.length (4 * S) := by rw [hA]; exact fit_double fit
  -- the state of the array after requests to the array
  let W := botV (ofService (tradeText K e a c (4 * S))) b
  have at' : ∀ rs : List (Op (ℕ × Option ℤ)), (∀ q ∈ rs, CellsOk (b < ·) (slotN n) q) →
      ArraySmall d K e a c (4 * S) N (stateOn W (W.start w (cellsOf G₀)).val rs) ∧ (∀ p < N, ∀ v : ℤ, EventsSmall d K e a c (4 * S) N (stateOn W (W.start w (cellsOf G₀)).val rs) p v) ∧
        (stateOn W (W.start w (cellsOf G₀)).val rs : (tradeText K e a c (4 * S)).State).1.keys = (twice b (dataOn cellsW (cellsOf G₀) rs)).toArray := fun rs hrs => by
    have ok : ∀ q ∈ rs.map (downB b), IntsOk N q := fun q hq => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hq
      exact downB_ok b (hrs o ho)
    have st : (W.start w (cellsOf G₀)).val = ((tradeText K e a c (4 * S)).start w A).val := by simp only [W, botV, val_bind, (twiceS_spec b (cellsOf G₀)).1]; rfl
    have r := reach_fixed (tradeText K e a c (4 * S)) (rs.map (downB b)) (rs.map (downB b)) ((tradeText K e a c (4 * S)).start w A).val [] rfl
    have pv : (policyOf (rs.map (downB b))).Valid A.length := by rw [hA]; exact policy_valid ok
    have e1 : stateOn W (W.start w (cellsOf G₀)).val rs = ((tradeText K e a c (4 * S)).reach (policyOf (rs.map (downB b))) (rs.map (downB b)).length ((tradeText K e a c (4 * S)).start w A).val []).1 := by
      rw [r, st]; exact state_bot b rs _
    rw [e1]
    refine ⟨?_, fun p hp v => ?_, ?_⟩
    · have := (h1 K e a c (4 * S) A fit' w _ pv (rs.map (downB b)).length).1
      rw [hA] at this; exact this
    · obtain ⟨t1, t2, -, t4⟩ := h2 K e a c (4 * S) A fit' w _ pv (rs.map (downB b)).length p (by rw [hA]; exact hp) v
      rw [hA] at t2 t4
      exact ⟨t1, t2, t4⟩
    · have := (h1 K e a c (4 * S) A fit' w _ pv (rs.map (downB b)).length).2
      refine this.trans ?_
      change (arrayRun A ((tradeText K e a c (4 * S)).reach (policyOf (rs.map (downB b))) (rs.map (downB b)).length ((tradeText K e a c (4 * S)).start w A).val []).2).toArray = _
      rw [r, array_edits, data_bot]
  have st : (V.start w xs).val = (G₀, (W.start w (cellsOf G₀)).val) := (gap_start W hn hx w).1
  have hσ : σ = (layG G₀ qs, stateOn W (W.start w (cellsOf G₀)).val (downs G₀ qs)) := by
    change stateOn V (V.start w xs).val qs = _
    rw [st]; exact state_gap W qs G₀ _
  have hold := (data_gap qs G₀ xs g).1
  have ok := (downs_facts qs g hv hq).1
  have cv := (gap_run_vals qs g hv hq)
  rw [hσ]
  refine ⟨by have := slotN_le' hn; omega, layout_small hn hold, (at' _ ok).1, (at' _ ok).2.2.trans (by rw [(data_gap qs G₀ xs g).2]), fun e' he' ms₁ m ms₂ hm => ?_⟩
  obtain ⟨-, -, a3, -⟩ := editG_cells hold e'
  have okm : ∀ m' ∈ (editG (layG G₀ qs) e').val.2, (readM m').1 < slotN n ∧ ∀ v, (readM m').2 = some v → b < v := fun m' hm' => by
    obtain ⟨x1, x2⟩ := a3 _ (List.mem_map_of_mem (f := readM) hm')
    exact ⟨x1, fun v hv' => vals_after cv he' v (x2 v hv')⟩
  have hm' : (editG (layG G₀ qs) e').val.2 = ms₁ ++ m :: ms₂ := hm
  have ok' : ∀ q ∈ downs G₀ qs ++ sends ms₁, CellsOk (b < ·) (slotN n) q := fun q hq' => by
    rcases List.mem_append.1 hq' with c | c
    · exact ok q c
    · obtain ⟨m', hm'', rfl⟩ := List.mem_map.1 c
      exact okm m' (by rw [hm']; exact List.mem_append_left _ hm'')
  have e2 : (movesV W (stateOn W (W.start w (cellsOf G₀)).val (downs G₀ qs)) ms₁).val = stateOn W (W.start w (cellsOf G₀)).val (downs G₀ qs ++ sends ms₁) := by rw [stateOn_append, state_sends]
  have last := (okm m (by rw [hm']; exact List.mem_append_right _ List.mem_cons_self)).1
  obtain ⟨y1, y2, -⟩ := at' _ ok'
  intro τ
  have e3 : τ = stateOn W (W.start w (cellsOf G₀)).val (downs G₀ qs ++ sends ms₁) := e2
  rw [e3]
  exact ⟨y1, y2 _ (by change _ < 2 * slotN n; omega) _⟩

end RangeLIS.PaperText.XGap
