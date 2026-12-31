import RangeLIS.Machine.RcBuild

/-!
# The RAM program reads the array

After the first round (`RcTable.lean`) there are two passes: `passC`, upwards, one entry of the array for each round: the entry becomes a word that waits in the cells of the entry. `backC`,
downwards: these words become a list. So the pairs are made in the order of `Final.Tree.load`. At the end the argument of `init` is made.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap Op Tree listOf cell)
open RangeLIS.Machine.Sim

/-- One entry. Register `20`: the end of the array; `21`: the entry that is next. -/
def passC : Cmd :=
  .ifEq 21 20 (litC 5 0 ;; .op (.const 6 5))
    (.op (.move 22 21) ;; loadC 8 ;; isC 16 2 (litC 8 0) (litC 9 0 ;; newC 8 8 9) ;; .op (.move 22 21) ;; storeC 8 ;; .op (.const 23 2) ;; .op (.add 21 21 23))

/-- `two`: there are two parameters. -/
def backC (two : Bool) : Cmd :=
  .ifEq 21 3 ((if two then newC 6 6 7 else .skip) ;; newC 1 5 6 ;; litC 2 0 ;; .op (.const 20 0) ;; .op (.const 6 1))
    (.op (.const 23 2) ;; .op (.sub 21 21 23) ;; .op (.move 22 21) ;; loadC 8 ;; newC 5 8 5)

/-- The two cells of an entry. -/
def pairOf : Option ℤ → ℕ × ℕ
  | none => (2, 0)
  | some v => (sign v, v.natAbs)

/-! ### The list, in two passes -/

def cells : List (Option ℤ) → Heap → Heap × List Word
  | [], h => (h, [])
  | c :: l, h => ((cells l ((cell c).load h).1).1, ((cell c).load h).2 :: (cells l ((cell c).load h).1).2)

def link (us : List Word) (s : Heap × Word) : Heap × Word := us.foldr (fun u s => Final.cons s.1 u s.2) s

theorem load_list : ∀ (A : List (Option ℤ)) (h : Heap), (listOf (A.map cell)).load h = link (cells A h).2 ((cells A h).1, .num 0)
  | [], _ => rfl
  | c :: l, h => by
    change Final.cons _ _ _ = Final.cons _ _ _
    rw [load_list l]
    rfl

theorem link_last (us : List Word) (u : Word) (s : Heap × Word) : link (us ++ [u]) s = link us (Final.cons s.1 u s.2) := by simp [link]

theorem length_cells : ∀ (A : List (Option ℤ)) (h : Heap), (cells A h).2.length = A.length
  | [], _ => rfl
  | c :: l, h => by simp [cells, length_cells l]

variable {R : Size} {Q Q' H : Post} {r r' : Reg → ℕ} {m m' : ℕ → ℕ} {M : Final.Machine} {a b E N K K' n x y : ℕ} {h : Heap} {J : ℕ × ℕ × ℕ} {O O' : Slot → Option Word}
  {Y Y' : ℕ → Option Word} {Z Z' : ℕ → Option (ℕ × ℕ)} {g : Place} {w c p v : Word} {two : Bool}

/-- The numbers of the input in the registers; `c`, `p`: the two programs. -/
def given (a n x y : ℕ) (c p : Option Word) : Slot → Option Word := fun i =>
  if i = 0 then c else if i = 1 then some (.num a) else if i = 2 then some (.num n) else if i = 6 then some (.num x) else if i = 7 then some (.num y) else if i = 14 then p else none

/-- Other modes. -/
theorem Built.jump {j : ℕ × ℕ × ℕ} (o : Built M a E N K h J O Y Z r m g) (h1 : r' 6 = j.1 ∧ r' 20 = j.2.1 ∧ r' 21 = j.2.2) (e : ∀ i ∉ [(6 : Reg), 20, 21, 22, 23], r' i = r i) :
    Built M a E N K h j O Y Z r' m g := by
  have t : ∀ k ∈ [(6 : Reg), 20, 21, 22, 23], k ∈ [(6 : Reg), 7, 8, 9, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31] := by decide
  refine o.regs ⟨⟨(e 7 (by decide)).trans o.own.free, (e 8 (by decide)).trans o.own.word, fun i w hw => ?_, o.own.most, o.own.full, o.own.near, o.own.few, h1, o.own.none'⟩, ?_⟩ rfl
  · have gd := o.own.good hw
    rw [e _ fun k => (ok_ne gd (t _ k)).1 rfl, e _ fun k => (ok_ne gd (t _ k)).2 rfl]
    exact o.own.regs i w hw
  · rw [e 9 (by decide)]; exact o.own.mem

/-- Raw cells are read into a place without a word. -/
theorem wp_raw (F : Fit R M (a + 2 * E + 1) N) (o : Built M a E N K h J O Y Z r m g) {k : ℕ} {q₀ : ℕ × ℕ} (h22 : r 22 = a + 2 * k) (no : O 8 = none) (raw : Z k = some q₀)
    (q : ∀ r', Built M a E N K h J O Y Z r' m g → r' 16 = q₀.1 → r' 17 = q₀.2 → Q r' m) : wp R (loadC 8) Q H r m := by
  have hc := F.cells
  have hr := F.room
  obtain ⟨hk, m0, m1⟩ := o.raw k q₀ raw
  have e8 : lo 8 = 16 := rfl
  have e8' : hi 8 = 17 := rfl
  have l := small F
  ev l [loadC, e8, e8', h22]
  refine ⟨by omega, by omega, by omega, q _ (o.regs ((o.own.scratch (r' := set (set r 23 1) 22 (a + 2 * k + 1)) fun j hj => ?_).other (d := 8) rfl no fun j h1 h2 => ?_) rfl) ?_ ?_⟩
  · simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hj
    simp only [set, hj, ite_false]
  · have h1 : j ≠ 16 := h1
    have h2 : j ≠ 17 := h2
    simp only [set, h1, h2, ite_false]
  · simp [set]; exact m0
  · simp [set]; exact m1

/-- The words `ws` wait, and then come the raw entries `l`. -/
def Waits (M : Final.Machine) (a E N K : ℕ) (h : Heap) (J : ℕ × ℕ × ℕ) (O : Slot → Option Word) (ws : List Word) (l : List (Option ℤ)) : Post := fun r m =>
  ∃ g, Built M a E N K h J O (fun k => ws[k]?) (fun k => if ws.length ≤ k then (l[k - ws.length]?).map pairOf else none) r m g

theorem wp_pass (F : Fit R M (a + 2 * E + 1) N) (hK : K + 1 ≤ N) {ws : List Word} {e : Option ℤ} {l : List (Option ℤ)} (hn : ws.length < n) (hE : n ≤ E)
    (o : Waits M a E N K h (4, a + 2 * n, a + 2 * ws.length) (given a n x y (some c) (some p)) ws (e :: l) r m) :
    wp R passC (Waits M a E N (K + 1) ((cell e).load h).1 (4, a + 2 * n, a + 2 * (ws ++ [((cell e).load h).2]).length) (given a n x y (some c) (some p)) (ws ++ [((cell e).load h).2]) l) H r m := by
  have l2 := small F 2 (by norm_num)
  have hc := F.cells
  have hr := F.room
  obtain ⟨g, o⟩ := o
  unfold passC wp
  rw [ite_eq_right (by rw [o.own.mode.2.1, o.own.mode.2.2]; dsimp only; omega)]
  simp only [wp_seqs]
  -- the end is the same in both cases
  have last : ∀ (K' : ℕ) (h' : Heap) (w : Word) (O' : Slot → Option Word) (r : Reg → ℕ) (m : ℕ → ℕ) (g : Place), K' ≤ K + 1 → put O' 8 none = given a n x y (some c) (some p) → O' 8 = some w →
      Built M a E N K' h' (4, a + 2 * n, a + 2 * ws.length) O' (fun k => ws[k]?) (fun k => if ws.length ≤ k then ((e :: l)[k - ws.length]?).map pairOf else none) r m g →
      wp R (.op (.move 22 21)) (wp R (storeC 8) (wp R (.op (.const 23 2)) (wp R (.op (.add 21 21 23))
        (Waits M a E N (K + 1) h' (4, a + 2 * n, a + 2 * (ws ++ [w]).length) (given a n x y (some c) (some p)) (ws ++ [w]) l) H) H) H) H r m := by
    intro K' h' w O' r m g le eO own o
    have h21 : r 21 = a + 2 * ws.length := o.own.mode.2.2
    refine wp_store F (o.scratch (r' := set r 22 (r 21)) fun j hj => set_ne' (by rintro rfl; simp at hj)) (k := ws.length) (by simp [set, h21]) (by omega) own (by simp) fun r₁ m o e1 => ?_
    have h21 : r₁ 21 = a + 2 * ws.length := o.own.mode.2.2
    rw [eO] at o
    have e : set r₁ 23 2 21 + set r₁ 23 2 23 = a + 2 * (ws.length + 1) := by simp only [set, Fin.isValue, Fin.reduceEq, ite_true, ite_false, h21]; omega
    refine ⟨l2, by rw [e]; omega, g, ?_⟩
    have o' := (o.jump (j := (4, a + 2 * n, a + 2 * (ws.length + 1))) (r' := set (set r₁ 23 2) 21 (set r₁ 23 2 21 + set r₁ 23 2 23)) ⟨?_, ?_, e⟩ fun i hi => ?_).mono le
    · have eY : putY (fun k => ws[k]?) ws.length (some w) = fun k => (ws ++ [w])[k]? := funext fun k => by
        unfold putY
        dsimp only
        rw [List.getElem?_append]
        split_ifs with h1 h2 h2
        · omega
        · subst h1; simp
        · rfl
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
      rw [eY] at o'
      rw [List.length_append, List.length_singleton]
      refine o'.weak (fun _ => .inl rfl) fun k q₀ hk => ?_
      split_ifs at hk with h1
      unfold putY
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show k - ws.length = (k - (ws.length + 1)) + 1 by omega, List.getElem?_cons_succ]
      exact hk
    · simp only [set, Fin.isValue, Fin.reduceEq, ite_false]; exact o.own.mode.1
    · simp only [set, Fin.isValue, Fin.reduceEq, ite_false]; exact o.own.mode.2.1
    · simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hi
      simp only [set, hi, ite_false]
  have h21 : r 21 = a + 2 * ws.length := o.own.mode.2.2
  refine wp_raw F (o.scratch (r' := set r 22 (r 21)) fun j hj => set_ne' (by rintro rfl; simp at hj)) (k := ws.length) (q₀ := pairOf e) (by simp [set, h21]) rfl (by simp) fun r o h16 h17 => ?_
  cases e with
  | none =>
    refine wp_isC l2 (by decide) (fun _ => ?_) fun k => absurd h16 k
    have o := o.scratch (r' := set r 23 2) fun j hj => set_ne' (by rintro rfl; simp at hj)
    refine wp_lit F o.own (d := 8) (z := 0) rfl rfl fun r o' => ?_
    exact last K _ _ _ r m g (by omega) (by rw [put_put]; exact put_self rfl) (put_eq _ _ _) (o.regs o' rfl)
  | some v =>
    refine wp_isC l2 (by decide) (fun k => ?_) fun _ => ?_
    · rw [h16] at k; simp only [pairOf, sign] at k; split_ifs at k <;> omega
    have o := (o.scratch (r' := set r 23 2) fun j hj => set_ne' (by rintro rfl; simp at hj)).number (i := 8) (z := v) (r' := set r 23 2) rfl rfl (by
      rw [show lo 8 = 16 from rfl, tag_num]; simp [set, h16, pairOf, sign]) (by rw [show hi 8 = 17 from rfl]; simp [set, h17, pairOf]) fun _ _ => rfl
    simp only [wp_seqs]
    refine wp_lit F o.own (d := 9) (z := 0) rfl rfl fun r o' => ?_
    refine Built.new F (o.regs o' rfl) hK (u := 8) (v := 9) rfl rfl (by decide) rfl rfl fun r m g o => ?_
    refine last (K + 1) _ _ _ r m g le_rfl ?_ (put_eq _ _ _) o
    exact funext (all_slots (by simp [put, given]))

theorem wp_back (F : Fit R M (a + 2 * E + 1) N) (hK : K + 1 ≤ N) {us : List Word} {u v : Word} (hE : us.length < E)
    (o : Waits M a E N K h (5, a + 2 * n, a + 2 * (us ++ [u]).length) (put (given a n x y (some c) (some p)) 5 (some v)) (us ++ [u]) [] r m) :
    wp R (backC two) (Waits M a E N (K + 1) (Final.cons h u v).1 (5, a + 2 * n, a + 2 * us.length) (put (given a n x y (some c) (some p)) 5 (some (Final.cons h u v).2)) us []) H r m := by
  have l2 := small F 2 (by norm_num)
  obtain ⟨g, o⟩ := o
  have h3 : r 3 = a := o.own.num (i := 1) rfl
  have h21 : r 21 = a + 2 * (us.length + 1) := by have := o.own.mode.2.2; simpa using this
  unfold backC wp
  rw [ite_eq_right (by omega)]
  simp only [wp_seqs]
  have e : set r 23 2 21 - set r 23 2 23 = a + 2 * us.length := by simp only [set, Fin.isValue, Fin.reduceEq, ite_true, ite_false, h21]; omega
  refine ⟨l2, by simp only [set, Fin.isValue, Fin.reduceEq, ite_true, ite_false, h21]; omega, ?_⟩
  have o' := o.jump (j := (5, a + 2 * n, a + 2 * us.length)) (r' := set (set (set r 23 2) 21 (set r 23 2 21 - set r 23 2 23)) 22 (a + 2 * us.length)) ⟨?_, ?_, ?_⟩ fun i hi => ?_
  · have e2 : set (set (set r 23 2) 21 (set r 23 2 21 - set r 23 2 23)) 22 (set (set r 23 2) 21 (set r 23 2 21 - set r 23 2 23) 21) =
        set (set (set r 23 2) 21 (set r 23 2 21 - set r 23 2 23)) 22 (a + 2 * us.length) := by rw [e]; congr 1
    change wp R (loadC 8) _ H _ m
    rw [e2]
    refine wp_load F o' (k := us.length) (by simp [set]) (d := 8) rfl rfl (w := u) (by simp) fun r o => ?_
    refine Built.new F o hK (u := 8) (v := 5) rfl rfl (by decide) rfl rfl fun r m g o => ⟨g, ?_⟩
    have eY : putY (fun k => (us ++ [u])[k]?) us.length none = fun k => us[k]? := funext fun k => by
      unfold putY
      dsimp only
      rw [List.getElem?_append]
      split_ifs with h1 h2 h2
      · subst h1; simp
      · rfl
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    have eO : put (put (put (put (put (given a n x y (some c) (some p)) 5 (some v)) 8 (some u)) 8 none) 5 none) 5 (some (Final.cons h u v).2) =
        put (given a n x y (some c) (some p)) 5 (some (Final.cons h u v).2) := by
      rw [put_put _ 8, put_self (i := 8) (v := none) rfl, put_put, put_put]
    rw [eY, eO] at o
    exact o.weak (fun _ => .inl rfl) fun k q₀ hk => by simp at hk
  · simp only [set, Fin.isValue, Fin.reduceEq, ite_false]; exact o.own.mode.1
  · simp only [set, Fin.isValue, Fin.reduceEq, ite_false]; exact o.own.mode.2.1
  · simp only [set, Fin.isValue, Fin.reduceEq, ite_true, ite_false, h21]; omega
  · simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hi
    simp only [set, hi, ite_false]

end RangeLIS.Ram.Rc
