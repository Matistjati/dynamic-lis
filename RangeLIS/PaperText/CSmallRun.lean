import RangeLIS.PaperText.CSmallBuild

/-!
# The numbers in the whole state stay small: preprocessing, events, the run

**The invariant `Kept b T`**: all trees of tails and of keys have numbers up to `b` (`Keys`), and each block has a copy with `copyK b (2M) age`, where `age ≤ ⌊S/2⌋`.  So an age is the number of events of the structures in the copy, and the program itself bounds it: at
`age = ⌊S/2⌋` the copy is built again.  `initT_kept`, `eventT_kept`, `textRun_kept`: it holds after preprocessing and after every assignment, **for all random numbers `χ` and every cap `N`**, without `RepT`.  Only the array is tracked exactly (`Cells`), since
a build and the next event read it.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Sizes

open RangeLIS.PaperText Steps DynLIS.CubeOuter

variable {Q b : ℕ} {c : Par} {hS : 1 ≤ c.S} {A : Arr} {a : Array (Option ℤ)}

/-! ### One tail moves -/

theorem keys_ins {t : Ordnode ℤ} (h : Keys b t) {x : ℕ} (hx : x ≤ b) : Keys b ((cubeDict c).ins t x).val := by
  refine Words.Tails.insert h ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hx

theorem keys_del {t : Ordnode ℤ} (h : Keys b t) (x : ℕ) : Keys b ((cubeDict c).del t x).val := Words.Tails.erase h x

/-- **One tail moves**, on any interval `[x,y]` with `x ≤ b`. -/
theorem moveT_kept (hY : c.Y ≤ b) (up : Bool) {x : ℕ} (hx : x ≤ b) (y : ℕ) {t : (cubeDict c).δ} (h : Keys b t) : Keys b (moveT (cubeDict c) up x y t).val := by
  unfold moveT
  simp only [val_ite, val_bind]
  split_ifs
  · exact keys_ins (keys_del h (y+1)) hx
  · exact keys_ins (keys_del h x) (by omega)
  · exact keys_del h x

/-! ### Blocks -/

/-- **The invariant of a block.** -/
def slotK (b : ℕ) (s : Slot Q (cubeScores c hS) (cubeDict c)) : Prop := copyK b (2 * c.M) s.age s.G ∧ Keys b s.ks ∧ s.age ≤ c.S / 2

theorem slotK_mk {G : Cp Q (cubeScores c hS)} {ks : (cubeDict c).δ} {age : ℕ} (h1 : copyK b (2 * c.M) age G) (h2 : Keys b ks) (h3 : age ≤ c.S / 2) : slotK b (⟨G, ks, age⟩ : Slot Q (cubeScores c hS) (cubeDict c)) := ⟨h1, h2, h3⟩

theorem slotK_default : slotK b (default : Slot Q (cubeScores c hS) (cubeDict c)) := ⟨fun _ h => absurd h List.not_mem_nil, Words.tails_nil b, Nat.zero_le _⟩

/-- **The invariant of the state**, without the array. -/
def tablesK (b : ℕ) (tl : Array (cubeDict c).δ) (cp : Array (Slot Q (cubeScores c hS) (cubeDict c))) : Prop := (∀ t ∈ tl, Keys b t) ∧ ∀ s ∈ cp, slotK b s

section
variable {tl : Array (cubeDict c).δ} {cp : Array (Slot Q (cubeScores c hS) (cubeDict c))}

theorem tablesK.tl_get (h : tablesK b tl cp) (k : ℕ) : Keys b tl[k]! := all_get (f := Keys b) h.1 (Words.tails_nil b) k

theorem tablesK.cp_get (h : tablesK b tl cp) (k : ℕ) : slotK b cp[k]! := all_get h.2 slotK_default k

/-- A read after a write. -/
theorem get_set {α : Type} [Inhabited α] (a : Array α) (i : ℕ) (v : α) (j : ℕ) : (j = i ∧ i < a.size ∧ (a.setIfInBounds i v)[j]! = v) ∨ (¬ (j = i ∧ i < a.size) ∧ (a.setIfInBounds i v)[j]! = a[j]!) := by
  by_cases h : i = j
  · subst h
    by_cases h1 : i < a.size
    · left; refine ⟨rfl, h1, ?_⟩
      rw [getElem!_pos _ i (by rw [Array.size_setIfInBounds]; exact h1), Array.getElem_setIfInBounds_self]
    · right; exact ⟨fun h => h1 h.2, by rw [Array.setIfInBounds_eq_of_size_le (by omega)]⟩
  · right
    refine ⟨fun h' => h h'.1.symm, ?_⟩
    rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne h]

/-- The loop changes no age, and no length. -/
theorem loopT_age (up : Bool) (j : ℕ) : ∀ (m k : ℕ) (I : Option (ℕ × ℕ)) (tl : Array (cubeDict c).δ) (cp : Array (Slot Q (cubeScores c hS) (cubeDict c))),
    (loopT c (cubeScores c hS) (cubeDict c) up m k I tl cp).val.2[j]!.age = cp[j]!.age ∧ (loopT c (cubeScores c hS) (cubeDict c) up m k I tl cp).val.2.size = cp.size
  | 0, _, _, _, _ => ⟨rfl, rfl⟩
  | _+1, _, none, _, _ => ⟨rfl, rfl⟩
  | m+1, k, some (x, y), tl, cp => by
    simp only [loopT, val_bind, val_ite, val_writeA, val_pure]
    split_ifs
    · obtain ⟨e1, e2⟩ := loopT_age up j m (k+1) (externalS (cubeScores c hS) ((cubeDict c).rank tl[k]!) ((cubeDict c).rank (moveT (cubeDict c) up x y tl[k]!).val) x y up cp[k + 1]!.G).val.2
        (tl.setIfInBounds k (moveT (cubeDict c) up x y tl[k]!).val) (cp.setIfInBounds (k+1) ⟨(externalS (cubeScores c hS) ((cubeDict c).rank tl[k]!) ((cubeDict c).rank (moveT (cubeDict c) up x y tl[k]!).val) x y up cp[k + 1]!.G).val.1, cp[k+1]!.ks, cp[k+1]!.age⟩)
      rw [e1, e2, Array.size_setIfInBounds]
      refine ⟨?_, rfl⟩
      rcases get_set cp (k+1) (⟨(externalS (cubeScores c hS) ((cubeDict c).rank tl[k]!) ((cubeDict c).rank (moveT (cubeDict c) up x y tl[k]!).val) x y up cp[k + 1]!.G).val.1, cp[k+1]!.ks, cp[k+1]!.age⟩ : Slot Q (cubeScores c hS) (cubeDict c)) j with ⟨rfl, -, e⟩ | ⟨-, e⟩
      · rw [e]
      · rw [e]
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- **The loop of `Event`**: `External` at the blocks behind, with one tail for each. -/
theorem loopT_kept (hb : c.M + c.Y + 1 ≤ b) (up : Bool) : ∀ (m k : ℕ) (I : Option (ℕ × ℕ)) {tl : Array (cubeDict c).δ} {cp : Array (Slot Q (cubeScores c hS) (cubeDict c))}, (∀ x y, I = some (x, y) → x ≤ b ∧ y ≤ b) →
    tablesK b tl cp → tablesK b (loopT c (cubeScores c hS) (cubeDict c) up m k I tl cp).val.1 (loopT c (cubeScores c hS) (cubeDict c) up m k I tl cp).val.2
  | 0, _, _, _, _, _, h => h
  | _+1, _, none, _, _, _, h => h
  | m+1, k, some (x, y), tl, cp, hI, h => by
    have t' := moveT_kept (c := c) (by omega : c.Y ≤ b) up (hI x y rfl).1 y (h.tl_get k)
    simp only [loopT, val_bind, val_ite, val_writeA, val_pure]
    split_ifs
    · have s := h.cp_get (k+1)
      have e := external_kept (S := c.S) (M := c.M) (Y := c.Y) (hS := hS) (hτ := le_max_right (dictCost c.Y) _) (by omega : c.Y ≤ b) ((cubeDict c).rank tl[k]!) ((cubeDict c).rank (moveT (cubeDict c) up x y tl[k]!).val) x y up s.1
      exact loopT_kept hb up m (k+1) _ e.2 ⟨all_set (f := Keys b) h.1 t' k, all_set h.2 (slotK_mk e.1 s.2.1 s.2.2) (k+1)⟩
    · exact ⟨all_set (f := Keys b) h.1 t' k, h.2⟩
    · exact h
end

/-- **The invariant of the state.** -/
structure Kept (b : ℕ) (A : Arr) (T : TSt c Q (cubeScores c hS) (cubeDict c)) : Prop where
  cells : Cells c A T.A
  zero : ∀ v, T.A[0]! = some v → |v| ≤ c.U
  tables : tablesK b T.tl T.cp
  ages : ∀ j : ℕ, (T.cp[j]! : Slot Q (cubeScores c hS) (cubeDict c)).age < c.S / 2

/-! ### Preprocessing -/

theorem addT_kept (hA : Small c.n c.U A) (ha : Cells c A a) (hY : c.Y ≤ b) : ∀ (m h : ℕ) {t : Ordnode ℤ}, Keys b t → Keys b (addT c (cubeDict c) a m h t).val
  | 0, _, _, ht => ht
  | m+1, h, t, ht => by
    simp only [addT, val_bind]
    refine addT_kept hA ha hY m (h+1) ?_
    split
    · exact ht
    · rename_i v e
      split_ifs at e with h1
      rw [ha.2 _ (by omega) h1] at e
      exact moveT_kept hY true ((key_bounds (by omega) h1 (hA _ v (by omega) h1 e)).2.trans hY) _ ht

theorem initL_kept (hA : Small c.n c.U A) (ha : Cells c A a) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (χ : Fin Q → ℕ) : ∀ (m k : ℕ) {tl : Array (cubeDict c).δ} {cp : Array (Slot Q (cubeScores c hS) (cubeDict c))}, tablesK b tl cp →
    tablesK b (initL (cubeBuilder c hS Q) χ a m k tl cp).val.1 (initL (cubeBuilder c hS Q) χ a m k tl cp).val.2
  | 0, _, _, _, h => h
  | m+1, k, tl, cp, h => by
    simp only [initL, val_bind, val_writeA]
    have g := build_kept hS hA ha hb hQ χ (k+1) tl[k]!
    exact initL_kept hA ha hb hQ χ m (k+1) ⟨all_set (f := Keys b) h.1 (addT_kept hA ha (by omega) c.M (k * c.M) (h.tl_get k)) (k+1), all_set h.2 (slotK_mk g.1 g.2 (Nat.zero_le _)) (k+1)⟩

/-- A new copy has age `0`. -/
theorem initL_age (χ : Fin Q → ℕ) (j : ℕ) : ∀ (m k : ℕ) {tl : Array (cubeDict c).δ} {cp : Array (Slot Q (cubeScores c hS) (cubeDict c))}, cp[j]!.age = 0 → (initL (cubeBuilder c hS Q) χ a m k tl cp).val.2[j]!.age = 0
  | 0, _, _, _, h => h
  | m+1, k, tl, cp, h => by
    simp only [initL, val_bind, val_writeA]
    refine initL_age χ j m (k+1) ?_
    rcases get_set cp (k+1) (⟨((cubeBuilder c hS Q).build χ a (k+1) tl[k]!).val.1, ((cubeBuilder c hS Q).build χ a (k+1) tl[k]!).val.2, 0⟩ : Slot Q (cubeScores c hS) (cubeDict c)) j with ⟨-, -, e⟩ | ⟨-, e⟩
    · exact congrArg Slot.age e
    · exact (congrArg Slot.age e).trans h

/-- **After preprocessing.** -/
theorem initT_kept (hA : Small c.n c.U A) (ha : Cells c A a) (h0 : ∀ v, a[0]! = some v → |v| ≤ c.U) (h2S : 2 ≤ c.S) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (χ : Fin Q → ℕ) : Kept b A (initT (cubeBuilder c hS Q) χ a).val := by
  have hs : ∀ s ∈ (List.replicate (c.n' + 1) (default : Slot Q (cubeScores c hS) (cubeDict c))).toArray, s = default := fun s hs => (List.mem_replicate.1 (List.mem_toArray.1 hs)).2
  refine ⟨ha, h0, ?_, fun j => ?_⟩ <;> unfold initT <;> simp only [val_bind, val_replicateL, val_toArrayL, val_pure]
  · refine initL_kept hA ha hb hQ χ c.n' 0 ⟨fun t ht => ?_, fun s h => ?_⟩
    · rw [(List.mem_replicate.1 (List.mem_toArray.1 ht)).2]; exact Words.tails_nil b
    · rw [hs s h]; exact slotK_default
  · rw [initL_age χ j c.n' 0 (all_get (f := fun s : Slot Q (cubeScores c hS) (cubeDict c) => s.age = 0) (fun s h => by rw [hs s h]; rfl) rfl j)]; omega

/-! ### Events -/

/-- The key of the point of an event. -/
theorem evPt_le {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ c.n) {w : Option ℤ} (hw : ∀ v, w = some v → |v| ≤ c.U) : (evPt c h w).2 ≤ c.Y := by
  refine (key_bounds h1 h2 ?_).2
  cases w with
  | none => simp
  | some v => exact hw v rfl

/-- The array after an event. -/
theorem cells_set (ha : Cells c A a) {h : ℕ} (v : Option ℤ) : Cells c (Function.update A h v) (a.setIfInBounds h v) := by
  refine ⟨by rw [Array.size_setIfInBounds]; exact ha.1, fun i h1 h2 => ?_⟩
  by_cases e : i = h
  · subst e
    rw [Function.update_self, getElem!_pos _ i (by rw [Array.size_setIfInBounds, ha.1]; omega), Array.getElem_setIfInBounds_self]
  · rw [Function.update_of_ne e, ← ha.2 i h1 h2]
    rcases get_set a h v i with ⟨e', -⟩ | ⟨-, e'⟩
    · exact absurd e' e
    · exact e'

/-- **An event.** -/
theorem eventT_kept (hA : Small c.n c.U A) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (χ : Fin Q → ℕ) (N : ℕ) {h : ℕ} {v : Option ℤ} {up : Bool} (hl : Legal c.n c.U A h v up) {T : TSt c Q (cubeScores c hS) (cubeDict c)}
    (hT : Kept b A T) : Kept b (Function.update A h v) (eventT (cubeScores c hS) (cubeDict c) (cubeBuilder c hS Q) χ N h v up T).val := by
  obtain ⟨ha, h0, ht, hg⟩ := hT
  obtain ⟨h1, h2, h3⟩ := hl
  have hA' := Legal.small ⟨h1, h2, h3⟩ hA
  have key : (evPt c h (if up then v else T.A[h]!)).2 ≤ b := by
    refine (evPt_le h1 h2 fun w e => ?_).trans (by omega : c.Y ≤ b)
    rcases h3 with ⟨rfl, -, y, rfl, hy⟩ | ⟨rfl, -, -⟩
    · rw [← Option.some.inj e]; exact hy
    · have e : T.A[h]! = some w := e
      rw [ha.2 h h1 h2] at e; exact hA h w h1 h2 e
  have ca := cells_set ha (h := h) v
  have c0 : ∀ w, (T.A.setIfInBounds h v)[0]! = some w → |w| ≤ c.U := fun w e => by
    rcases get_set T.A h v 0 with ⟨e', -⟩ | ⟨-, e'⟩
    · omega
    · rw [e'] at e; exact h0 w e
  unfold eventT
  generalize evPt c h (if up then v else T.A[h]!) = p at key ⊢
  generalize c.blockOf h = k
  have s := ht.cp_get k
  have g := hg k
  simp only [val_bind, val_writeA, val_ite, val_pure]
  have l : copyK b (2 * c.M) (T.cp[k]!.age + 1) (localS (cubeScores c hS) ((cubeDict c).rank T.tl[k-1]!) N p (!((cubeDict c).mem T.cp[k]!.ks p.2).val) up T.cp[k]!.G).val.1 ∧
      ∀ x y, (localS (cubeScores c hS) ((cubeDict c).rank T.tl[k-1]!) N p (!((cubeDict c).mem T.cp[k]!.ks p.2).val) up T.cp[k]!.G).val.2 = some (x, y) → x ≤ b ∧ y ≤ b :=
    local_kept (hτ := le_max_right (dictCost c.Y) _) (by omega : c.M + c.Y + 1 ≤ b) _ N p _ up s.1
  generalize localS (cubeScores c hS) ((cubeDict c).rank T.tl[k-1]!) N p (!((cubeDict c).mem T.cp[k]!.ks p.2).val) up T.cp[k]!.G = r at l ⊢
  have s' := slotK_mk l.1 (keys_ins s.2.1 key) g
  have ea : (⟨r.val.1, ((cubeDict c).ins T.cp[k]!.ks p.2).val, T.cp[k]!.age + 1⟩ : Slot Q (cubeScores c hS) (cubeDict c)).age = T.cp[k]!.age + 1 := rfl
  generalize (⟨r.val.1, ((cubeDict c).ins T.cp[k]!.ks p.2).val, T.cp[k]!.age + 1⟩ : Slot Q (cubeScores c hS) (cubeDict c)) = ns at s' ea ⊢
  have lo := loopT_kept (hS := hS) (by omega : c.M + c.Y + 1 ≤ b) up (c.n' + 1) k _ l.2 ⟨ht.1, all_set ht.2 s' k⟩
  have la := fun j => loopT_age (hS := hS) up j (c.n' + 1) k r.val.2 T.tl (T.cp.setIfInBounds k ns)
  generalize loopT c (cubeScores c hS) (cubeDict c) up (c.n' + 1) k r.val.2 T.tl (T.cp.setIfInBounds k ns) = lp at lo la ⊢
  split_ifs with hr
  · have bu := build_kept hS hA' ca hb hQ χ k lp.val.1[k-1]!
    refine ⟨ca, c0, ⟨lo.1, all_set lo.2 (slotK_mk bu.1 bu.2 (Nat.zero_le _)) k⟩, fun j => ?_⟩
    rcases get_set lp.val.2 k (⟨((cubeBuilder c hS Q).build χ (T.A.setIfInBounds h v) k lp.val.1[k-1]!).val.1, ((cubeBuilder c hS Q).build χ (T.A.setIfInBounds h v) k lp.val.1[k-1]!).val.2, 0⟩ :
      Slot Q (cubeScores c hS) (cubeDict c)) j with ⟨-, -, e⟩ | ⟨n1, e⟩
    · exact (congrArg Slot.age e).trans_lt (by change 0 < c.S / 2; omega)
    · refine (congrArg Slot.age e).trans_lt ((la j).1.trans_lt ?_)
      rw [(la j).2, Array.size_setIfInBounds] at n1
      rcases get_set T.cp k ns j with ⟨m1, m2, -⟩ | ⟨-, e⟩
      · exact absurd ⟨m1, m2⟩ n1
      · exact (congrArg Slot.age e).trans_lt (hg j)
  · refine ⟨ca, c0, lo, fun j => (la j).1.trans_lt ?_⟩
    rcases get_set T.cp k ns j with ⟨-, -, e⟩ | ⟨-, e⟩
    · exact (congrArg Slot.age e).trans_lt (by rw [ea]; omega)
    · exact (congrArg Slot.age e).trans_lt (hg j)

/-! ### Assignments -/

/-- **The whole states after the single events of an assignment** `q = (h, y)`: after the deletion, if the cell `h` is not empty, and after the insertion of `y`. -/
noncomputable def eventStates (χ : Fin Q → ℕ) (N : ℕ) (q : ℕ × ℤ) (T : TSt c Q (cubeScores c hS) (cubeDict c)) : List (TSt c Q (cubeScores c hS) (cubeDict c)) :=
  if (T.A[q.1]!).isSome then
    let T1 := (eventT (cubeScores c hS) (cubeDict c) (cubeBuilder c hS Q) χ N q.1 none false T).val
    [T1, (eventT (cubeScores c hS) (cubeDict c) (cubeBuilder c hS Q) χ N q.1 (some q.2) true T1).val]
  else [(eventT (cubeScores c hS) (cubeDict c) (cubeBuilder c hS Q) χ N q.1 (some q.2) true T).val]

/-- The last of them is the state after the assignment. -/
theorem eventStates_last (χ : Fin Q → ℕ) (N : ℕ) (q : ℕ × ℤ) (T : TSt c Q (cubeScores c hS) (cubeDict c)) :
    (eventStates χ N q T).getLast? = some (assignT (cubeBuilder c hS Q) χ N q T).val.1 := by
  unfold eventStates assignT
  simp only [val_bind, val_ite, val_pure]
  split_ifs
  · rw [List.getLast?_cons_cons, List.getLast?_singleton]
  · rw [List.getLast?_singleton]

/-- **Every single event of an assignment.** -/
theorem events_kept (hA : Small c.n c.U A) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (χ : Fin Q → ℕ) (N : ℕ) {q : ℕ × ℤ} (h1 : 1 ≤ q.1) (h2 : q.1 ≤ c.n) (h3 : |q.2| ≤ c.U) {T : TSt c Q (cubeScores c hS) (cubeDict c)}
    (hT : Kept b A T) : ∀ T' ∈ eventStates χ N q T, ∃ A', Small c.n c.U A' ∧ Kept b A' T' := by
  have e0 := hT.cells.2 q.1 h1 h2
  unfold eventStates
  intro T' m
  split_ifs at m with h
  · rw [e0] at h
    have l1 : Legal c.n c.U A q.1 none false := ⟨h1, h2, Or.inr ⟨rfl, h, rfl⟩⟩
    have a1 := l1.small hA
    have l2 : Legal c.n c.U (Function.update A q.1 none) q.1 (some q.2) true := ⟨h1, h2, Or.inl ⟨rfl, Function.update_self .., q.2, rfl, h3⟩⟩
    have k1 := eventT_kept hA hb hQ χ N l1 hT
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, a1, k1⟩
    · obtain rfl := List.mem_singleton.1 m
      exact ⟨_, l2.small a1, eventT_kept a1 hb hQ χ N l2 k1⟩
  · rw [e0] at h
    have l2 : Legal c.n c.U A q.1 (some q.2) true := ⟨h1, h2, Or.inl ⟨rfl, by simpa using h, q.2, rfl, h3⟩⟩
    obtain rfl := List.mem_singleton.1 m
    exact ⟨_, l2.small hA, eventT_kept hA hb hQ χ N l2 hT⟩

/-- **An assignment**, with its one or two events. -/
theorem assignT_kept (hA : Small c.n c.U A) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (χ : Fin Q → ℕ) (N : ℕ) {q : ℕ × ℤ} (h1 : 1 ≤ q.1) (h2 : q.1 ≤ c.n) (h3 : |q.2| ≤ c.U) {T : TSt c Q (cubeScores c hS) (cubeDict c)}
    (hT : Kept b A T) : ∃ A', Small c.n c.U A' ∧ Kept b A' (assignT (cubeBuilder c hS Q) χ N q T).val.1 :=
  events_kept hA hb hQ χ N h1 h2 h3 hT _ (List.mem_of_getLast? (eventStates_last χ N q T))

/-- **The run**, against every legal adversary, for every number `t` of assignments. The array is always an array with values up to `U`; it need not be the one of the true history, since the adversary reads the reports. -/
theorem textRun_kept (hA : Small c.n c.U A) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (χ : Fin Q → ℕ) (N : ℕ) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv c.n c.U adv) {T : TSt c Q (cubeScores c hS) (cubeDict c)} (hT : Kept b A T) :
    ∀ t, ∃ A', Small c.n c.U A' ∧ Kept b A' (textRun (cubeBuilder c hS Q) χ N T adv t).val.1
  | 0 => ⟨A, hA, hT⟩
  | t+1 => by
    obtain ⟨A', h1, h2⟩ := textRun_kept hA hb hQ χ N hadv hT t
    obtain ⟨g1, g2, g3⟩ := hadv (textRun (cubeBuilder c hS Q) χ N T adv t).val.2
    simp only [textRun, val_bind, val_pure]
    exact assignT_kept h1 hb hQ χ N g1 g2 g3 h2

end RangeLIS.PaperText.Cube.Sizes
