import RangeLIS.PaperText.CSmallBackJob

/-!
# Copies in the background: the numbers in the whole state stay small, for every outcome of the random bits

**`KeptW b E A T`**, the invariant after `E` events: the array and the trees of the cells are exact (for an array `A` with values up to `U`), all other numbers are up to `b`, every present copy has had at most `E` events since its build, and every job has `jobK b E` (`CSmallBackJob.lean`).
`initW_kept` (`E = 0`), `eventW_kept` (`E` becomes `E+1`), `statesW_kept`: **all whole states** of a run, after every single event.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Sizes

open RangeLIS.PaperText Steps DynLIS.CubeOuter DynLIS.CubeOuter.Slow RangeLIS.Corridor Background

variable {Q b E : ℕ} {c : Par} {hS : 1 ≤ c.S} {A : Arr} {a : Array (Option ℤ)}

/-- A job between two events. -/
def jobG (b E : ℕ) (j : JobW Q (cubeScores c hS) (cubeDict c)) : Prop := jobK b E j ∧ j.cnt < qq c.S

theorem jobG.mono {E' : ℕ} (hE : E ≤ E') {j : JobW Q (cubeScores c hS) (cubeDict c)} (h : jobG b E j) : jobG b E' j := ⟨h.1.mono hE, h.2⟩

/-! ### The loop -/

/-- **The loop of `Event`.** Block `k` and the blocks before it have had this event, the others get at most one. -/
theorem loopW_kept (hb : c.M + c.Y + 1 ≤ b) (N g : ℕ) (up : Bool) : ∀ (m k : ℕ) (I : Option (ℕ × ℕ)) {tl : Array (cubeDict c).δ} {cp : Array (Slot Q (cubeScores c hS) (cubeDict c))} {jb : Array (JobW Q (cubeScores c hS) (cubeDict c))},
    (∀ x y, I = some (x, y) → x ≤ b ∧ y ≤ b) → (∀ t ∈ tl, Keys b t) → (∀ j ≤ k, agedK b (E+1) cp[j]!) → (∀ j, k < j → agedK b E cp[j]!) →
    (∀ j, 1 ≤ j → j ≤ k → jobG b (E+1) jb[j]!) → (∀ j, k < j → j ≤ c.n' → jobG b E jb[j]!) →
    let r := loopW c (cubeScores c hS) (cubeDict c) N g up m k I tl cp jb
    (∀ t ∈ r.val.1, Keys b t) ∧ (∀ j : ℕ, agedK b (E+1) r.val.2.1[j]!) ∧ r.val.2.2.size = jb.size ∧ r.val.2.2[0]! = jb[0]! ∧ ∀ j, 1 ≤ j → j ≤ c.n' → jobG b (E+1) r.val.2.2[j]! := by
  have stop : ∀ {k : ℕ} {cp : Array (Slot Q (cubeScores c hS) (cubeDict c))} {jb : Array (JobW Q (cubeScores c hS) (cubeDict c))}, (∀ j ≤ k, agedK b (E+1) cp[j]!) → (∀ j, k < j → agedK b E cp[j]!) →
      (∀ j, 1 ≤ j → j ≤ k → jobG b (E+1) jb[j]!) → (∀ j, k < j → j ≤ c.n' → jobG b E jb[j]!) → (∀ j : ℕ, agedK b (E+1) cp[j]!) ∧ ∀ j, 1 ≤ j → j ≤ c.n' → jobG b (E+1) jb[j]! := fun {k _ _} h1 h2 h3 h4 =>
    ⟨fun j => (le_or_gt j k).elim (h1 j) fun h => (h2 j h).mono (Nat.le_succ E), fun j j1 j2 => (le_or_gt j k).elim (h3 j j1) fun h => (h4 j h j2).mono (Nat.le_succ E)⟩
  intro m; induction m with
  | zero => intro k I tl cp jb _ ht h1 h2 h3 h4; obtain ⟨s1, s2⟩ := stop h1 h2 h3 h4; exact ⟨ht, s1, rfl, rfl, s2⟩
  | succ m ih =>
    intro k I tl cp jb hI ht h1 h2 h3 h4
    obtain ⟨s1, s2⟩ := stop h1 h2 h3 h4
    rcases I with _ | ⟨x, y⟩
    · exact ⟨ht, s1, rfl, rfl, s2⟩
    · have tk : Keys b tl[k]! := all_get (f := Keys b) ht (Words.tails_nil b) k
      have t' := moveT_kept (c := c) (by omega : c.Y ≤ b) up (hI x y rfl).1 y tk
      simp only [loopW, val_bind, val_ite, val_writeA, val_pure]
      split_ifs with hk hk'
      · have o := outerW_kept (it := .ext tl[k]! (moveT (cubeDict c) up x y tl[k]!).val x y up) hb N g ⟨tk, t', hI x y rfl⟩ (h2 (k+1) (Nat.lt_succ_self k)) (h4 (k+1) (Nat.lt_succ_self k) hk').1
        have hc := (h4 (k+1) (Nat.lt_succ_self k) hk').2
        dsimp only at o
        generalize outerW N g (.ext tl[k]! (moveT (cubeDict c) up x y tl[k]!).val x y up) cp[k+1]! jb[k+1]! = R at o ⊢
        obtain ⟨o1, o2, o3, o4⟩ := o
        have c1 : ∀ j ≤ k+1, agedK b (E+1) (cp.setIfInBounds (k+1) R.val.1)[j]! := fun j hj => by
          rcases get_set cp (k+1) R.val.1 j with ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e]
          · exact o1
          · exact s1 j
        have c2 : ∀ j, k+1 < j → agedK b E (cp.setIfInBounds (k+1) R.val.1)[j]! := fun j hj => by
          rcases get_set cp (k+1) R.val.1 j with ⟨e, -⟩ | ⟨-, e⟩
          · omega
          · rw [e]; exact h2 j (by omega)
        have c3 : ∀ j, 1 ≤ j → j ≤ k+1 → jobG b (E+1) (jb.setIfInBounds (k+1) R.val.2.2)[j]! := fun j j1 j2 => by
          rcases get_set jb (k+1) R.val.2.2 j with ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e]
          · exact ⟨o3, by rw [o4]; exact hc⟩
          · exact s2 j j1 (by omega)
        have c4 : ∀ j, k+1 < j → j ≤ c.n' → jobG b E (jb.setIfInBounds (k+1) R.val.2.2)[j]! := fun j j1 j2 => by
          rcases get_set jb (k+1) R.val.2.2 j with ⟨e, -⟩ | ⟨-, e⟩
          · omega
          · rw [e]; exact h4 j (by omega) j2
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih (k+1) R.val.2.1 o2 (all_set (f := Keys b) ht t' k) c1 c2 c3 c4
        refine ⟨r1, r2, r3.trans Array.size_setIfInBounds, r4.trans ?_, r5⟩
        rcases get_set jb (k+1) R.val.2.2 0 with ⟨e, -⟩ | ⟨-, e⟩
        · omega
        · exact e
      · exact ⟨all_set (f := Keys b) ht t' k, s1, rfl, rfl, s2⟩
      · exact ⟨ht, s1, rfl, rfl, s2⟩

/-! ### The state -/

/-- **The invariant of the state**, after `E` events. The slot `0` of the trees of the cells and of the jobs is not used. -/
structure KeptW (b E : ℕ) (A : Arr) (T : WSt c Q (cubeScores c hS) (cubeDict c)) : Prop where
  cells : Cells c A T.A
  zero : ∀ v, T.A[0]! = some v → |v| ≤ c.U
  tl : ∀ t ∈ T.tl, Keys b t
  cp : ∀ j : ℕ, agedK b E T.cp[j]!
  rws : T.rw.size = c.n' + 1
  row0 : T.rw[0]! = .cell none
  row : ∀ j, 1 ≤ j → j ≤ c.n' → RowOk c A j T.rw[j]!
  jbs : T.jb.size = c.n' + 1
  job0 : T.jb[0]! = default
  job : ∀ j, 1 ≤ j → j ≤ c.n' → jobG b E T.jb[j]!

variable {T : WSt c Q (cubeScores c hS) (cubeDict c)}

/-- **An event.** -/
theorem eventW_kept (hA : Small c.n c.U A) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (h2S : 2 ≤ c.S) (χ : Fin Q → ℕ) (N g : ℕ) {h : ℕ} {v : Option ℤ} {up : Bool} (hl : Legal c.n c.U A h v up) (hT : KeptW b E A T) :
    KeptW b (E+1) (Function.update A h v) (eventW (cubeRowBuilder c hS Q) χ N g h v up T).val := by
  obtain ⟨ha, h0, ht, hcp, rws, row0, row, jbs, job0, job⟩ := hT
  have hA' := hl.small hA
  obtain ⟨h1, h2, h3⟩ := hl
  obtain ⟨k1, k2, k3, k4⟩ := Par.blockOf_spec c hS h1 h2
  have key : (evPt c h (if up then v else T.A[h]!)).2 ≤ b := by
    refine (evPt_le h1 h2 fun w e => ?_).trans (by omega : c.Y ≤ b)
    rcases h3 with ⟨rfl, -, y, rfl, hy⟩ | ⟨rfl, -, -⟩
    · rw [← Option.some.inj e]; exact hy
    · have e : T.A[h]! = some w := e
      rw [ha.2 h h1 h2] at e; exact hA h w h1 h2 e
  have pos : (evPt c h (if up then v else T.A[h]!)).1 ≤ b := by
    change h - (c.blockOf h - 1) * c.M ≤ b
    have ek : c.blockOf h * c.M = (c.blockOf h - 1) * c.M + c.M := by obtain ⟨j, e⟩ : ∃ j, c.blockOf h = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos k1).symm⟩; rw [e, Nat.add_sub_cancel]; ring
    omega
  have c0 : ∀ w, (T.A.setIfInBounds h v)[0]! = some w → |w| ≤ c.U := fun w e => by
    rcases get_set T.A h v 0 with ⟨e', -⟩ | ⟨-, e'⟩
    · omega
    · rw [e'] at e; exact h0 w e
  have q1 := (row_put (row _ k1 k2) hS k1 k3 k4 h2 v).1
  have rowo : ∀ j, 1 ≤ j → j ≤ c.n' → j ≠ c.blockOf h → RowOk c (Function.update A h v) j T.rw[j]! := fun j j1 j2 j3 => row_same (row j j1 j2) fun i h1 h2 => Function.update_of_ne (fun e => by
    subst e
    rcases Nat.lt_or_gt_of_ne j3 with h3 | h3
    · have := Nat.mul_le_mul_right c.M (show j ≤ c.blockOf i - 1 by omega); omega
    · have := Nat.mul_le_mul_right c.M (show c.blockOf i ≤ j - 1 by omega); omega) _ _
  unfold eventW
  generalize evPt c h (if up then v else T.A[h]!) = p at key pos ⊢
  simp only [val_bind, val_writeA, val_pure]
  generalize c.blockOf h = k at *
  generalize (putS v T.rw[k]! (h - ((k-1) * c.M + 1))).val = rw1 at q1 ⊢
  have i := innerW_kept (hS := hS) hA' hb hQ h2S χ N g k1 q1 (t := T.tl[k-1]!) (all_get (f := Keys b) ht (Words.tails_nil b) (k-1)) (p := p) ⟨pos, key⟩ up (hcp k) (job k k1 k2).1 (job k k1 k2).2
  dsimp only at i
  generalize innerW (cubeRowBuilder c hS Q) χ N g k rw1 T.tl[k-1]! p up T.cp[k]! T.jb[k]! = R at i ⊢
  obtain ⟨i1, i2, i3, i4⟩ := i
  have l := loopW_kept (hS := hS) (E := E) (by omega : c.M + c.Y + 1 ≤ b) N g up (c.n' + 1) k R.val.2.1 (tl := T.tl) (cp := T.cp.setIfInBounds k R.val.1) (jb := T.jb.setIfInBounds k R.val.2.2) i2 ht
    (fun j _ => by
      rcases get_set T.cp k R.val.1 j with ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e]
      exacts [i1, (hcp j).mono (Nat.le_succ E)])
    (fun j hj => by
      rcases get_set T.cp k R.val.1 j with ⟨e, -⟩ | ⟨-, e⟩
      · omega
      · rw [e]; exact hcp j)
    (fun j j1 j2 => by
      rcases get_set T.jb k R.val.2.2 j with ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e]
      exacts [⟨i3, i4⟩, (job j j1 (by omega)).mono (Nat.le_succ E)])
    (fun j j1 j2 => by
      rcases get_set T.jb k R.val.2.2 j with ⟨e, -⟩ | ⟨-, e⟩
      · omega
      · rw [e]; exact job j (by omega) j2)
  dsimp only at l
  obtain ⟨l1, l2, l3, l4, l5⟩ := l
  refine ⟨cells_set ha v, c0, l1, l2, Array.size_setIfInBounds.trans rws, ?_, fun j j1 j2 => ?_, l3.trans (Array.size_setIfInBounds.trans jbs), l4.trans ?_, l5⟩
  · rcases get_set T.rw k rw1 0 with ⟨e, -⟩ | ⟨-, e⟩
    · omega
    · exact e.trans row0
  · rcases get_set T.rw k rw1 j with ⟨rfl, -, e⟩ | ⟨n1, e⟩ <;> dsimp only <;> rw [e]
    · exact q1
    · exact rowo j j1 j2 fun e => n1 ⟨e, by omega⟩
  · rcases get_set T.jb k R.val.2.2 0 with ⟨e, -⟩ | ⟨-, e⟩
    · omega
    · exact e.trans job0

end RangeLIS.PaperText.Cube.Sizes
