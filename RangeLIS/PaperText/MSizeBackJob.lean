import RangeLIS.PaperText.MSizeRun
import RangeLIS.PaperText.CSmallBackJob

/-!
# Copies in the background, for the program of the text: the numbers of one block stay small

As `CSmallBackJob.lean`, for `partsT`. **`jobK b E j`**, the invariant of a job after `E` events: what the present piece of work will return is a copy with numbers up to `b` that has had at most `e` events since its build, and **`e + len ≤ E`**, where `len` is
the number of entries of the log. `outerW_kept`, `innerW_kept`: one event at a block. Nothing is asked about the tails, the intervals or the random numbers `χ`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Whole.Sizes

open RangeLIS.PaperText RangeLIS.PaperText.Cube.Sizes Steps DynLIS.CubeOuter RangeLIS.Corridor Background

variable {Q b E e : ℕ} {c : Par} {hS : 1 ≤ c.S} {A : Arr}

/-! ### One event on one copy -/

/-- A block's copy with numbers up to `b` and at most `e` events. -/
def agedK (b e : ℕ) (s : Slot Q (cubeScores partsT c hS) (cubeDict partsT c)) : Prop := copyK b (2 * c.M) e s.G ∧ Keys b s.ks ∧ s.age ≤ e

theorem agedK.mono {e' : ℕ} (he : e ≤ e') {s : Slot Q (cubeScores partsT c hS) (cubeDict partsT c)} (h : agedK b e s) : agedK b e' s := ⟨copyK.mono he h.1, h.2.1, h.2.2.trans he⟩

theorem agedK_mk {G : Cp Q (cubeScores partsT c hS)} {ks : (cubeDict partsT c).δ} {age : ℕ} (h1 : copyK b (2 * c.M) e G) (h2 : Keys b ks) (h3 : age ≤ e) : agedK b e (⟨G, ks, age⟩ : Slot Q (cubeScores partsT c hS) (cubeDict partsT c)) := ⟨h1, h2, h3⟩

theorem agedK_default : agedK b e (default : Slot Q (cubeScores partsT c hS) (cubeDict partsT c)) := ⟨fun _ h => absurd h List.not_mem_nil, Words.tails_nil b, Nat.zero_le _⟩

/-- The numbers of a logged event. -/
def itemK (b : ℕ) : Item (cubeDict partsT c) → Prop
  | .ext t t' x y _ => Keys b t ∧ Keys b t' ∧ x ≤ b ∧ y ≤ b
  | .loc t p _ => Keys b t ∧ p.1 ≤ b ∧ p.2 ≤ b

theorem itemK_default : itemK b (default : Item (cubeDict partsT c)) := ⟨Words.tails_nil b, Nat.zero_le _, Nat.zero_le _⟩

/-- **One event on one copy**, present or new. -/
theorem applyW_kept (hb : c.M + c.Y + 1 ≤ b) (N : ℕ) {s : Slot Q (cubeScores partsT c hS) (cubeDict partsT c)} (h : agedK b e s) : ∀ {it : Item (cubeDict partsT c)}, itemK b it →
    agedK b (e+1) (applyW (cubeScores partsT c hS) (cubeDict partsT c) N s it).val.1 ∧ ∀ x y, (applyW (cubeScores partsT c hS) (cubeDict partsT c) N s it).val.2 = some (x, y) → x ≤ b ∧ y ≤ b
  | .ext t t' x y up, _ => by
    simp only [applyW, val_bind, val_pure]
    have g := external_kept (S := c.S) (M := c.M) (Y := c.Y) (hS := hS) (hτ := le_max_right (dictCost c.Y) _) (by omega : c.Y ≤ b) ((cubeDict partsT c).rank t) ((cubeDict partsT c).rank t') x y up h.1
    exact ⟨agedK_mk (copyK.mono (Nat.le_succ e) g.1) h.2.1 (h.2.2.trans (Nat.le_succ e)), g.2⟩
  | .loc t p up, hi => by
    simp only [applyW, val_bind, val_pure]
    have g := local_kept (S := c.S) (M := c.M) (Y := c.Y) (hS := hS) (hτ := le_max_right (dictCost c.Y) _) hb ((cubeDict partsT c).rank t) N p (!((cubeDict partsT c).mem s.ks p.2).val) up h.1
    exact ⟨agedK_mk g.1 (keys_ins h.2.1 hi.2.2) (Nat.succ_le_succ h.2.2), g.2⟩

/-! ### Jobs -/

/-- **The invariant of a job**, after `E` events. -/
structure jobK (b E : ℕ) (j : JobW Q (cubeScores partsT c hS) (cubeDict partsT c)) : Prop where
  cur : ∃ e, agedK b e j.cur.result ∧ e + j.log.len ≤ E
  log : ∀ x ∈ j.log.a, itemK b x
  size : j.log.a.size = c.M + 2
  hd : j.log.hd < c.M + 2

variable {j : JobW Q (cubeScores partsT c hS) (cubeDict partsT c)}

theorem jobK.mono {E' : ℕ} (hE : E ≤ E') (h : jobK b E j) : jobK b E' j := by
  obtain ⟨⟨e, h1, h2⟩, h3, h4, h5⟩ := h
  exact ⟨⟨e, h1, h2.trans hE⟩, h3, h4, h5⟩

theorem push_kept (h : jobK b E j) {it : Item (cubeDict partsT c)} (hi : itemK b it) (n : ℕ) : jobK b (E+1) (⟨j.cur, (j.log.push it).val, n⟩ : JobW Q (cubeScores partsT c hS) (cubeDict partsT c)) := by
  obtain ⟨⟨e, h1, h2⟩, h3, h4, h5⟩ := h
  refine ⟨⟨e, h1, ?_⟩, ?_, ?_, h5⟩
  · change e + (j.log.len + 1) ≤ E + 1; omega
  · exact all_set (f := itemK b) h3 hi _
  · change (j.log.a.setIfInBounds _ it).size = _; rw [Array.size_setIfInBounds, h4]

/-- **A round**, for every budget `g`. -/
theorem round_kept (hb : c.M + c.Y + 1 ≤ b) (N g : ℕ) (h : jobK b E j) : jobK b E (roundW N g j).val ∧ (roundW N g j).val.cnt = j.cnt := by
  obtain ⟨⟨e, h1, h2⟩, h3, h4, h5⟩ := h
  unfold roundW
  simp only [val_bind]
  split
  · exact ⟨⟨⟨e, h1, h2⟩, h3, h4, h5⟩, rfl⟩
  · rename_i s hs
    split
    · exact ⟨⟨⟨e, h1, h2⟩, h3, h4, h5⟩, rfl⟩
    · rename_i it log hl
      unfold Ring.pop? at hl
      split_ifs at hl with h0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl)
      have es : s = j.cur.result := by
        unfold Later.take? at hs; split_ifs at hs; exact (Option.some.inj hs).symm
      subst es
      have g1 := (applyW_kept hb N h1 (all_get (f := itemK b) h3 itemK_default j.log.hd)).1
      refine ⟨⟨⟨e+1, g1, ?_⟩, h3, h4, ?_⟩, rfl⟩
      · change e + 1 + (j.log.len - 1) ≤ E; omega
      · change (j.log.hd + 1) % j.log.a.size < _; rw [h4]; exact Nat.mod_lt _ (by omega)

theorem rounds_kept (hb : c.M + c.Y + 1 ≤ b) (N g : ℕ) : ∀ (m : ℕ) {j : JobW Q (cubeScores partsT c hS) (cubeDict partsT c)}, jobK b E j → jobK b E (roundsW N g m j).val ∧ (roundsW N g m j).val.cnt = j.cnt
  | 0, _, h => ⟨h, rfl⟩
  | m+1, j, h => by
    simp only [roundsW, val_bind]
    obtain ⟨g1, g2⟩ := round_kept hb N g h
    obtain ⟨g3, g4⟩ := rounds_kept hb N g m g1
    exact ⟨g3, g4.trans g2⟩

/-! ### Builds and orders -/

/-- **A build for a job**: from the tree of the cells it makes the same copy as `cubeBuilder` from an array with these cells. -/
theorem rowBuild_kept (hA : Small c.n c.U A) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (χ : Fin Q → ℕ) {k : ℕ} (hk : 1 ≤ k) {row : DynLIS.CubeOuter.Slow.Row} (hr : RowOk c A k row) (t : (cubeDict partsT c).δ) :
    copyK b (2 * c.M) 0 ((cubeRowBuilder partsT c hS Q).build χ row k t).val.1 ∧ Keys b ((cubeRowBuilder partsT c hS Q).build χ row k t).val.2 := by
  obtain ⟨a, ha⟩ := cells_exist c A
  have l := (listW_eq ha hS hk hr).1
  have e : ((cubeRowBuilder partsT c hS Q).build χ row k t).val = ((cubeBuilder partsT c hS Q).build χ a k t).val := by
    change (buildRow (scoreBuildT hS (le_max_right _ _)) χ row k t).val = (do
      let p ← (do let L ← ptsL c.n c.U a ((k-1) * c.M) c.M 1; planL (Dc := cubeDict partsT c) (scoreBuildT hS (le_max_right _ _)) χ L)
      let G ← mkCopy (cubeScores partsT c hS) ((cubeDict partsT c).rank t) p.1
      return (G, p.2) : Steps _).val
    unfold buildRow
    simp only [val_bind, val_pure]
    rw [l]; rfl
  rw [e]; exact build_kept hS hA ha hb hQ χ k t

theorem buildW_kept (hA : Small c.n c.U A) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (χ : Fin Q → ℕ) {k : ℕ} (hk : 1 ≤ k) {row : DynLIS.CubeOuter.Slow.Row} (hr : RowOk c A k row) (t : (cubeDict partsT c).δ) :
    agedK b e (buildW (cubeRowBuilder partsT c hS Q) χ row k t).val := by
  have g := rowBuild_kept (hS := hS) hA hb hQ χ hk hr t
  exact agedK_mk (copyK.mono (Nat.zero_le e) g.1) g.2 (Nat.zero_le e)

/-- **An order.** -/
theorem order_kept (hA : Small c.n c.U A) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (χ : Fin Q → ℕ) {k : ℕ} (hk : 1 ≤ k) {row : DynLIS.CubeOuter.Slow.Row} (hr : RowOk c A k row) (t : (cubeDict partsT c).δ) {q : Array (Item (cubeDict partsT c))}
    (h1 : ∀ x ∈ q, itemK b x) (h2 : q.size = c.M + 2) : jobK b E (orderW (cubeRowBuilder partsT c hS Q) χ row k t q) :=
  ⟨⟨0, buildW_kept hA hb hQ χ hk hr t, Nat.zero_le _⟩, h1, h2, Nat.succ_pos _⟩

/-! ### One event at one block -/

variable {s : Slot Q (cubeScores partsT c hS) (cubeDict partsT c)}

/-- **An external event at a block.** -/
theorem outerW_kept (hb : c.M + c.Y + 1 ≤ b) (N g : ℕ) {it : Item (cubeDict partsT c)} (hi : itemK b it) (hs : agedK b E s) (hj : jobK b E j) :
    let R := outerW N g it s j
    agedK b (E+1) R.val.1 ∧ (∀ x y, R.val.2.1 = some (x, y) → x ≤ b ∧ y ≤ b) ∧ jobK b (E+1) R.val.2.2 ∧ R.val.2.2.cnt = j.cnt := by
  intro R
  simp only [R, outerW, val_bind, val_pure]
  obtain ⟨a1, a2⟩ := applyW_kept hb N hs hi
  obtain ⟨r1, r2⟩ := round_kept hb N g (push_kept hj hi j.cnt)
  exact ⟨a1, a2, r1, r2⟩

/-- **A local event at a block.** The counter stays below `⌊S/2⌋`: at this number the next copy is ordered. -/
theorem innerW_kept (hA : Small c.n c.U A) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (h2S : 2 ≤ c.S) (χ : Fin Q → ℕ) (N g : ℕ) {k : ℕ} (hk : 1 ≤ k) {row : DynLIS.CubeOuter.Slow.Row} (hr : RowOk c A k row) {t : (cubeDict partsT c).δ} (ht : Keys b t)
    {p : ℕ × ℕ} (hp : p.1 ≤ b ∧ p.2 ≤ b) (up : Bool) (hs : agedK b E s) (hj : jobK b E j) (hc : j.cnt < qq c.S) :
    let R := innerW (cubeRowBuilder partsT c hS Q) χ N g k row t p up s j
    agedK b (E+1) R.val.1 ∧ (∀ x y, R.val.2.1 = some (x, y) → x ≤ b ∧ y ≤ b) ∧ jobK b (E+1) R.val.2.2 ∧ R.val.2.2.cnt < qq c.S := by
  intro R
  have hq : 0 < qq c.S := by unfold qq; omega
  simp only [R, innerW, val_bind]
  obtain ⟨a1, a2⟩ := applyW_kept (it := .loc t p up) (by omega) N hs ⟨ht, hp⟩
  obtain ⟨r1, r2⟩ := rounds_kept (by omega) N g (VV c.S c.M + XX c.S c.M) (push_kept (it := .loc t p up) hj ⟨ht, hp⟩ (j.cnt + 1))
  generalize roundsW N g (VV c.S c.M + XX c.S c.M) ⟨j.cur, (j.log.push (.loc t p up)).val, j.cnt + 1⟩ = J at r1 r2 ⊢
  change J.val.cnt = j.cnt + 1 at r2
  have o := order_kept (hS := hS) (E := E+1) hA hb hQ χ hk hr t r1.log r1.size
  split_ifs with h
  · split
    · rename_i s' e'
      refine ⟨?_, a2, o, hq⟩
      unfold JobW.ready at e'
      split_ifs at e'
      unfold Later.take? at e'
      split_ifs at e'
      obtain ⟨e, g1, g2⟩ := r1.cur
      obtain rfl := Option.some.inj e'
      exact g1.mono (by omega)
    · exact ⟨buildW_kept hA hb hQ χ hk hr t, a2, o, hq⟩
  · exact ⟨a1, a2, r1, by change J.val.cnt < _; omega⟩

end RangeLIS.PaperText.Cube.Whole.Sizes
