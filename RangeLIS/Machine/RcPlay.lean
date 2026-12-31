import RangeLIS.Machine.RcStart

/-!
# Preprocessing on the word RAM

`boot_rc`: from the registers and cells of `Ram.input` to the state in which `Final.Play` starts `init`, in at most `2 n + 3` rounds. `near_init`: while `init` runs, the pairs of the table are kept
too; `Final.Play` does not count them, and here they are added.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap Op Tree listOf cell Event)
open RangeLIS.Machine.Sim

variable {R : Size} {Q Q' H : Post} {r r' : Reg → ℕ} {m m' : ℕ → ℕ} {M : Final.Machine} {a b E N K K' n x y k k' S t : ℕ} {h h' T : Heap} {g : Place} {w c d p v : Word} {two : Bool}
  {init prog : Tree} {A : List (Option ℤ)} {O O' : Slot → Option Word} {policy : List ℤ → Op}

/-! ### The program that waits while `init` runs -/

theorem step_ext {s s' : Final.State} (st : StepR M s s') : Ext s.heap s'.heap := by
  cases st <;> first
    | exact Ext.refl _
    | exact Ext.cons _ _ _
    | exact (Ext.cons _ _ _).trans (Ext.cons _ _ _)
    | exact ((Ext.cons _ _ _).trans (Ext.cons _ _ _)).trans (Ext.cons _ _ _)
    | exact (Ext.cons _ _ _).trans ((Ext.cons _ _ _).trans (Ext.cons _ _ _))

theorem steps_ext : ∀ (i : ℕ) {s s' : Final.State}, Final.steps M i s = some s' → Ext s.heap s'.heap
  | 0, _, _, e => by cases e; exact Ext.refl _
  | i + 1, s, s', e => by
    obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.1 (show (Final.step M s).bind _ = some s' from e)
    exact (step_ext (step_cases h1)).trans (steps_ext i h2)

/-- The bound for the space of `init`, and with the pairs of the table. -/
theorem near_init (tb : Table T c p init prog) {c' : Word} (run : Final.Runs M S t h c' w h' v) (x : Ext T h) (i : ℕ) (hi : i ≤ t) (s : Final.State) (e : Final.steps M i ⟨h, true, c', w, .num 0⟩ = some s) :
    Near (S + T.size) (fun _ => 0) p s := by
  obtain ⟨F, f1, f2, f3⟩ := within_iff.1 (run.2 i hi s e)
  have g3 := tb.closed (x.trans (steps_ext i e))
  have g1 := Finset.card_range T.size
  refine ⟨F ∪ Finset.range T.size, fun a ha q hq b hb => ?_, (Finset.card_union_le _ _).trans (by omega), ⟨?_, ?_, ?_, ?_⟩, fun _ hx => absurd hx (lt_irrefl _)⟩
  · exact Finset.mem_union.2 ((Finset.mem_union.1 ha).imp (fun ha => f3 a ha q hq b hb) fun ha => g3 a ha q hq b hb)
  · exact (f2 _ (by simp)).mono Finset.subset_union_left
  · exact (f2 _ (by simp)).mono Finset.subset_union_left
  · exact (f2 _ (by simp)).mono Finset.subset_union_left
  · exact tb.roots_in.2.mono Finset.subset_union_right

/-- A shorter tape. -/
theorem Own.tape {L : ℕ} {tape₀ tape : List ℕ} {X : ℕ → ℕ} {J : ℕ × ℕ × ℕ} (o : Own ⟨L, tape₀⟩ b N K X h J O r m g) (pre : tape <+: tape₀) : Own ⟨L, tape⟩ b N K X h J O r m g :=
  ⟨⟨o.free, o.word, o.regs, o.most, o.full, o.near, o.few, o.mode, o.none'⟩,
    ⟨pre.length_le.trans o.mem.low, o.mem.pos, fun i z hz => o.mem.tape i z (by
      obtain ⟨t, rfl⟩ := pre
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hz).1]; exact hz),
      o.mem.inj, o.mem.slot, o.mem.pairs, o.mem.kids, o.mem.roots, o.mem.count, o.mem.dead, o.mem.nodup, o.mem.chain⟩⟩

/-! ### Preprocessing -/

/-- The heap when `init` starts, and its argument. -/
def first (T : Heap) (A : List (Option ℤ)) (i : Tree) : Heap × Word := (Tree.pair (listOf (A.map cell)) i).load T

theorem boot_rc {tape : List ℕ} {L : ℕ} (tb : Table T c p init prog) (F : Fit R ⟨L, tape⟩ (tape.length + 2 * A.length + 1) N) (f1 : init.Fits L) (f2 : prog.Fits L) (hN : T.size + 2 * A.length + 2 ≤ N) :
    Reach R (whole (coldC T c p) two) (2 * A.length + 3) (fun r m => ∃ g, Own ⟨L, tape⟩ (tape.length + 2 * A.length + 1) N (T.size + 2 * A.length + 2) (fun _ => 0)
      (first T A (param two x y)).1 (1, 0, tape.length) (words c (first T A (param two x y)).2 (.num 0) p) r m g) (input L tape A x y).reg (input L tape A x y).mem := by
  have cold := Reach.one (C := whole (coldC T c p) two) (r := (input L tape A x y).reg) (m := (input L tape A x y).mem) (wp_whole F.four fun r' e =>
    .inl ⟨rfl, wp_cold (A := A) (x := x) (y := y) (H := fun _ _ => False) tb F f1 f2 (by omega) e⟩)
  have up := cold.trans fun r m o => pass_rc F le_rfl A [] (by simp) (by omega) o
  have down := up.trans fun r m o => back_rc F (cells A T).2 (by rw [length_cells]) (by rw [length_cells]; omega) o
  have := down.trans fun r m o => Reach.one (C := whole (coldC T c p) two) (wp_whole F.four fun r' e => .inr (.inr ⟨o.six, wp_last (two := two) F (by rw [length_cells]; omega) (o.scratch e)⟩))
  rw [length_cells, show 1 + (A.length + 1) + A.length + 1 = 2 * A.length + 3 by omega, show T.size + A.length + A.length + 2 = T.size + 2 * A.length + 2 by omega, ← load_list] at this
  exact this

end RangeLIS.Ram.Rc
