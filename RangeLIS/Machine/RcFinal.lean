import RangeLIS.Machine.RcMain

/-!
# Every pair of programs

`load_table`: the heap of `Final.Play`, in which each pair of the trees has an address of its own, is a `Table` (`RcTable.lean`). So `ram_play` (`RcMain.lean`) gives **`exists_ram`**, for every pair of programs of
the heap machine. The first two theorems do not need this: they use the much smaller tables of `RamTable.lean` and `RamTableWhole.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap Op Tree Event)
open RangeLIS.Machine.Sim

variable {h h' : Heap} {u v : Word} {i a : ℕ}

theorem kids_mono (e : Ext h h') (p : 0 < kids h i a) : 0 < kids h' i a := by
  unfold kids at p ⊢
  split at p
  · rename_i u v k; rw [e _ _ k]; exact p
  · exact absurd p (lt_irrefl _)

theorem kids_last (h : Heap) (u v : Word) (a : ℕ) : kids (Final.cons h u v).1 h.size a = one u a + one v a := by
  unfold kids
  rw [show (Final.cons h u v).1[h.size]? = some (u, v) by simp [Final.cons]]

theorem load_inv : ∀ (t : Tree) (h : Heap), Older h → Older (t.load h).1 ∧ (∀ k, (t.load h).2 = .ptr k → k < (t.load h).1.size) ∧
    ∀ a, h.size ≤ a → a < (t.load h).1.size → (t.load h).2 = .ptr a ∨ ∃ i, 0 < kids (t.load h).1 i a
  | .num z, h, o => ⟨o, fun k e => (by cases e), fun a h1 h2 => absurd h2 (Nat.not_lt.2 h1)⟩
  | .pair s t, h, o => by
    obtain ⟨o1, p1, q1⟩ := load_inv s h o
    obtain ⟨o2, p2, q2⟩ := load_inv t (s.load h).1 o1
    have z := (load_spec t (s.load h).1).2.2
    have e := (load_spec t (s.load h).1).2.1
    change Older (Final.cons (t.load (s.load h).1).1 (s.load h).2 (t.load (s.load h).1).2).1 ∧ (∀ k, Word.ptr (t.load (s.load h).1).1.size = .ptr k → k < (Final.cons (t.load (s.load h).1).1 _ _).1.size) ∧
      ∀ a, h.size ≤ a → a < (Final.cons (t.load (s.load h).1).1 (s.load h).2 (t.load (s.load h).1).2).1.size → Word.ptr (t.load (s.load h).1).1.size = .ptr a ∨
        ∃ i, 0 < kids (Final.cons (t.load (s.load h).1).1 (s.load h).2 (t.load (s.load h).1).2).1 i a
    generalize (t.load (s.load h).1).1 = g at *
    generalize (t.load (s.load h).1).2 = v at *
    generalize (s.load h).2 = u at *
    generalize (s.load h).1 = g₁ at *
    have x := Ext.cons g u v
    have l := kids_last g u v
    refine ⟨fun a u' v' k => ?_, fun k k' => ?_, fun a h1 h2 => ?_⟩
    · by_cases c : a = g.size
      · subst c
        have : (Final.cons g u v).1[g.size]? = some (u, v) := by simp [Final.cons]
        cases this.symm.trans k
        exact ⟨fun k k' => (p1 k k').trans_le (by omega), p2⟩
      · refine o2 a u' v' ?_
        simp only [Final.cons, Array.getElem?_push] at k
        rwa [ite_eq_right c] at k
    · cases k'; rw [size_cons]; omega
    · rw [size_cons] at h2
      by_cases c : a = g.size
      · exact .inl (by rw [c])
      · right
        have down : ∀ w, w = Word.ptr a → 0 < one w a := fun w k => one_pos.2 k
        by_cases c' : a < g₁.size
        · obtain k | ⟨i, k⟩ := q1 a h1 c'
          · exact ⟨g.size, by have := down _ k; rw [l]; omega⟩
          · exact ⟨i, kids_mono (e.trans x) k⟩
        · obtain k | ⟨i, k⟩ := q2 a (by omega) (by omega)
          · exact ⟨g.size, by have := down _ k; rw [l]; omega⟩
          · exact ⟨i, kids_mono x k⟩

/-- **Two trees, each pair with an address of its own, are a table.** -/
theorem load_table (init prog : Tree) : Table (prog.load (init.load #[]).1).1 (init.load #[]).2 (prog.load (init.load #[]).1).2 init prog := by
  obtain ⟨o1, p1, q1⟩ := load_inv init #[] fun a u v e => by simp at e
  obtain ⟨o2, p2, q2⟩ := load_inv prog _ o1
  have e := (load_spec prog (init.load #[]).1).2.1
  refine ⟨(load_spec init #[]).1.mono e, (load_spec prog _).1, o2, fun a ha => ?_⟩
  by_cases c : a < (init.load #[]).1.size
  · obtain k | ⟨i, k⟩ := q1 a (Nat.zero_le _) c
    · exact .inl k
    · exact .inr (.inr ⟨i, kids_mono e k⟩)
  · obtain k | k := q2 a (by omega) ha
    · exact .inr (.inl k)
    · exact .inr (.inr k)

/-- **Every pair of programs of the heap machine is a RAM program.** The constant `C` is at most `400` times the number of pairs of the programs plus `13000` (the proof gives `113`). -/
theorem exists_ram (init prog : Tree) (two : Bool) : ∃ (P : Program) (C : ℕ), C ≤ 400 * (init.pairs + prog.pairs) + 13000 ∧ ∀ (R : Size) (L S t₀ s x y : ℕ) (tape₀ tape : List ℕ) (A : List (Option ℤ))
    (policy : List ℤ → Op) (es : List Event), Final.Play L tape₀ tape init prog (param two x y) A policy t₀ S s es → tape <+: tape₀ →
    4 ≤ R.w → L ≤ R.w → R.cells < 2 ^ R.w → C * (tape₀.length + A.length + S + 1) ≤ R.cells →
    (∀ z ∈ tape₀, z < 2 ^ R.w) → (∀ v, some v ∈ A → v.natAbs < 2 ^ L) → x < 2 ^ R.w → y < 2 ^ R.w → (∀ seen, (policy seen).tree.Fits L) →
    Play R P L tape₀ A x y policy (C * (A.length + t₀ + 1)) s (es.map fun e => { e with time := C * (e.time + 1) }) := by
  obtain ⟨C, h1, h2⟩ := ram_play (load_table init prog) two
  rw [(load_spec prog _).2.2, (load_spec init _).2.2] at h1
  have h3 : C ≤ 113 * (init.pairs + prog.pairs) + 13000 := by simpa using h1
  exact ⟨_, C, by omega, h2⟩

end RangeLIS.Ram.Rc
