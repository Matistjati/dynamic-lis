import RangeLIS.Machine.HeapInv

/-!
# Which bound for space comes for free

`Final.Within h ds S`: at most `S` pairs can be reached from the words `ds`.

* **Free, inside one operation** (`RunsT.within`): if at most `S` pairs can be reached from the program and its argument at the start, then during `t` steps never more
  than `S + 3 t`. So the space clause of `Final.Runs` follows from the time and from a bound at the start.
* **Free, for a whole run** (`RunT.free` in `HeapRun.lean`): the pairs of the programs and the input, plus all pairs made so far: three for each step, four for
  each operation. This grows with the number of operations.
* **Not free:** a bound for the pairs that can be reached from the state **between** two operations. A certificate says which tree a state is, not how it is shared, so
  this needs its own proof for each program. `Rep.within`: the number of pairs of the tree is one bound; it is useless when much is shared.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Sim

open Final (Word Heap Within)
open Final.Word

variable {M : Final.Machine} {h h' : Heap} {p x v : Word} {S t : ℕ}

theorem within_iff {ds : List Word} : Within h ds S ↔ ∃ F : Finset ℕ, F.card ≤ S ∧ (∀ w ∈ ds, In F w) ∧ Closed F h :=
  ⟨fun ⟨F, h1, h2, h3⟩ => ⟨F, h1, fun _ hw a e => h2 a (e ▸ hw), h3⟩, fun ⟨F, h1, h2, h3⟩ => ⟨F, h1, fun a ha => h2 _ ha a rfl, h3⟩⟩

theorem _root_.RangeLIS.Final.Within.mono {ds ds' : List Word} {S' : ℕ} (w : Within h ds S) (hd : ∀ d ∈ ds', d ∈ ds) (hS : S ≤ S') : Within h ds' S' :=
  let ⟨F, h1, h2, h3⟩ := w
  ⟨F, h1.trans hS, fun a ha => h2 a (hd _ ha), h3⟩

theorem inv_steps {F : Finset ℕ} : ∀ (i : ℕ) (s s' : Final.State), Inv F s → Final.steps M i s = some s' → ∃ G, F ⊆ G ∧ G.card ≤ F.card + 3 * i ∧ Inv G s'
  | 0, _, _, i, e => by cases e; exact ⟨F, Finset.Subset.refl _, by simp, i⟩
  | n + 1, s, s', i, e => by
    obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.1 (show (Final.step M s).bind _ = some s' from e)
    obtain ⟨G, g1, g2, g3⟩ := i.step h1
    obtain ⟨G', g4, g5, g6⟩ := inv_steps n s₁ s' g3 h2
    exact ⟨G', g1.trans g4, by omega, g6⟩

/-- Space inside one operation. -/
theorem RunsT.within (r : RunsT M t h p x h' v) (w : Within h [p, x] S) : Final.Runs M (S + 3 * t) t h p x h' v ∧ Within h' [p, v] (S + 3 * t) := by
  obtain ⟨F, h1, h2, h3⟩ := within_iff.1 w
  have i0 : Inv F ⟨h, true, p, x, num 0⟩ := ⟨h3, h2 p (by simp), h2 x (by simp), In.num 0⟩
  refine ⟨⟨r, fun i hi s e => ?_⟩, ?_⟩
  · obtain ⟨G, g1, g2, g3⟩ := inv_steps i _ _ i0 e
    refine within_iff.2 ⟨G, by omega, fun w hw => ?_, g3.closed⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain rfl | rfl | rfl | rfl := hw
    exacts [i0.code.mono g1, g3.code, g3.val, g3.stack]
  · obtain ⟨c, z, e⟩ := r
    obtain ⟨G, g1, g2, g3⟩ := inv_steps t _ _ i0 e
    refine within_iff.2 ⟨G, by omega, fun w hw => ?_, g3.closed⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain rfl | rfl := hw
    exacts [i0.code.mono g1, g3.val]

/-- All pairs of a tree: a bound for what its representation reaches. -/
def _root_.RangeLIS.Machine.V.pairs : V → ℕ
  | .int _ => 0
  | .pair a b => a.pairs + b.pairs + 1

theorem Rep.within : ∀ (y : V) (x : Word), Rep h x y → Within h [x] y.pairs
  | .int z, _, r => by cases show _ = num z from r; exact within_iff.2 ⟨∅, by simp, by simpa using In.num z, fun _ ha => by simp at ha⟩
  | .pair a b, _, r => by
    obtain ⟨p, u, v, rfl, h1, h2, h3⟩ := r
    obtain ⟨F, f1, f2, f3⟩ := within_iff.1 (Rep.within a u h2)
    obtain ⟨G, g1, g2, g3⟩ := within_iff.1 (Rep.within b v h3)
    refine within_iff.2 ⟨insert p (F ∪ G), ?_, ?_, ?_⟩
    · have := Finset.card_insert_le p (F ∪ G)
      have := Finset.card_union_le F G
      simp only [V.pairs]
      omega
    · intro w hw a e
      simp only [List.mem_singleton] at hw
      cases hw.symm.trans e
      exact Finset.mem_insert_self _ _
    · intro a ha q hq b hb
      obtain rfl | ha := Finset.mem_insert.1 ha
      · cases hq.symm.trans h1
        exact Finset.mem_insert_of_mem (Finset.mem_union.2 (hb.imp (f2 u (by simp) b) (g2 v (by simp) b)))
      · exact Finset.mem_insert_of_mem (Finset.mem_union.2 ((Finset.mem_union.1 ha).imp (fun ha => f3 a ha q hq b hb) (fun ha => g3 a ha q hq b hb)))

end RangeLIS.Machine.Sim
