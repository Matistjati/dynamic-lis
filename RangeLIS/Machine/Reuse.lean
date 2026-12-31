import RangeLIS.Machine.Safe

/-!
# Why space may be counted in reachable pairs

A word RAM that runs the machine of `Statement.lean` gives each pair a counter for the references to it, from the registers and from other pairs. A
pair whose counter becomes `0` goes on a list of dead pairs, and nothing else happens. A new pair takes the place of a dead one, if there is one, and only
then the counters of the two parts of the dead pair go down. So a step costs `O(1)`, also in the worst case. A new address is used only when no pair is
dead. `all_seen`: **then every pair can be reached from the registers**, since there are no cycles (`rank`: the time when a pair was made).
`size_le`: so there are at most `S` pairs, if `Within … S`. This holds at every moment, so never more than `S + 3` addresses are used (a step makes
three pairs), also when the number of operations is not bounded.

This file proves the last step only, and on the heap machine. The program of a word RAM that does all this, with its proof, is in the files `Rc*.lean` (`RcReuse.lean` is the same argument for cells).
-/

set_option autoImplicit false

namespace RangeLIS.Final

open Word

/-- If every pair of the heap is referred to by a register or by a pair, and references go to older pairs, then every pair can be reached. -/
theorem all_seen {h : Heap} {ds : List Word} (rank : ℕ → ℕ)
    (older : ∀ (a : ℕ) (q : Word × Word), h[a]? = some q → ∀ b, q.1 = ptr b ∨ q.2 = ptr b → rank b < rank a)
    (alive : ∀ b < h.size, ptr b ∈ ds ∨ ∃ (a : ℕ) (q : Word × Word), h[a]? = some q ∧ (q.1 = ptr b ∨ q.2 = ptr b)) :
    ∀ b < h.size, Seen h ds (ptr b) := by
  -- induction on how much younger than `b` a pair can be
  obtain ⟨top, ht⟩ : ∃ top, ∀ a < h.size, rank a ≤ top :=
    ⟨(Finset.range h.size).sup rank, fun a ha => Finset.le_sup (f := rank) (Finset.mem_range.2 ha)⟩
  have key : ∀ m b, b < h.size → top - rank b ≤ m → Seen h ds (ptr b) := by
    intro m
    induction m with
    | zero =>
      intro b hb le
      rcases alive b hb with r | ⟨a, q, hq, r⟩
      · exact .root r
      · have := older a q hq b r
        have := ht a (Array.getElem?_eq_some_iff.1 hq).1
        omega
    | succ m ih =>
      intro b hb le
      rcases alive b hb with r | ⟨a, q, hq, r⟩
      · exact .root r
      · have lt := older a q hq b r
        have ha := (Array.getElem?_eq_some_iff.1 hq).1
        have := ht a ha
        have sa := ih a ha (by omega)
        rcases r with r | r
        · exact r ▸ .left (u := q.1) (v := q.2) sa hq
        · exact r ▸ .right (u := q.1) (v := q.2) sa hq
  exact fun b hb => key _ b hb le_rfl

/-- What can be reached is in every set that `Within` allows. -/
theorem seen_mem {h : Heap} {ds : List Word} {F : Finset ℕ} (roots : ∀ a, ptr a ∈ ds → a ∈ F)
    (closed : ∀ a ∈ F, ∀ p, h[a]? = some p → ∀ b, p.1 = ptr b ∨ p.2 = ptr b → b ∈ F) {w : Word} (s : Seen h ds w) : ∀ a, w = ptr a → a ∈ F := by
  induction s with
  | root m => rintro a rfl; exact roots a m
  | left _ e ih => obtain ⟨b, hb, e, -⟩ := at_some e; exact fun a ha => closed b (ih b hb) _ e a (.inl ha)
  | right _ e ih => obtain ⟨b, hb, e, -⟩ := at_some e; exact fun a ha => closed b (ih b hb) _ e a (.inr ha)

/-- **No dead pair, so at most `S` pairs.** -/
theorem size_le {h : Heap} {ds : List Word} {S : ℕ} (w : Within h ds S) (rank : ℕ → ℕ)
    (older : ∀ (a : ℕ) (q : Word × Word), h[a]? = some q → ∀ b, q.1 = ptr b ∨ q.2 = ptr b → rank b < rank a)
    (alive : ∀ b < h.size, ptr b ∈ ds ∨ ∃ (a : ℕ) (q : Word × Word), h[a]? = some q ∧ (q.1 = ptr b ∨ q.2 = ptr b)) : h.size ≤ S := by
  obtain ⟨F, card, roots, closed⟩ := w
  have sub : Finset.range h.size ⊆ F := fun b hb =>
    seen_mem roots closed (all_seen rank older alive b (Finset.mem_range.1 hb)) b rfl
  simpa using (Finset.card_le_card sub).trans card

/-- `Within` is the number of pairs that can be reached, not only a bound for it. -/
theorem within_iff {h : Heap} {ds : List Word} {S : ℕ} : Within h ds S ↔ ∃ F : Finset ℕ, F.card ≤ S ∧ ∀ a, Seen h ds (ptr a) → a ∈ F := by
  constructor
  · rintro ⟨F, card, roots, closed⟩; exact ⟨F, card, fun a s => seen_mem roots closed s a rfl⟩
  · classical
    rintro ⟨F, card, all⟩
    refine ⟨F.filter fun a => Seen h ds (ptr a), (Finset.card_filter_le _ _).trans card, fun a m => ?_, fun a ha p hp b hb => ?_⟩
    · exact Finset.mem_filter.2 ⟨all a (.root m), .root m⟩
    · have s := (Finset.mem_filter.1 ha).2
      have : Seen h ds (ptr b) := by
        rcases hb with r | r
        · exact r ▸ .left (u := p.1) (v := p.2) s hp
        · exact r ▸ .right (u := p.1) (v := p.2) s hp
      exact Finset.mem_filter.2 ⟨all b this, this⟩

end RangeLIS.Final
