import RangeLIS.Machine.RamPair

/-!
# Pairs whose cells are used again: the counts (no program here)

A pair of the heap machine has **five** cells: its four words, and a fifth. The fifth is the number of references to the pair, from registers and from pairs that have cells;
or, if there are none (the pair is *dead*), the address of the next dead pair. A dead pair is not taken apart: its two references still count, until its cells are used again.

`Place` says which pairs of the heap machine have cells, and where. `Counted`: the memory is as described. `inc`, `dec`, `die`, `pop`, `fill`: what one program step does to this.
`all_near`: **if no pair is dead, every pair with cells can be reached** (there are no cycles, since a pair refers to older ones only).
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap)
open RangeLIS.Machine.Sim (Closed In)

/-- The pair `a` of the heap machine has cells if `a ∈ A`; they are the cells number `ψ a`, five each. `n`: the number of fives used so far. `dead`: pairs without references. -/
structure Place where
  ψ : ℕ → ℕ
  A : Finset ℕ
  n : ℕ
  dead : List ℕ

/-- The first cell of the pair `a`. -/
def adr (b : ℕ) (ψ : ℕ → ℕ) (a : ℕ) : ℕ := b + 5 * ψ a

/-- Is `w` a reference to `x`? -/
def one (w : Word) (x : ℕ) : ℕ := if w = .ptr x then 1 else 0

/-- The references from the pair `a` to `x`. -/
def kids (h : Heap) (a x : ℕ) : ℕ := match h[a]? with
  | some (u, v) => one u x + one v x
  | none => 0

/-- All references to `x`: `E x` from the registers, the others from the pairs in `A`. -/
def refs (h : Heap) (A : Finset ℕ) (E : ℕ → ℕ) (x : ℕ) : ℕ := E x + ∑ a ∈ A, kids h a x

/-- The list of the dead pairs, from the address `f` on; `next` is the fifth cell; `0` is the end. -/
def Chain (at' next : ℕ → ℕ) : ℕ → List ℕ → Prop
  | f, [] => f = 0
  | f, a :: l => f = at' a ∧ Chain at' next (next a) l

/-- The memory `m` holds the tape and the pairs in `g.A`; `f`: the first dead pair. -/
structure Counted (M : Final.Machine) (b : ℕ) (h : Heap) (E : ℕ → ℕ) (g : Place) (f : ℕ) (m : ℕ → ℕ) : Prop where
  low : M.tape.length ≤ b
  pos : 0 < b
  tape : ∀ (i z : ℕ), M.tape[i]? = some z → m i = z
  inj : ∀ a ∈ g.A, ∀ a' ∈ g.A, g.ψ a = g.ψ a' → a = a'
  slot : ∀ a ∈ g.A, g.ψ a < g.n
  pairs : ∀ a ∈ g.A, ∃ u v, h[a]? = some (u, v) ∧ m (adr b g.ψ a) = tag u ∧ m (adr b g.ψ a + 1) = payOf (adr b g.ψ) u ∧ m (adr b g.ψ a + 2) = tag v ∧
    m (adr b g.ψ a + 3) = payOf (adr b g.ψ) v
  kids : ∀ a ∈ g.A, ∀ x, 0 < kids h a x → x ∈ g.A ∧ x < a
  roots : ∀ x, 0 < E x → x ∈ g.A
  count : ∀ a ∈ g.A, a ∉ g.dead → m (adr b g.ψ a + 4) = refs h g.A E a
  dead : ∀ a, a ∈ g.dead ↔ a ∈ g.A ∧ refs h g.A E a = 0
  nodup : g.dead.Nodup
  chain : Chain (adr b g.ψ) (fun a => m (adr b g.ψ a + 4)) f g.dead

variable {M : Final.Machine} {b : ℕ} {h : Heap} {E E' : ℕ → ℕ} {g : Place} {f : ℕ} {m : ℕ → ℕ} {x : ℕ} {u v w : Word}

theorem one_pos {w : Word} {x : ℕ} : 0 < one w x ↔ w = .ptr x := by unfold one; split_ifs <;> simp_all

theorem one_le (w : Word) (x : ℕ) : one w x ≤ 1 := by unfold one; split_ifs <;> simp

theorem one_ptr (a x : ℕ) : one (.ptr a) x = if x = a then 1 else 0 := by simp [one, eq_comm]

theorem one_num (z : ℤ) (x : ℕ) : one (.num z) x = 0 := by simp [one]

theorem Chain.congr {at' at'' next next' : ℕ → ℕ} : ∀ {l : List ℕ} {f : ℕ}, Chain at' next f l → (∀ a ∈ l, at'' a = at' a ∧ next' a = next a) → Chain at'' next' f l
  | [], _, c, _ => c
  | a :: l, f, ⟨c1, c2⟩, e => ⟨c1.trans (e a (by simp)).1.symm, by
      rw [(e a (by simp)).2]; exact c2.congr fun y hy => e y (List.mem_cons_of_mem _ hy)⟩

theorem set_ne {m : ℕ → ℕ} {i j v : ℕ} (e : j ≠ i) : set m i v j = m j := by unfold set; rw [ite_eq_right e]

theorem set_eq (m : ℕ → ℕ) (i v : ℕ) : set m i v i = v := by unfold set; rw [ite_eq_left rfl]

namespace Counted

theorem kid_mem (c : Counted M b h E g f m) (hx : x ∈ g.A) (e : h[x]? = some (u, v)) : (∀ y, u = .ptr y → y ∈ g.A ∧ y < x) ∧ ∀ y, v = .ptr y → y ∈ g.A ∧ y < x := by
  constructor <;> intro y hy <;> apply c.kids x hx y <;> unfold Rc.kids <;> rw [e] <;> dsimp only
  · have := one_pos.2 hy; omega
  · have := one_pos.2 hy; omega

/-- Only pairs with cells have references. -/
theorem refs_pos (c : Counted M b h E g f m) (hx : 0 < refs h g.A E x) : x ∈ g.A := by
  unfold refs at hx
  by_contra no
  have h1 : E x = 0 := by by_contra k; exact no (c.roots x (by omega))
  have h2 : ∑ a ∈ g.A, Rc.kids h a x = 0 := Finset.sum_eq_zero fun a ha => by by_contra k; exact no (c.kids a ha x (by omega)).1
  omega

theorem alive (c : Counted M b h E g f m) (hx : 0 < refs h g.A E x) : x ∉ g.dead := fun k => by have := ((c.dead x).1 k).2; omega

/-- A new value in the fifth cell of `x` changes no other cell. -/
theorem apart (c : Counted M b h E g f m) (hx : x ∈ g.A) (v : ℕ) :
    (∀ a j, j < 4 → set m (adr b g.ψ x + 4) v (adr b g.ψ a + j) = m (adr b g.ψ a + j)) ∧
    (∀ a ∈ g.A, a ≠ x → set m (adr b g.ψ x + 4) v (adr b g.ψ a + 4) = m (adr b g.ψ a + 4)) ∧
    ∀ i < b, set m (adr b g.ψ x + 4) v i = m i := by
  refine ⟨fun a j hj => set_ne ?_, fun a ha ne => set_ne ?_, fun i hi => set_ne ?_⟩ <;> unfold adr
  · omega
  · have : g.ψ a ≠ g.ψ x := fun e => ne (c.inj a ha x hx e)
    omega
  · omega

/-- The general form: the fifth cell of `x` and the references to `x` change. -/
theorem change (c : Counted M b h E g f m) (hx : x ∈ g.A) (he : ∀ y ≠ x, E' y = E y) {v f' : ℕ} {l : List ℕ} (hr : ∀ y, 0 < E' y → y ∈ g.A)
    (h1 : x ∉ l → v = refs h g.A E' x) (h2 : ∀ a, a ∈ l ↔ a ∈ g.A ∧ refs h g.A E' a = 0) (h3 : l.Nodup)
    (h4 : Chain (adr b g.ψ) (fun a => set m (adr b g.ψ x + 4) v (adr b g.ψ a + 4)) f' l) :
    Counted M b h E' { g with dead := l } f' (set m (adr b g.ψ x + 4) v) := by
  obtain ⟨a1, a2, a3⟩ := c.apart hx v
  refine ⟨c.low, c.pos, fun i z e => ?_, c.inj, c.slot, fun a ha => ?_, c.kids, hr, fun a ha hl => ?_, h2, h3, h4⟩
  · have := (List.getElem?_eq_some_iff.1 e).1
    rw [a3 i (this.trans_le c.low)]; exact c.tape i z e
  · obtain ⟨u, v, e, e0, e1, e2, e3⟩ := c.pairs a ha
    exact ⟨u, v, e, (a1 a 0 (by norm_num)).trans e0, (a1 a 1 (by norm_num)).trans e1, (a1 a 2 (by norm_num)).trans e2, (a1 a 3 (by norm_num)).trans e3⟩
  · dsimp only at ha hl ⊢
    by_cases ax : a = x
    · subst ax; rw [set_eq]; exact h1 hl
    · have r : refs h g.A E' a = refs h g.A E a := by unfold refs; rw [he a ax]
      rw [a2 a ha ax, r]
      exact c.count a ha fun k => hl ((h2 a).2 ⟨ha, r.trans ((c.dead a).1 k).2⟩)

/-- One reference more. -/
theorem inc (c : Counted M b h E g f m) (hx : 0 < refs h g.A E x) (he : ∀ y, E' y = E y + one (.ptr x) y) :
    Counted M b h E' g f (set m (adr b g.ψ x + 4) (m (adr b g.ψ x + 4) + 1)) := by
  have mem := c.refs_pos hx
  have al := c.alive hx
  have rx : ∀ y, refs h g.A E' y = refs h g.A E y + one (.ptr x) y := fun y => by unfold refs; rw [he]; omega
  refine c.change mem (fun y ne => by rw [he, one_ptr, ite_eq_right ne, Nat.add_zero]) (fun y hy => ?_) (fun _ => ?_) (fun a => ?_) c.nodup (c.chain.congr fun a ha => ⟨rfl, ?_⟩)
  · by_cases e : y = x
    · exact e ▸ mem
    · rw [he, one_ptr, ite_eq_right e] at hy; exact c.roots y (by omega)
  · rw [rx, one_ptr, ite_eq_left rfl, c.count x mem al]
  · rw [c.dead a, rx, one_ptr]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [ite_eq_right (by rintro rfl; omega)]; omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · exact (c.apart mem _).2.1 a ((c.dead a).1 ha).1 (by rintro rfl; exact al ha)

/-- One reference less, not the last one. -/
theorem dec (c : Counted M b h E g f m) (he : ∀ y, E y = E' y + one (.ptr x) y) (hx : m (adr b g.ψ x + 4) ≠ 1) :
    Counted M b h E' g f (set m (adr b g.ψ x + 4) (m (adr b g.ψ x + 4) - 1)) := by
  have ex := he x
  rw [one_ptr, ite_eq_left rfl] at ex
  have pos : 0 < refs h g.A E x := by unfold refs; omega
  have mem := c.refs_pos pos
  have al := c.alive pos
  have rx : ∀ y, refs h g.A E y = refs h g.A E' y + one (.ptr x) y := fun y => by unfold refs; rw [he]; omega
  have cx := c.count x mem al
  have rxx := rx x
  rw [one_ptr, ite_eq_left rfl] at rxx
  refine c.change mem (fun y ne => by rw [he, one_ptr, ite_eq_right ne, Nat.add_zero]) (fun y hy => c.roots y (by rw [he]; omega)) (fun _ => by omega) (fun a => ?_) c.nodup
    (c.chain.congr fun a ha => ⟨rfl, ?_⟩)
  · rw [c.dead a, rx a, one_ptr]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [ite_eq_right (by rintro rfl; omega)]; omega⟩
  · exact (c.apart mem _).2.1 a ((c.dead a).1 ha).1 (by rintro rfl; exact al ha)

/-- The last reference goes: the pair is now the first dead one. -/
theorem die (c : Counted M b h E g f m) (he : ∀ y, E y = E' y + one (.ptr x) y) (hx : m (adr b g.ψ x + 4) = 1) :
    Counted M b h E' { g with dead := x :: g.dead } (adr b g.ψ x) (set m (adr b g.ψ x + 4) f) := by
  have ex := he x
  rw [one_ptr, ite_eq_left rfl] at ex
  have pos : 0 < refs h g.A E x := by unfold refs; omega
  have mem := c.refs_pos pos
  have al := c.alive pos
  have rx : ∀ y, refs h g.A E y = refs h g.A E' y + one (.ptr x) y := fun y => by unfold refs; rw [he]; omega
  have cx := c.count x mem al
  have rxx := rx x
  rw [one_ptr, ite_eq_left rfl] at rxx
  refine c.change mem (fun y ne => by rw [he, one_ptr, ite_eq_right ne, Nat.add_zero]) (fun y hy => c.roots y (by rw [he]; omega)) (fun k => absurd (List.mem_cons_self) k) (fun a => ?_)
    (List.nodup_cons.2 ⟨al, c.nodup⟩) ⟨rfl, ?_⟩
  · rw [List.mem_cons, c.dead a, rx a, one_ptr]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨mem, by omega⟩
      · exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      by_cases e : a = x
      · exact .inl e
      · exact .inr ⟨h1, by rw [ite_eq_right e]; omega⟩
  · dsimp only
    rw [set_eq]
    exact c.chain.congr fun a ha => ⟨rfl, (c.apart mem _).2.1 a ((c.dead a).1 ha).1 (by rintro rfl; exact al ha)⟩

end Counted

end RangeLIS.Ram.Rc
