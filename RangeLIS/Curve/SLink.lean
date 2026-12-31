import RangeLIS.Curve.SDefs

/-!
# S3 at one factor: the two exchanges

**Paper:** `lem:exchange`.

`B false`, `B true` are the projected boxes at the two dates.  `Half f B m` says what the comparison needs from one factor: for an edge `(a, c)` of the box of date 0 and an edge `(b, d)` of the box of date 1, if the entrance intervals meet,

* `straight`: the exits meet, too: `H₀(a,c) + H₁(b,d) ≤ H₁(a,c) + H₀(b,d)`;
* `cross`: `a ≤ b` and the old edge overtakes, `d < c`: `H₀(a,c) + H₁(b,d) ≤ H₁(a,d) + H₀(b,c)`, which is (8), and the two new edges are feasible;
* `all`: the same without `d < c`, if the inserted cut has the new interval before the old one (`m = .lt`).

`Sides`: the ordinary tests and the lines (7) (`half_of_sides`).  `Layered`: for any two edges a layer attaining on both, with the tests (6) (`half_of_layered`).  Both are closed under the exchange of the dates (`swap`) and the transposition (`turn`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Mat)

/-! ### Exchange of dates, transposition -/

def Factor.swap (f : Factor) : Factor := ⟨f.F, fun d => f.M !d⟩

def Factor.turn (f : Factor) : Factor := ⟨fun j x => f.F x j, fun d j x => f.M d x j⟩

/-- The two properties of a factor that the exchange needs. -/
structure Factor.Fair (f : Factor) : Prop where
  crossed : Crossed f.F
  rises : ∀ d, Rises f.F (f.M d)

theorem Factor.Good.fair {f : Factor} (h : f.Good) : f.Fair := ⟨h.crossed, h.rises⟩

theorem Factor.Fair.swap {f : Factor} (h : f.Fair) : f.swap.Fair := ⟨h.crossed, fun d => h.rises !d⟩

theorem Factor.Fair.turn {f : Factor} (h : f.Fair) : f.turn.Fair :=
  ⟨fun a b c d hab hcd h1 h2 x j hx hx' hj hj' => h.crossed c d a b hcd hab h2 h1 j x hj hj' hx hx', fun e a b c d hab hcd h1 h2 => by
    have := h.rises e c d a b hcd hab h2 h1; change f.M e d a + f.M e c b ≤ f.M e c a + f.M e d b; omega⟩

theorem Factor.Good.turn {f : Factor} (h : f.Good) : f.turn.Good := by
  obtain ⟨B, hB⟩ := h.bounded
  exact ⟨h.fair.turn.crossed, h.fair.turn.rises, B, fun x j h => (hB j x h).symm⟩

theorem Factor.Good.swap {f : Factor} (h : f.Good) : f.swap.Good := ⟨h.fair.swap.crossed, h.fair.swap.rises, h.bounded⟩

theorem Box.flip_has {b : Box} {x j : ℤ} : b.flip.Has x j ↔ b.Has j x := ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-! ### What the comparison needs -/

/-- Two intervals `[l, h]` and `[l', h']` meet. -/
def Touch (l h l' h' : ℤ) : Prop := l' ≤ h ∧ l ≤ h'

def RowsMeet (B : Bool → Box) : Prop := Touch (B false).r₁ (B false).r₂ (B true).r₁ (B true).r₂

def ColsMeet (B : Bool → Box) : Prop := Touch (B false).c₁ (B false).c₂ (B true).c₁ (B true).c₂

/-- `(a, c)` is an edge of the box of date 0 and `(b, d)` an edge of the box of date 1. -/
structure Edges (f : Factor) (B : Bool → Box) (a c b d : ℤ) : Prop where
  old : (B false).Has a c ∧ f.F a c
  new : (B true).Has b d ∧ f.F b d

/-- (8), with the feasibility of the two new edges. -/
def Crosses (f : Factor) (a c b d : ℤ) : Prop := (f.F a d ∧ f.F b c) ∧ f.M false a c + f.M true b d ≤ f.M true a d + f.M false b c

structure Half (f : Factor) (B : Bool → Box) (m : Ordering) : Prop where
  straight : m = .eq → RowsMeet B → ColsMeet B → ∀ a c b d, Edges f B a c b d → f.M false a c + f.M true b d ≤ f.M true a c + f.M false b d
  cross : m = .eq → RowsMeet B → ∀ a c b d, Edges f B a c b d → a ≤ b → d < c → Crosses f a c b d
  all : m = .lt → RowsMeet B → ∀ a c b d, Edges f B a c b d → a ≤ b → Crosses f a c b d

/-! ### Ordinary tests and lines -/

/-- Both diagonal corners are feasible. -/
def Ends (F : ℤ → ℤ → Prop) (b : Box) : Prop := (b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂) ∧ F b.r₁ b.c₁ ∧ F b.r₂ b.c₂

/-- One side: an ordinary test, or a high side whose cell the other box `b'` misses. -/
def Side (F : ℤ → ℤ → Prop) (D : Mat) (b b' : Box) : Prop := FlatOn F D b ∨ ∃ z : Box, (∀ x j, z.Has x j → F x j) ∧ Inside F b z ∧ Misses F b' z ∧ Lines D b z

structure Sides (f : Factor) (B : Bool → Box) : Prop where
  ends : ∀ d, Ends f.F (B d)
  side : ∀ d, Side f.F f.gain (B d) (B !d)

theorem FlatOn.neg {F : ℤ → ℤ → Prop} {D D' : Mat} {b : Box} (h : FlatOn F D b) (e : ∀ x j, D' x j = -D x j) : FlatOn F D' b := by
  obtain ⟨c, h⟩ := h
  exact ⟨-c, fun x j h1 h2 => by rw [e, h x j h1 h2]⟩

theorem Lines.neg {D D' : Mat} {b z : Box} (h : Lines D b z) (e : ∀ x j, D' x j = -D x j) : Lines D' b z :=
  ⟨fun j hj => (h.1 j hj).imp' Neg.neg fun c h x h1 h2 => by rw [e, h x h1 h2], fun x hx => (h.2 x hx).imp' Neg.neg fun c h j h1 h2 => by rw [e, h j h1 h2]⟩

theorem gain_swap (f : Factor) (x j : ℤ) : f.swap.gain x j = -f.gain x j := by simp only [Factor.gain, Factor.swap, Bool.not_true, Bool.not_false]; omega

theorem Sides.swap {f : Factor} {B : Bool → Box} (h : Sides f B) : Sides f.swap fun d => B !d := by
  refine ⟨fun d => h.ends !d, fun d => ?_⟩
  rcases h.side !d with h1 | ⟨z, h1, h2, h3, h4⟩
  · exact Or.inl (h1.neg (gain_swap f))
  · exact Or.inr ⟨z, h1, h2, h3, h4.neg (gain_swap f)⟩

theorem FlatOn.turn {F : ℤ → ℤ → Prop} {D : Mat} {b : Box} (h : FlatOn F D b) : FlatOn (fun j x => F x j) (fun j x => D x j) b.flip :=
  h.imp fun _ h j x h1 h2 => h x j (Box.flip_has.1 h1) h2

theorem Ends.turn {F : ℤ → ℤ → Prop} {b : Box} (h : Ends F b) : Ends (fun j x => F x j) b.flip := ⟨⟨h.1.2, h.1.1⟩, h.2⟩

theorem Sides.turn {f : Factor} {B : Bool → Box} (h : Sides f B) : Sides f.turn fun d => (B d).flip := by
  refine ⟨fun d => (h.ends d).turn, fun d => ?_⟩
  rcases h.side d with h1 | ⟨z, h1, h2, h3, h4⟩
  · exact Or.inl h1.turn
  · exact Or.inr ⟨z.flip, fun x j h => h1 j x (Box.flip_has.1 h), fun x j h h' => Box.flip_has.2 (h2 j x (Box.flip_has.1 h) h'), fun x j h h' h'' => h3 j x (Box.flip_has.1 h) h' (Box.flip_has.1 h''),
      h4.2, h4.1⟩

/-- The box is inside a rectangle on both axes if its two corners are feasible. -/
theorem Inside.axes {F : ℤ → ℤ → Prop} {b z : Box} (he : Ends F b) (h : Inside F b z) : (z.r₁ ≤ b.r₁ ∧ b.r₂ ≤ z.r₂) ∧ z.c₁ ≤ b.c₁ ∧ b.c₂ ≤ z.c₂ := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := he
  have h5 := h _ _ ⟨⟨le_rfl, h1⟩, le_rfl, h2⟩ h3
  have h6 := h _ _ ⟨⟨h1, le_rfl⟩, h2, le_rfl⟩ h4
  exact ⟨⟨h5.1.1, h6.1.2⟩, h5.2.1, h6.2.2⟩

/-- **(8) and the overlap of two boxes, for ordinary tests and the lines (7).** -/
theorem half_of_sides {f : Factor} (hf : f.Fair) {B : Bool → Box} (h : Sides f B) : Half f B .eq := by
  have e0 := h.ends false; have e1 := h.ends true
  have s0 := h.side false; have s1 := h.side true
  simp only [Bool.not_false, Bool.not_true] at s0 s1
  refine ⟨fun _ hr hc a c b d hE => ?_, fun _ hr a c b d hE hab hdc => ?_, fun h => by cases h⟩
  · -- "the maximum of the two lower diagonal corners would give a shared feasible point, by crossed feasibility"
    obtain ⟨r1, r2⟩ := hr
    obtain ⟨c1, c2⟩ := hc
    have hF : f.F (max (B false).r₁ (B true).r₁) (max (B false).c₁ (B true).c₁) := by
      rcases le_total (B false).r₁ (B true).r₁ with h1 | h1 <;> rcases le_total (B false).c₁ (B true).c₁ with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2]; exact e1.2.1
      · rw [max_eq_right h1, max_eq_left h2]; exact hf.crossed _ _ _ _ h1 h2 e0.2.1 e1.2.1 _ _ h1 le_rfl h2 le_rfl
      · rw [max_eq_left h1, max_eq_right h2]; exact hf.crossed _ _ _ _ h1 h2 e1.2.1 e0.2.1 _ _ h1 le_rfl h2 le_rfl
      · rw [max_eq_left h1, max_eq_left h2]; exact e0.2.1
    have i0 : (B false).Has (max (B false).r₁ (B true).r₁) (max (B false).c₁ (B true).c₁) := ⟨⟨le_max_left _ _, max_le e0.1.1 r1⟩, le_max_left _ _, max_le e0.1.2 c1⟩
    have i1 : (B true).Has (max (B false).r₁ (B true).r₁) (max (B false).c₁ (B true).c₁) := ⟨⟨le_max_right _ _, max_le r2 e1.1.1⟩, le_max_right _ _, max_le c2 e1.1.2⟩
    rcases s0 with ⟨u, hu⟩ | ⟨z, -, h2, h3, -⟩
    · rcases s1 with ⟨v, hv⟩ | ⟨z, -, h2, h3, -⟩
      · have g1 := hu _ _ i0 hF; have g2 := hv _ _ i1 hF
        have g3 := hu _ _ hE.old.1 hE.old.2; have g4 := hv _ _ hE.new.1 hE.new.2
        simp only [Factor.gain] at g1 g2 g3 g4
        omega
      · exact absurd (h2 _ _ i1 hF) (h3 _ _ i0 hF)
    · exact absurd (h2 _ _ i0 hF) (h3 _ _ i1 hF)
  · obtain ⟨⟨⟨⟨a1, a2⟩, c1, c2⟩, Fac⟩, ⟨⟨b1, b2⟩, d1, d2⟩, Fbd⟩ := hE
    obtain ⟨r1, r2⟩ := hr
    have R := hf.crossed a b d c hab hdc.le Fac Fbd
    -- "pick `r ∈ [a,b] ∩ I₀ ∩ I₁`"
    obtain ⟨r, hr⟩ : ∃ r, r = max a (B true).r₁ := ⟨_, rfl⟩
    have ra : a ≤ r := hr ▸ le_max_left _ _
    have rb : r ≤ b := hr ▸ max_le hab b1
    have r3 : (B true).r₁ ≤ r := hr ▸ le_max_right _ _
    have r4 : r ≤ (B false).r₂ := hr ▸ max_le a2 r1
    clear hr
    -- the old side
    have old : f.M false a c - f.M false r c ≤ f.M true a d - f.M true r d := by
      rcases s0 with ⟨u, hu⟩ | ⟨z, hz, h2, h3, h4⟩
      · have g1 := hu a c ⟨⟨a1, a2⟩, c1, c2⟩ Fac
        have g2 := hu r c ⟨⟨a1.trans ra, r4⟩, c1, c2⟩ (R _ _ ra rb hdc.le le_rfl)
        have g3 := hf.rises true a r d c ra hdc.le Fac (R _ _ ra rb le_rfl hdc.le)
        simp only [Factor.gain] at g1 g2
        omega
      · obtain ⟨⟨z1, z2⟩, z3, z4⟩ := h2.axes e0
        have n : d < z.c₁ := by
          by_contra hc
          exact h3 r d ⟨⟨r3, rb.trans b2⟩, d1, d2⟩ (R _ _ ra rb le_rfl hdc.le) ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        obtain ⟨u, hu⟩ := h4.1 z.c₁ (Or.inl rfl)
        have g1 := hu a a1 a2; have g2 := hu r (a1.trans ra) r4
        have g3 := hf.rises true a r d z.c₁ ra n.le (R _ _ le_rfl hab n.le (by omega)) (R _ _ ra rb le_rfl hdc.le)
        have g4 := hf.rises false a r z.c₁ c ra (by omega) Fac (R _ _ ra rb n.le (by omega))
        simp only [Factor.gain] at g1 g2
        omega
    -- the new side
    have new : f.M false r c - f.M false b c ≤ f.M true r d - f.M true b d := by
      rcases s1 with ⟨u, hu⟩ | ⟨z, hz, h2, h3, h4⟩
      · have g1 := hu b d ⟨⟨b1, b2⟩, d1, d2⟩ Fbd
        have g2 := hu r d ⟨⟨r3, rb.trans b2⟩, d1, d2⟩ (R _ _ ra rb le_rfl hdc.le)
        have g3 := hf.rises false r b d c rb hdc.le (R _ _ ra rb hdc.le le_rfl) Fbd
        simp only [Factor.gain] at g1 g2
        omega
      · obtain ⟨⟨z1, z2⟩, z3, z4⟩ := h2.axes e1
        have n : z.c₂ < c := by
          by_contra hc
          exact h3 r c ⟨⟨a1.trans ra, r4⟩, c1, c2⟩ (R _ _ ra rb hdc.le le_rfl) ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        obtain ⟨u, hu⟩ := h4.1 z.c₂ (Or.inr rfl)
        have g1 := hu b b1 b2; have g2 := hu r r3 (rb.trans b2)
        have g3 := hf.rises false r b z.c₂ c rb n.le (R _ _ ra rb hdc.le le_rfl) (R _ _ hab le_rfl (by omega) n.le)
        have g4 := hf.rises true r b d z.c₂ rb (by omega) (R _ _ ra rb (by omega) n.le) Fbd
        simp only [Factor.gain] at g1 g2
        omega
    exact ⟨⟨R _ _ le_rfl hab le_rfl hdc.le, R _ _ hab le_rfl hdc.le le_rfl⟩, by omega⟩

/-! ### Layers -/

def Layer.swap (l : Layer) : Layer := ⟨l.FA, l.FC, fun d => l.A !d, fun d => l.C !d⟩

def Layer.turn (l : Layer) : Layer := ⟨fun j p => l.FC p j, fun p x => l.FA x p, fun d j p => l.C d p j, fun d p x => l.A d x p⟩

/-- The relation of the pivot intervals `[s d false, s d true]` at the inserted cut: `.lt`, the new one lies before the old one; `.gt`, after it; `.eq`, they meet. -/
def Rel (s : Bool → Bool → ℤ) : Ordering → Prop
  | .eq => Touch (s false false) (s false true) (s true false) (s true true)
  | .lt => s true true < s false false
  | .gt => s false true < s true false

/-- One layer in the high cell `z`: its two legs have passed the tests (6). -/
structure Fitted (f : Factor) (B : Bool → Box) (m : Ordering) (z : Box) (l : Layer) (s : Bool → Bool → ℤ) : Prop where
  first : l.first.Fair
  last : l.last.Fair
  one : Sides l.first fun d => ⟨(B d).r₁, (B d).r₂, s d false, s d true⟩
  two : Sides l.last fun d => ⟨s d false, s d true, (B d).c₁, (B d).c₂⟩
  rel : Rel s m
  offer : ∀ d x p j, z.Has x j → l.FA x p → l.FC p j → l.A d x p + l.C d p j ≤ f.M d x j

/-- Both boxes are in the cell `z`, and for any two edges some layer in the one class `m` attains on both, with pivots in its intervals. -/
def Layered (f : Factor) (B : Bool → Box) (m : Ordering) : Prop :=
  ∃ z : Box, (∀ x j, z.Has x j → f.F x j) ∧ (∀ d x j, (B d).Has x j → z.Has x j) ∧ ∀ a c b d, Edges f B a c b d →
    ∃ l s p q, Fitted f B m z l s ∧ ((s false false ≤ p ∧ p ≤ s false true) ∧ l.Hits f false a c p) ∧ (s true false ≤ q ∧ q ≤ s true true) ∧ l.Hits f true b d q

theorem rel_swap {s : Bool → Bool → ℤ} {m : Ordering} (h : Rel s m) : Rel (fun d => s !d) m.swap := by
  cases m
  · exact h
  · exact ⟨h.2, h.1⟩
  · exact h

theorem Fitted.swap {f : Factor} {B : Bool → Box} {m : Ordering} {z : Box} {l : Layer} {s : Bool → Bool → ℤ} (h : Fitted f B m z l s) : Fitted f.swap (fun d => B !d) m.swap z l.swap fun d => s !d :=
  ⟨h.first.swap, h.last.swap, h.one.swap, h.two.swap, rel_swap h.rel, fun d => h.offer !d⟩

theorem Fitted.turn {f : Factor} {B : Bool → Box} {m : Ordering} {z : Box} {l : Layer} {s : Bool → Bool → ℤ} (h : Fitted f B m z l s) : Fitted f.turn (fun d => (B d).flip) m z.flip l.turn s :=
  ⟨h.last.turn, h.first.turn, h.two.turn, h.one.turn, h.rel, fun d x p j h1 h2 h3 => by have := h.offer d j p x (Box.flip_has.1 h1) h3 h2; change l.C d p x + l.A d j p ≤ f.M d j x; omega⟩

theorem Layered.swap {f : Factor} {B : Bool → Box} {m : Ordering} (h : Layered f B m) : Layered f.swap (fun d => B !d) m.swap := by
  obtain ⟨z, h1, h2, h3⟩ := h
  refine ⟨z, h1, fun d => h2 !d, fun a c b d hE => ?_⟩
  obtain ⟨l, s, p, q, h4, h5, h6⟩ := h3 b d a c ⟨hE.new, hE.old⟩
  exact ⟨l.swap, fun d => s !d, q, p, h4.swap, h6, h5⟩

theorem Layer.Hits.turn {l : Layer} {f : Factor} {d : Bool} {x j p : ℤ} (h : l.Hits f d x j p) : l.turn.Hits f.turn d j x p := ⟨⟨h.1.2, h.1.1⟩, (add_comm _ _).trans h.2⟩

theorem Layered.turn {f : Factor} {B : Bool → Box} {m : Ordering} (h : Layered f B m) : Layered f.turn (fun d => (B d).flip) m := by
  obtain ⟨z, h1, h2, h3⟩ := h
  refine ⟨z.flip, fun x j h => h1 j x (Box.flip_has.1 h), fun d x j h => Box.flip_has.2 (h2 d j x (Box.flip_has.1 h)), fun a c b d hE => ?_⟩
  obtain ⟨l, s, p, q, h4, h5, h6⟩ := h3 c a d b ⟨⟨Box.flip_has.1 hE.old.1, hE.old.2⟩, Box.flip_has.1 hE.new.1, hE.new.2⟩
  exact ⟨l.turn, s, p, q, h4.turn, ⟨h5.1, h5.2.turn⟩, h6.1, h6.2.turn⟩

/-- **The exchanges through a layer**: in the first leg if the new pivot is before the old one, otherwise in the second leg. -/
theorem half_of_layered {f : Factor} {B : Bool → Box} {m : Ordering} (h : Layered f B m) : Half f B m := by
  obtain ⟨z, full, inz, h⟩ := h
  have key : ∀ a c b d, Edges f B a c b d → z.Has a d ∧ z.Has b c := fun a c b d hE => by
    have h1 := inz _ _ _ hE.old.1; have h2 := inz _ _ _ hE.new.1
    exact ⟨⟨h1.1, h2.2⟩, h2.1, h1.2⟩
  -- the crossing in the first leg
  have cross1 : RowsMeet B → ∀ a c b d, Edges f B a c b d → a ≤ b → ∀ l s p q, Fitted f B m z l s → ((s false false ≤ p ∧ p ≤ s false true) ∧ l.Hits f false a c p) →
      ((s true false ≤ q ∧ q ≤ s true true) ∧ l.Hits f true b d q) → q < p → Crosses f a c b d := by
    intro hr a c b d hE hab l s p q hl ⟨hp, ⟨hp1, hp2⟩, hp3⟩ ⟨hq, ⟨hq1, hq2⟩, hq3⟩ hqp
    obtain ⟨z1, z2⟩ := key a c b d hE
    obtain ⟨⟨g1, g2⟩, g3⟩ := (half_of_sides hl.first hl.one).cross rfl hr a p b q ⟨⟨⟨hE.old.1.1, hp⟩, hp1⟩, ⟨hE.new.1.1, hq⟩, hq1⟩ hab hqp
    have o1 := hl.offer true a q d z1 g1 hq2
    have o2 := hl.offer false b p c z2 g2 hp2
    change l.A false a p + l.A true b q ≤ l.A true a q + l.A false b p at g3
    exact ⟨⟨full _ _ z1, full _ _ z2⟩, by omega⟩
  refine ⟨fun hm hr hc a c b d hE => ?_, fun hm hr a c b d hE hab hdc => ?_, fun hm hr a c b d hE hab => ?_⟩
  · obtain ⟨l, s, p, q, hl, ⟨hp, ⟨hp1, hp2⟩, hp3⟩, hq, ⟨hq1, hq2⟩, hq3⟩ := h a c b d hE
    have rel := hl.rel
    rw [hm] at rel
    have g1 := (half_of_sides hl.first hl.one).straight rfl hr rel a p b q ⟨⟨⟨hE.old.1.1, hp⟩, hp1⟩, ⟨hE.new.1.1, hq⟩, hq1⟩
    have g2 := (half_of_sides hl.last hl.two).straight rfl rel hc p c q d ⟨⟨⟨hp, hE.old.1.2⟩, hp2⟩, ⟨hq, hE.new.1.2⟩, hq2⟩
    have o1 := hl.offer true a p c (inz _ _ _ hE.old.1) hp1 hp2
    have o2 := hl.offer false b q d (inz _ _ _ hE.new.1) hq1 hq2
    change l.A false a p + l.A true b q ≤ l.A true a p + l.A false b q at g1
    change l.C false p c + l.C true q d ≤ l.C true p c + l.C false q d at g2
    omega
  · obtain ⟨l, s, p, q, hl, hp, hq⟩ := h a c b d hE
    rcases lt_or_ge q p with hqp | hqp
    · exact cross1 hr a c b d hE hab l s p q hl hp hq hqp
    · obtain ⟨hp, ⟨hp1, hp2⟩, hp3⟩ := hp
      obtain ⟨hq, ⟨hq1, hq2⟩, hq3⟩ := hq
      have rel := hl.rel
      rw [hm] at rel
      obtain ⟨z1, z2⟩ := key a c b d hE
      have g1 := (half_of_sides hl.first hl.one).straight rfl hr rel a p b q ⟨⟨⟨hE.old.1.1, hp⟩, hp1⟩, ⟨hE.new.1.1, hq⟩, hq1⟩
      obtain ⟨⟨g2, g3⟩, g4⟩ := (half_of_sides hl.last hl.two).cross rfl rel p c q d ⟨⟨⟨hp, hE.old.1.2⟩, hp2⟩, ⟨hq, hE.new.1.2⟩, hq2⟩ hqp hdc
      have o1 := hl.offer true a p d z1 hp1 g2
      have o2 := hl.offer false b q c z2 hq1 g3
      change l.A false a p + l.A true b q ≤ l.A true a p + l.A false b q at g1
      change l.C false p c + l.C true q d ≤ l.C true p d + l.C false q c at g4
      exact ⟨⟨full _ _ z1, full _ _ z2⟩, by omega⟩
  · obtain ⟨l, s, p, q, hl, hp, hq⟩ := h a c b d hE
    have rel := hl.rel
    rw [hm] at rel
    exact cross1 hr a c b d hE hab l s p q hl hp hq (hq.1.2.trans_lt (lt_of_lt_of_le rel hp.1.1))

end RangeLIS.Curve
