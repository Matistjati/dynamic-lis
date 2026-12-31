import RangeLIS.Curve.RIndexStatements
import RangeLIS.Curve.RCount

/-!
# R1, a sum of comparisons: the places of the list and the tree on them

**Paper:** `lem:signed`, `lem:history`.

* `places_spec`: the places `0 … M` of an ordered list of boxes; `B z` is the box at place `z`, `M ≤` the growth of the corners;
* `hull B x y`: "a node's hull, which is the rectangle from the first lower to the last upper corner";
* `fails_le`: "The hulls at each depth are ordered", so at most `2 k` of one depth fail.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)

/-- The sum of the corners. -/
def Box.size (b : Box) : ℤ := b.r₁ + b.r₂ + b.c₁ + b.c₂

/-- What the places are. -/
structure Places (b₀ : Box) (L : List Box) (I : List (ℤ × Box)) (i M : ℤ) (B : ℤ → Box) : Prop where
  first : B i = b₀
  range : i ≤ M
  same : I.map Prod.snd = L
  mem : ∀ x ∈ I, (i ≤ x.1 ∧ x.1 ≤ M) ∧ x.2 = B x.1
  onto : ∀ z, i < z → z ≤ M → ∃ x ∈ I, x.1 = z
  last : (rLastT i I).val = M
  ord : ∀ x y, i ≤ x → x < y → y ≤ M → (B x).r₂ ≤ (B y).r₁ ∧ (B x).c₂ ≤ (B y).c₁
  box : ∀ z, i ≤ z → z ≤ M → B z ∈ b₀ :: L
  grow : ∀ z, i ≤ z → z ≤ M → b₀.size + (z - i) ≤ (B z).size

theorem places_spec : ∀ (L : List Box) (b₀ : Box) (i : ℤ), Ordered (b₀ :: L) → (∀ b ∈ b₀ :: L, b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂) → ∃ M B, Places b₀ L (placesT b₀ i L).val i M B
  | [], b₀, i, _, _ => ⟨i, fun _ => b₀, rfl, le_rfl, rfl, fun x hx => absurd hx List.not_mem_nil, fun z h h' => absurd h (by omega), rfl, fun x y _ _ _ => by omega,
      fun _ _ _ => List.mem_cons_self, fun z _ _ => by omega⟩
  | b :: L, b₀, i, hL, hin => by
    unfold Ordered at hL
    obtain ⟨o1, o2⟩ := List.pairwise_cons.1 hL
    have hin' : ∀ x ∈ b :: L, x.r₁ ≤ x.r₂ ∧ x.c₁ ≤ x.c₂ := fun x hx => hin x (List.mem_cons_of_mem _ hx)
    by_cases e : b.r₁ = b₀.r₁ ∧ b.r₂ = b₀.r₂ ∧ b.c₁ = b₀.c₁ ∧ b.c₂ = b₀.c₂
    · have eb : b = b₀ := by obtain ⟨e1, e2, e3, e4⟩ := e; cases b; cases b₀; simp_all
      obtain ⟨M, B, h⟩ := places_spec L b i o2 hin'
      have ev : (placesT b₀ i (b :: L)).val = (i, b) :: (placesT b i L).val := by simp only [placesT, val_bind, val_pure, if_pos e]
      rw [ev]
      refine ⟨M, B, ⟨h.first.trans eb, h.range, by rw [List.map_cons, h.same], fun x hx => ?_, fun z z1 z2 => ?_, ?_, h.ord, fun z z1 z2 => List.mem_cons_of_mem _ (h.box z z1 z2), fun z z1 z2 => eb ▸ h.grow z z1 z2⟩⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨⟨le_rfl, h.range⟩, h.first.symm⟩
        · exact h.mem x hx
      · obtain ⟨x, x1, x2⟩ := h.onto z z1 z2
        exact ⟨x, List.mem_cons_of_mem _ x1, x2⟩
      · simp only [rLastT, val_bind]; exact h.last
    · obtain ⟨M, B, h⟩ := places_spec L b (i + 1) o2 hin'
      have ev : (placesT b₀ i (b :: L)).val = (i + 1, b) :: (placesT b (i + 1) L).val := by simp only [placesT, val_bind, val_pure, if_neg e]
      have hr := h.range
      have up : ∀ z, i + 1 ≤ z → (if z = i then b₀ else B z) = B z := fun z hz => if_neg (by omega)
      rw [ev]
      refine ⟨M, fun z => if z = i then b₀ else B z, ⟨if_pos rfl, by omega, by rw [List.map_cons, h.same], fun x hx => ?_, fun z z1 z2 => ?_, ?_, fun x y x1 x2 x3 => ?_, fun z z1 z2 => ?_, fun z z1 z2 => ?_⟩⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by rw [up _ le_rfl, h.first]⟩
        · obtain ⟨⟨a1, a2⟩, a3⟩ := h.mem x hx
          exact ⟨⟨by omega, a2⟩, by rw [up _ a1, ← a3]⟩
      · rcases (by omega : z = i + 1 ∨ i + 1 < z) with rfl | hz
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨x, x1, x2⟩ := h.onto z hz z2
          exact ⟨x, List.mem_cons_of_mem _ x1, x2⟩
      · simp only [rLastT, val_bind]; exact h.last
      · rw [up y (by omega)]
        by_cases c : x = i
        · rw [if_pos c]; exact o1 _ (h.box y (by omega) x3)
        · rw [if_neg c]; exact h.ord x y (by omega) x2 x3
      · by_cases c : z = i
        · rw [if_pos c]; exact List.mem_cons_self
        · rw [if_neg c]; exact List.mem_cons_of_mem _ (h.box z (by omega) z2)
      · by_cases c : z = i
        · rw [if_pos c, c]; omega
        · rw [if_neg c]
          have := h.grow z (by omega) z2
          have o := o1 b List.mem_cons_self
          have i1 := hin b₀ List.mem_cons_self
          have i2 := hin' b List.mem_cons_self
          unfold Box.size at this ⊢
          omega

theorem placesT_cost : ∀ (L : List Box) (b₀ : Box) (i : ℤ), (placesT b₀ i L).cost = L.length + 1 ∧ (placesT b₀ i L).val.length = L.length
  | [], _, _ => ⟨rfl, rfl⟩
  | b :: L, b₀, i => by
    have h := placesT_cost L b
    simp only [placesT, cost_bind, cost_tick, cost_pure, val_bind, val_pure, List.length_cons, (h _).1, (h _).2, and_true]; omega

theorem lastT_cost : ∀ (I : List (ℤ × Box)) (i : ℤ), (rLastT i I).cost = I.length + 1
  | [], _ => rfl
  | x :: I, i => by simp only [rLastT, cost_bind, cost_tick, lastT_cost I, List.length_cons]; omega

/-! ### The tree on the places -/

def hull (B : ℤ → Box) (x y : ℤ) : Box := ⟨(B x).r₁, (B y).r₂, (B x).c₁, (B y).c₂⟩

/-- The nodes at depth `i` below the node `x … y`. -/
def nodes : ℕ → ℤ → ℤ → List (ℤ × ℤ)
  | 0, x, y => [(x, y)]
  | i + 1, x, y => if x = y then [] else nodes i x ((x + y) / 2) ++ nodes i ((x + y) / 2 + 1) y

theorem nodes_in : ∀ (i : ℕ) (x y : ℤ), x ≤ y → (∀ u ∈ nodes i x y, x ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 ≤ y) ∧ (nodes i x y).Pairwise fun u w => u.2 < w.1
  | 0, x, y, h => ⟨fun u hu => by obtain rfl := List.mem_singleton.1 hu; exact ⟨le_rfl, h, le_rfl⟩, List.pairwise_singleton _ _⟩
  | i + 1, x, y, h => by
    unfold nodes
    by_cases e : x = y
    · rw [if_pos e]; exact ⟨fun u hu => absurd hu List.not_mem_nil, List.Pairwise.nil⟩
    · rw [if_neg e]
      obtain ⟨a1, a2⟩ := nodes_in i x ((x + y) / 2) (by omega)
      obtain ⟨b1, b2⟩ := nodes_in i ((x + y) / 2 + 1) y (by omega)
      refine ⟨fun u hu => ?_, List.pairwise_append.2 ⟨a2, b2, fun u hu w hw => ?_⟩⟩
      · rcases List.mem_append.1 hu with hu | hu
        · have := a1 u hu; omega
        · have := b1 u hu; omega
      · have := a1 u hu; have := b1 w hw; omega

/-- The boxes at the places `0 … M` are ordered and lie in the rectangle. -/
structure Laid (S : Shape) (M : ℤ) (B : ℤ → Box) : Prop where
  ord : ∀ x y, 0 ≤ x → x < y → y ≤ M → (B x).r₂ ≤ (B y).r₁ ∧ (B x).c₂ ≤ (B y).c₁
  box : ∀ z, 0 ≤ z → z ≤ M → (B z).In S

variable {r₀ r₁ c₀ c₁ M : ℤ} {B : ℤ → Box}

theorem hull_in (h : Laid (full r₀ r₁ c₀ c₁) M B) {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ M) : (hull B x y).In (full r₀ r₁ c₀ c₁) ∧
    ∀ z, x ≤ z → z ≤ y → ∀ p j, (B z).Has p j → (hull B x y).Has p j := by
  have hbx := h.box x hx (by omega)
  have hby := h.box y (by omega) hy
  have le : ∀ u w, 0 ≤ u → u ≤ w → w ≤ M → (B u).r₁ ≤ (B w).r₁ ∧ (B u).c₁ ≤ (B w).c₁ ∧ (B u).r₂ ≤ (B w).r₂ ∧ (B u).c₂ ≤ (B w).c₂ := by
    intro u w u1 u2 u3
    rcases u2.eq_or_lt with rfl | l
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    · have := h.ord u w u1 l u3
      have := (h.box u u1 (by omega)).1
      have := (h.box w (by omega) u3).1
      omega
  have hxy' := le x y hx hxy hy
  have c1 := hbx.2 (B x).r₁ (B x).c₁ ⟨⟨le_rfl, hbx.1.1⟩, le_rfl, hbx.1.2⟩
  have c2 := hby.2 (B y).r₂ (B y).c₂ ⟨⟨hby.1.1, le_rfl⟩, hby.1.2, le_rfl⟩
  simp only [full, Shape.Feas, Shape.Row] at c1 c2
  refine ⟨⟨⟨by have := hbx.1; simp only [hull]; omega, by have := hbx.1; simp only [hull]; omega⟩, fun p j f => ?_⟩, fun z z1 z2 p j f => ?_⟩
  · simp only [hull, Box.Has] at f
    simp only [full, Shape.Feas, Shape.Row]; omega
  · have := le x z hx z1 (by omega)
    have := le z y (by omega) z2 hy
    simp only [hull, Box.Has] at f ⊢; omega

open Classical in
/-- How many nodes below `x … y` fail the test. -/
noncomputable def fails (D : Mat) (B : ℤ → Box) : ℕ → ℤ → ℤ → ℕ
  | 0, _, _ => 0
  | d + 1, x, y => if Flat D (hull B x y) then 0 else if x = y then 1 else 1 + fails D B d x ((x + y) / 2) + fails D B d ((x + y) / 2 + 1) y

open Classical in
theorem fails_sum (D : Mat) (B : ℤ → Box) : ∀ (d : ℕ) (x y : ℤ), fails D B d x y ≤ ∑ i ∈ Finset.range d, (nodes i x y).countP fun u => decide (¬ Flat D (hull B u.1 u.2))
  | 0, _, _ => by simp [fails]
  | d + 1, x, y => by
    rw [Finset.sum_range_succ', fails]
    by_cases f : Flat D (hull B x y)
    · rw [if_pos f]; exact Nat.zero_le _
    · have e0 : (nodes 0 x y).countP (fun u => decide (¬ Flat D (hull B u.1 u.2))) = 1 := by simp [nodes, f]
      rw [if_neg f, e0]
      by_cases e : x = y
      · rw [if_pos e]; omega
      · rw [if_neg e]
        have h1 := fails_sum D B d x ((x + y) / 2)
        have h2 := fails_sum D B d ((x + y) / 2 + 1) y
        have e1 : ∀ i, (nodes (i + 1) x y).countP (fun u => decide (¬ Flat D (hull B u.1 u.2))) = (nodes i x ((x + y) / 2)).countP (fun u => decide (¬ Flat D (hull B u.1 u.2))) +
            (nodes i ((x + y) / 2 + 1) y).countP (fun u => decide (¬ Flat D (hull B u.1 u.2))) := fun i => by rw [nodes, if_neg e, List.countP_append]
        simp only [e1, Finset.sum_add_distrib]
        omega

/-- **"The hulls at each depth are ordered"**: at most `2 k` failures at each depth. -/
theorem fails_le {D : Mat} {k : ℕ} (hD : Masks (full r₀ r₁ c₀ c₁) k D) (h : Laid (full r₀ r₁ c₀ c₁) M B) (d : ℕ) {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ M) :
    fails D B d x y ≤ d * (2 * k) := by
  classical
  refine (fails_sum D B d x y).trans ((Finset.sum_le_card_nsmul _ _ (2 * k) fun i _ => ?_).trans (by simp))
  obtain ⟨n1, n2⟩ := nodes_in i x y hxy
  have o : Ordered ((nodes i x y).map fun u => hull B u.1 u.2) := by
    unfold Ordered
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {u w} hu hw l => ?_) n2
    exact h.ord u.2 w.1 (by have := n1 u hu; omega) l (by have := n1 w hw; omega)
  have := hD.nonflat o fun b hb => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hb
    have := n1 u hu
    exact (hull_in h (by omega) (by omega) (by omega)).1
  rw [List.countP_map] at this
  convert this using 2
  exact funext fun u => decide_eq_decide.2 Iff.rfl

end RangeLIS.Curve
