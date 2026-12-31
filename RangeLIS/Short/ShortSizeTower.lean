import RangeLIS.Short.ShortSizeNew
import RangeLIS.Short.ShortSizeRoot
import RangeLIS.Short.UnitGroup

/-!
# Short proof, sizes 24: all levels

**Paper:** `sec:limits`: "every number is at most a fixed power of `n`", for the groups of all levels and all units inside them.

| paper | Lean |
|---|---|
| what is said of the numbers of a group of the capacity `h`: its own, those of its units, and those of the groups inside their calculations | `towerNum` |
| the exponent is the same on all levels | **`tower_sized`** |

`KN`, `LN`: the statements about what the kits keep (`LegKit.Sized`, `LowKit.Sized`).  Levels only add the number `H` of levels to the base.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono one_le_pow)

/-- `P` with the finished units, group and questions; only the kits and the cells are free. -/
abbrev Pieces.std (P : Pieces) : Pieces := { P with leaf := Leaf.leaf, bottom := Bottom.bottom, fixLeg := Fixed.fixLeg, fixTrans := Fixed.fixTrans, group := Clock.groupOf, query := Query.theAsker }

/-- The programs of all levels. -/
abbrev towerOf (P : Pieces) : ℕ → GMaker := P.std.all.tower

/-- **The numbers of a group and of everything inside it.** -/
def towerNum (P : Pieces) (KN : ℕ → P.legKit.St → Prop) (LN : ℕ → P.lowKit.St → Prop) : ∀ h : ℕ, ℕ → (towerOf P h).State → Prop
  | 0 => Clock.groupN (A := ⟨Leaf.leaf, idleG, idleS, Bottom.bottom, Fixed.fixLeg, Fixed.fixTrans⟩) ⟨leafNum, fun _ _ => True, fun _ _ => True, bottomNum, Fixed.fixedNum true, Fixed.fixedNum false⟩
  | h + 1 => Clock.groupN (A := ⟨Leaf.leaf, crossOf P.cells (legOf P.legKit (towerOf P h)) (lowOf P.lowKit (towerOf P h) (legOf P.legKit (towerOf P h))), legOf P.legKit (towerOf P h), Bottom.bottom, Fixed.fixLeg, Fixed.fixTrans⟩)
      ⟨leafNum, crossNum (legNum KN (towerNum P KN LN h)) (lowNum LN (towerNum P KN LN h) (legNum KN (towerNum P KN LN h))), legNum KN (towerNum P KN LN h), bottomNum, Fixed.fixedNum true, Fixed.fixedNum false⟩

/-- For all large constants. -/
def Large (Q : ℕ → Prop) : Prop := ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → Q K

theorem Large.and {Q Q' : ℕ → Prop} (h : Large Q) (h' : Large Q') : Large fun K => Q K ∧ Q' K := by
  obtain ⟨a, a1, x⟩ := h
  obtain ⟨b, -, y⟩ := h'
  exact ⟨max a b, a1.trans (le_max_left _ _), fun K hK => ⟨x K ((le_max_left _ _).trans hK), y K ((le_max_right _ _).trans hK)⟩⟩

theorem Large.map {Q Q' : ℕ → Prop} (h : Large Q) (i : ∀ K, Q K → Q' K) : Large Q' := by
  obtain ⟨a, a1, x⟩ := h
  exact ⟨a, a1, fun K hK => i K (x K hK)⟩

/-- A contract that costs a factor. -/
theorem Large.step {Q Q' : ℕ → Prop} (h : Large Q) (c : ℕ) (i : ∀ K K', 1 ≤ K → K * c ≤ K' → Q K → Q' K') : Large Q' := by
  obtain ⟨a, a1, x⟩ := h
  exact ⟨a * c + 1, Nat.succ_pos _, fun K hK => i a K a1 (by omega) (x a le_rfl)⟩

theorem Large.get {Q : ℕ → Prop} (h : Large Q) : ∃ K, 1 ≤ K ∧ Q K := by
  obtain ⟨a, a1, x⟩ := h
  exact ⟨a, a1, x a le_rfl⟩

/-- **The contracts of all programs of one level, with one exponent**, for all large constants. -/
theorem level_claims {P : Pieces} (H : P.Ok) (b : ℕ) : ∃ a, ∀ n T h, 2 ≤ n → h ≤ T → Large fun K =>
    GroupClaims ⟨b, n, T⟩ (L n ^ a) K h (P.all.tower h) ∧ LeafClaims ⟨b, n, T⟩ (L n ^ a) K P.leaf ∧ BottomClaims ⟨b, n, T⟩ (L n ^ a) K P.bottom ∧ FixedLegClaims ⟨b, n, T⟩ (L n ^ a) K P.fixLeg ∧ FixedTransClaims ⟨b, n, T⟩ (L n ^ a) K P.fixTrans ∧
    LegClaims ⟨b, n, T⟩ (L n ^ a) K h (P.all.leg (P.all.tower h)) ∧ LowClaims ⟨b, n, T⟩ (L n ^ a) K h (P.all.low (P.all.tower h) (P.all.leg (P.all.tower h))) ∧
    CrossClaims ⟨b, n, T⟩ (L n ^ a) K h (P.all.cross (P.all.leg (P.all.tower h)) (P.all.low (P.all.tower h) (P.all.leg (P.all.tower h)))) := by
  have O := Pieces.ok H
  obtain ⟨a₁, k₁, leaf⟩ := O.leaf b
  obtain ⟨a₄, k₄, bottom⟩ := O.bottom b
  obtain ⟨a₅, k₅, fixed⟩ := O.fixed b
  obtain ⟨a₃, leg⟩ := O.leg b
  obtain ⟨a₆, low⟩ := O.low b
  obtain ⟨a₂, kc, cross⟩ := O.cross b a₃ a₆
  obtain ⟨a₀, κ, tower⟩ := tower_ok O b
  obtain ⟨kl, leg⟩ := leg a₀
  obtain ⟨kw, low⟩ := low a₀ a₃
  refine ⟨a₀ + a₁ + a₂ + a₃ + a₄ + a₅ + a₆, fun n T h hn hT => ?_⟩
  have up : ∀ {x}, x ≤ a₀ + a₁ + a₂ + a₃ + a₄ + a₅ + a₆ → L n ^ x ≤ L n ^ (a₀ + a₁ + a₂ + a₃ + a₄ + a₅ + a₆) := fun h => pow_mono n h
  have l1 : Large fun K => GroupClaims ⟨b, n, T⟩ (L n ^ a₀) K h (P.all.tower h) := ⟨_, one_le_pow _ _, fun K hK => tower n T h K hn hT hK⟩
  have l2 := l1.step (Q' := fun K => LegClaims ⟨b, n, T⟩ (L n ^ a₃) K h (P.all.leg (P.all.tower h))) (L n ^ kl) fun K K' K1 l g => leg n T h K K' hn K1 l _ g
  have l3 := (l1.and l2).step (Q' := fun K => LowClaims ⟨b, n, T⟩ (L n ^ a₆) K h (P.all.low (P.all.tower h) (P.all.leg (P.all.tower h)))) (L n ^ kw) fun K K' K1 l g => low n T h K K' hn K1 l _ _ g.1 g.2
  have l4 := (l2.and l3).step (Q' := fun K => CrossClaims ⟨b, n, T⟩ (L n ^ a₂) K h (P.all.cross (P.all.leg (P.all.tower h)) (P.all.low (P.all.tower h) (P.all.leg (P.all.tower h))))) (L n ^ kc) fun K K' K1 l g => cross n T h K K' hn K1 l _ _ g.1 g.2
  have l5 : Large fun K => LeafClaims ⟨b, n, T⟩ (L n ^ a₁) K P.leaf := ⟨_, one_le_pow _ _, fun K hK => leaf n T K hn hK⟩
  have l6 : Large fun K => BottomClaims ⟨b, n, T⟩ (L n ^ a₄) K P.bottom := ⟨_, one_le_pow _ _, fun K hK => bottom n T K hn hK⟩
  have l7 : Large fun K => FixedLegClaims ⟨b, n, T⟩ (L n ^ a₅) K P.fixLeg ∧ FixedTransClaims ⟨b, n, T⟩ (L n ^ a₅) K P.fixTrans := ⟨_, one_le_pow _ _, fun K hK => fixed n T K hn hK⟩
  refine (((l1.and l2).and (l3.and l4)).and ((l5.and l6).and l7)).map fun K ⟨⟨⟨g, l⟩, w, x⟩, ⟨lf, bt⟩, f, f'⟩ => ?_
  exact ⟨g.wider (up (by omega)), lf.wider (up (by omega)), bt.wider (up (by omega)), f.wider (up (by omega)), f'.wider (up (by omega)), l.wider (up (by omega)), w.wider (up (by omega)), x.wider (up (by omega))⟩

/-- **The numbers on all levels**: one exponent `e`. -/
theorem tower_sized {P : Pieces} (H : P.std.Ok) {KN : ℕ → P.legKit.St → Prop} {LN : ℕ → P.lowKit.St → Prop} (hk : P.legKit.Sized KN) (hl : P.lowKit.Sized LN) (b : ℕ) :
    ∃ e, ∀ n T h, 2 ≤ n → h ≤ T → GSize (towerOf P h) ⟨b, n, T⟩ (InCap h) e (towerNum P KN LN h) := by
  obtain ⟨a, claims⟩ := level_claims H b
  obtain ⟨c, -, hc⟩ := given_poly b
  obtain ⟨e₁, leaf⟩ := leaf_num b
  obtain ⟨e₂, leafN⟩ := leaf_new b
  obtain ⟨e₃, bottom⟩ := bottom_num b
  obtain ⟨e₄, leg⟩ := leg_num hk b
  obtain ⟨e₅, low⟩ := low_num hl b
  obtain ⟨e₆, crossN, cross⟩ := cross_num H.cells b
  obtain ⟨e₇, fixed⟩ := Fixed.fixed_num b
  obtain ⟨m, hm⟩ : ∃ m, m = c + e₂ + e₆ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 2 * m + 3 + e₁ + e₃ + e₄ + e₅ + e₇ := ⟨_, rfl⟩
  have pos : ∀ n, 1 ≤ L n ^ a := fun n => one_le_pow _ _
  refine ⟨e, fun n T h => ?_⟩
  have fl : ∀ n T, SNum Fixed.fixLeg ⟨b, n, T⟩ (fun _ r => Once r) e (Fixed.fixedNum true) := fun n T W r ok dr o => fixed n T e true (by omega) W r ok dr ⟨o, fun q => absurd q (by decide)⟩
  have ft : ∀ n T, SNum Fixed.fixTrans ⟨b, n, T⟩ (fun _ r => Once r ∧ r.G.src = []) e (Fixed.fixedNum false) := fun n T W r ok dr o => fixed n T e false (by omega) W r ok dr ⟨o.1, fun _ => o.2⟩
  have lf : ∀ n T, GNum Leaf.leaf ⟨b, n, T⟩ (fun _ _ => True) e leafNum := fun n T => (leaf n T).up (by omega) fun _ _ _ h => h
  have bt : ∀ n T, SNum Bottom.bottom ⟨b, n, T⟩ (fun _ _ => True) e bottomNum := fun n T => (bottom n T).up (by omega) fun _ _ _ h => h
  have ln : ∀ n T, GNew Leaf.leaf ⟨b, n, T⟩ (fun _ _ => True) m := fun n T => (leafN n T).up (by omega) fun _ _ _ h => h
  induction h with
  | zero =>
    intro hn hT
    obtain ⟨K, K1, -, c1, c2, c3, c4, -⟩ := (claims n T 0 hn hT).get
    have G : (⟨Leaf.leaf, idleG, idleS, Bottom.bottom, Fixed.fixLeg, Fixed.fixTrans⟩ : Clock.Makers).Good ⟨b, n, T⟩ (L n ^ a) K 0 := ⟨c1, fun h' q => by omega, c2, c3, c4⟩
    exact ⟨Clock.group_num hc rfl G ⟨pos n, K1⟩ ⟨lf n T, fun h' q => by omega, bt n T, fl n T, ft n T⟩ (by omega),
      (Clock.group_new hc rfl G ⟨pos n, K1⟩ ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ (e := m) (by omega) (ln n T) fun h' q => by omega).up (by omega) fun _ _ _ h => h⟩
  | succ h ih =>
    intro hn hT
    have I := ih hn (by omega)
    obtain ⟨K, K1, g, c1, c2, c3, c4, cl, cw, cx⟩ := (claims n T h hn (by omega)).get
    have nl := leg n T h a K e _ _ hn K1 (by omega) g I
    have nw := low n T h a K e _ _ _ _ hn K1 (by omega) g cl I nl
    have nx := cross n T h a K e _ _ _ _ hn K1 (by omega) cl cw nl nw
    have G : (⟨Leaf.leaf, crossOf P.cells (legOf P.legKit (towerOf P h)) (lowOf P.lowKit (towerOf P h) (legOf P.legKit (towerOf P h))), legOf P.legKit (towerOf P h), Bottom.bottom, Fixed.fixLeg, Fixed.fixTrans⟩ : Clock.Makers).Good ⟨b, n, T⟩ (L n ^ a) K (h + 1) :=
      ⟨c1, fun h' q => by obtain rfl : h' = h := by omega
                          exact ⟨cx, cl⟩, c2, c3, c4⟩
    refine ⟨Clock.group_num hc rfl G ⟨pos n, K1⟩ ⟨lf n T, fun h' q => ?_, bt n T, fl n T, ft n T⟩ (by omega),
      (Clock.group_new hc rfl G ⟨pos n, K1⟩ ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ (e := m) (by omega) (ln n T) fun h' q => ?_).up (by omega) fun _ _ _ h => h⟩
    · obtain rfl : h' = h := by omega
      exact ⟨nx, nl⟩
    · obtain rfl : h' = h := by omega
      exact (crossN n T h' _ _ hn).up (by omega) fun _ _ _ h => h

end RangeLIS.Short
