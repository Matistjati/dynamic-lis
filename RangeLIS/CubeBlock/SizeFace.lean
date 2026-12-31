module

public import RangeLIS.CubeBlock.SizeLegs

/-!
# The numbers of a leg index and of a short index

The two statements that a user of these indices needs. Let the ends of the strip, its width, `n + 1` and the coordinates of the points and marks at the build be between `-P` and `P`, and let there be at most `m` points and
at most `m` marks. Then **for any such points, and for any later events at any places**:

* `leg_new`, `leg_change`: after `k` events all numbers in a leg index are at most `cap P m = 280 (m + 1) P ^ 2`, except for the sums in its stores of weighted cells, which are at most `grown P m k = 4 m + k (4 cap P m + 4 m + 4)`.
* `short_new`, `short_change`: the same for a short index.

`Leg P m k s` and `Short P m k s` are the invariants; `Leg.nums`, `Short.nums` give the full list of numbers (`Nums.face`, `Nums.whole` in `SizeNums.lean`). Only the sums grow, and only linearly in the number of events.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K9

open WaveLIS DirectLIS CubeOuter RangeLIS RangeLIS.Steps

/-- The bound for all numbers but the sums. -/
def cap (P : ℤ) (m : ℕ) : ℤ := 280 * (m + 1) * P ^ 2

/-- The bound for the sums after `k` events. -/
def grown (P : ℤ) (m k : ℕ) : ℤ := 4 * m + k * K8.step (cap P m) m

/-- **A leg index after at most `k` events.** -/
structure Leg (P : ℤ) (m k : ℕ) (s : Face Nums.LegS) : Prop where
  piv : Nums.cut (cap P m) s.piv
  up : K8.Held (cap P m) (grown P m k) m s.up
  dn : K8.Held (cap P m) (grown P m k) m s.dn

/-- **A short index after at most `k` events.** -/
structure Short (P : ℤ) (m k : ℕ) (s : Whole (K6.Strip CellSum)) : Prop where
  a : ∀ x, s.a = some x → |x| ≤ cap P m
  strip : K6.Held (cap P m) (grown P m k) s.strip

variable {P : ℤ} {m k : ℕ}

theorem Leg.nums : ∀ {s : Face Nums.LegS}, Leg P m k s → Nums.face (cap P m) (grown P m k) s
  | ⟨_, _, _⟩, h => ⟨h.piv, h.up.nums, h.dn.nums⟩

theorem Short.nums : ∀ {s : Whole (K6.Strip CellSum)}, Short P m k s → Nums.whole (cap P m) (grown P m k) s
  | ⟨_, _⟩, h => ⟨h.a, h.strip.1⟩

theorem cap_pos : 0 ≤ cap P m := by unfold cap; positivity

theorem step_pos : 0 ≤ K8.step (cap P m) m := by have := cap_pos (P := P) (m := m); unfold K8.step; positivity

theorem grown_pos : 0 ≤ grown P m k := by have := step_pos (P := P) (m := m); unfold grown; positivity

theorem grown_succ : grown P m (k + 1) = grown P m k + K8.step (cap P m) m := by unfold grown; push_cast; ring

theorem grown_mono {k' : ℕ} (h : k ≤ k') : grown P m k ≤ grown P m k' := by
  have := mul_le_mul_of_nonneg_right (show (k : ℤ) ≤ k' by exact_mod_cast h) (step_pos (P := P) (m := m))
  unfold grown; omega

theorem Leg.mono {k' : ℕ} (hk : k ≤ k') {s : Face Nums.LegS} (h : Leg P m k s) : Leg P m k' s := ⟨h.piv, h.up.mono (grown_mono hk), h.dn.mono (grown_mono hk)⟩

theorem Short.mono {k' : ℕ} (hk : k ≤ k') {s : Whole (K6.Strip CellSum)} (h : Short P m k s) : Short P m k' s := ⟨h.a, h.strip.mono le_rfl (grown_mono hk)⟩

/-! ### Events -/

/-- **An event at any place.** -/
theorem leg_change {T n : ℕ} {l r : ℤ} {s : Face Nums.LegS} (h : Leg P m k s) (z : Point) (add : Bool) :
    ((legsAt T n l r).event s z add).val.1 = s ∧ Leg P m (k + 1) ((legsAt T n l r).event s z add).val.2.1 := by
  change (legEventS sideOps (frame n l r) s z).val.1 = s ∧ Leg P m (k + 1) (legEventS sideOps (frame n l r) s z).val.2.1
  have up : grown P m k ≤ grown P m (k + 1) := grown_mono (Nat.le_succ k)
  simp only [legEventS, val_bind, val_ite]
  split_ifs
  · exact ⟨rfl, h.piv, grown_succ ▸ K8.toggle_held grown_pos cap_pos h.up _, h.dn.mono up⟩
  · exact ⟨rfl, h.piv, h.up.mono up, grown_succ ▸ K8.toggle_held grown_pos cap_pos h.dn _⟩

/-- **An event at any place.** -/
theorem short_change {n : ℕ} {l r : ℤ} {s : Whole (K6.Strip CellSum)} (h : Short P m k s) (z : Point) (add : Bool) :
    ((shortsAt n l r).event s z add).val.1 = s ∧ Short P m (k + 1) ((shortsAt n l r).event s z add).val.2.1 := by
  change (shortEventS (stripOps domOps) (frame n l r) s z add).val.1 = s ∧ Short P m (k + 1) (shortEventS (stripOps domOps) (frame n l r) s z add).val.2.1
  simp only [shortEventS, val_bind, val_pure]
  refine ⟨trivial, h.a, grown_succ ▸ (K6.toggle_held grown_pos h.strip _).mono le_rfl ?_⟩
  have : (0 : ℤ) ≤ m := Nat.cast_nonneg m
  unfold K8.step; omega

/-! ### The coordinates of a frame -/

/-- What the coded coordinates are bounded by. -/
def edge (P : ℤ) : ℤ := 42 * P ^ 2

/-- What the build gets: the strip. -/
structure Room (P : ℤ) (n : ℕ) (l r : ℤ) : Prop where
  num : (n : ℤ) + 1 ≤ P
  left : |l| ≤ P
  wide : |r - l| ≤ P

section
variable {n : ℕ} {l r : ℤ} (h : Room P n l r)
include h

theorem Room.box : |(frame n l r).X| ≤ 2 * P ∧ |(frame n l r).Y| ≤ 8 * P ^ 2 + 8 * P + 2 := by
  have p1 := h.num; have w := abs_le.1 h.wide
  constructor
  · simp only [frame, Frame.X, abs_mul]; rw [abs_two]; have := h.wide; omega
  · simp only [frame, Frame.Y]
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg (show (0 : ℤ) ≤ n + 1 by omega) (show (0 : ℤ) ≤ P + (r - l) by omega), mul_nonneg (show (0 : ℤ) ≤ n + 1 by omega) (show (0 : ℤ) ≤ P - (r - l) by omega), mul_nonneg (show (0 : ℤ) ≤ P by omega) (show (0 : ℤ) ≤ P - (n + 1) by omega)]

/-- A code: twice a place in the strip, and a slot for a value. -/
theorem Room.slot {v s : ℤ} (hv : |v| ≤ P) (hs : |s| ≤ 4 * P) : |CubeBlock.slot (frame n l r).M (frame n l r).U v s| ≤ 8 * P ^ 2 + 12 * P + 2 := by
  have p1 := h.num; have w := abs_le.1 h.wide; have v' := abs_le.1 hv; have s' := abs_le.1 hs
  simp only [frame, CubeBlock.slot]
  have a : |(v + ((n : ℤ) + 1)) * (2 * (r - l) + 1)| ≤ (2 * P) * (2 * P + 1) := by
    rw [abs_mul]
    exact mul_le_mul (by rw [abs_le]; omega) (by rw [abs_le]; omega) (abs_nonneg _) (by omega)
  have a' := abs_le.1 a
  rw [abs_le]
  constructor <;> nlinarith

theorem Room.point {z : Point} (hz : Nums.pt P z) : |((frame n l r).point z).1| ≤ 4 * P ∧ |((frame n l r).point z).2| ≤ 8 * P ^ 2 + 12 * P + 2 := by
  have p1 := h.num; have w := abs_le.1 h.wide; have z' := abs_le.1 hz.1; have l' := abs_le.1 h.left
  exact ⟨by simp only [frame, Frame.point, codePoint]; rw [abs_le]; omega, h.slot hz.2 (by change |r - l - (z.1 - l)| ≤ _; rw [abs_le]; omega)⟩

theorem Room.pivot {z : Point} (hz : Nums.pt P z) : |((frame n l r).pivot z).1| ≤ 4 * P ∧ |((frame n l r).pivot z).2| ≤ 8 * P ^ 2 + 12 * P + 2 := by
  have p1 := h.num; have w := abs_le.1 h.wide; have z' := abs_le.1 hz.1; have l' := abs_le.1 h.left
  exact ⟨by simp only [frame, Frame.pivot, codePivot]; rw [abs_le]; omega, h.slot hz.2 (by change |2 * (r - l) - (z.1 - l)| ≤ _; rw [abs_le]; omega)⟩

/-- All points that the two halves get. -/
theorem Room.codes {z : Point} (hz : Nums.pt P z) : Nums.pt (edge P) ((frame n l r).point z) ∧ Nums.pt (edge P) ((frame n l r).pivot z) ∧
    Nums.pt (edge P) ((frame n l r).turn ((frame n l r).point z)) ∧ Nums.pt (edge P) ((frame n l r).back ((frame n l r).pivot z)) := by
  have p1 : (1 : ℤ) ≤ P := by have := h.num; omega
  have sq : P ≤ P ^ 2 := by nlinarith
  obtain ⟨b1, b2⟩ := h.box
  obtain ⟨c1, c2⟩ := h.point hz
  obtain ⟨d1, d2⟩ := h.pivot hz
  simp only [Nums.pt, Frame.turn, Frame.back, edge]
  simp only [abs_le] at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

end

theorem split_part (F : Frame) (a : Array Point) (Q : Point → Prop) : ∀ (Z acc : List Point), (∀ z ∈ Z, Q (F.point z) ∧ Q (F.turn (F.point z))) → (∀ p ∈ acc, Q p) → ∀ p ∈ (splitS F a Z acc).val.1 ++ (splitS F a Z acc).val.2, Q p
  | [], acc, _, h, p, hp => by simp only [splitS, val_bind, val_pure, List.nil_append] at hp; exact h p hp
  | z :: Z, acc, hz, h, p, hp => by
    have h0 := hz z List.mem_cons_self
    have hs := fun z' h' => hz z' (List.mem_cons_of_mem z h')
    simp only [splitS, val_bind, val_ite] at hp
    split_ifs at hp
    · simp only [val_pure, List.cons_append] at hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h0.1
      · exact split_part F a Q Z acc hs h p hp
    · exact split_part F a Q Z _ hs (fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ h0.2) (h p)) p hp

theorem back_part (F : Frame) (Q : Point → Prop) : ∀ (ps acc : List Point), (∀ z ∈ ps, Q (F.back (F.pivot z))) → (∀ p ∈ acc, Q p) → ∀ p ∈ (backS F ps acc).val, Q p
  | [], acc, _, h, p, hp => h p hp
  | z :: ps, acc, hz, h, p, hp => by
    simp only [backS, val_bind] at hp
    exact back_part F Q ps _ (fun z' h' => hz z' (List.mem_cons_of_mem z h')) (fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ hz z List.mem_cons_self) (h p)) p hp

/-! ### Build -/

theorem size_edge {n : ℕ} (h : (n : ℤ) + 1 ≤ P) : (size n : ℤ) + 2 ≤ 34 * P ^ 2 := by unfold size; push_cast; nlinarith [sq_nonneg (n : ℤ), Nat.cast_nonneg (α := ℤ) n]

/-- The bound is large enough for `Legs*.lean`. -/
theorem cap_room {n : ℕ} (h : (n : ℤ) + 1 ≤ P) : 4 * edge P + 2 * m + 8 ≤ cap P m ∧ ((3 * m * (size n + 2) : ℕ) : ℤ) ≤ cap P m := by
  have q : (1 : ℤ) ≤ P ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℤ) n]
  have s := size_edge h
  have m0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
  have a := mul_le_mul_of_nonneg_left q m0
  have b := mul_le_mul_of_nonneg_left s (show (0 : ℤ) ≤ 3 * m by omega)
  constructor
  · unfold cap edge; nlinarith
  · unfold cap; push_cast; nlinarith

theorem cap_ge (h : 1 ≤ P) : edge P ≤ cap P m ∧ P ≤ cap P m := by
  have q : P ≤ P ^ 2 := by nlinarith
  have m0 := mul_nonneg (Nat.cast_nonneg (α := ℤ) m) (sq_nonneg P)
  constructor <;> unfold cap <;> (try unfold edge) <;> nlinarith

theorem side_new {B C : ℤ} {n : ℕ} (T : ℕ) {X Y : ℤ} (cut : ℤ → Steps ℤ) {src Z : List Point} (hn : (n : ℤ) ≤ C) (hX : |X| ≤ C) (hY : |Y| ≤ C) (hp : ∀ p ∈ src ++ Z, Nums.pt C p) (hs : src.length ≤ m) (hZ : Z.length ≤ m)
    (h1 : 4 * C + 2 * m + 8 ≤ B) (h2 : ((3 * m * (n + 2) : ℕ) : ℤ) ≤ B) : K8.Held B (4 * m) m (sideOps.build n T X Y cut src Z).val := K8.build_held T cut hn hX hY hp hs hZ h1 h2

/-- **A new leg index.** -/
theorem leg_new (T : ℕ) {n : ℕ} {l r : ℤ} (h : Room P n l r) (W : Win) {Z ps : List Point} (hZ : ∀ z ∈ Z, Nums.pt P z) (hp : ∀ p ∈ ps, Nums.pt P p) (lZ : Z.length ≤ m) (lp : ps.length ≤ m) :
    Leg P m 0 ((legsAt T n l r).build W Z ps).val := by
  have p1 : (1 : ℤ) ≤ P := by have := h.num; omega
  have sq : P ≤ P ^ 2 := by nlinarith
  obtain ⟨g1, g2⟩ := cap_ge (m := m) p1
  obtain ⟨c1, c2⟩ := cap_room (m := m) h.num
  obtain ⟨b1, b2⟩ := h.box
  have s := split_length (frame n l r) ps.toArray Z []
  have b := back_length (frame n l r) ps []
  have q := split_part (frame n l r) ps.toArray (Nums.pt (edge P)) Z [] (fun z hz => ⟨(h.codes (hZ z hz)).1, (h.codes (hZ z hz)).2.2.1⟩) (by simp)
  have t := back_part (frame n l r) (Nums.pt (edge P)) ps [] (fun z hz => (h.codes (hp z hz)).2.2.2) (by simp)
  have n1 : (size n : ℤ) ≤ edge P := by have := size_edge h.num; unfold edge; omega
  have x1 : |(frame n l r).X| ≤ edge P := b1.trans (by unfold edge; omega)
  have y1 : |(frame n l r).Y| ≤ edge P := b2.trans (by unfold edge; omega)
  have z0 : grown P m 0 = 4 * m := by unfold grown; push_cast; ring
  have key : ∀ (cut : ℤ → Steps ℤ) (src Z : List Point), (∀ p ∈ src ++ Z, Nums.pt (edge P) p) → src.length ≤ m → Z.length ≤ m →
      K8.Held (cap P m) (4 * m) m (sideOps.build (size n) T (frame n l r).X (frame n l r).Y cut src Z).val := fun cut src Z a b c => side_new T cut n1 x1 y1 a b c c1 c2
  simp only [List.length_nil, add_zero] at s b
  change Leg P m 0 (legBuildS sideOps T n (frame n l r) Z ps).val
  simp only [legBuildS, val_bind, val_pure, val_mapL, val_toArrayL]
  refine ⟨⟨by rw [List.size_toArray]; have : (ps.length : ℤ) ≤ m := (by exact_mod_cast lp); have : 0 ≤ edge P := (by unfold edge; positivity); omega, fun p h => Nums.pt_mono g2 (hp p (by simpa using h))⟩, ?_, ?_⟩ <;> rw [z0]
  · dsimp only
    refine key _ _ _ (fun p hq => ?_) (by rw [List.length_map]; exact lp) (by omega)
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
      exact (h.codes (hp z hz)).2.1
    · exact q p (List.mem_append_left _ hq)
  · dsimp only
    refine key _ _ _ (fun p hq => ?_) (by omega) (by omega)
    rcases List.mem_append.1 hq with hq | hq
    · exact t p hq
    · exact q p (List.mem_append_right _ hq)

/-- **A new short index.** -/
theorem short_new {n : ℕ} {l r : ℤ} (h : Room P n l r) {W : Win} (hW : ∀ x, W.a = some x → |x| ≤ P) {Z : List Point} (lZ : Z.length ≤ m) : Short P m 0 ((shortsAt n l r).build W Z).val := by
  have p1 : (1 : ℤ) ≤ P := by have := h.num; omega
  have sq : P ≤ P ^ 2 := by nlinarith
  obtain ⟨g1, g2⟩ := cap_ge (m := m) p1
  obtain ⟨c1, c2⟩ := cap_room (m := m) h.num
  obtain ⟨b1, b2⟩ := h.box
  have n1 : (size n : ℤ) ≤ edge P := by have := size_edge h.num; unfold edge; omega
  have e0 : 0 ≤ edge P := by unfold edge; positivity
  have x1 : |(frame n l r).X| ≤ edge P := b1.trans (by unfold edge; omega)
  have y1 : |(frame n l r).Y| ≤ edge P := b2.trans (by unfold edge; omega)
  have z0 : grown P m 0 = 4 * m := by unfold grown; push_cast; ring
  change Short P m 0 (shortBuildS (stripOps domOps) n (frame n l r) W Z).val
  simp only [shortBuildS, val_bind, val_pure, val_mapL]
  refine ⟨fun x e => (hW x e).trans g2, ?_⟩
  rw [z0]
  refine K6.build_held (n1.trans g1) (Nums.wide_of (by omega)) (x1.trans g1) (y1.trans g1) (.inl rfl) (.inr (.inl ⟨frame n l r, ?_, rfl⟩)) (by rw [List.length_map]; exact lZ)
  exact ⟨h.wide.trans g2, by have := h.num; change |(n : ℤ) + 1| ≤ _; rw [abs_of_nonneg (by positivity)]; exact this.trans g2, h.left.trans g2⟩

end DynLIS.CubeBlock.K9
