import RangeLIS.PaperText.QNestSize

/-!
# The sizes of the numbers in a leaf: the list and the contract

* **`leafN rowN B y`**: the list of all numbers in the state `y` of a leaf, with a name for each field: the slab with the random numbers, the inner partition with a structure for each term, the search tree of the points, the age.  `rowN` is the list of one layer (legs and selector).
* `LeafSizeQ`: the state after at most `k` events of an epoch.  An event after which the leaf is built again gives numbers of the first day, so the count goes on.  `leaf_new_ok`, `leaf_push_ok`.
* **`leaf_sized`**: `TermSized (leafQ innerT O) (leafN rowN) .leaf 37` (`USizeSpec.lean`) from `RowSized` and `RowWords`, for any selector `O`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf.Route (Shelf Fair fill_fair)
open RangeLIS.BelowHalf.Piece (Spot)
open RangeLIS.BelowHalf.Frame (Env ShortI LegI leafH lg_self inside_le span_nonneg)
open RangeLIS.BelowHalf.Words (Deep)
open RangeLIS.PaperText.Below (innerT)

variable {τ : Type}

/-! ### The list -/

section list
variable (rowN : ℤ → RowQ LegI τ → Prop) (B : ℤ)

/-- One term of the inner partition: a short transfer, or the period and the layers. -/
def nodeN : NodeQ ShortI LegI τ → Prop
  | .short s => Words.whole B B s
  | .high D Ls => (D : ℤ) ≤ B ∧ ∀ x ∈ Ls, rowN B x

/-- The inner partition, and the structure of each term. -/
def nestN : NestQ ShortI LegI τ → Prop
  | ⟨p, nodes⟩ => Words.part B p ∧ Words.table B (nodeN rowN B) nodes

/-- **All numbers in the state of a leaf.** -/
def leafN : LeafQ ShortI LegI τ → Prop
  | ⟨q, x, pts, age⟩ => Words.spot B q ∧ nestN rowN B x ∧ Words.table B (fun o => ∀ h, o = some h → |h| ≤ B) pts ∧ (age : ℤ) ≤ B

end list

/-! ### The state -/

variable {O : PickOps LegI τ} {W : Spot → PickBox → ℕ → RowQ LegI τ → Prop} {env : Env} {k : ℕ}

/-- **The state of a leaf after at most `k` events.** -/
structure LeafSizeQ (W : Spot → PickBox → ℕ → RowQ LegI τ → Prop) (env : Env) (k : ℕ) (y : LeafQ ShortI LegI τ) : Prop where
  spot : ∃ t : BelowHalf.Term, y.q = spotQ env t ∧ |t.l| ≤ leafH env.n ∧ |t.w| ≤ leafH env.n
  nest : NestOk (leafH env.n) W y.q k y.x
  pts : Fair (leafH env.n) 0 env.X y.pts
  age : y.age ≤ env.R

theorem spot_ok (hX : 2 ≤ env.n ∧ env.X + 2 * env.n + env.R ≤ leafH env.n) {t : BelowHalf.Term} (h1 : |t.l| ≤ leafH env.n) (h2 : |t.w| ≤ leafH env.n) : SpotOk (leafH env.n) (spotQ env t) :=
  ⟨⟨by change 2 ≤ env.X + 2 * env.n + env.R; omega, hX.2⟩, by change |(0 : ℤ)| ≤ _; rw [abs_zero]; positivity, by change |((env.X : ℕ) : ℤ)| ≤ _; rw [abs_of_nonneg (by positivity)]; omega, h1, h2⟩

/-- The start. -/
theorem leaf_new_ok (hR : RowSized O (leafH env.n) W) (hX : 2 ≤ env.n ∧ env.X + 2 * env.n + env.R ≤ leafH env.n) {e : Entry} (h1 : |e.term.l| ≤ leafH env.n) (h2 : |e.term.w| ≤ leafH env.n)
    (hs : Sorted e.pts) (hz : ∀ z ∈ e.pts, |z.1| ≤ leafH env.n ∧ |z.2| ≤ leafH env.n) (hl : e.pts.length ≤ 2 * leafH env.n + 1) : LeafSizeQ W env 0 ((leafQ innerT O).build env e).val := by
  have b := nest_new_ok hR (spot_ok hX h1 h2) hs hz hl
  change LeafSizeQ W env 0 (leafStartQ innerT O (spotQ env e.term) e.pts).val
  simp only [leafStartQ, val_bind, val_pure]
  exact ⟨⟨e.term, rfl, h1, h2⟩, b, fill_fair _ fun z h => (hz z h).2, Nat.zero_le _⟩

/-- **One event**, right or wrong, also one after which the leaf is built again. -/
theorem leaf_push_ok (hR : RowSized O (leafH env.n) W) (hX : 2 ≤ env.n ∧ env.X + 2 * env.n + env.R ≤ leafH env.n) {y : LeafQ ShortI LegI τ} (h : LeafSizeQ W env k y) {z : Point} (h1 : |z.1| ≤ leafH env.n)
    (h2 : |z.2| ≤ leafH env.n) (up : Bool) : LeafSizeQ W env (k + 1) ((leafQ innerT O).edit env y z up).val := by
  obtain ⟨t, q, t1, t2⟩ := h.spot
  have P := h.pts.put z up h2
  change LeafSizeQ W env (k + 1) (leafEventQ innerT O y z up).val
  simp only [leafEventQ, val_bind]
  by_cases a : y.age + 1 < y.q.T
  · rw [ite_eq_left a]
    simp only [val_bind, val_pure]
    exact ⟨h.spot, nest_edit_ok hR h.nest h1 h2 up, P, by dsimp only; rw [q] at a; exact a.le⟩
  · rw [ite_eq_right a]
    simp only [val_bind, val_pure]
    have L := P.list (Int.natCast_nonneg _)
    have len := L.length
    have b := nest_new_ok hR (q := y.q) (by rw [q]; exact spot_ok hX t1 t2) L.1 (fun p hp => by
      obtain ⟨a1, a2, a3⟩ := L.2 p hp
      exact ⟨by rw [abs_le]; omega, a3⟩) (by omega)
    exact ⟨h.spot, b.more hR (Nat.zero_le _), P, Nat.zero_le _⟩

/-! ### The bounds -/

/-- **What `B` must be at least**, for the coordinates `H`, the size `N` of an index and at most `E` events. -/
structure Enlarged (H N E : ℕ) (B : ℤ) : Prop where
  deep : Deep H N E B
  cube : 8 * (2 * (H : ℤ) + 2) ^ 3 + 8 ≤ B

/-- The numbers of a layer after at most `E` events are in the list. -/
def RowWords (H : ℕ) (W : Spot → PickBox → ℕ → RowQ LegI τ → Prop) (rowN : ℤ → RowQ LegI τ → Prop) : Prop :=
  ∀ (q : Spot) (b : PickBox) (k E : ℕ) (x : RowQ LegI τ) (B : ℤ), SpotOk H q → W q b k x → k ≤ E → Enlarged H q.n E B → rowN B x

theorem Enlarged.linear {H N E : ℕ} {B : ℤ} (h : Enlarged H N E B) : 8 * (2 * (H : ℤ) + 2) + 8 ≤ B := by
  have a : (1 : ℤ) ≤ 2 * H + 2 := by omega
  have := le_self_pow₀ a (show (3 : ℕ) ≠ 0 by norm_num)
  have := h.cube
  omega

variable {rowN : ℤ → RowQ LegI τ → Prop} {H E : ℕ} {q : Spot} {B : ℤ}

theorem node_words (hW : RowWords H W rowN) (hq : SpotOk H q) (r : Enlarged H q.n E B) (hk : k ≤ E) {t : BelowHalf.Term} : ∀ {N : NodeQ ShortI LegI τ}, NodeOk H W q t k N → nodeN rowN B N
  | .short s, h => Words.index_of (G := .short s) r.deep hk h
  | .high D Ls, h => ⟨by have := r.linear; have := h.1; omega, fun x hx => hW _ _ _ _ x _ hq (h.2 x hx) hk r⟩

theorem nest_words (hW : RowWords H W rowN) (hq : SpotOk H q) (r : Enlarged H q.n E B) (hk : k ≤ E) {x : NestQ ShortI LegI τ} (h : NestOk H W q k x) : nestN rowN B x := by
  have l := r.linear
  have c := r.cube
  obtain ⟨m, F, t1, t0, t2, t3, t4⟩ := h.tabs
  refine ⟨Words.part_of _ (fun e he => ?_) fun c hc => (h.divs c hc).trans (by omega), ?_⟩
  · have f := h.term e he
    exact ⟨by have := t3 e he; omega, Words.term_of f.term (by omega), fun p hp => ⟨(f.pts p hp).1.trans (by omega), (f.pts p hp).2.trans (by omega)⟩⟩
  · have d := t1.small (m + 3) (by push_cast; omega)
    have := lg_self (x := m + 3) (by omega)
    refine ⟨by rw [t1.lo_eq, abs_zero]; omega, by rw [t1.hi_eq, abs_of_nonneg (by positivity)]; omega, by omega, fun N hN => ?_⟩
    obtain ⟨i, i0, e⟩ := Store.Arr.Full.look t0 N hN
    rw [t1.lo_eq, t1.hi_eq] at e
    rw [t1.val i i0.1 i0.2] at e
    obtain ⟨en, -, -, ok⟩ := t4 i i0.1 i0.2 N e
    exact node_words hW hq r hk ok

/-- **All numbers in the state of a leaf** are at most `B`. -/
theorem leaf_words (hW : RowWords (leafH env.n) W rowN) (hX : 2 ≤ env.n ∧ env.X + 2 * env.n + env.R ≤ leafH env.n) (r : Enlarged (leafH env.n) (env.X + 2 * env.n + env.R) E B) (h256 : (env.B : ℤ) ≤ B)
    (hw : ∀ w ∈ env.ws, (w : ℤ) ≤ B) (hk : k ≤ E) {y : LeafQ ShortI LegI τ} (h : LeafSizeQ W env k y) : leafN rowN B y := by
  have l := r.linear
  obtain ⟨t, e, h1, h2⟩ := h.spot
  have z : |(0 : ℤ)| ≤ B := by rw [abs_zero]; omega
  refine ⟨?_, nest_words hW (e ▸ spot_ok hX h1 h2) (show Enlarged _ y.q.n E B by rw [e]; exact r) hk h.nest, ⟨?_, ?_, ?_, fun o ho x hx => ?_⟩, by have := h.age; omega⟩
  · rw [e]
    exact ⟨by omega, by omega, h256, hw, z, by rw [abs_of_nonneg (by positivity)]; omega, h1.trans (by omega), h2.trans (by omega), z,
      by rw [abs_neg, abs_one]; omega⟩
  · rw [h.pts.1]; exact z
  · rw [h.pts.2.1, abs_of_nonneg (by positivity)]; omega
  · have d := h.pts.depth (by omega) (by omega)
    have p : 3 ≤ (2 * (leafH env.n : ℤ)).toNat := by unfold leafH; omega
    have := lg_self p
    omega
  · have := Words.flat_leaves _ h.pts.2.2.1 o ho x hx
    omega

/-- `2^64 (n+2)^5` is large enough. -/
theorem enlarged {n N E : ℕ} (hN : N ≤ 27 * n) (hE : E ≤ n + 2) : Enlarged (leafH n) N E (2 ^ 64 * ((n : ℤ) + 2) ^ 5) := by
  have f : (leafH n : ℤ) = 1024 * (n + 2) := by unfold leafH; push_cast; ring
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = (n : ℤ) + 2 := ⟨_, rfl⟩
  rw [← hx] at f ⊢
  have x2 : x ≤ x ^ 2 := by nlinarith
  have x5 : 0 ≤ x ^ 5 := by have : 0 ≤ x := by omega
                            positivity
  have x3 : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ (by omega) (by norm_num)
  have x0 : 1 ≤ x ^ 3 := one_le_pow₀ (by omega)
  obtain ⟨c, d⟩ := inside_le (P := BelowHalf.Piece.span (leafH n) N) (x := x) (p := 2587) (c := 512) (m := 2 * leafH n + 1) (k := E) (by omega) (span_nonneg _ _) (by norm_num)
    (by unfold BelowHalf.Piece.span; rw [f]; omega) (by push_cast; rw [f]; omega) (by linarith [show (E : ℤ) ≤ x by omega])
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have a : 2 * (leafH n : ℤ) + 2 ≤ 2049 * x := by rw [f]; linarith
  have := pow_le_pow_left₀ (by omega) a 3
  have q : (2049 * x) ^ 3 = 8602523649 * x ^ 3 := by ring
  linarith

theorem Enlarged.up {H N E : ℕ} {B B' : ℤ} (r : Enlarged H N E B) (h : B ≤ B') : Enlarged H N E B' := ⟨⟨r.deep.1.trans h, r.deep.2.trans h⟩, r.cube.trans h⟩

/-- The constant is a power, too. -/
theorem power_up {n : ℕ} (hn : 2 ≤ n) : (2 : ℤ) ^ 64 * ((n : ℤ) + 2) ^ 5 ≤ ((n : ℤ) + 2) ^ 37 := by
  have x4 : (4 : ℤ) ≤ (n : ℤ) + 2 := by omega
  generalize (n : ℤ) + 2 = x at x4 ⊢
  have h : (4 : ℤ) ^ 32 ≤ x ^ 32 := pow_le_pow_left₀ (by norm_num) x4 32
  have e : (2 : ℤ) ^ 64 = 4 ^ 32 := by norm_num
  rw [e, show (37 : ℕ) = 32 + 5 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- **The sizes of the leaves**, for any selector with the two contracts for a layer. -/
theorem leaf_sized (hR : ∀ H, ∃ W, RowSized O H W ∧ RowWords H W rowN) : TermSized (leafQ innerT O) (leafN rowN) .leaf 37 := by
  intro n S m ws g env
  obtain ⟨W, hR, hW⟩ := hR (leafH n)
  have C := sized g.fit
  have fit := g.fit
  have nH : 1024 * n + 2048 = leafH n := by unfold leafH; ring
  have X : env.X = 2 * m := rfl
  have en : env.n = n := rfl
  have eR : env.R = S := rfl
  have hX : env.X + 2 * env.n + env.R ≤ 27 * n := by have := g.slots; have := C.S_le; omega
  have n2 : 2 ≤ n := C.S_two.trans C.S_le
  have hX' : 2 ≤ env.n ∧ env.X + 2 * env.n + env.R ≤ leafH env.n := by rw [en] at hX ⊢; omega
  refine ⟨fun _ _ k s => LeafSizeQ W env k s, ⟨fun e he hk => ?_, fun e Z Z' k s z up he hk _ hz _ _ _ _ _ _ _ _ h => ?_⟩, fun e Z k s hk h B hB => ?_⟩
  · have t := he.tidy
    obtain ⟨s1, s2, s3⟩ := he.seated.within.span
    refine leaf_new_ok hR hX' (by rw [abs_le]; omega) (by rw [abs_le]; omega) t.sorted (fun z hz => ?_) (by have := t.few; rw [en] at this ⊢; omega)
    obtain ⟨⟨a, b⟩, c, d⟩ := t.grid z hz
    exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩
  · obtain ⟨⟨a, b⟩, c, d⟩ := hz
    exact leaf_push_ok hR hX' h (by rw [abs_le]; omega) (by rw [abs_le]; omega) up
  · have hE : env.E ≤ n + 2 := by
      have := C.epoch'
      have e : env.E = sizeE n S := rfl
      have := C.S_two
      rw [e]
      nlinarith
    have r' : Enlarged (leafH n) (env.X + 2 * env.n + env.R) env.E B := (enlarged hX hE).up ((power_up n2).trans hB)
    have l := r'.linear
    exact leaf_words hW hX' r' (by change (256 : ℤ) ≤ B; omega) (fun w hw => by have := g.words w hw; omega) hk h

end RangeLIS.PaperText.Below.Trade
