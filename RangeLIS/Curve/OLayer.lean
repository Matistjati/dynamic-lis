import RangeLIS.Curve.OPlain

/-!
# O3, step 1: one layer (proof of `LayerGood`)

**Paper:** `lem:opening`.

* `data`: the second product `W(p) + e(p) + C(p, j)` with `W(p) = max_x (w(x) + A(x, p))` read from the first tree is an instance of the switch tree of paper 2.
* `first_rise`: after `+1` on a suffix of the sites the first maxima rise by one exactly on a suffix of the pivots.
* `layerGood`: "Use the second tree for exactly that interval change": one seam.  The winner at a terminal with a pivot is eligible, and its site is a physical one (`far`, `far'`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf (Dual.sign)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.Curve.High (mx le_mx mx_mem mx_le mx_congr)
open RangeLIS.PaperText (feas IsBest maxAt Crossing lem_switch_build lem_switch_column lem_switch_repair)
open RangeLIS.PaperText.Switch (IsTree Data Seam SwT)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open DynLIS.CubeBlock (K3.first)

variable {T : Layered} {A C : Mat} {h : ℤ → ℤ} {n κ : ℕ} {W : ℤ} {s : Vec × Sw} {w : ℤ → ℤ}

/-- The logarithms of the second tree. -/
def Layered.lam (T : Layered) : ℕ := lg T.ends + lg T.marks + 1

theorem lg_succ_le (n : ℕ) : lg (n + 1) ≤ lg n + 1 := by
  unfold lg
  have : Nat.log 2 (n + 1 + 2) ≤ Nat.log 2 ((n + 2) * 2) := Nat.log_mono_right (by omega)
  rw [Nat.log_mul_base (by norm_num) (by omega)] at this
  omega

theorem Layered.Fits.lam_le (f : T.Fits A C h n κ W) : T.lam ≤ 2 * lg n + 3 := by
  have h1 := f.slab.pivots
  have h2 := f.ends
  simp only [Layered.slab, oneSlab] at h1
  have a1 : lg T.ends ≤ lg (n + 1) := DynLIS.CubeBlock.K3.lg_mono (by unfold Layered.ends; omega)
  have a2 : lg T.marks ≤ lg (n + 1) := DynLIS.CubeBlock.K3.lg_mono (by unfold Layered.marks; omega)
  have := lg_succ_le n
  unfold Layered.lam; omega

theorem Layered.marks_le (T : Layered) : T.marks ≤ 2 ^ T.lam ∧ T.ends ≤ 2 ^ T.lam ∧ 1 ≤ T.lam := by
  have a := DynLIS.CubeBlock.K3.lt_two_pow_lg T.marks
  have b := DynLIS.CubeBlock.K3.lt_two_pow_lg T.ends
  have c : 2 ^ lg T.marks ≤ 2 ^ T.lam := Nat.pow_le_pow_right (by norm_num) (by unfold Layered.lam; omega)
  have d : 2 ^ lg T.ends ≤ 2 ^ T.lam := Nat.pow_le_pow_right (by norm_num) (by unfold Layered.lam; omega)
  exact ⟨by omega, by omega, by unfold Layered.lam; omega⟩

/-- An entry of the second product with private weights. -/
theorem entry_spec (f : T.Fits A C h n κ W) (k : OneIs T.a T.slab A s w) {v : ℤ → Steps ℤ} {e : ℤ → ℤ} {κ' : ℕ} (hv : ∀ p, T.p₀ ≤ p → p ≤ T.p₁ → (v p).val = e p ∧ (v p).cost ≤ κ') {i j : ℕ} (hi : i < T.marks) (hj : j < T.ends) :
    (T.entryT s v i j).val = T.first A w (T.p₀ + i) + e (T.p₀ + i) + C (T.p₀ + i) (T.z₀ + j) ∧ (T.entryT s v i j).cost ≤ oneReads.1.unit n κ + κ' + κ := by
  have hp : T.p₀ ≤ T.p₀ + i ∧ T.p₀ + i ≤ T.p₁ := by unfold Layered.marks at hi; omega
  have hz : T.z₀ ≤ T.z₀ + j ∧ T.z₀ + j ≤ T.z₁ := by unfold Layered.ends at hj; omega
  obtain ⟨a1, -, -, a4⟩ := ask_first f.slab f.drops k (p := T.p₀ + i) hp
  obtain ⟨b1, b2⟩ := hv _ hp.1 hp.2
  obtain ⟨c1, c2⟩ := f.reads (T.p₀ + i) (T.z₀ + j) (feas_full.2 ⟨hp, hz⟩)
  constructor
  · simp only [Layered.entryT, val_bind, val_pure, a1, b1, c1]; rfl
  · simp only [Layered.entryT, cost_bind, cost_pure]; omega

/-- **The second product is a switch tree problem**, all pivots feasible. -/
theorem data (f : T.Fits A C h n κ W) (k : OneIs T.a T.slab A s w) {v : ℤ → Steps ℤ} {e b : ℤ → ℤ} {κ' : ℕ} (hv : ∀ p, T.p₀ ≤ p → p ≤ T.p₁ → (v p).val = e p ∧ (v p).cost ≤ κ') (hb : ∀ p, T.p₀ ≤ p → p ≤ T.p₁ → b p = T.first A w p + e p) :
    Data T.marks T.ends (fun _ => 0) (fun i j => C (T.p₀ + i) (T.z₀ + j)) (fun i => b (T.p₀ + i)) (T.entryT s v) (oneReads.1.unit n κ + κ' + κ) where
  mono _ _ _ _ := le_rfl
  cross := by
    refine ⟨fun i i' j j' h1 h2 h3 h4 => ⟨⟨h3.1, Nat.zero_le _, h4.2.2⟩, h4.1, Nat.zero_le _, h3.2.2⟩, fun i i' j j' h1 h2 h3 h4 => ?_⟩
    have a := h4.1
    have b := h3.2.2
    unfold Layered.marks at a
    unfold Layered.ends at b
    exact rising_full.1 f.rising _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  value i j hi _ hj := by
    obtain ⟨a1, a2⟩ := entry_spec f k hv hi hj
    have hp : T.p₀ ≤ T.p₀ + i ∧ T.p₀ + i ≤ T.p₁ := by unfold Layered.marks at hi; omega
    exact ⟨by rw [a1, hb _ hp.1 hp.2], a2⟩

theorem plain_reads (p : ℤ) (_ : T.p₀ ≤ p) (_ : p ≤ T.p₁) : (Layered.plain p).val = (fun _ => 0 : ℤ → ℤ) p ∧ (Layered.plain p).cost ≤ 0 := ⟨rfl, le_rfl⟩

theorem repair_nil (J : ℕ → ℕ) (N : ℕ) (ev : ℕ → ℕ → Steps ℤ) (t : SwT) (a b : ℕ) : (RangeLIS.PaperText.Switch.repair J N ev t a b []).val = t := by
  cases t <;> simp [RangeLIS.PaperText.Switch.repair]

/-- **The first maxima rise on a suffix of the pivots.**  `s₁` is the version after `+1` on the sites from `x` on. -/
theorem first_rise (f : T.Fits A C h n κ W) {s₁ : Vec × Sw} {x : ℤ} (k : OneIs T.a T.slab A s₁ fun y => w y + if x ≤ y then 1 else 0) :
    let v := K3.first T.p₀ T.p₁ fun p => (do let r ← (oneSolver T.a T.slab).ask s₁ p; return decide (x ≤ r.2.1) : Steps Bool)
    (T.p₀ ≤ v.val ∧ v.val ≤ T.p₁ + 1) ∧ (∀ p, T.p₀ ≤ p → p ≤ T.p₁ → T.first A (fun y => w y + if x ≤ y then 1 else 0) p = T.first A w p + if v.val ≤ p then 1 else 0) ∧ v.cost ≤ lg n * (oneReads.1.unit n κ + 1) + 1 := by
  intro v
  have hp : T.p₀ ≤ T.p₁ := f.slab.pivots.1
  have hs : T.x₀ ≤ T.x₁ := f.slab.sites.1
  have g := fun p h1 h2 => ask_first f.slab f.drops k (p := p) ⟨h1, h2⟩
  have R := fun u y p q h1 h2 h3 h4 h5 h6 => rising_full.1 f.drops.rising u y p q h1 h2 h3 h4 h5 h6
  have up : DynLIS.CubeBlock.K3.Up T.p₀ T.p₁ fun p => (do let r ← (oneSolver T.a T.slab).ask s₁ p; return decide (x ≤ r.2.1) : Steps Bool) := fun p q h1 h2 h3 hx => by
    simp only [val_bind, val_pure, decide_eq_true_eq] at hx ⊢
    have a := (g p h1 (h2.trans h3)).2.1
    have b := (g q (h1.trans h2) h3).2.1
    refine hx.trans ?_
    refine High.first_mono (M := fun p y => (w y + if x ≤ y then 1 else 0) + A y p) (a := T.p₀) (b := T.p₁) (c := T.x₀) (d := T.x₁) (High.rising_of fun u v y z h1 h2 h3 h4 h5 h6 => ?_) h1 h2 h3 ⟨a.1, fun y hy => a.2 hy⟩ ⟨b.1, fun y hy => b.2 hy⟩
    have := R y z u v h4 h5 h6 h1 h2 h3
    omega
  refine ⟨DynLIS.CubeBlock.K3.first_range _ (by omega), fun p h1 h2 => ?_, DynLIS.CubeBlock.K3.first_cost_le (N := n) f.slab.pivots.2 fun p h1 h2 => ?_⟩
  · have a := (g p h1 h2).2.1
    have b := DynLIS.CubeBlock.K3.first_iff up h1 h2
    simp only [val_bind, val_pure, decide_eq_true_eq] at b
    have c := rise_iff (g := fun y => w y + A y p) (x := x) hs (ℓ := ((oneSolver T.a T.slab).ask s₁ p).val.2.1) (by
      have e : (fun y => w y + A y p + if x ≤ y then 1 else 0) = fun y => (w y + if x ≤ y then 1 else 0) + A y p := funext fun y => by omega
      rw [e]; exact a)
    have e : T.first A (fun y => w y + if x ≤ y then 1 else 0) p = mx T.x₀ T.x₁ fun y => w y + A y p + if x ≤ y then 1 else 0 := mx_congr fun y _ _ => by beta_reduce; omega
    rw [e, c]
    simp only [b]; rfl
  · simp only [cost_bind, cost_pure, add_zero]
    exact (g p h1 h2).2.2.2

/-- **One repair of the second tree**: `S` has the seams. -/
theorem second_repair (f : T.Fits A C h n κ W) {s₁ : Vec × Sw} {w₁ : ℤ → ℤ} (k : OneIs T.a T.slab A s w) (k₁ : OneIs T.a T.slab A s₁ w₁) {v v₁ : ℤ → Steps ℤ} {e e₁ b b₁ : ℤ → ℤ} {κ₀ κ' : ℕ}
    (hv : ∀ p, T.p₀ ≤ p → p ≤ T.p₁ → (v p).val = e p ∧ (v p).cost ≤ κ₀) (hv₁ : ∀ p, T.p₀ ≤ p → p ≤ T.p₁ → (v₁ p).val = e₁ p ∧ (v₁ p).cost ≤ κ')
    (hb : ∀ p, T.p₀ ≤ p → p ≤ T.p₁ → b p = T.first A w p + e p) (hb₁ : ∀ p, T.p₀ ≤ p → p ≤ T.p₁ → b₁ p = T.first A w₁ p + e₁ p) {t : SwT}
    (ht : IsTree T.marks T.ends (fun _ => 0) (fun i j => C (T.p₀ + i) (T.z₀ + j)) (fun i => b (T.p₀ + i)) T.lam t) (S : List ℕ)
    (hS : ∀ p, T.p₀ ≤ p → p < T.p₁ → b₁ (p + 1) - b₁ p ≠ b (p + 1) - b p → (p - T.p₀).toNat ∈ S) :
    let r := RangeLIS.PaperText.Switch.repair (fun _ => 0) T.ends (T.entryT s₁ v₁) t 0 (T.marks - 1) S
    IsTree T.marks T.ends (fun _ => 0) (fun i j => C (T.p₀ + i) (T.z₀ + j)) (fun i => b₁ (T.p₀ + i)) T.lam r.val ∧ r.cost ≤ S.length * (44 * ((2 * lg n + 3) ^ 2 * (2 * lg n + 3 + (oneReads.1.unit n κ + κ' + κ)))) + 1 := by
  have hp : T.p₀ ≤ T.p₁ := f.slab.pivots.1
  obtain ⟨-, l2, l1⟩ := T.marks_le
  obtain ⟨a1, a2⟩ := lem_switch_repair (data f k hv hb) (data f k₁ hv₁ hb₁) (by unfold Layered.marks; omega) l1 l2 ht S fun i hi ⟨j, _, _, _, hj⟩ => by
    unfold Layered.marks at hi
    have e : T.p₀ + ((i + 1 : ℕ) : ℤ) = T.p₀ + i + 1 := by push_cast; ring
    beta_reduce at hj
    rw [e] at hj
    have := hS (T.p₀ + i) (by omega) (by omega) fun hc => hj (by omega)
    rwa [show (T.p₀ + i - T.p₀).toNat = i by omega] at this
  refine ⟨a1, a2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left f.lam_le 2) (Nat.add_le_add_right f.lam_le _)))) 1)⟩

/-- **A question to the second tree**: the maximum of `b(p) + C(p, j)` with the least (`true`) or greatest winner. -/
theorem second_ask (f : T.Fits A C h n κ W) (k : OneIs T.a T.slab A s w) {v : ℤ → Steps ℤ} {e b : ℤ → ℤ} {κ' : ℕ} (hv : ∀ p, T.p₀ ≤ p → p ≤ T.p₁ → (v p).val = e p ∧ (v p).cost ≤ κ') (hb : ∀ p, T.p₀ ≤ p → p ≤ T.p₁ → b p = T.first A w p + e p) {t : SwT}
    (ht : IsTree T.marks T.ends (fun _ => 0) (fun i j => C (T.p₀ + i) (T.z₀ + j)) (fun i => b (T.p₀ + i)) T.lam t) {j : ℤ} (h1 : T.z₀ ≤ j) (h2 : j ≤ T.z₁) :
    let r := fun st => RangeLIS.PaperText.Switch.ask (T.entryT s v) st t 0 (T.marks - 1) (j - T.z₀).toNat
    IsLeast {p | High.Best T.p₀ T.p₁ (fun p => b p + C p j) p} (T.p₀ + (r true).val.2) ∧ IsGreatest {p | High.Best T.p₀ T.p₁ (fun p => b p + C p j) p} (T.p₀ + (r false).val.2) ∧
      ∀ st, (r st).val.1 = mx T.p₀ T.p₁ (fun p => b p + C p j) ∧ (r st).cost ≤ 3 * (2 * lg n + 3 + (oneReads.1.unit n κ + κ' + κ)) := by
  intro r
  have hp : T.p₀ ≤ T.p₁ := f.slab.pivots.1
  have hj : (j - T.z₀).toNat < T.ends := by unfold Layered.ends; omega
  have ej : T.z₀ + ((j - T.z₀).toNat : ℤ) = j := by omega
  have m : ∀ i : ℕ, i < T.marks ↔ T.p₀ + (i : ℤ) ≤ T.p₁ := fun i => by unfold Layered.marks; omega
  obtain ⟨a1, a2, a3⟩ := lem_switch_column (data f k hv hb) T.marks_le.2.2 ht (j - T.z₀).toNat ⟨0, (m 0).2 (by simpa using hp), Nat.zero_le _, hj⟩
  have best : ∀ i : ℕ, IsBest (feas T.marks T.ends fun _ => 0) (fun i j => C (T.p₀ + i) (T.z₀ + j)) (fun i => b (T.p₀ + i)) (j - T.z₀).toNat i ↔ High.Best T.p₀ T.p₁ (fun p => b p + C p j) (T.p₀ + i) := fun i => by
    constructor
    · rintro ⟨c1, c2⟩
      refine ⟨⟨by omega, (m i).1 c1.1⟩, fun y y1 y2 => ?_⟩
      have ey : T.p₀ + ((y - T.p₀).toNat : ℤ) = y := by omega
      have := c2 (y - T.p₀).toNat ⟨(m _).2 (by omega), Nat.zero_le _, hj⟩
      beta_reduce at this
      rwa [ej, ey] at this
    · rintro ⟨c1, c2⟩
      refine ⟨⟨(m i).2 c1.2, Nat.zero_le _, hj⟩, fun i' hi' => ?_⟩
      beta_reduce
      rw [ej]
      exact c2 _ (by omega) ((m i').1 hi'.1)
  have back : ∀ p, High.Best T.p₀ T.p₁ (fun p => b p + C p j) p → ∃ i : ℕ, p = T.p₀ + i ∧ IsBest (feas T.marks T.ends fun _ => 0) (fun i j => C (T.p₀ + i) (T.z₀ + j)) (fun i => b (T.p₀ + i)) (j - T.z₀).toNat i := fun p hb => by
    have := hb.1.1
    have e : p = T.p₀ + ((p - T.p₀).toNat : ℤ) := by omega
    exact ⟨_, e, (best _).2 (e ▸ hb)⟩
  refine ⟨⟨(best _).1 a1.1, fun p hp => ?_⟩, ⟨(best _).1 a2.1, fun p hp => ?_⟩, fun st => ⟨?_, (a3 st).2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right f.lam_le _))⟩⟩
  · obtain ⟨i, rfl, hi⟩ := back p hp
    have := a1.2 hi
    exact Int.add_le_add_left (Int.ofNat_le.2 this) _
  · obtain ⟨i, rfl, hi⟩ := back p hp
    have := a2.2 hi
    exact Int.add_le_add_left (Int.ofNat_le.2 this) _
  · have e := High.Best.eq ((best _).1 a1.1)
    have q := (best _).2 ((best _).1 a1.1)
    rw [(a3 st).1, q.maxAt_eq, ← e]
    beta_reduce
    rw [ej]

end RangeLIS.Curve.Low
