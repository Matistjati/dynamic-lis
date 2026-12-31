import RangeLIS.Short.LegCold
import RangeLIS.Short.LegView

/-!
# Short proof, leg calculations, 10: all groups of a calculation, as the program keeps them

**Paper:** `sec:sizes`, `lem:units`, `lem:prices`.

`fan k`: the groups `1 … t` after `k` commands.
* `seats_ok`: the birth makes `fan 0`; `fan_step`: a command makes `fan (k+1)`.
* **`fan_born`**, **`fan_paid`**: the time, with the time to prepare all new terms.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.Curve.Ind (Truth Place)

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {ω K h k b : ℕ} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {i₁ : ℤ} {leg : Bool}

/-- The names of the first terms of the group `f + 1`. -/
noncomputable def ids (A : GMaker) (W : Truth) (r : Life) (C : CalcData) (leg : Bool) (f : ℕ) : List ℕ := (A.view (A.birth (partG W r C leg f)).val).all.val

/-- The group `f + 1` after `k` commands. -/
noncomputable def fan1 (A : GMaker) (W : Truth) (r : Life) (C : CalcData) (leg : Bool) (k f : ℕ) : Seat A := seatAt A W r (partG W r C leg f) (ids A W r C leg f) k

noncomputable def fan (A : GMaker) (W : Truth) (r : Life) (C : CalcData) (leg : Bool) (k : ℕ) : List (Seat A) := (List.range C.t).map (fan1 A W r C leg k)

theorem fan_len : (fan A W r C leg k).length = C.t := by unfold fan; rw [List.length_map, List.length_range]
theorem fan_get {f : ℕ} (hf : f < C.t) : (fan A W r C leg k)[f]? = some (fan1 A W r C leg k f) := by unfold fan; rw [List.getElem?_map, List.getElem?_range hf]; rfl
theorem fan_get' {f : ℕ} {x : Seat A} (h : (fan A W r C leg k)[f]? = some x) : f < C.t ∧ x = fan1 A W r C leg k f := by
  have hf : f < C.t := by rw [← fan_len (A := A) (W := W) (r := r) (leg := leg) (k := k)]; exact (List.getElem?_eq_some_iff.1 h).1
  exact ⟨hf, Option.some.inj (h.symm.trans (fan_get hf))⟩

theorem fan_view {f : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ C.t) : viewAt (fan A W r C leg k).toArray f = (fan1 A W r C leg k (f - 1)).view := by
  unfold viewAt
  rw [ite_eq_right (by omega), List.getElem?_toArray, fan_get (by omega)]

theorem fan_out {f j : ℕ} (h : ((viewAt (fan A W r C leg k).toArray f).term j).val ≠ none) : 1 ≤ f ∧ f ≤ C.t := by
  by_contra n
  refine h ?_
  unfold viewAt
  by_cases z : f = 0
  · rw [ite_eq_left z]; rfl
  · rw [ite_eq_right z, List.getElem?_toArray, List.getElem?_eq_none (by rw [fan_len]; omega)]; rfl

theorem map_range_sum (g : ℕ → ℕ) (t : ℕ) : ((List.range t).map g).sum = ∑ f ∈ Finset.range t, g f := by
  induction t with
  | zero => rfl
  | succ t ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-! ### Birth -/

/-- **The names of the groups.** -/
theorem fst_step (H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ i₁ leg C Zs) (hi : leg = true → i₁ = r.G.i₀ + r.G.src.length - 1) {f : ℕ} (hf : f < C.t) (hl : leg = true) :
    r.G.i₀ ≤ C.fst (f + 1) ∧ C.fst (f + 1) ≤ C.fst f ∧ C.fst f ≤ r.G.i₀ + r.G.src.length := by
  obtain ⟨S0, S⟩ := H.sorts hl
  obtain ⟨⟨a1, a2⟩, a3⟩ := S (f + 1) (by omega) hf
  have hi := hi hl
  rcases Nat.eq_zero_or_pos f with rfl | f1
  · omega
  · obtain ⟨⟨b1, b2⟩, b3⟩ := S f f1 hf.le
    refine ⟨a1, ?_, b2⟩
    by_contra n
    have jl : (C.fst f - r.G.i₀).toNat < r.G.src.length := by omega
    have p := (b3 _ jl).1 (by omega)
    have q := (a3 _ jl).2 (p.trans (H.cuts.2.2 f hf))
    omega

theorem src_len (H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ i₁ leg C Zs) (hi : leg = true → i₁ = r.G.i₀ + r.G.src.length - 1) {f : ℕ} (hf : f < C.t) (hl : leg = true) :
    ((partG W r C leg f).src.length : ℤ) = C.fst f - C.fst (f + 1) := by
  have := fst_step H hi hf hl
  rw [partG_eq, hl]
  simp only [ite_true, List.length_take, List.length_drop]
  omega

theorem given_cost (H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ i₁ leg C Zs) (hi : leg = true → i₁ = r.G.i₀ + r.G.src.length - 1) {f : ℕ} (hf : f < C.t) (Z : List PaperText.Below.Pt) :
    (seatGivenT r.G C f Z leg).cost ≤ 2 * r.G.src.length + 2 := by
  unfold seatGivenT
  cases leg
  · show 1 + 0 + 0 ≤ _; omega
  · have := fst_step H hi hf rfl
    simp only [ite_true, cost_bind, val_bind, val_dropL, cost_dropL, cost_takeL, cost_pure]
    omega

/-- The time for one group at the birth. -/
noncomputable def bornCost (A : GMaker) (W : Truth) (r : Life) (C : CalcData) (leg : Bool) (f : ℕ) : ℕ :=
  (seatGivenT r.G C f (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀) leg).cost + ((A.birth (partG W r C leg f)).cost + (A.view (A.birth (partG W r C leg f)).val).all.cost)

theorem seats_go : ∀ (Zs : List (List PaperText.Below.Pt)) (f₀ : ℕ), (∀ (i : ℕ) p, Zs[i]? = some p → p = ptsOf W (C.slab r.G.I (f₀ + i + 1)) r.G.I.D₀) → let x := seatsT A r.G C leg f₀ Zs
    x.val = (List.range' f₀ Zs.length).map (fan1 A W r C leg 0) ∧ x.cost = 1 + ((List.range' f₀ Zs.length).map (bornCost A W r C leg)).sum
  | [], _, _ => ⟨rfl, rfl⟩
  | Z :: Zs, f₀, h => by
    obtain ⟨a, b⟩ := seats_go Zs (f₀ + 1) fun i p q => by
      have := h (i + 1) p q
      rwa [show f₀ + (i + 1) + 1 = f₀ + 1 + i + 1 by omega] at this
    have z : Z = ptsOf W (C.slab r.G.I (f₀ + 1)) r.G.I.D₀ := h 0 Z rfl
    rw [List.length_cons, List.range'_succ, List.map_cons, List.map_cons, List.sum_cons]
    rw [z]
    refine ⟨?_, ?_⟩
    · show _ :: (seatsT A r.G C leg (f₀ + 1) Zs).val = _
      rw [a]; rfl
    · show (seatGivenT r.G C f₀ (ptsOf W (C.slab r.G.I (f₀ + 1)) r.G.I.D₀) leg).cost + ((A.birth (partG W r C leg f₀)).cost + ((A.view (A.birth (partG W r C leg f₀)).val).all.cost + 0) + ((seatsT A r.G C leg (f₀ + 1) Zs).cost + 0)) = _
      rw [b]; unfold bornCost; omega

theorem seats_ok (H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ i₁ leg C Zs) : let x := seatsT A r.G C leg 0 Zs
    x.val = fan A W r C leg 0 ∧ x.cost = 1 + ∑ f ∈ Finset.range C.t, bornCost A W r C leg f := by
  obtain ⟨a, b⟩ := seats_go (A := A) (W := W) (r := r) (C := C) (leg := leg) Zs 0 fun i p q => by rw [Nat.zero_add]; exact H.pieces i p q
  rw [H.len, ← List.range_eq_range'] at a b
  exact ⟨a, by rw [b, map_range_sum]⟩

/-! ### One command -/

theorem fan_step {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : let x := stepsT (Seat.step W.seed r.G.I.g c.1 c.2) (fan A W r C leg k)
    x.val = fan A W r C leg (k + 1) ∧ x.cost = 1 + ∑ f ∈ Finset.range C.t, ((fan1 A W r C leg k f).step W.seed r.G.I.g c.1 c.2).cost := by
  intro x
  constructor
  · show (stepsT _ _).val = _
    rw [steps_val]; unfold fan; rw [List.map_map]
    exact List.map_congr_left fun f _ => (seatAt_succ hc).symm
  · show (stepsT _ _).cost = _
    rw [steps_cost]; unfold fan; rw [List.map_map, Nat.add_comm, ← map_range_sum]; rfl

/-! ### The views of the programs -/

/-- The view of the program itself, between the last save and some date. -/
theorem raw_good {G : Given} {js : List ℕ} (hA : GroupClaims E ω K h A) (H : Inside W E h r G) (hk : k ≤ r.cs.length) :
    ∃ κ cφ cρ, ∃ fin : Prop, (A.view (seatAt A W r G js k).s).Good W G.I (r.saved k) (r.date k) ω κ cφ cρ fin (Pairs G.I) G.src G.i₀ := by
  obtain ⟨L, C⟩ := H.life hk
  obtain ⟨d1, d2, d3, -⟩ := H.dates hk
  rw [(seatAt_play (A := A) (W := W) (r := r) (G := G) (js := js) (k := k)).2]
  exact ⟨_, _, _, _, (hA.view W _ L C _ le_rfl).move d1 d2 d3⟩

theorem raw_size {G : Given} {js : List ℕ} (hA : GroupClaims E ω K h A) (H : Inside W E h r G) (hk : k ≤ r.cs.length) :
    ∀ j τ, ((A.view (seatAt A W r G js k).s).term j).val = some τ → 1 ≤ τ.size := by
  obtain ⟨κ, cφ, cρ, fin, g⟩ := raw_good (js := js) hA H hk
  intro j τ q
  refine le_trans ?_ (((g.term j).2.2 τ q).size.1)
  unfold TermView.count; split <;> omega

theorem cold_le {c : ℕ} {x : Seat A} (h : ∀ j τ, ((A.view x.s).term j).val = some τ → 1 ≤ τ.size) : coldPrice c ω x ≤ 1 + (1 + ω + 2 * c) * (x.new.map (Life.weight (A.view x.s))).sum := by
  unfold coldPrice
  refine Nat.add_le_add_left ?_ 1
  induction x.new with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    have := weight_pos h j
    nlinarith

/-! ### The time -/

/-- **One command, with the preparation of its new terms.** -/
theorem fan_paid (hA : GroupClaims E ω K h A) (I : ∀ f < C.t, Inside W E h r (partG W r C leg f)) (c : ℕ) {x : ℕ × Cmd} (hx : r.cs[k]? = some x) :
    (stepsT (Seat.step W.seed r.G.I.g x.1 x.2) (fan A W r C leg k)).cost + ((fan A W r C leg (k + 1)).map (coldPrice c ω)).sum ≤
      1 + C.t + (1 + ω + 2 * c) * ∑ f ∈ Finset.range C.t, seatPrice A W r (partG W r C leg f) (ids A W r C leg f) k := by
  have hk : k < r.cs.length := (List.getElem?_eq_some_iff.1 hx).1
  rw [(fan_step hx).2]
  have e : ((fan A W r C leg (k + 1)).map (coldPrice c ω)).sum = ∑ f ∈ Finset.range C.t, coldPrice c ω (fan1 A W r C leg (k + 1) f) := by unfold fan; rw [List.map_map, ← map_range_sum]; rfl
  rw [e, Nat.add_assoc, Nat.add_assoc, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Nat.add_le_add_left ?_ 1
  have t : C.t = ∑ f ∈ Finset.range C.t, 1 := by simp
  conv_rhs => rw [t, ← t]
  rw [show C.t + ∑ f ∈ Finset.range C.t, (1 + ω + 2 * c) * seatPrice A W r (partG W r C leg f) (ids A W r C leg f) k = ∑ f ∈ Finset.range C.t, (1 + (1 + ω + 2 * c) * seatPrice A W r (partG W r C leg f) (ids A W r C leg f) k) by rw [Finset.sum_add_distrib]; simp]
  refine Finset.sum_le_sum fun f hf => ?_
  have hf := Finset.mem_range.1 hf
  have a := cold_le (c := c) (ω := ω) (raw_size (js := ids A W r C leg f) hA (I f hf) (k := k + 1) hk)
  have s : seatPrice A W r (partG W r C leg f) (ids A W r C leg f) k = ((fan1 A W r C leg k f).step W.seed r.G.I.g x.1 x.2).cost + ((fan1 A W r C leg (k + 1) f).new.map (Life.weight (A.view (fan1 A W r C leg (k + 1) f).s))).sum := by unfold seatPrice; rw [hx]; rfl
  rw [s, Nat.mul_add]
  have a : coldPrice c ω (fan1 A W r C leg (k + 1) f) ≤ _ := a
  have : ((fan1 A W r C leg k f).step W.seed r.G.I.g x.1 x.2).cost ≤ (1 + ω + 2 * c) * ((fan1 A W r C leg k f).step W.seed r.G.I.g x.1 x.2).cost := Nat.le_mul_of_pos_left _ (by omega)
  refine (Nat.add_le_add this a).trans (le_of_eq ?_)
  show _ = 1 + (_ + (1 + ω + 2 * c) * ((fan1 A W r C leg (k + 1) f).new.map (Life.weight (A.view (fan1 A W r C leg (k + 1) f).s))).sum)
  unfold fan1; omega

/-- **All commands until now.** -/
theorem fan_total (hA : GroupClaims E ω K h A) (R : r.Ok W E) (H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ i₁ leg C Zs) (I : ∀ f < C.t, Inside W E h r (partG W r C leg f)) (hk : k ≤ r.cs.length) :
    ∑ i ∈ Finset.range k, ∑ f ∈ Finset.range C.t, seatPrice A W r (partG W r C leg f) (ids A W r C leg f) i ≤ C.t * k + K * runB r k (mass r k) := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun f _ => seat_bill (A := A) (W := W) (r := r) (G := partG W r C leg f) (js := ids A W r C leg f) k hk, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  refine Nat.add_le_add_left (le_trans ?_ (Nat.mul_le_mul_left K (parts_bill (leg := leg) R H I hk))) _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun f hf => by
    obtain ⟨L, c⟩ := (I f (Finset.mem_range.1 hf)).life hk
    exact hA.run W _ L c _ le_rfl

/-- The sources of all groups together. -/
theorem src_sum (H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ i₁ leg C Zs) (hi : leg = true → i₁ = r.G.i₀ + r.G.src.length - 1) : ∑ f ∈ Finset.range C.t, (partG W r C leg f).src.length ≤ r.G.src.length := by
  cases hl : leg with
  | false =>
    rw [Finset.sum_congr rfl fun f _ => (by rw [partG_eq]; rfl : (partG W r C false f).src.length = 0)]; simp
  | true =>
    subst hl
    have key : ∀ s ≤ C.t, ((∑ f ∈ Finset.range s, (partG W r C true f).src.length : ℕ) : ℤ) = C.fst 0 - C.fst s := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ih => intro hs; rw [Finset.sum_range_succ, Nat.cast_add, ih (by omega), src_len H hi (by omega) rfl]; ring
    have a := key C.t le_rfl
    have b := (H.sorts rfl).1
    have c := ((H.sorts rfl).2 C.t H.cuts.1.1 le_rfl).1.1
    have := hi rfl
    omega

/-- **The birth of all groups, with the preparation of all terms.** -/
theorem fan_born (hA : GroupClaims E ω K h A) (hK : 1 ≤ K) (R : r.Ok W E) (H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ i₁ leg C Zs) (hi : leg = true → i₁ = r.G.i₀ + r.G.src.length - 1) (I : ∀ f < C.t, Inside W E h r (partG W r C leg f)) (c : ℕ) :
    (seatsT A r.G C leg 0 Zs).cost + ((fan A W r C leg 0).map (coldPrice c ω)).sum ≤ (10 + 4 * ω + 2 * c) * (K * (1 + r.G.Z.length + r.G.N.g * (r.G.src.length + 1))) := by
  rw [(seats_ok H).2]
  have e : ((fan A W r C leg 0).map (coldPrice c ω)).sum = ∑ f ∈ Finset.range C.t, coldPrice c ω (fan1 A W r C leg 0 f) := by unfold fan; rw [List.map_map, ← map_range_sum]; rfl
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℕ, B = fun f => K * (1 + ((C.slab r.G.I (f + 1)).pop W r.G.I.D₀).card + r.G.N.g * (partG W r C leg f).src.length) := ⟨_, rfl⟩
  have one : ∀ f ∈ Finset.range C.t, bornCost A W r C leg f + coldPrice c ω (fan1 A W r C leg 0 f) ≤ (2 * r.G.src.length + 3 + ω) + (1 + 1 + 2 * ω + 2 * c) * B f := fun f hf => by
    have hf := Finset.mem_range.1 hf
    obtain ⟨L, cp⟩ := (I f hf).life (k := 0) (Nat.zero_le _)
    have gb := hA.birth W _ L cp
    obtain ⟨κ, cφ, cρ, fin, g⟩ := raw_good (js := ids A W r C leg f) hA (I f hf) (k := 0) (Nat.zero_le _)
    have al := g.all.2
    have sz := raw_size (js := ids A W r C leg f) hA (I f hf) (k := 0) (Nat.zero_le _)
    have cl := cold_le (c := c) (ω := ω) sz
    have gv := given_cost H hi hf (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀)
    have z : (partG W r C leg f).Z.length = ((C.slab r.G.I (f + 1)).pop W r.G.I.D₀).card := by rw [partG_eq, Clock.pts_len]
    have N : (partG W r C leg f).N = r.G.N := by rw [partG_eq]
    have len : ∀ l : List ℕ, l.length ≤ (l.map (Life.weight (A.view (A.birth (partG W r C leg f)).val))).sum := fun l => by
      induction l with
      | nil => exact le_rfl
      | cons j l ih => rw [List.map_cons, List.sum_cons, List.length_cons]; have := weight_pos sz j; have this : 1 ≤ Life.weight (A.view (A.birth (partG W r C leg f)).val) j := this; omega
    have gb : (A.birth (partG W r C leg f)).cost + ((ids A W r C leg f).map (Life.weight (A.view (A.birth (partG W r C leg f)).val))).sum ≤ B f := by
      rw [hB]; beta_reduce; rw [← z, ← N]; exact gb
    have al : (A.view (A.birth (partG W r C leg f)).val).all.cost ≤ ω * (1 + (ids A W r C leg f).length) := al
    have cl : coldPrice c ω (fan1 A W r C leg 0 f) ≤ 1 + (1 + ω + 2 * c) * ((ids A W r C leg f).map (Life.weight (A.view (A.birth (partG W r C leg f)).val))).sum := cl
    have l := len (ids A W r C leg f)
    generalize ((ids A W r C leg f).map (Life.weight (A.view (A.birth (partG W r C leg f)).val))).sum = w at *
    unfold bornCost
    have h1 : ω * (1 + (ids A W r C leg f).length) ≤ ω + ω * B f := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    have h2 : (1 + ω + 2 * c) * w ≤ (1 + ω + 2 * c) * B f := Nat.mul_le_mul_left _ (by omega)
    have h3 : (1 + 1 + 2 * ω + 2 * c) * B f = B f + ω * B f + (1 + ω + 2 * c) * B f := by ring
    omega
  rw [e, Nat.add_assoc, ← Finset.sum_add_distrib]
  have s := (Finset.sum_le_sum one).trans_eq (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul])
  have sB : ∑ f ∈ Finset.range C.t, B f ≤ K * (C.t + r.G.Z.length + r.G.N.g * r.G.src.length) := by
    rw [hB, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (by simp) ?_) (Nat.mul_le_mul_left _ (src_sum H hi)))
    rw [R.right.list, Clock.pts_len]; exact pop_sum H.cuts _
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + r.G.Z.length + r.G.N.g * (r.G.src.length + 1) := ⟨_, rfl⟩
  have few := H.few
  have x1 : C.t + r.G.Z.length + r.G.N.g * r.G.src.length ≤ X := by rw [hX, Nat.mul_add]; omega
  have x2 : C.t * (2 * r.G.src.length + 3 + ω) ≤ (3 + ω) * X := by
    calc _ ≤ r.G.N.g * ((3 + ω) * (r.G.src.length + 1)) := Nat.mul_le_mul few (by nlinarith)
      _ = (3 + ω) * (r.G.N.g * (r.G.src.length + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have x3 : (1 + 1 + 2 * ω + 2 * c) * ∑ f ∈ Finset.range C.t, B f ≤ (2 + 2 * ω + 2 * c) * (K * X) := Nat.mul_le_mul_left _ (sB.trans (Nat.mul_le_mul_left _ x1))
  have x4 : X ≤ K * X := Nat.le_mul_of_pos_left _ hK
  have x5 : 1 ≤ X := by omega
  rw [← hX]
  calc _ ≤ 1 + ((3 + ω) * X + (2 + 2 * ω + 2 * c) * (K * X)) := by omega
    _ ≤ (K * X) + ((3 + ω) * (K * X) + (2 + 2 * ω + 2 * c) * (K * X)) := by gcongr; omega
    _ = (6 + 3 * ω + 2 * c) * (K * X) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end RangeLIS.Short
