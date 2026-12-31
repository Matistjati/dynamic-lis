import RangeLIS.Curve.OOpenStatements
import RangeLIS.BelowHalf.StoreArr

/-!
# O3, one group: the table of the terms at one name

**Paper:** `lem:opening`.

`TIs B I T u`: in the table `T` every term has a version with the weights `u x - u x₀`: "Subtract the first site's current weight in each term, and normalize them to zero".
* `install_spec`, `shift_spec`, `rises_spec`: the table after installing the terms, after one more on a suffix of the sites, after all rises of the first name.
* `output_spec`: "compare offers of terms incident to its terminal": the best offer is the maximum of (O2) for this group, since every offer is a raw candidate and the terms cover every pair.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Vec Table Table.Is tableGood)
open RangeLIS.Curve.High (mx le_mx mx_mem mx_le mx_congr)
open DynLIS.CubeOuter (Price lg)

variable {σ : Type}

/-- The table `T` belongs to the profile `u`. -/
def TIs (B : Block σ) (I : ℕ → σ → (ℤ → ℤ) → Prop) (T : Table σ) (u : ℤ → ℤ) : Prop :=
  ∃ G, Table.Is 0 B.N T G ∧ ∀ k : ℕ, k < B.N → ∃ s, G k = some s ∧ I k s fun x => u x - u (B.term k).x₀

variable {B : Block σ} {I : ℕ → σ → (ℤ → ℤ) → Prop} {cand : ℕ → ℤ → ℤ → ℤ → Prop} {M : Mat} {d e W : ℤ} {κ t n : ℕ} {r : ℕ → ℕ} {T : Table σ} {u : ℤ → ℤ}

/-- One access of a table. -/
def τ₀ (n : ℕ) : ℕ := tableGood.1.unit n 0

theorem table (hN : B.N ≤ n) {G : ℤ → Option σ} (h : Table.Is 0 B.N T G) {k : ℕ} (hk : k < B.N) :
    ((T.get k).val = G k ∧ (T.get k).cost ≤ τ₀ n) ∧ ∀ s, Table.Is 0 B.N (T.put k s).val (fun j => if j = k then some s else G j) ∧ (T.put k s).cost ≤ τ₀ n :=
  (tableGood.2 σ n 0 B.N (by omega) (by omega)).2 T G h k (by omega) (by omega)

/-- Only differences of the profile matter. -/
theorem TIs.congr (hB : B.Good I cand M d e κ t r W) (h : TIs B I T u) {u' : ℤ → ℤ} (e' : ∀ x y, d ≤ x → x ≤ e → d ≤ y → y ≤ e → u x - u y = u' x - u' y) : TIs B I T u' := by
  obtain ⟨G, h1, h2⟩ := h
  refine ⟨G, h1, fun k hk => ?_⟩
  obtain ⟨s, s1, s2⟩ := h2 k hk
  have b := (hB.term k hk).box
  have c := (hB.inside k hk).1
  exact ⟨s, s1, (hB.term k hk).congr s _ _ s2 fun x x1 x2 => e' x _ (by omega) (by omega) (by omega) (by omega)⟩

/-! ### Installing -/

theorem install_spec (hB : B.Good I cand M d e κ t r W) (hN : B.N ≤ n) : ∀ (m k : ℕ) (T : Table σ) (G : ℤ → Option σ), k + m = B.N → Table.Is 0 B.N T G → (∀ j : ℕ, j < k → ∃ s, G j = some s ∧ I j s fun _ => 0) →
    TIs B I (installT B m k T).val (fun _ => 0) ∧ (installT B m k T).cost ≤ ∑ i ∈ Finset.range m, (κ * (r (k + i) + 1) + τ₀ n + 1) + 1
  | 0, k, T, G, hk, hT, h => by
    refine ⟨⟨G, hT, fun j hj => ?_⟩, by simp [installT]⟩
    simpa only [sub_zero] using h j (by omega)
  | m + 1, k, T, G, hk, hT, h => by
    have hk' : k < B.N := by omega
    obtain ⟨s1, s2⟩ := (hB.term k hk').start
    obtain ⟨p1, p2⟩ := (table hN hT hk').2 (B.term k).start.val
    obtain ⟨a1, a2⟩ := install_spec hB hN m (k + 1) _ _ (by omega) p1 fun j hj => by
      by_cases hjk : j = k
      · subst hjk; exact ⟨_, ite_eq_left rfl, s1⟩
      · obtain ⟨s, h1, h2⟩ := h j (by omega)
        exact ⟨s, by beta_reduce; rw [ite_eq_right (by exact_mod_cast hjk)]; exact h1, h2⟩
    refine ⟨a1, ?_⟩
    have c : (installT B (m + 1) k T).cost = 1 + ((B.term k).start.cost + ((T.put k (B.term k).start.val).cost + (installT B m (k + 1) (T.put k (B.term k).start.val).val).cost)) := rfl
    rw [c, Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range m, (κ * (r (k + (i + 1)) + 1) + τ₀ n + 1) = ∑ i ∈ Finset.range m, (κ * (r (k + 1 + i) + 1) + τ₀ n + 1) := Finset.sum_congr rfl fun i _ => by rw [show k + (i + 1) = k + 1 + i by ring]
    rw [e, add_zero]
    omega

/-! ### One more on a suffix -/

theorem bumps_spec (hB : B.Good I cand M d e κ t r W) (hN : B.N ≤ n) (x : ℤ) : ∀ (L : List ℕ) (T : Table σ) (G : ℤ → Option σ) (w : ℕ → ℤ → ℤ), L.Nodup → (∀ k ∈ L, k < B.N ∧ (B.term k).x₀ < x ∧ x ≤ (B.term k).x₁) → Table.Is 0 B.N T G →
    (∀ k : ℕ, k < B.N → ∃ s, G k = some s ∧ I k s (w k)) →
    (∃ G', Table.Is 0 B.N (bumpsT B x L T).val G' ∧ ∀ k : ℕ, k < B.N → ∃ s, G' k = some s ∧ I k s fun y => w k y + if k ∈ L ∧ x ≤ y then 1 else 0) ∧ (bumpsT B x L T).cost ≤ L.length * (1 + 2 * τ₀ n + κ) + 1
  | [], T, G, w, _, _, hT, h => ⟨⟨G, hT, fun k hk => by simpa using h k hk⟩, by simp [bumpsT]⟩
  | k :: L, T, G, w, nd, hL, hT, h => by
    obtain ⟨hk, x1, x2⟩ := hL k List.mem_cons_self
    obtain ⟨s, s1, s2⟩ := h k hk
    obtain ⟨b1, b2⟩ := (hB.term k hk).bump s _ x s2 x1 x2
    obtain ⟨⟨g1, g2⟩, q⟩ := table hN hT hk
    obtain ⟨p1, p2⟩ := q ((B.term k).bump s x).val
    have nd' := List.nodup_cons.1 nd
    obtain ⟨⟨G', a1, a2⟩, a3⟩ := bumps_spec hB hN x L _ _ (fun j => if j = k then fun y => w k y + if x ≤ y then 1 else 0 else w j) nd'.2 (fun j hj => hL j (List.mem_cons_of_mem _ hj)) p1 fun j hj => by
      by_cases hjk : j = k
      · subst hjk; exact ⟨_, ite_eq_left rfl, by rw [ite_eq_left rfl]; exact b1⟩
      · obtain ⟨s', h1, h2⟩ := h j hj
        exact ⟨s', by beta_reduce; rw [ite_eq_right (by exact_mod_cast hjk)]; exact h1, by rw [ite_eq_right hjk]; exact h2⟩
    have g : (T.get k).val = some s := g1.trans s1
    have e : (bumpsT B x (k :: L) T).val = (bumpsT B x L (T.put k ((B.term k).bump s x).val).val).val ∧
        (bumpsT B x (k :: L) T).cost = 1 + ((T.get k).cost + (((B.term k).bump s x).cost + ((T.put k ((B.term k).bump s x).val).cost + (bumpsT B x L (T.put k ((B.term k).bump s x).val).val).cost))) := by
      constructor
      · simp only [bumpsT, val_bind, g]
      · simp only [bumpsT, cost_bind, g, cost_tick]
    refine ⟨⟨G', by rw [e.1]; exact a1, fun j hj => ?_⟩, ?_⟩
    · obtain ⟨s', h1, h2⟩ := a2 j hj
      refine ⟨s', h1, ?_⟩
      by_cases hjk : j = k
      · subst hjk
        rw [ite_eq_left rfl] at h2
        simpa [nd'.1] using h2
      · rw [ite_eq_right hjk] at h2
        simpa [hjk] using h2
    · rw [e.2, List.length_cons, Nat.add_mul, one_mul]; omega

/-- **One more on all sites from `x` on.** -/
theorem shift_spec (hB : B.Good I cand M d e κ t r W) (hN : B.N ≤ n) (h : TIs B I T u) {x : ℤ} (h1 : d < x) (h2 : x ≤ e) :
    TIs B I (shiftT B x T).val (fun y => u y + if x ≤ y then 1 else 0) ∧ (shiftT B x T).cost ≤ κ + (t * (1 + 2 * τ₀ n + κ) + 1) := by
  obtain ⟨G, g1, g2⟩ := h
  obtain ⟨c1, c2, c3, c4⟩ := hB.across x h1 h2
  obtain ⟨⟨G', a1, a2⟩, a3⟩ := bumps_spec hB hN x _ T G (fun k y => u y - u (B.term k).x₀) c1 (fun k hk => (c2 k).1 hk) g1 g2
  refine ⟨⟨G', a1, fun k hk => ?_⟩, ?_⟩
  · obtain ⟨s, s1, s2⟩ := a2 k hk
    refine ⟨s, s1, (hB.term k hk).congr s _ _ s2 fun y y1 y2 => ?_⟩
    have := c2 k
    beta_reduce
    by_cases hx : k ∈ (B.across x).val
    · have b := (this.1 hx).2
      rw [ite_eq_right (show ¬ x ≤ (B.term k).x₀ by omega)]
      simp only [hx, true_and]; ring
    · have b : ¬ ((B.term k).x₀ < x ∧ x ≤ (B.term k).x₁) := fun c => hx (this.2 ⟨hk, c⟩)
      simp only [hx, false_and, ite_false]
      split_ifs <;> omega
  · have c : (shiftT B x T).cost = (B.across x).cost + (bumpsT B x (B.across x).val T).cost := rfl
    rw [c]
    exact Nat.add_le_add c4 (a3.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ c3) 1))

/-- The first name. -/
theorem rises_spec (hB : B.Good I cand M d e κ t r W) (hN : B.N ≤ n) : ∀ (L : List ℤ) (T : Table σ) (u : ℤ → ℤ), TIs B I T u → (∀ x ∈ L, d < x ∧ x ≤ e) →
    TIs B I (risesT B L T).val (fun y => u y + (L.countP fun x => decide (x ≤ y) : ℕ)) ∧ (risesT B L T).cost ≤ L.length * (1 + (κ + (t * (1 + 2 * τ₀ n + κ) + 1))) + 1
  | [], T, u, h, _ => ⟨by simpa [risesT] using h, by simp [risesT]⟩
  | x :: L, T, u, h, hL => by
    obtain ⟨x1, x2⟩ := hL x List.mem_cons_self
    obtain ⟨a1, a2⟩ := shift_spec hB hN h x1 x2
    obtain ⟨b1, b2⟩ := rises_spec hB hN L _ _ a1 fun y hy => hL y (List.mem_cons_of_mem _ hy)
    have e : (fun y => u y + (((x :: L).countP fun x => decide (x ≤ y) : ℕ) : ℤ)) = fun y => (u y + if x ≤ y then 1 else 0) + (L.countP fun x => decide (x ≤ y) : ℕ) := funext fun y => by
      rw [List.countP_cons]; push_cast
      by_cases h : x ≤ y <;> simp [h]; ring
    refine ⟨by rw [e]; exact b1, ?_⟩
    have c : (risesT B (x :: L) T).cost = 1 + ((shiftT B x T).cost + (risesT B L (shiftT B x T).val).cost) := rfl
    rw [c, List.length_cons, Nat.add_mul, one_mul]; omega

/-! ### An output entry -/

/-- `v` is an offer at the terminal `j` for the profile `u`. -/
def Offer (B : Block σ) (cand : ℕ → ℤ → ℤ → ℤ → Prop) (u : ℤ → ℤ) (j v : ℤ) : Prop := ∃ k < B.N, ∃ x a, ((B.term k).x₀ ≤ x ∧ x ≤ (B.term k).x₁) ∧ cand k x j a ∧ v = u x + a

theorem best_spec (hB : B.Good I cand M d e κ t r W) (hN : B.N ≤ n) (h : TIs B I T u) (hu : ∀ x y, d ≤ x → x ≤ e → d ≤ y → y ≤ e → u x - u y ≤ W) {f : Entry} {i : ℤ} (hf : ∀ x, d ≤ x → x ≤ e → (f i x).val = u x ∧ (f i x).cost ≤ κ) {j : ℤ} :
    ∀ (L : List ℕ) (v : Option ℤ), (∀ k ∈ L, k < B.N ∧ (B.term k).z₀ ≤ j ∧ j ≤ (B.term k).z₁) → (∀ c, v = some c → Offer B cand u j c) → let q := bestT B f T i j L v
      ((∀ c, q.val = some c → Offer B cand u j c) ∧ (∀ c, v = some c → ∃ c', q.val = some c' ∧ c ≤ c') ∧ ∀ k ∈ L, ∀ x a, (B.term k).x₀ ≤ x → x ≤ (B.term k).x₁ → cand k x j a → ∃ c', q.val = some c' ∧ u x + a ≤ c') ∧
        q.cost ≤ L.length * (1 + τ₀ n + 2 * κ) + 1 := by
  intro L
  induction L with
  | nil => exact fun v _ hv => ⟨⟨hv, fun c h => ⟨c, h, le_rfl⟩, fun _ h => absurd h List.not_mem_nil⟩, by simp [bestT]⟩
  | cons k L ih =>
    intro v hL hv
    obtain ⟨hk, j1, j2⟩ := hL k List.mem_cons_self
    obtain ⟨G, g1, g2⟩ := h
    obtain ⟨s, s1, s2⟩ := g2 k hk
    obtain ⟨t1, t2⟩ := (table hN g1 hk).1
    have g : (T.get k).val = some s := t1.trans s1
    have b := (hB.term k hk).box
    have c := (hB.inside k hk).1
    obtain ⟨o1, o2, o3⟩ := (hB.term k hk).offer s _ j s2 (fun x y x1 x2 y1 y2 => by have := hu x y (by omega) (by omega) (by omega) (by omega); omega) j1 j2
    obtain ⟨f1, f2⟩ := hf (B.term k).x₀ (by omega) (by omega)
    have step := fun v' => ih v' fun k hk => hL k (List.mem_cons_of_mem _ hk)
    cases ho : ((B.term k).offer s j).val with
    | none =>
      have e : (bestT B f T i j (k :: L) v).val = (bestT B f T i j L v).val ∧ (bestT B f T i j (k :: L) v).cost = 1 + ((T.get k).cost + (((B.term k).offer s j).cost + (bestT B f T i j L v).cost)) := by
        constructor
        · simp only [bestT, val_bind, g, ho]
        · simp only [bestT, cost_bind, g, ho, cost_tick]
      obtain ⟨⟨a1, a2, a3⟩, a4⟩ := step v hv
      intro q
      rw [show q.val = _ from e.1, show q.cost = _ from e.2]
      refine ⟨⟨a1, a2, fun k' hk' x a x1 x2 hc => ?_⟩, by rw [List.length_cons, Nat.add_mul, one_mul]; omega⟩
      rcases List.mem_cons.1 hk' with rfl | hk'
      · obtain ⟨v', h1, -⟩ := o3 x a x1 x2 hc
        rw [ho] at h1; exact absurd h1 (by simp)
      · exact a3 k' hk' x a x1 x2 hc
    | some o =>
      obtain ⟨v', hv'⟩ : ∃ v' : ℤ, v' = (match v with | none => u (B.term k).x₀ + o | some c => max c (u (B.term k).x₀ + o)) := ⟨_, rfl⟩
      have e : (bestT B f T i j (k :: L) v).val = (bestT B f T i j L (some v')).val ∧ (bestT B f T i j (k :: L) v).cost = 1 + ((T.get k).cost + (((B.term k).offer s j).cost + ((f i (B.term k).x₀).cost + (bestT B f T i j L (some v')).cost))) := by
        rw [hv']
        constructor
        · cases v <;> simp only [bestT, val_bind, g, ho, f1]
        · cases v <;> simp only [bestT, cost_bind, val_bind, g, ho, cost_tick, f1]
      have le : u (B.term k).x₀ + o ≤ v' := by rw [hv']; cases v; exacts [le_rfl, le_max_right _ _]
      have off : Offer B cand u j (u (B.term k).x₀ + o) := by
        obtain ⟨x, a, hx, hc, h1⟩ := o2 o ho
        exact ⟨k, hk, x, a, hx, hc, by rw [h1]; ring⟩
      obtain ⟨⟨a1, a2, a3⟩, a4⟩ := step (some v') fun c hc => by
        obtain rfl := Option.some.inj hc
        rw [hv']
        cases v with
        | none => exact off
        | some c =>
          rcases max_choice c (u (B.term k).x₀ + o) with h1 | h1
          · show Offer B cand u j (max c (u (B.term k).x₀ + o)); rw [h1]; exact hv c rfl
          · show Offer B cand u j (max c (u (B.term k).x₀ + o)); rw [h1]; exact off
      obtain ⟨c', c1, c2⟩ := a2 v' rfl
      intro q
      rw [show q.val = _ from e.1, show q.cost = _ from e.2]
      refine ⟨⟨a1, fun c hc => ⟨c', c1, le_trans ?_ c2⟩, fun k' hk' x a x1 x2 hc => ?_⟩, by rw [List.length_cons, Nat.add_mul, one_mul]; omega⟩
      · subst hc; rw [hv']; exact le_max_left _ _
      · rcases List.mem_cons.1 hk' with rfl | hk'
        · obtain ⟨o', h1, h2⟩ := o3 x a x1 x2 hc
          obtain rfl := Option.some.inj (ho.symm.trans h1)
          exact ⟨c', c1, by omega⟩
        · exact a3 k' hk' x a x1 x2 hc

/-- **An output entry is the maximum of the group.** -/
theorem output_spec (hB : B.Good I cand M d e κ t r W) (hN : B.N ≤ n) (h : TIs B I T u) (hu : ∀ x y, d ≤ x → x ≤ e → d ≤ y → y ≤ e → u x - u y ≤ W) {f : Entry} {i : ℤ} (hf : ∀ x, d ≤ x → x ≤ e → (f i x).val = u x ∧ (f i x).cost ≤ κ) {j : ℤ} (h1 : d ≤ j) (h2 : j ≤ e) :
    (outputT B f T i j).val = mx d j (fun x => u x + M x j) ∧ (outputT B f T i j).cost ≤ κ + (t * (1 + τ₀ n + 2 * κ) + 1) := by
  obtain ⟨c1, c2, c3⟩ := hB.ends j h1 h2
  obtain ⟨⟨a1, -, a3⟩, a4⟩ := best_spec hB hN h hu hf (j := j) (B.ends j).val none (fun k hk => (c1 k).1 hk) fun c hc => absurd hc (by simp)
  obtain ⟨x, x1, x2, x3⟩ := mx_mem (f := fun x => u x + M x j) h1
  obtain ⟨k, hk, hx, hc⟩ := hB.covered x j x1 x2 h2
  obtain ⟨c', e1, e2⟩ := a3 k ((c1 k).2 ⟨hk, (hB.offers k hk x j _ hc).1⟩) x _ hx.1 hx.2 hc
  have v : (outputT B f T i j).val = c' := by
    show (bestT B f T i j (B.ends j).val none).val.getD 0 = c'
    rw [e1]; rfl
  refine ⟨?_, ?_⟩
  · rw [v]
    refine le_antisymm ?_ (x3 ▸ e2)
    obtain ⟨k', hk', y, a, hy, hc', h'⟩ := a1 c' e1
    have o := hB.offers k' hk' y j a hc'
    have := (hB.inside k' hk').1
    have := le_mx (f := fun x => u x + M x j) (show d ≤ y by omega) o.2.1
    beta_reduce at this
    omega
  · show (B.ends j).cost + ((bestT B f T i j (B.ends j).val none).cost + 0) ≤ _
    have := Nat.mul_le_mul_right (1 + τ₀ n + 2 * κ) c2
    omega

end RangeLIS.Curve.Low
