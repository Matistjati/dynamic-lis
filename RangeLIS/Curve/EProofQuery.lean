import RangeLIS.Curve.EOuterDefs

/-!
# E1, (35): the exterior query is right, and its price

**Paper:** `lem:query`, `lem:assignments`.

`query_right`, `query_price`, from the claims of D1 for the exterior (`Door.Good`, `High4.Priced`).  Also `scanT_spec`: the enumeration of a layer of a small high cell, "This costs `≲ S` by (23)".
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open RangeLIS.BelowHalf.Meet (Mat)

variable {E E' : ℤ → Prop} {f : ℤ → ℤ} {a b o : Option ℤ}

/-! ### Largest values -/

theorem Largest.max (h : Largest E f a) (h' : Largest E' f b) : Largest (fun p => E p ∨ E' p) f (maxO a b) := by
  rcases a with _ | v
  · rcases b with _ | w
    · exact fun p hp => hp.elim (h p) (h' p)
    · exact ⟨h'.1.imp fun p hp => ⟨Or.inr hp.1, hp.2⟩, fun p hp => h'.2 p (hp.resolve_left (h p))⟩
  · rcases b with _ | w
    · exact ⟨h.1.imp fun p hp => ⟨Or.inl hp.1, hp.2⟩, fun p hp => h.2 p (hp.resolve_right (h' p))⟩
    · refine ⟨?_, fun p hp => ?_⟩
      · rcases le_total v w with l | l
        · simpa [max_eq_right l] using h'.1.imp fun p hp => (⟨Or.inr hp.1, hp.2⟩ : (E p ∨ E' p) ∧ f p = w)
        · simpa [max_eq_left l] using h.1.imp fun p hp => (⟨Or.inl hp.1, hp.2⟩ : (E p ∨ E' p) ∧ f p = v)
      · rcases hp with hp | hp
        · exact (h.2 p hp).trans (le_max_left _ _)
        · exact (h'.2 p hp).trans (le_max_right _ _)

theorem Largest.congr (h : Largest E f o) (hE : ∀ p, E p ↔ E' p) : Largest E' f o := by
  have : E = E' := funext fun p => propext (hE p)
  subst this; exact h

theorem Largest.values (h : Largest E f o) : Largest (fun w => ∃ p, E p ∧ f p = w) id o := by
  rcases o with _ | v
  · rintro w ⟨p, hp, -⟩; exact h p hp
  · exact ⟨⟨v, h.1, rfl⟩, by rintro w ⟨p, hp, rfl⟩; exact h.2 p hp⟩

theorem Largest.eq_some {v : ℤ} (h : Largest E id o) (hv : E v) (hle : ∀ w, E w → w ≤ v) : o = some v := by
  rcases o with _ | w
  · exact absurd hv (h v)
  · obtain ⟨⟨p, hp, e⟩, h2⟩ := h
    have a1 := h2 v hv
    have a2 := hle p hp
    simp only [id] at e a1
    rw [Option.some_inj]; omega

theorem single_largest (p : ℤ) : Largest (fun q => q = p) f (some (f p)) := ⟨⟨p, rfl, rfl⟩, by rintro _ rfl; exact le_rfl⟩

/-! ### The loops -/

theorem bestT_val (g : ℕ → Steps (Option ℤ)) (V : ℕ → ℤ → Prop) : ∀ L : List ℕ, (∀ l ∈ L, Largest (V l) id (g l).val) → Largest (fun w => ∃ l ∈ L, V l w) id (bestT g L).val
  | [], _ => by rintro w ⟨l, hl, -⟩; simp at hl
  | l :: L, h => ((h l List.mem_cons_self).max (bestT_val g V L fun m hm => h m (List.mem_cons_of_mem _ hm))).congr fun w => by simp

theorem bestT_cost (g : ℕ → Steps (Option ℤ)) (B : ℕ) : ∀ L : List ℕ, (∀ l ∈ L, (g l).cost ≤ B) → (bestT g L).cost ≤ (B + 1) * L.length + 1
  | [], _ => by simp [bestT]
  | l :: L, h => by
    have h1 := h l List.mem_cons_self
    have h2 := bestT_cost g B L fun m hm => h m (List.mem_cons_of_mem _ hm)
    simp only [bestT, Steps.cost_bind, Steps.cost_tick, Steps.cost_pure, List.length_cons]
    rw [Nat.mul_succ]; omega

theorem sumsT_spec (u v : ℤ → ℤ) : ∀ ps : List ℤ, Largest (fun p => p ∈ ps) (fun p => u p + v p) (sumsT (ps.map u) (ps.map v)).val ∧ (sumsT (ps.map u) (ps.map v)).cost = ps.length + 1
  | [] => ⟨by intro p hp; simp at hp, rfl⟩
  | p :: ps => by
    obtain ⟨h1, h2⟩ := sumsT_spec u v ps
    refine ⟨((single_largest (f := fun p => u p + v p) p).max h1).congr fun q => by simp, ?_⟩
    simp only [List.map_cons, sumsT, Steps.cost_bind, Steps.cost_tick, Steps.cost_pure, List.length_cons, h2]; omega

/-- **The enumeration of one layer**: `≲ 1 + r`.  With (23), `r Λ ≤ M m_C`, `m_C ≤ S²`, `Λ ≥ S`, this is `≲ S`. -/
theorem scanT_spec {A C : ℤ → Steps ℤ} {u v : ℤ → ℤ} {κ : ℕ} : ∀ ps : List ℤ, (∀ p ∈ ps, ((A p).val = u p ∧ (A p).cost ≤ κ) ∧ (C p).val = v p ∧ (C p).cost ≤ κ) →
    Largest (fun p => p ∈ ps) (fun p => u p + v p) (scanT A C ps).val ∧ (scanT A C ps).cost ≤ (2 * κ + 1) * ps.length + 1
  | [], _ => ⟨by intro p hp; simp at hp, by simp [scanT]⟩
  | p :: ps, h => by
    obtain ⟨h1, h2⟩ := scanT_spec ps fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h p List.mem_cons_self
    constructor
    · have := ((single_largest (f := fun p => u p + v p) p).max h1).congr (E' := fun q => q ∈ p :: ps) fun q => by simp
      simpa [scanT, a1, a3] using this
    · simp only [scanT, Steps.cost_bind, Steps.cost_tick, Steps.cost_pure, List.length_cons]
      rw [Nat.mul_succ]; omega

/-! ### One layer of a large cell -/

variable {Q : Door} {G : History} {s S K J q : ℕ} {PC : Term → ℕ} {x j : ℤ}

theorem layerT_spec {C : Term} {l : ℕ} {ps : List ℤ} {A B : Mat} {P : ℕ} (hs : ps.Pairwise (· < ·)) (hm : (Q.marks C l x j).val = ps ∧ (Q.marks C l x j).cost ≤ K * (1 + ps.length))
    (hA : Points (Q.first C l) A (fun x' p => x' = x ∧ p ∈ ps) K P) (hB : Points (Q.second C l) B (fun p j' => j' = j ∧ p ∈ ps) K P) :
    Largest (fun p => p ∈ ps) (fun p => A x p + B p j) (layerT Q C x j l).val ∧ (layerT Q C x j l).cost ≤ 3 * (K + 1) * (1 + ps.length) + 2 * P := by
  obtain ⟨a1, a2⟩ := hA (ps.map fun p => (x, p)) (List.pairwise_map.2 (hs.imp fun h => ⟨le_rfl, h.le⟩)) fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy; exact ⟨rfl, hp⟩
  obtain ⟨b1, b2⟩ := hB (ps.map fun p => (p, j)) (List.pairwise_map.2 (hs.imp fun h => ⟨h.le, le_rfl⟩)) fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy; exact ⟨rfl, hp⟩
  rw [List.map_map] at a1 b1
  rw [List.length_map] at a2 b2
  obtain ⟨c1, c2⟩ := sumsT_spec (fun p => A x p) (fun p => B p j) ps
  have e1 : (Q.first C l (ps.map fun p => (x, p))).val = ps.map fun p => A x p := a1
  have e2 : (Q.second C l (ps.map fun p => (p, j))).val = ps.map fun p => B p j := b1
  constructor
  · simp only [layerT, Steps.val_bind, Steps.val_mapL, hm.1, e1, e2]; exact c1
  · simp only [layerT, Steps.cost_bind, Steps.val_mapL, Steps.cost_mapL, hm.1, e1, e2, c2]
    have := hm.2
    have e : 3 * (K + 1) * (1 + ps.length) = 3 * (K * (1 + ps.length)) + 3 * (1 + ps.length) := by ring
    omega

/-! ### (35) -/

/-- All layers of a high cell: the largest sum is the score. -/
theorem layers_right {ls : List ℕ} {ps : ℕ → List ℤ} {A B : ℕ → Mat} {v : ℤ} (h : Layered ls ps A B x j v) {g : ℕ → Steps (Option ℤ)}
    (hg : ∀ l ∈ ls, Largest (fun p => p ∈ ps l) (fun p => A l x p + B l p j) (g l).val) : (bestT g ls).val.getD 0 = v := by
  have h1 := bestT_val g (fun l w => ∃ p, p ∈ ps l ∧ A l x p + B l p j = w) ls fun l hl => (hg l hl).values
  rw [h1.eq_some (v := v) h.hit (by rintro w ⟨l, hl, p, hp, rfl⟩; exact h.le l hl p hp)]; rfl

namespace Proved

/-- The query is right, if the claims of D1 hold. -/
theorem query_right (h : Q.Good G s S PC K J q) (h1 : G.d ≤ x) (h2 : x ≤ j) (h3 : j ≤ G.e) : (askT Q x j).val = G.T s x j := by
  obtain ⟨-, g, -, -, ho, h4⟩ := h.find x j h1 h2 h3
  unfold askT
  simp only [Steps.val_bind]
  cases hk : (Q.find x j).val.2 with
  | direct => rw [hk] at h4; exact h4.1
  | low =>
    rw [hk] at h4
    have := (h4.2 [(x, j)] (List.pairwise_singleton _ _) fun y hy => by rw [List.mem_singleton.1 hy]; exact ho).1
    simp only [Steps.val_bind, Steps.val_pure, this]; rfl
  | few =>
    rw [hk] at h4
    obtain ⟨-, -, ps, A, B, hL, h5⟩ := h4
    exact layers_right hL fun l hl => (h5 l hl).1
  | high =>
    rw [hk] at h4
    obtain ⟨-, -, -, ps, A, B, hL, h5⟩ := h4
    exact layers_right hL fun l hl => (layerT_spec (hL.sorted l hl) ⟨(h5 l hl).1.1, (h5 l hl).1.2.1⟩ (h5 l hl).2.1 (h5 l hl).2.2).1

/-- (35), with `B` for the records at the births of the generations that are active at the date `s`. -/
theorem query_price_at {e : Epoch} {Ep B : ℕ} (hS : 1 ≤ S) (hJ : 1 ≤ J) (h : (e.door s).Good e.G s S e.PC K J q) (hP : High4.Priced e.G S e.recs e.PC K K Ep) (hr : ∀ g ∈ e.G.V s, (e.recs g.birth).card ≤ S ^ 2 * B)
    (h1 : e.G.d ≤ x) (h2 : x ≤ j) (h3 : j ≤ e.G.e) : (askT (e.door s) x j).cost ≤ 40 * (K + 1) ^ 4 * (1 + q + S / J + Ep * B) := by
  obtain ⟨hf, g, hg, hC, ho, h4⟩ := h.find x j h1 h2 h3
  -- `X` is the factor of the prices of the readings
  obtain ⟨X, hX⟩ : ∃ X, X = K * Ep := ⟨_, rfl⟩
  refine le_trans (b := 40 * (K + 1) ^ 3 * (1 + q + S / J + X * B)) ?_ (by
    have a1 : 1 + q + S / J + X * B ≤ (K + 1) * (1 + q + S / J + Ep * B) := by
      rw [hX]; nlinarith [Nat.zero_le (K * (1 + q + S / J)), Nat.zero_le (Ep * B)]
    calc _ ≤ 40 * (K + 1) ^ 3 * ((K + 1) * (1 + q + S / J + Ep * B)) := Nat.mul_le_mul_left _ a1
      _ = _ := by ring)
  have price : ¬ g.dom.Small → K * e.PC ((e.door s).find x j).val.1 ≤ K * (X * B) := fun hs => by
    have a1 := hP.price s g hg hs _ hC
    have a2 : held (e.recs g.birth) g.dom ≤ S ^ 2 * B := (held_le_card _ _).trans (hr g hg)
    refine Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right (a1.trans ((Nat.mul_le_mul_left _ a2).trans_eq ?_)) (Nat.pow_pos hS (n := 2)))
    rw [hX]; ring
  -- all sums below are at most this one
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + q + S / J + X * B := ⟨_, rfl⟩
  rw [← hZ]
  have y0 : 0 ≤ S / J := Nat.zero_le _
  have hK : 1 ≤ K + 1 := by omega
  have k2 : (K + 1) * (K + 1) ≤ (K + 1) ^ 3 := by calc _ = (K + 1) * (K + 1) * 1 := by ring
                                                    _ ≤ (K + 1) * (K + 1) * (K + 1) := Nat.mul_le_mul_left _ hK
                                                    _ = _ := by ring
  have k1 : K + 1 ≤ (K + 1) ^ 3 := (Nat.le_mul_of_pos_left _ hK).trans k2
  have z1 : 1 ≤ Z := by omega
  have small : ∀ y, y ≤ 20 * (K + 1) ^ 3 → y ≤ 20 * (K + 1) ^ 3 * Z := fun y hy => hy.trans (Nat.le_mul_of_pos_right _ z1)
  unfold askT
  simp only [Steps.cost_bind]
  cases hk : ((e.door s).find x j).val.2 with
  | direct =>
    rw [hk] at h4
    have := h4.2
    have := small (2 * (K + 1)) (by omega)
    simp only
    nlinarith
  | low =>
    rw [hk] at h4
    have a1 := (h4.2 [(x, j)] (List.pairwise_singleton _ _) fun y hy => by rw [List.mem_singleton.1 hy]; exact ho).2
    have a2 := price h4.1
    have a3 : K * (X * B) ≤ (K + 1) ^ 3 * Z := Nat.mul_le_mul (by omega) (by omega)
    have := small (3 * (K + 1)) (by omega)
    simp only [Steps.cost_bind, Steps.cost_pure, List.length_singleton] at a1 ⊢
    nlinarith
  | few =>
    rw [hk] at h4
    obtain ⟨a1, a2, ps, A, B', hL, h5⟩ := h4
    have a3 := bestT_cost (fun l => (e.door s).near ((e.door s).find x j).val.1 l x j) _ _ fun l hl => (h5 l hl).2
    have a4 : (K * (1 + q) + 1) * ((e.door s).layers ((e.door s).find x j).val.1).val.length ≤ (K + 1) ^ 3 * Z := by
      calc _ ≤ ((K + 1) * Z) * (K + 1) := Nat.mul_le_mul (by nlinarith [Nat.zero_le (S / J), Nat.zero_le (X * B)]) (by omega)
        _ = (K + 1) * (K + 1) * Z := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ k2
    have := small (3 * (K + 1)) (by omega)
    simp only [Steps.cost_bind, Steps.cost_pure]
    nlinarith
  | high =>
    rw [hk] at h4
    obtain ⟨a0, a1, a2, ps, A, B', hL, h5⟩ := h4
    have hp := price a0
    have a3 := bestT_cost (layerT (e.door s) ((e.door s).find x j).val.1 x j) (3 * (K + 1) * ((K + 1) * (1 + S / J)) + 2 * (K * (X * B))) _ fun l hl => by
      obtain ⟨⟨b1, b2, b3⟩, b4, b5⟩ := h5 l hl
      refine (layerT_spec (hL.sorted l hl) ⟨b1, b2⟩ b4 b5).2.trans ?_
      have b6 : (ps l).length ≤ K * (1 + S / J) := by
        refine Nat.le_of_mul_le_mul_right (b3.trans ?_) hJ
        have : S < J * (S / J + 1) := Nat.lt_mul_div_succ _ hJ
        calc K * S ≤ K * (J * (S / J + 1)) := Nat.mul_le_mul_left _ this.le
          _ = _ := by ring
      have b7 : 1 + (ps l).length ≤ (K + 1) * (1 + S / J) := by nlinarith [Nat.zero_le (S / J)]
      have := Nat.mul_le_mul_left (3 * (K + 1)) b7
      omega
    have a4 : (3 * (K + 1) * ((K + 1) * (1 + S / J)) + 2 * (K * (X * B)) + 1) * ((e.door s).layers ((e.door s).find x j).val.1).val.length ≤ 6 * (K + 1) ^ 3 * Z := by
      have c1 : (K + 1) * (1 + S / J) ≤ (K + 1) * Z := Nat.mul_le_mul_left _ (by omega)
      have c2 : K * (X * B) ≤ (K + 1) * ((K + 1) * Z) := by
        calc _ ≤ (K + 1) * Z := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ _ := Nat.le_mul_of_pos_left _ hK
      have c3 : 1 ≤ (K + 1) * ((K + 1) * Z) := Nat.mul_pos hK (Nat.mul_pos hK z1)
      calc _ ≤ (6 * ((K + 1) * ((K + 1) * Z))) * (K + 1) := by
            refine Nat.mul_le_mul ?_ (by omega)
            have := Nat.mul_le_mul_left (3 * (K + 1)) c1
            nlinarith
        _ = _ := by ring
    have := small (3 * (K + 1)) (by omega)
    simp only [Steps.cost_bind, Steps.cost_pure]
    nlinarith

/-- **(35)**, `≲ q + S/J + E R`: `q` is the price of a layer of a small high cell, `S/J` of the pivots of a large layer, `E R` of its ordered lists or of the low rectangle; `B` bounds the records, so the ratios are at most `B / S²`. -/
theorem query_price {e : Epoch} {Ep B : ℕ} (hS : 1 ≤ S) (hJ : 1 ≤ J) (h : (e.door s).Good e.G s S e.PC K J q) (hP : High4.Priced e.G S e.recs e.PC K K Ep) (hr : ∀ s, (e.recs s).card ≤ S ^ 2 * B)
    (h1 : e.G.d ≤ x) (h2 : x ≤ j) (h3 : j ≤ e.G.e) : (askT (e.door s) x j).cost ≤ 40 * (K + 1) ^ 4 * (1 + q + S / J + Ep * B) :=
  query_price_at hS hJ h hP (fun _ _ => hr _) h1 h2 h3

end Proved

end RangeLIS.Curve.Rates
