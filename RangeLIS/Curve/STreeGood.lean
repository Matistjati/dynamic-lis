import RangeLIS.Curve.STreeStep
import RangeLIS.Curve.SProgGood

/-!
# S5, (9): a screen with a small price for each box

**Paper:** `lem:compress`, `lem:patch-list`.  `thinScreen_good` belongs to `lem:compress`.

**`thinScreen_good`**: a screen that costs `κ (m + 1) + ρ` on `m` boxes, with at most `φ` flags, gives a screen that costs `thinκ e (m + 1) + thinρ e κ φ ρ`, still with at most `φ` flags.  With `κ` about the number `d` of factors, `φ = C`, `ρ = P` and `e` about `log n` this is (9): "`≲ 1 + b + d (1 + C) + P`".
"In particular `P` is never multiplied by `d` in this conversion."

**`longScreen_good`**: S4 and S5 together, for the product.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open Steps

variable {r₀ r₁ c₀ c₁ : ℤ} {D : Mat} {Q : Screen} {κ φ ρ e : ℕ}

/-- The price for each box. -/
def thinκ (e : ℕ) : ℕ := (e + 1) * (e + 1) + 2 * (e + 1) + 20

/-- The price of one call: `e + 1` depths with at most `2 φ + 1` hulls, and the final batch. -/
def thinρ (e κ φ ρ : ℕ) : ℕ := (e + 1) * (κ * (2 * φ + 2) + ρ + 16 * φ + 13) + 2 * (κ * ((e + 1) * φ + 1) + ρ)

theorem thinT_spec (hQ : Q.Good (full r₀ r₁ c₀ c₁) D κ φ ρ) (he : 2 * (r₁ - r₀) + 2 * (c₁ - c₀) + 1 ≤ 2 ^ e) {L : List Box} (hL : ∀ b ∈ L, b.In (full r₀ r₁ c₀ c₁)) (o : Ordered L) :
    List.Forall₂ (Final D) L (thinT Q e L).val ∧ (thinT Q e L).val.countP Option.isNone ≤ φ ∧ (thinT Q e L).cost + 2 * (L.length + 1) ≤ thinκ e * (L.length + 1) + thinρ e κ φ ρ := by
  obtain ⟨p1, p2, p3, p4⟩ := pack_spec L (fun b hb => (hL b hb).1) o
  obtain ⟨p5, p6⟩ := pack_length hL o he
  have ek : thinκ e * (L.length + 1) = (e + 1) * (2 * (L.length + 1)) + (e + 1) * (e + 1) * (L.length + 1) + 20 * (L.length + 1) := by unfold thinκ; ring
  simp only [thinT, val_bind, cost_bind, val_lenL, cost_lenL]
  generalize (packT L).val = K at *
  by_cases h0 : K.length = 0
  · have : L = [] := by rw [← p1, List.length_eq_zero_iff.1 h0]; rfl
    subst this
    simp only [h0, if_true, val_pure, cost_pure]
    refine ⟨List.Forall₂.nil, Nat.zero_le _, ?_⟩
    rw [ek]
    simp only [List.length_nil] at *
    omega
  · simp only [h0, if_false, val_bind, cost_bind]
    -- the tree
    have root : Depth (full r₀ r₁ c₀ c₁) L.length φ (e + 1) [⟨K, K.length⟩] := by
      refine ⟨fun t ht => ?_, fun t ht => ?_, List.pairwise_singleton _ _, by simpa using p5, by simp⟩
      · obtain rfl := List.mem_singleton.1 ht
        exact ⟨fun h => h0 (by dsimp only at h; rw [h]; rfl), rfl, p3.imp fun h => h.1, fun x hx => hL _ (p2 x hx).1⟩
      · obtain rfl := List.mem_singleton.1 ht
        have : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
        dsimp only; omega
    have a1 := batch_ok (turn := depthT Q) (glue := fun _ => appendL) (Ok := BunchAns D) (Inv := Depth (full r₀ r₁ c₀ c₁) L.length φ) (fun L h => by
        cases L with
        | nil => rfl
        | cons t L =>
          have h1 := h.short t List.mem_cons_self; have h2 := h.ok t List.mem_cons_self
          have h3 := h2.len
          have : t.items.length ≠ 0 := fun e => h2.some (List.length_eq_zero_iff.1 e)
          norm_num at h1; omega) (fun d L _ h => ⟨(depth_step hQ h).1, (depth_step hQ h).2.1⟩) (e + 1) _ root
    have a2 := (batch_cost (turn := depthT Q) (Inv := Depth (full r₀ r₁ c₀ c₁) L.length φ) (fun d L _ h => ⟨(depth_step hQ h).2.2.1, (depth_step hQ h).2.1⟩) (e + 1) _ root).2
    have a3 := batch_meas bare (fun a b => (List.countP_append (l₁ := a) (l₂ := b)).le) (turn := depthT Q) (Inv := Depth (full r₀ r₁ c₀ c₁) L.length φ) (fun d L _ h => ⟨(depth_step hQ h).2.2.2, (depth_step hQ h).2.1⟩) (e + 1) _ root
    generalize batchT (depthT Q) (fun _ => appendL) (e + 1) [⟨K, K.length⟩] = A at a1 a2 a3 ⊢
    obtain ⟨a, ha⟩ : ∃ a, A.val = [a] := by
      obtain ⟨a, u, -, h, ha⟩ := List.forall₂_cons_left_iff.1 a1
      exact ⟨a, by rw [ha, List.forall₂_nil_left_iff.1 h]⟩
    rw [ha] at a1 a3
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true] at a1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at a3
    simp only [ha, List.headD_cons]
    obtain ⟨b1, b2⟩ := a1
    have al : a.length = K.length := by rw [← List.length_map (f := Prod.fst), b1]
    have mk : ∀ x ∈ a, x.1 ∈ K := fun x hx => by have := List.mem_map_of_mem (f := Prod.fst) hx; rwa [b1] at this
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := finish_spec hQ (A := a) (fun x hx => hL _ (p2 _ (mk x hx)).1) (by
      have : K.Pairwise (fun x y : Pack => Before x.1 y.1) := p3.imp fun h => h.1
      rw [show K = a.map Prod.fst from b1.symm] at this
      exact (List.pairwise_map (f := Prod.fst) (R := fun x y : Pack => Before x.1 y.1)).1 this) b2
    rw [b1] at f1
    generalize finishT Q a = F at f1 f2 f3 f4 ⊢
    have fl : F.val.length = K.length := by rw [← List.length_map (f := Prod.fst), f1]
    obtain ⟨u1, u2, u3⟩ := unpack_spec (A := Final D) F.val f2 fun x hx hn => by
      have h1 : x.1 ∈ K := by have := List.mem_map_of_mem (f := Prod.fst) hx; rwa [f1] at this
      have h2 := (f2 x hx).2 hn
      rcases (p2 _ h1).2.2 with h | h
      · exact h
      · rw [h] at h2; cases h2
    rw [f1, p1] at u1 u3
    refine ⟨u1, u2.trans f3, ?_⟩
    -- the price
    have m1 : κ * (bare a + 1) ≤ κ * ((e + 1) * φ + 1) := Nat.mul_le_mul le_rfl (by omega)
    have m2 : (e + 1) * (2 * L.length + 5 * (2 * φ + 1) + 2 + (κ * (2 * φ + 2) + ρ) + 3 * (2 * φ + 1) + 3) = (e + 1) * (2 * L.length) + (e + 1) * (κ * (2 * φ + 2) + ρ + 16 * φ + 13) := by ring
    have m3 : (e + 1) * (2 * (L.length + 1)) = (e + 1) * (2 * L.length) + (e + 1) * 2 := by ring
    have m4 : (e + 1) * (e + 1) * (L.length + 1) = (e + 1) * (e + 1) * L.length + (e + 1) * (e + 1) := by ring
    rw [m2] at a2
    rw [ek, m3, m4, thinρ]
    rw [al] at f4
    rw [fl] at u3
    omega

/-- **S5, (9).**  The price for each box no longer depends on `κ`. -/
theorem thinScreen_good (hQ : Q.Good (full r₀ r₁ c₀ c₁) D κ φ ρ) (he : 2 * (r₁ - r₀) + 2 * (c₁ - c₀) + 1 ≤ 2 ^ e) : (thinScreen Q e).Good (full r₀ r₁ c₀ c₁) D (thinκ e) φ (thinρ e κ φ ρ) := by
  constructor
  · intro L hL o
    have hB : ∀ b ∈ L.map (fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box)), b.In (full r₀ r₁ c₀ c₁) := fun b hb => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      refine ⟨⟨le_rfl, le_rfl⟩, fun p j ⟨⟨h1, h2⟩, h3, h4⟩ => ?_⟩
      obtain rfl : p = x.1 := le_antisymm h2 h1
      obtain rfl : j = x.2 := le_antisymm h4 h3
      exact hL x hx
    obtain ⟨h1, -, h3⟩ := thinT_spec hQ he hB (List.pairwise_map.2 o)
    rw [List.length_map] at h3
    have h4 := forall₂_maps h1
    have hl := h4.length_eq
    simp only [thinScreen, val_bind, cost_bind, val_mapL, cost_mapL, ← hl]
    refine ⟨?_, by omega⟩
    clear h1 h3 hl hB hL o
    generalize (thinT Q e (L.map fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box))).val = A at h4
    induction h4 with
    | nil => rfl
    | @cons x v L A h _ ih =>
      rw [List.map_cons, List.map_cons, ih]
      cases v with
      | none => have := h.2 rfl; simp [Box.isPoint] at this
      | some c => rw [Option.getD_some, h.1 c rfl x.1 x.2 ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩]
  · intro L hL o
    obtain ⟨h1, h2, h3⟩ := thinT_spec hQ he hL o
    exact ⟨h1.imp fun _ _ h => h.1, h2, by change (thinT Q e L).cost ≤ _; omega⟩

/-! ### S4 and S5 together -/

variable {ν : Type} [Inhabited ν] {W : Walker ν} {f : ℕ → Factor} {n : ℕ} {S : Shape} {D' : Bool → Mat} {can : Bool → ℤ × ℤ → ℕ → ℤ} {Note : ℕ → Bool → ℤ → ℤ → ν → Prop} {N : ℕ → ℕ} {κp : ℕ} {τ : ℕ → ℕ}

/-- **The screen of a product, for lists of any length**: `prodκ` is about the number of factors, and it is multiplied by the number of flags only. -/
theorem longScreen_good (hf : ∀ k < n, (f k).Good) (hD : Value f n D') (gS : S.Good) (hS : ∀ i j, Joined f n i j ↔ S.Feas i j) (hc : ∀ x, S.Row x → c₀ ≤ S.adm x) {K : ℕ} (hK : Masks S K (gap D')) (he : S.hi - S.lo ≤ 2 ^ e)
    (hW : W.Good f n S D' can Note N κ ρ τ κp) {g : ℕ} (hg : 2 * (S.hi - 1 - S.lo) + 2 * (S.stop - 1 - c₀) + 1 ≤ 2 ^ g) :
    (thinScreen (prodScreen W n e) g).Good (rect S c₀) (wide S (gap D')) (thinκ g) ((∑ k ∈ Finset.range n, N k) + 2 * K) (thinρ g (prodκ n e κ κp) ((∑ k ∈ Finset.range n, N k) + 2 * K) (prodρ n ρ τ)) :=
  thinScreen_good (prodScreen_good hf hD gS hS hc hK he hW) hg

end RangeLIS.Curve
