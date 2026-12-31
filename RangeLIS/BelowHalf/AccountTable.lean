module

public import RangeLIS.BelowHalf.FrameSpec

/-!
# Range LIS with both operations below `√n`: from the table of prices to the contract of a term

A term has pieces, each with its *age* (own phases since its installation), and one local clock (phases of the span since the last capture). The proof on paper pays

| when | steps, times one unit |
|---|---|
| a phase in the span | `T` |
| the restart of a piece, after at least `T / 2` own phases | `T ^ 2` |
| a capture, after `D` phases of the span | `R W` |

* `Ticks`: how one phase moves the clocks. **`Ticks.pays`**: with the potential `2 T · ages + T · loc` a phase costs at most `4 T` on average. So the charging sets of the proof on
  paper (disjoint phases for successive payments) are a potential here, and the bound holds for every prefix.
* **`TermPrices.good`**: a kind of terms with these prices satisfies `TermGood`, so parts 7 and 8 may prove `TermPrices` and never speak of potentials.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps
open Scale (side)

variable {a c : ℕ}

/-! ### Clocks -/

/-- `ages`: the own phases of all pieces together, each since its last installation. `loc`: the phases of the span since the last capture. -/
structure Clocks where
  ages : ℕ
  loc : ℕ

/-- One phase of the span, with `r` restarts and `m` captures. -/
structure Ticks (R r m : ℕ) (k k' : Clocks) : Prop where
  ages : k'.ages + r * (T⟮R⟯ / 2) ≤ k.ages + 1
  loc : k'.loc + m * D⟮R⟯ ≤ k.loc + 1

/-- What the phases since the last payments have put aside; `u` is one unit. -/
def Clocks.pot (u R : ℕ) (k : Clocks) : ℕ := u * ((2 * k.ages + k.loc) * T⟮R⟯)

theorem Ticks.pays {R r m u cost : ℕ} {k k' : Clocks} (hR : 2 ≤ R) (he : Even R) (h : Ticks R r m k k')
    (hc : cost ≤ u * (T⟮R⟯ + r * T⟮R⟯ ^ 2 + m * (R * W⟮R⟯))) : cost + k'.pot u R ≤ k.pot u R + 4 * u * T⟮R⟯ := by
  obtain ⟨h1, h2⟩ := h
  have half : 2 * (T⟮R⟯ / 2) = T⟮R⟯ := (Scale.half_T hR he).1
  have a1 : r * T⟮R⟯ ^ 2 + 2 * k'.ages * T⟮R⟯ ≤ 2 * (k.ages + 1) * T⟮R⟯ := by
    calc _ = (k'.ages * 2 + r * T⟮R⟯) * T⟮R⟯ := by ring
      _ = 2 * (k'.ages + r * (T⟮R⟯ / 2)) * T⟮R⟯ := by
        have : r * T⟮R⟯ = 2 * (r * (T⟮R⟯ / 2)) := by rw [Nat.mul_left_comm, half]
        rw [this]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
  have a2 : m * (R * W⟮R⟯) + k'.loc * T⟮R⟯ ≤ (k.loc + 1) * T⟮R⟯ := by
    calc _ = (k'.loc + m * D⟮R⟯) * T⟮R⟯ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h2
  unfold Clocks.pot
  calc _ ≤ u * (T⟮R⟯ + r * T⟮R⟯ ^ 2 + m * (R * W⟮R⟯)) + u * ((2 * k'.ages + k'.loc) * T⟮R⟯) := Nat.add_le_add_right hc _
    _ = u * (T⟮R⟯ + (r * T⟮R⟯ ^ 2 + 2 * k'.ages * T⟮R⟯) + (m * (R * W⟮R⟯) + k'.loc * T⟮R⟯)) := by ring
    _ ≤ u * (T⟮R⟯ + 2 * (k.ages + 1) * T⟮R⟯ + (k.loc + 1) * T⟮R⟯) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-! ### The table -/

/-- **The table for one kind of terms**, with clocks in place of a potential. -/
structure TermPrices (O : TermOps) (Inv : Ctx a c → ℕ → ℕ → Entry → O.State → Clocks → Prop) (k : Kind) (K e : ℕ) : Prop where
  build : ∀ (C : Ctx a c) (s : ℕ) (en : Entry), s ≤ C.zs.length → Born C s en → en.term.kind = k → let r := O.build C.env en
    Inv C s s en r.val ⟨0, 0⟩ ∧ r.cost ≤ unit K e C.n * (en.pts.length + side C.n * W⟮side C.n⟯)
  keep : ∀ (C : Ctx a c) (s t : ℕ) (en : Entry) (x : O.State) (w : Clocks), Inv C s t en x w → s ≤ t → t < s + E⟮side C.n⟯ → (h : t < C.zs.length) →
    ¬ en.term.Sees C.zs[t].head.2 → Inv C s (t + 1) en x w
  edit : ∀ (C : Ctx a c) (s t : ℕ) (en : Entry) (x : O.State) (w : Clocks), Inv C s t en x w → s ≤ t → t < s + E⟮side C.n⟯ → (h : t < C.zs.length) → en.term.Sees C.zs[t].head.2 →
    let r := O.edit C.env x C.zs[t].head C.zs[t].fill
    ∃ (w' : Clocks) (restarts captures : ℕ), Inv C s (t + 1) en r.val w' ∧ Ticks (side C.n) restarts captures w w' ∧
      r.cost ≤ unit K e C.n * (T⟮side C.n⟯ + restarts * T⟮side C.n⟯ ^ 2 + captures * (side C.n * W⟮side C.n⟯))
  ask : ∀ (C : Ctx a c) (s t : ℕ) (en : Entry) (x : O.State) (w : Clocks), Inv C s t en x w → s ≤ t → t ≤ C.zs.length → ∀ i j, en.term.Has i j → let r := O.ask C.env x i j
    r.val = C.H t i j ∧ r.cost ≤ unit K e C.n * T⟮side C.n⟯

theorem unit_four (K e n : ℕ) : unit (4 * K) e n = 4 * unit K e n := by unfold unit; ring

/-- **Prices give the contract**, with four times the constant. -/
theorem TermPrices.good {O : TermOps} {Inv : Ctx a c → ℕ → ℕ → Entry → O.State → Clocks → Prop} {k : Kind} {K e : ℕ} (h : TermPrices O Inv k K e) :
    TermGood O (fun C s t en x φ => ∃ w, Inv C s t en x w ∧ φ = w.pot (unit K e C.n) (side C.n)) k (4 * K) e where
  build C s en hs hb hk := by
    obtain ⟨h1, h2⟩ := h.build C s en hs hb hk
    refine ⟨⟨_, h1, by simp [Clocks.pot]⟩, h2.trans (Nat.mul_le_mul_right _ ?_)⟩
    rw [unit_four]; omega
  keep C s t en x φ hx hs hE ht see := by
    obtain ⟨w, hw, e⟩ := hx
    exact ⟨w, h.keep C s t en x w hw hs hE ht see, e⟩
  edit C s t en x φ hx hs hE ht see := by
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨w', r, m, h1, h2, h3⟩ := h.edit C s t en x w hw hs hE ht see
    exact ⟨_, ⟨w', h1, rfl⟩, by rw [unit_four]; exact h2.pays (Scale.two_le_side _) (Scale.even_side _) h3⟩
  ask C s t en x φ hx hs ht i j hij := by
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨h1, h2⟩ := h.ask C s t en x w hw hs ht i j hij
    refine ⟨h1, h2.trans (Nat.mul_le_mul_right _ ?_)⟩
    rw [unit_four]; omega

end RangeLIS.BelowHalf.Frame
