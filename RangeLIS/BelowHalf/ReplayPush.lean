module

public import RangeLIS.BelowHalf.ReplayCapture

/-!
# Part 9: one phase of a low term, with its average cost

* `Low.turn_spec`: the reflected family, and the change `dq` of `q`; nothing is done if the point is above the divider.
* `Low.leads`: one edit of `fwd` together with `dq` is one entry of the log. No piece of `fwd` is installed anew here, so its ticket goes to the version that the next entry starts from.
* `Low.pot`: the potential: ages of `rot` over `T`, ages of `fwd` over `⌈T/2⌉`, and for every logged phase its part of the next capture.
* **`Low.push_spec`**: the invariant holds again, and `steps + potential after ≤ potential before + Low.rate`.
* `Low.Is.idle`: a phase with no point in the span.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open Piece (Turns)
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Point → List Point → Prop} {n T D Q κ g : ℕ}
  {X Y l c w : ℤ} {N N' M M' : Past} {𝓕 𝓕' : Set Frame} {Z Z' : List Point} {z : Point} {up : Bool}

/-- A family with one source at the left border needs no waves from inside. -/
theorem Family.Is.no_inner {x₀ X lo hi l : ℤ} {R : Family ρ γ ν} (H : R.Is V n T x₀ X lo hi N 𝓕 [(x₀, l)] Z) {u : ℤ} : ∀ s ∈ R.slabs, s.a < u → u ≤ s.b →
    Changes hi s.b Z Z' (inside s.a s.b [(x₀, l)]) [] := fun s hs _ _ =>
  Changes.nil fun p hp => Or.inl (by rw [List.mem_singleton.1 hp]; exact (H.path.between s hs).1)

theorem Low.Is.idle {L : Low ρ γ τ ν} (H : L.Is V n T D X Y l c w N M 𝓕 𝓕' Z) (hcw : c ≤ w) (hN : Passes 𝓕 z N N') (hM : Passes 𝓕' (turnP X Y z) M M')
    (hz : ¬ (l < z.2 ∧ z.2 ≤ w)) : L.Is V n T D X Y l c w N' M' 𝓕 𝓕' Z :=
  ⟨⟨H.axes, H.fwd.idle hN fun h => hz h.2, H.rot.idle hM (by simp only [turnP]; omega), H.young⟩, H.count, H.ages, H.log⟩

/-- **The reflected family.** -/
theorem Low.turn_spec (G : K.Good V cov n T κ) (F : Low.Fits n T D κ X Y l c w) (W : Low.Day cov n T Q X Y l c w N M 𝓕 𝓕' Z) (W' : Low.Day cov n T Q X Y l c w N' M' 𝓕 𝓕' Z')
    (hM : Passes 𝓕' (turnP X Y z) M M') (ht : Turns up z Z Z') (hx : 0 < z.1 ∧ z.1 ≤ X) (hy : l < z.2) {L : Low ρ γ τ ν} (H : L.Half V n T X Y l c w N M 𝓕 𝓕' Z)
    (hg : L.rot.slabs.length = g) : let b : Steps (Family ρ γ ν × List Wave) := if z.2 ≤ c then L.rot.push K T (turnP X Y z) up [] else pure (L.rot, [])
    let dq := Low.turnsW Y l c b.val.2
    (b.val.1.Is V n T 0 X (Y - c) (Y - l) M' 𝓕' [(0, Y - c)] (lowTurn X Y l c Z') ∧ (∀ s ∈ b.val.1.slabs, s.age < T) ∧ b.val.1.slabs.length = g) ∧
      (∀ t, l ≤ t → qOf X c Z' t = qOf X c Z t + dq.at t) ∧
      b.cost + fresh κ T 1 g * ages b.val.1.slabs / T ≤ 5 * κ * (T + 2 * (g + 1)) + fresh κ T 1 g * (ages L.rot.slabs + 1) / T := by
  intro b dq
  by_cases hz : z.2 ≤ c
  · have hb : b = L.rot.push K T (turnP X Y z) up [] := if_pos hz
    obtain ⟨a1, a2, a3, a4, a5⟩ := Family.push_spec G W.rot W'.rot hM F.log H.rot H.young (by simpa using G.pos.2)
      (lowTurn_turns ht W.fwd.good.sorted W'.fwd.good.sorted hx ⟨hy, hz⟩) (by simp only [turnP]; omega) (by simp only [turnP]; omega) H.rot.no_inner
    rw [← hb] at a1 a2 a3 a4 a5
    simp only [List.length_singleton, hg] at a5
    refine ⟨⟨a1, a2, a3.trans hg⟩, ?_, account_div G.pos.2 a5⟩
    obtain ⟨e, es, e1, e2, e3⟩ : ∃ e es, (∀ j, Y - c ≤ j → j ≤ Y - l → strip (lowTurn X Y l c Z') 0 X (Y - c) j = strip (lowTurn X Y l c Z) 0 X (Y - c) j + e.at j) ∧ es = [] ∧ b.val.2 = e :: es := by
      generalize b.val.2 = r at a4
      cases a4 with
      | cons h t => cases t; exact ⟨_, [], h, rfl, rfl⟩
    intro t h
    have hd : dq = Low.turnW Y l c e := by simp only [dq, e3, Low.turnsW]
    rw [hd]; exact qOf_turned e1 h
  · have hb : b = pure (L.rot, []) := if_neg hz
    have hq := lowTurn_off (X := X) (Y := Y) (l := l) ht (not_le.1 hz)
    have hd : dq = Wave.none := by simp only [dq, hb, val_pure, Low.turnsW]
    refine ⟨?_, fun t h => ?_, ?_⟩
    · simp only [hb, val_pure]
      refine ⟨?_, H.young, hg⟩
      rw [hq]; exact H.rot.idle hM (by simp only [turnP]; omega)
    · rw [hd, at_none, add_zero]
      by_cases h2 : t ≤ c
      · rw [← qOf_turn Z' X Y h h2, ← qOf_turn Z X Y h h2, hq]
      · rw [qOf_zero _ _ (by omega), qOf_zero _ _ (by omega)]
    · simp only [hb, val_pure, cost_pure]
      have : fresh κ T 1 g * ages L.rot.slabs / T ≤ fresh κ T 1 g * (ages L.rot.slabs + 1) / T := Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
      omega

/-- **One edit is one entry of the log.** -/
theorem Low.leads (hZ : Sorted Z) (hZ' : Sorted Z') {R : Family ρ γ ν} {r : Family ρ γ ν × Option (γ × τ) × List Wave} {A : List (Slab γ)} {s s' : Slab γ} {B : List (Slab γ)} {t : τ}
    {ps : List Point} (H : R.Is V n T 0 X l w N 𝓕 ps Z) (E : Edited V n T 0 X l w N' 𝓕 ps z Z Z' R r A s s' B t) {dq : Wave}
    (hq : ∀ t, l ≤ t → qOf X c Z' t = qOf X c Z t + dq.at t) : Entry.Leads V l l w ⟨dq, z.1, s'.ver, t⟩ (Low.now X l c w Z R) (Low.now X l c w Z' r.1) := by
  have hf : s'.frame l w = s.frame l w := by simp only [Slab.frame, E.same.1, E.same.2.1]
  have hs : s'.seg l w Z' = ⟨(s.seg l w Z).a, (s.seg l w Z).b, s'.ver, (s.frame l w).box Z'⟩ := by simp only [Slab.seg, hf, E.same.1, E.same.2.1]
  have seg : ∀ ss : List (Slab γ), (∀ a ∈ ss, a ∈ A ∨ a ∈ B) → ss.map (Slab.seg l w Z') = ss.map (Slab.seg l w Z) := fun ss h => List.map_congr_left fun a ha => by
    simp only [Slab.seg, E.others a (h a ha)]
  refine ⟨⟨qOf_falls hZ X c l w, qOf_falls hZ' X c l w⟩, fun t h _ => hq t h, fun p hp => ?_, A.map (Slab.seg l w Z), s.seg l w Z, B.map (Slab.seg l w Z), (s.frame l w).box Z',
    ⟨by simp [Low.now, E.old], ?_⟩, ⟨fun a ha => ?_, E.here.2⟩, E.tick, ?_⟩
  · obtain ⟨q, q1, rfl⟩ := List.mem_map.1 hp
    exact (H.slabs q q1).live
  · simp only [Low.now, E.new, List.map_append, List.map_cons, hs, seg A fun a h => Or.inl h, seg B fun a h => Or.inr h]
  · obtain ⟨q, q1, rfl⟩ := List.mem_map.1 ha
    exact E.before q q1
  · rw [← hs]; exact (E.good.slabs s' (by rw [E.new]; simp)).live

/-- The potential, with the part `S` of a capture for every logged phase. -/
def Low.pot (κ T g S : ℕ) (L : Low ρ γ τ ν) : ℕ := fresh κ T 1 g * ages L.rot.slabs / T + fresh κ T 1 g * ages L.fwd.slabs / ((T + 1) / 2) + L.count * S

/-- The steps of one phase on average. -/
def Low.rate (κ n T D g Q : ℕ) : ℕ := 5 * κ * (T + 2 * (g + 1)) + 4 * κ * (T + 2 * (g + 1)) + (fresh κ T 1 g / T + 1) + (fresh κ T 1 g / ((T + 1) / 2) + 1) +
  ((sweepCost κ n g Q + g + κ + 2) / D + 1)

theorem div_add_one_le (C a m : ℕ) : C * (a + 1) / m ≤ C * a / m + (C / m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 := Nat.lt_mul_div_succ (C * a) hm
    have h2 := Nat.lt_mul_div_succ C hm
    have h3 : C * (a + 1) / m < C * a / m + 1 + (C / m + 1) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_add m, Nat.mul_succ C a]; omega)
    omega

/-- **One phase with its point in the span.** -/
theorem Low.push_spec (G : K.Good V cov n T κ) (F : Low.Fits n T D κ X Y l c w) (W : Low.Day cov n T Q X Y l c w N M 𝓕 𝓕' Z) (W' : Low.Day cov n T Q X Y l c w N' M' 𝓕 𝓕' Z')
    (hN : Passes 𝓕 z N N') (hM : Passes 𝓕' (turnP X Y z) M M') (ht : Turns up z Z Z') (hx : 0 < z.1 ∧ z.1 ≤ X) (hy : l < z.2 ∧ z.2 ≤ w) {L : Low ρ γ τ ν}
    (H : L.Is V n T D X Y l c w N M 𝓕 𝓕' Z) (hg : L.fwd.slabs.length = g ∧ L.rot.slabs.length = g) : let r := L.push K T D z up
    let S := (sweepCost κ n g Q + g + κ + 2) / D + 1
    r.val.Is V n T D X Y l c w N' M' 𝓕 𝓕' Z' ∧ (r.val.fwd.slabs.length = g ∧ r.val.rot.slabs.length = g) ∧
      r.cost + r.val.pot κ T g S ≤ L.pot κ T g S + Low.rate κ n T D g Q := by
  obtain ⟨D1, D2⟩ := F.half
  have hl : L.fwd.lines.length = 1 := by have := congrArg List.length H.fwd.srcs; simpa using this
  have young : ∀ s ∈ L.fwd.slabs, s.age < T := fun s hs => by have := H.ages s hs; have := H.count; omega
  obtain ⟨⟨b1, b2, b3⟩, b4, b5⟩ := Low.turn_spec G F W W' hM ht hx hy.1 H.toHalf hg.2
  obtain ⟨A, s, s', B, t, E, f1⟩ := Family.edit_spec G W.fwd W'.fwd hN F.log H.fwd young ht hx hy H.fwd.no_inner
  obtain ⟨g1, g2, g3⟩ := E.ages
  rw [hl, hg.1, show (1 + 1 : ℕ) = 2 from rfl] at f1
  generalize hb : (if z.2 ≤ c then L.rot.push K T (turnP X Y z) up [] else pure (L.rot, []) : Steps (Family ρ γ ν × List Wave)) = b at *
  generalize hd : (Low.turnsW Y l c b.val.2) = dq at *
  have hE := Low.leads W.fwd.good.sorted W'.fwd.good.sorted H.fwd E b4
  generalize hf : L.fwd.edit K z up [] = f at *
  have hl' : f.val.1.slabs.length = g := g2.trans hg.1
  have e1 := div_add_one_le (fresh κ T 1 g) (ages L.rot.slabs) T
  have e2 := div_add_one_le (fresh κ T 1 g) (ages L.fwd.slabs) ((T + 1) / 2)
  have half : Low.Half V n T X Y l c w N' M' 𝓕 𝓕' Z' { L with fwd := f.val.1, rot := b.val.1, log := ⟨dq, z.1, s'.ver, t⟩ :: L.log, count := L.count + 1 } := ⟨H.axes, E.good, b1, b2⟩
  have hn := H.count
  by_cases c1 : D ≤ L.count + 1
  · obtain ⟨p1, ⟨-, p2, p3, p4⟩, p5⟩ := Low.capture_spec G F W' half (g3 T young) hl'
    generalize hC : Low.capture K T { L with fwd := f.val.1, rot := b.val.1, log := ⟨dq, z.1, s'.ver, t⟩ :: L.log, count := L.count + 1 } = P at *
    simp only [H.axes.1, H.axes.2.1, H.axes.2.2.1, H.axes.2.2.2] at hC
    have hval : (L.push K T D z up).val = P.val := by
      by_cases h : z.2 ≤ c <;> simp only [h, ↓reduceIte] at hb <;>
        simp only [h, Low.push, H.axes.1, H.axes.2.1, H.axes.2.2.1, H.axes.2.2.2, val_bind, hb, hf, E.ticket, hd, c1, ↓reduceIte, hC]
    have hcost : (L.push K T D z up).cost = b.cost + (f.cost + P.cost) := by
      by_cases h : z.2 ≤ c <;> simp only [h, ↓reduceIte] at hb <;>
        simp only [h, Low.push, H.axes.1, H.axes.2.1, H.axes.2.2.1, H.axes.2.2.2, val_bind, cost_bind, hb, hf, E.ticket, hd, c1, ↓reduceIte, hC]
    simp only [hval, hcost]
    refine ⟨p1, ⟨p2, by rw [p3]; exact b3⟩, ?_⟩
    simp only [Low.pot, p3, p4, zero_mul, add_zero, Low.rate, g1] at p5 ⊢
    -- the logged phases have paid for the capture
    have hD : L.count + 1 = D := by omega
    have pay : sweepCost κ n g Q + g + κ + 2 ≤ (L.count + 1) * ((sweepCost κ n g Q + g + κ + 2) / D + 1) := by
      rw [hD]; have := Nat.lt_mul_div_succ (sweepCost κ n g Q + g + κ + 2) D1; omega
    rw [Nat.add_mul, Nat.one_mul] at pay
    generalize L.count * ((sweepCost κ n g Q + g + κ + 2) / D + 1) = u1 at *
    generalize (sweepCost κ n g Q + g + κ + 2) / D = u2 at *
    omega
  · have hval : (L.push K T D z up).val = { L with fwd := f.val.1, rot := b.val.1, log := ⟨dq, z.1, s'.ver, t⟩ :: L.log, count := L.count + 1 } := by
      by_cases h : z.2 ≤ c <;> simp only [h, ↓reduceIte] at hb <;>
        simp only [h, Low.push, H.axes.1, H.axes.2.1, H.axes.2.2.1, H.axes.2.2.2, val_bind, hb, hf, E.ticket, hd, c1, ↓reduceIte, val_pure]
    have hcost : (L.push K T D z up).cost = b.cost + f.cost := by
      by_cases h : z.2 ≤ c <;> simp only [h, ↓reduceIte] at hb <;>
        simp only [h, Low.push, H.axes.1, H.axes.2.1, H.axes.2.2.1, H.axes.2.2.2, val_bind, cost_bind, hb, hf, E.ticket, hd, c1, ↓reduceIte, cost_pure, add_zero]
    simp only [hval, hcost]
    obtain ⟨M₀, m1, m2, m3⟩ := H.log
    refine ⟨⟨half, ⟨by simp [hn.1], by simp only; omega⟩, fun p hp => ?_, M₀, ⟨_, m1, hE⟩, m2, m3⟩, ⟨hl', b3⟩, ?_⟩
    · exact lt_of_le_of_lt (g3 ((T + 1) / 2 + L.count) H.ages p hp) (by simp only; omega)
    · simp only [Low.pot, Low.rate, g1, Nat.add_mul, Nat.one_mul]
      generalize L.count * ((sweepCost κ n g Q + g + κ + 2) / D + 1) = u1 at *
      omega

end RangeLIS.BelowHalf.Route
