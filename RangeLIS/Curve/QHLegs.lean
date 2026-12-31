import RangeLIS.Curve.QHNear
import RangeLIS.Curve.KPickReads

/-!
# `LegsOk`: one leg of a layer through its adoptions, as T2 wants it

**Paper:** `lem:adoptions`, `lem:edges`.

| text | here |
|---|---|
| "Let `D` be the most recent adoption"; the date of an adoption | `Flank.Good.found`: the search in the log gives the period of a date |
| "At a given date find the actual entries": the profile at the adoption plus the change since then | `Layer.Good.leg_ok`, field `now_`: `Layer.Good.reads` and the points of the screen |
| "For any two dates there screen the difference", "including its endpoint before any renewal" | field `near`: at the end of a period the search gives the next period, and there both dates are the adoption |
| "For each completed interval of `c>0` events" | field `index`: `Layer.Moved`; `c = H` by the clock of the span |
| "Let the maximum interval length be `H ≤ P`" | fields `short`, `allow`: `own_period`; `⌈p/S²⌉ ≤ ⌊hi p/S²⌋ + 1` |
| the events are masks through matrices of increasing differences | field `path`: `legPath` (R5) with `row_dates` |

**`legs_ok : NearOk B → LegsOk B`.**
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Little (Log)
open Comp (highPC)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B D κ : ℕ} {I : Place} {q : Plot} {L : Layer A} {T : ℕ → ℕ} {N : Num} {now : ℕ}

/-- The price of a log with `n` versions. -/
def logC (n : ℕ) : ℕ := Log.price₂.1.unit n 0

/-- **The period of a date**: the search gives the last adoption at or before `s`. -/
theorem Flank.Good.found {fan : ℕ} {F : Flank A} (h : F.Good Z W p k κ₀ B fan T D) {s : ℕ} (h0 : T 0 ≤ s) (h1 : s ≤ D) : let j := (F.log.find s).val
    j ≤ F.log.size ∧ (T j ≤ s ∧ s < T (j + 1)) ∧ (F.log.find s).cost ≤ logC W.n ∧ (F.sinceT s).val = T j ∧ (F.sinceT s).cost ≤ 2 * logC W.n := by
  intro j
  obtain ⟨ver, l⟩ := h.log
  obtain ⟨-, g, -, f, -⟩ := (Log.price₂.2 _ W.n).2 F.log T ver l
  obtain ⟨⟨a1, a2⟩, a3, -⟩ := f s h0
  obtain ⟨b1, b2⟩ := g j a1
  have c1 : T j ≤ s := by
    have := Nat.findGreatest_spec (P := fun i => T i ≤ s) (Nat.zero_le F.log.size) h0
    rw [← a2] at this; exact this
  refine ⟨a1, ⟨c1, ?_⟩, a3, ?_, ?_⟩
  · by_contra c
    have c := not_lt.1 c
    have d := Nat.le_findGreatest (P := fun i => T i ≤ s) ((h.dates.2 _).1 (c.trans h1)) c
    rw [← a2] at d
    exact absurd d (Nat.not_succ_le_self _)
  · unfold Flank.sinceT
    simp only [val_bind, val_pure]
    rw [b1]; rfl
  · unfold Flank.sinceT
    simp only [cost_bind, cost_pure]
    change (F.log.find s).cost + ((F.log.get j).cost + 0) ≤ _
    unfold logC at *
    omega

theorem Layer.Good.version (h : L.Good Z W p k κ₀ B κ I q T D) (two : Bool) : StrictMono T ∧ (∀ i, T i ≤ D ↔ i ≤ (L.side two).log.size) ∧
    ∀ i, T i ≤ D → ∃ v, ((L.side two).log.get i).val = some (T i, v) ∧ ((L.side two).log.get i).cost ≤ logC W.n := by
  obtain ⟨ver, l⟩ := (h.legs two).1.log
  have d := (h.legs two).1.dates.2
  exact ⟨l.mono, d, fun i hi => ⟨ver i, ((Log.price₂.2 _ W.n).2 _ T ver l).2.1 i ((d i).1 hi)⟩⟩

theorem evs_own (hS : Site W I N q now) {u t : ℕ} (h : u ≤ t) : evs (I.seen W q.dom) u t = ((home I q).own W u t).length := hS.seen_sum h

/-- The two readers of the profile at an adoption are one. -/
theorem Layer.Good.read_leg (hS : Site W I N q now) (hW : W.Ok B) (h : L.Good Z W p k κ₀ B κ I q T D) (two : Bool) {m : ℕ} (hm : T m ≤ D) {a b : ℤ} (f : (L.shape q.dom two).Feas a b) :
    let r := (if two then L.readC q.fx (T m) else L.readA q.fx (T m)) a b
    r.val = L.true_ W I q two (T m) a b ∧ r.cost ≤ κ₀ + 1 := by
  have R := h.reads hS hW hm
  have ea : q.fx.I.a = I.a ∧ q.fx.I.b = I.b := by rw [hS.fix]; exact ⟨rfl, rfl⟩
  cases two
  · have := R.first a b f; rw [ea.1] at this; exact this
  · have := R.last a b f; rw [ea.2] at this; exact this

/-- **The events are masks**, for both legs. -/
theorem Layer.Good.leg_masks (hS : Site W I N q now) (hW : W.Ok B) (h : L.Good Z W p k κ₀ B κ I q T D) (two : Bool) {u t : ℕ} (hut : u ≤ t) :
    Path (L.shape q.dom two) (evs (I.seen W q.dom) u t) (L.true_ W I q two u) (L.true_ W I q two t) := by
  have sl : 1 ≤ slope q.fx := by unfold slope; omega
  have P := legPath _ _ _ I.a I.b q.dom.r₁ q.dom.r₂ 0 L.lay.last q.dom.c₁ q.dom.c₂ (slope q.fx) L.lay.pt (row_dates hW hS hut) h.lay.marks sl
  cases two
  · exact P.1
  · exact P.2

/-- **One leg for T2**, from its screens inside the periods. -/
theorem Layer.Good.leg_ok (hS : Site W I N q now) (hW : W.Ok B) (h : L.Good Z W p k κ₀ B κ I q (tms W I q) now) (two : Bool) {K K' Pa : ℕ}
    (near : ∀ i u t, tms W I q i ≤ u → u ≤ t → t ≤ tms W I q (i + 1) → t ≤ now →
      (L.legScreen q.fx two (tms W I q i) u t).Good (L.shape q.dom two) (fun a b => L.true_ W I q two t a b - L.true_ W I q two u a b) K (K * ((home I q).own W u t).length) (K * Pa))
    (hPa : q.per ≤ Pa ∧ 1 ≤ Pa) (hK : K + 2 * logC W.n + κ₀ + κ + 3 ≤ K') :
    (L.leg q.fx two).Good (L.shape q.dom two) (L.true_ W I q two) (I.seen W q.dom) (tms W I q) now K' K' Pa q.per := by
  obtain ⟨-, d2, d3⟩ := hS.dates
  have hD : q.D ≤ W.es.length := d2.trans d3
  have g := (h.legs two).1
  obtain ⟨mono, size, get⟩ := h.version two
  have T0 : ∀ i, tms W I q 0 ≤ tms W I q i := fun i => mono.monotone (Nat.zero_le i)
  refine ⟨mono, fun s h1 h2 => ?_, fun i hi => ?_, fun i hi => ?_, fun s h1 h2 X hX hO => ?_, fun i u t h1 h2 h3 h4 X hX hO => ?_, fun i t h1 h2 h3 => ?_, hPa, fun u t _ h2 _ => h.leg_masks hS hW two h2⟩
  · obtain ⟨-, a, b, -⟩ := g.found h1 h2
    exact ⟨a.1, a.2, b.trans (by omega)⟩
  · obtain ⟨v, a, b⟩ := get i hi
    change (((L.side two).log.get i).val.map Prod.fst).getD 0 = _ ∧ ((L.side two).log.get i).cost + 0 ≤ _
    rw [a]; exact ⟨rfl, by omega⟩
  · have hi' : tms W I q i ≤ now := (mono (Nat.lt_succ_self i)).le.trans hi
    obtain ⟨a1, a2, -⟩ := tms_first hD d3 hi'
    obtain ⟨-, b2, b3⟩ := tms_first hD d3 hi
    have c := b3 _ a1 (mono (Nat.lt_succ_self i))
    have e := Place.loc_add (W := W) (I := home I q) a1 (show tms W I q i ≤ tms W I q (i + 1) from (mono (Nat.lt_succ_self i)).le)
    refine ⟨Nat.pos_of_ne_zero fun z => ?_, ?_⟩
    · rw [evs_own hS (show tms W I q i ≤ tms W I q (i + 1) from (mono (Nat.lt_succ_self i)).le)] at z
      rw [z, b2] at e
      exact absurd e c.ne'
    obtain ⟨ver, l, -, m⟩ := h.moved two
    obtain ⟨-, -, -, X, x1, x2⟩ := m i ((size _).1 hi)
    obtain ⟨y1, y2⟩ := ((Log.price₂.2 _ W.n).2 _ _ ver l).2.1 (i + 1) ((size _).1 hi)
    intro b hb
    obtain ⟨z1, z2⟩ := x2 b hb
    have ev : (L.leg q.fx two).index i b = ((L.side two).log.get (i + 1)) >>= fun v => match v.bind fun v => v.2.index with
      | none => pure none
      | some X => X.testT b := rfl
    rw [ev]
    change (∀ c, (match ((L.side two).log.get (i + 1)).val.bind fun v => v.2.index with
      | none => pure none
      | some X => X.testT b : Steps (Option ℤ)).val = some c ↔ _) ∧ ((L.side two).log.get (i + 1)).cost + (match ((L.side two).log.get (i + 1)).val.bind fun v => v.2.index with
      | none => pure none
      | some X => X.testT b : Steps (Option ℤ)).cost ≤ _
    rw [y1, Option.bind_some, x1]
    refine ⟨z1, ?_⟩
    have : ((L.side two).log.get (i + 1)).cost ≤ logC W.n := y2
    dsimp only
    omega
  · obtain ⟨a0, ⟨a1, a2⟩, -, a3, a4⟩ := g.found h1 h2
    set j := ((L.side two).log.find s).val
    have R := (near j _ s le_rfl a1 a2.le h2).points X hX hO
    obtain ⟨E1, E2⟩ := each_spec (fun x : ℤ × ℤ => (if two then L.readC q.fx (tms W I q j) else L.readA q.fx (tms W I q j)) x.1 x.2) (C := κ₀ + 1) X fun x hx => (h.read_leg hS hW two (a1.trans h2) (hX x hx)).2
    have E3 : X.map (fun x : ℤ × ℤ => ((if two then L.readC q.fx (tms W I q j) else L.readA q.fx (tms W I q j)) x.1 x.2).val) = X.map fun x => L.true_ W I q two (tms W I q j) x.1 x.2 :=
      List.map_congr_left fun x hx => (h.read_leg hS hW two (a1.trans h2) (hX x hx)).1
    rw [E3] at E1
    have ev : (L.leg q.fx two).now s X = ((L.side two).sinceT s) >>= fun π => (traverseL (fun x : ℤ × ℤ => (if two then L.readC q.fx π else L.readA q.fx π) x.1 x.2) X) >>= fun a =>
      ((L.legScreen q.fx two π π s).points X) >>= fun g => zipT (fun a g : ℤ => a + g) a g := rfl
    obtain ⟨Q1, Q2⟩ := zipT_spec (fun a g : ℤ => a + g) (X.map fun x => L.true_ W I q two (tms W I q j) x.1 x.2) (X.map fun x => L.true_ W I q two s x.1 x.2 - L.true_ W I q two (tms W I q j) x.1 x.2)
    rw [ev]
    simp only [val_bind, cost_bind, a3, E1, R.1, Q1]
    refine ⟨?_, ?_⟩
    · rw [List.zipWith_map, List.zipWith_self]
      exact List.map_congr_left fun x _ => by ring
    · have R2 := R.2
      rw [List.length_map] at Q2
      generalize X.length = n at *
      have : K' * (n + 1 + Pa) ≥ (K + 2 * logC W.n + κ₀ + κ + 3) * (n + 1 + Pa) := Nat.mul_le_mul_right _ hK
      have : (K + 2 * logC W.n + κ₀ + κ + 3) * (n + 1 + Pa) = K * (n + 1) + K * Pa + (κ₀ + 1 + 1) * (n + 1) + (n + 1) + 2 * logC W.n * (n + 1) + κ * (n + 1) + (2 * logC W.n + κ₀ + κ + 3) * Pa := by ring
      have : 2 * logC W.n ≤ 2 * logC W.n * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
  · have h0 : tms W I q 0 ≤ u := (T0 i).trans h1
    obtain ⟨a0, ⟨a1, a2⟩, -, a3, a4⟩ := g.found h0 (h2.trans h4)
    set j := ((L.side two).log.find u).val
    have ij : i < j + 1 := mono.lt_iff_lt.1 (h1.trans_lt a2)
    have R := (near j u t a1 h2 (h3.trans (mono.monotone ij)) h4).test X hX hO
    have ev : (L.leg q.fx two).near u t X = ((L.side two).sinceT u) >>= fun π => (L.legScreen q.fx two π u t).test X := rfl
    rw [ev]
    simp only [val_bind, cost_bind, a3]
    refine ⟨R.1, R.2.1.trans ?_, ?_⟩
    · rw [evs_own hS h2]; exact Nat.mul_le_mul_right _ (by omega)
    · have R2 := R.2.2
      generalize X.length = n at *
      have : K' * (n + 1 + Pa) ≥ (K + 2 * logC W.n) * (n + 1 + Pa) := Nat.mul_le_mul_right _ (by omega)
      have : (K + 2 * logC W.n) * (n + 1 + Pa) = K * (n + 1) + K * Pa + 2 * logC W.n * (n + 1) + 2 * logC W.n * Pa := by ring
      have : 2 * logC W.n ≤ 2 * logC W.n * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
  · rw [evs_own hS h1]; exact own_period hD (h3.trans d3) h1 h2

/-- `⌈p / S²⌉ ≤ ⌊hi p / S²⌋ + 1`. -/
theorem per_high (hS : Site W I N q now) (h1 : 1 ≤ N.S) (h2 : 1 ≤ N.hi) : q.per ≤ highPC N q.p + 1 := by
  have fN : q.fx.N = N := by rw [hS.fix]
  have s : 0 < N.S ^ 2 := Nat.pow_pos h1
  show (q.p + q.fx.N.S ^ 2 - 1) / q.fx.N.S ^ 2 ≤ N.hi * q.p / N.S ^ 2 + 1
  rw [fN, ← Nat.add_div_right _ s]
  refine Nat.div_le_div_right ?_
  have := Nat.le_mul_of_pos_left q.p h2
  omega

/-- **`LegsOk` from `NearOk`.** -/
theorem legs_ok {B : ℕ} (hN : NearOk B) : LegsOk B := by
  obtain ⟨e₀, hN⟩ := hN
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨b₁, hN⟩ := hN e he
  obtain ⟨b₂, hC⟩ : Mild fun n K => (2 * bits n) ^ b₁ * K ^ b₁ + 2 * logC n + K + (2 * bits n) ^ e * K ^ e + 3 :=
    ((((mild_power b₁).add ((Mild.const 2).mul (Mild.unit _ (Mild.const 0)))).add Mild.self).add (mild_power e)).add (Mild.const 3)
  refine ⟨max b₁ b₂, fun p st k κ₀ K K₁ K' A Z W I q now E L hL two => ?_⟩
  have big := E.big
  have hn := E.truth.2
  have L1 : 1 ≤ (2 * bits p.n) ^ max b₁ b₂ := Nat.pow_pos (by have := one_le_bits p.n; omega)
  have K1 : 1 ≤ K₁ := (L1.trans big.read.1).trans big.read.2
  have le := ((hC p.n K₁ K1).trans (pow_up K1 (le_max_right b₁ b₂))).trans big.up
  beta_reduce at le
  have sm : small W e ≤ (2 * bits p.n) ^ e * K₁ ^ e := by unfold small; rw [hn]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos K1)
  have S1 : 1 ≤ st.N.S := by rw [big.place.num.same.1]; exact big.par.one.1
  have H1 : 1 ≤ st.N.hi := by have := big.place.num.high; omega
  refine hL.leg_ok E.site E.truth.1 two (K := (2 * bits p.n) ^ b₁ * K₁ ^ b₁) (fun i u t h1 h2 h3 h4 => hN p st k κ₀ K K₁ _ A Z W I q now (E.low (le_max_left b₁ b₂)) L hL two i u t h1 h2 h3 h4) ⟨per_high E.site S1 H1, Nat.succ_pos _⟩ ?_
  have := big.read.2
  rw [hn]
  omega

end RangeLIS.Curve.Ind.Tall
