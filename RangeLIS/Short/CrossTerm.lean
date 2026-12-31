import RangeLIS.Short.CrossBox
import RangeLIS.Short.CellsRight

/-!
# Short proof: one term of a crossing unit is right at all dates

**Paper:** `sec:sizes`, lem:units (c), (d); eq:quota for the parts.

`sits_low`, `sits_snd`, `sits_fst`: the parts of a rectangle satisfy the hypotheses of their contracts; `cell_good`: then the term is right (`TermView.Good`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Sel (Marks)
open RangeLIS.Curve (full feas_full)
open RangeLIS.Curve.Ind (Truth Place)
open Pass (Term)

variable {W : Truth} {r : Life} {E : Env} {t : Term} {ps : List PaperText.Below.Pt} {B Lw : SMaker} {h k ω₁ ω₂ K ω ωc K' : ℕ} {c : Cell}

/-- The lives of a low rectangle (as in `LowClaims`). -/
def LowP (h : ℕ) (W : Truth) (r : Life) : Prop := r.G.src = [] ∧ (r.G.I.d < r.G.mid ∧ r.G.mid ≤ r.G.I.e) ∧ InUnit h W r ∧ (1 ≤ r.G.x ∧ r.G.Z.length ≤ r.G.N.S ^ 2 * r.G.x) ∧
  ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → transAt W r.G.I D r.G.I.d r.G.I.e ≤ (5 * Curve.Sample.bins W.n * r.G.N.S * r.G.N.g * r.G.x : ℕ)

/-- **What is given for a crossing unit** and its two suppliers. -/
structure Station' (W : Truth) (E : Env) (h ω₁ ω₂ K : ℕ) (B Lw : SMaker) (r : Life) : Prop where
  ok : r.Ok W E
  src : r.G.src = []
  mid : r.G.I.d < r.G.mid ∧ r.G.mid ≤ r.G.I.e
  size : r.G.x = sizeOf r.G.N.S r.G.Z.length
  unit : InUnit h W r
  legs : LegClaims E ω₁ K h B
  lows : LowClaims E ω₂ K h Lw
  one : 1 ≤ ω₁ ∧ 1 ≤ ω₂ ∧ 1 ≤ K

/-- The dates after `k` commands. -/
theorem Life.Right.dates' (H : r.Right W) (hk : k ≤ r.cs.length) : r.G.I.D₀ ≤ r.saved k ∧ r.saved k ≤ r.date k ∧ r.date k ≤ r.now :=
  ⟨(H.saved_le k).1, (H.saved_le k).2, (Clock.date_now H hk).2⟩

section
variable (H : Station' W E h ω₁ ω₂ K B Lw r) (hb : InUnitBox r t)
include H hb

/-- A part with fewer points and fewer events is in the unit, too. -/
theorem in_unit {G : Given} (e1 : G.N = r.G.N) (e2 : G.x = r.G.x) (e3 : G.Z.length ≤ r.G.Z.length) (e4 : G.I.D₀ = r.G.I.D₀) (e5 : ∀ u D, (G.I.own W u D).length = seen W r.G.I u D t.X₀ t.C₁) (hk : k ≤ r.cs.length) :
    InUnit h W (partLife W r G k) := by
  obtain ⟨d1, d2, d3⟩ := H.ok.right.dates' hk
  constructor
  · show (G.I.own W G.I.D₀ (r.date k)).length ≤ lifetime W.n G.N.S G.x
    rw [e5, e4, e1, e2]
    exact ((seen_le _ _ _ _ _).trans (own_mono W _ (d1.trans d2) d3)).trans H.unit.1
  · show Cap G.N.g G.N.S h ((G.Z.length + G.N.g - 1) / G.N.g + lifetime W.n G.N.S G.x)
    rw [e1, e2]
    exact cap_mono H.unit.2 (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _)

theorem low_len : (lowG r.G t).Z.length ≤ r.G.Z.length := List.length_filter_le _ _

theorem sits_low (low : ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → transAt W r.G.I D t.X₀ t.C₁ ≤ (5 * Curve.Sample.bins W.n * r.G.N.S * r.G.N.g * r.G.x : ℕ)) : Sits W E (LowP h) r (lowG r.G t) where
  ok := H.ok
  fits := low_fits H.ok hb
  cond k hk := by
    have hx := hb.x; have hm := hb.mid
    refine ⟨rfl, ⟨show t.X₀ < t.C₀ by omega, hb.c⟩, in_unit H hb rfl rfl (low_len H hb) rfl (seen_box hb.lo hb.hi) hk, ?_, fun D d1 d2 => ?_⟩
    · exact ⟨(unit_of H.ok H.size H.unit.1).x1, (low_len H hb).trans (unit_of H.ok H.size H.unit.1).mass⟩
    · have : transAt W (boxPlace r.G.I t) D t.X₀ t.C₁ = transAt W r.G.I D t.X₀ t.C₁ := trans_box H.ok.truth hb.lo hb.hi H.ok.right.place.slab.2.1 le_rfl le_rfl
      have key := low D d1 (d2.trans (H.ok.right.dates' hk).2.2)
      rw [← this] at key
      exact key

variable (few : 2 * r.G.N.g * ps.length ≤ r.G.N.S) (m : Marks r.G.I.a r.G.I.b 1 (bare ps).W (bare ps).mk') (up : ps.Pairwise fun p q => p.2 < q.2) (inside : ∀ p ∈ ps, t.X₀ < p.2 ∧ p.2 ≤ t.C₁)
include few m up inside

theorem sits_snd : Sits W E (InUnit h) r (sndG r.G t ps) := ⟨H.ok, snd_fits H.ok hb few m up inside, fun _ hk => in_unit H hb rfl rfl (low_len H hb) rfl (seen_box hb.lo hb.hi) hk⟩

theorem sits_fst : Sits W E (InUnit h) r (fstG r.G t ps) := ⟨H.ok, fst_fits H.ok hb few m up inside, fun _ hk => in_unit H hb rfl rfl (by
  show ((lowG r.G t).Z.map _).reverse.length ≤ _
  rw [List.length_reverse, List.length_map]; exact low_len H hb) rfl (seen_turn H.ok hb) hk⟩
end

/-- The legs of a layer as the view shows them. -/
def layerV (B : SMaker) (W : Truth) (r : Life) (t : Term) (k : ℕ) (ps : List PaperText.Below.Pt) : LayerView :=
  ⟨ps.toArray, (chairAt B W r (fstG r.G t ps) k).side.mirror ps.length W.n, (chairAt B W r (sndG r.G t ps) k).side⟩

theorem termAt_low (l : c.layers = none) : termAt B Lw W r k c = ⟨c.box, false, .ord (chairAt Lw W r (lowG r.G c.box) k).side, c.rows, c.count, c.points⟩ := by
  unfold termAt CellSt.view cellAt; simp only [l]

theorem termAt_high {ls : List (List PaperText.Below.Pt)} (l : c.layers = some ls) : termAt B Lw W r k c = ⟨c.box, false, .high (ls.map (layerV B W r c.box k)), c.rows, c.count, c.points⟩ := by
  unfold termAt CellSt.view cellAt; simp only [l, List.map_map]
  congr 3

/-- Density speaks only of the pivots. -/
theorem dense_ps {I : Place} {D : ℕ} {f : List PaperText.Below.Pt → LayerView} (hf : ∀ ps, (f ps).ps = ps.toArray) {ls : List (List PaperText.Below.Pt)} (d : Dense W I (ls.map bare) t D) : Dense W I (ls.map f) t D := by
  have e : ∀ ps, (f ps).at_ W I D = (bare ps).at_ W I D := fun ps => by
    unfold LayerView.at_ LayerView.mk' LayerView.W; rw [hf]; rfl
  intro x z hx hz
  have := d x z hx hz
  rw [List.countP_map, List.length_map] at this ⊢
  have key : ∀ g g' : List PaperText.Below.Pt → Pass.Layer, g = g' → Curve.Text.L W.n ^ 3 * (by classical exact ls.countP fun ps => decide (¬ (g' ps).Hits (transAt W I D) x z)) ≤ ls.length →
      Curve.Text.L W.n ^ 3 * (by classical exact ls.countP fun ps => decide (¬ (g ps).Hits (transAt W I D) x z)) ≤ ls.length := fun g g' q h => by subst q; exact h
  exact key (fun ps => (f ps).at_ W I D) (fun ps => (bare ps).at_ W I D) (funext e) this

/-- The numbers of a finished and of an unfinished part. -/
theorem numbers {F : Prop} [Decidable F] {ω K ω' K' g a : ℕ} (h1 : ω + 3 ≤ ω') (h2 : K + 3 ≤ K') (e : ℕ) : (if F then ω else K) + 3 ≤ (if F then ω' else K') ∧
    (if F then ω else K * g) * e ≤ (if F then ω' else K' * g) * e ∧ (if F then ω else K * K * a) * e ≤ (if F then ω' else K' * K' * a) * e := by
  have hK : K ≤ K' := by omega
  split_ifs
  · exact ⟨h1, Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩
  · exact ⟨h2, Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK), Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hK hK))⟩

open Classical in
/-- **The two legs of a layer.** -/
theorem layer_good (H : Station' W E h ω₁ ω₂ K B Lw r) (hb : InUnitBox r t) (few : 2 * r.G.N.g * ps.length ≤ r.G.N.S) (m : Marks r.G.I.a r.G.I.b 1 (bare ps).W (bare ps).mk') (up : ps.Pairwise fun p q => p.2 < q.2)
    (inside : ∀ p ∈ ps, t.X₀ < p.2 ∧ p.2 ≤ t.C₁) (hω : ω₁ + 3 ≤ ω) (hK : K + 3 ≤ K') (hk : k ≤ r.cs.length) :
    (layerV B W r t k ps).Good W r.G.I (r.saved k) (r.date k) ω (if r.fin k then ω else K') (if r.fin k then ω else K' * r.G.N.g) (if r.fin k then ω else K' * K' * r.G.N.g ^ 2) (r.fin k) t (seen W r.G.I (r.saved k) (r.date k) t.X₀ t.C₁) := by
  have w : (layerV B W r t k ps).W = (ps.length : ℤ) := by show (ps.toArray.size : ℤ) = _; rw [List.size_toArray]
  have w' : (bare ps).W = (ps.length : ℤ) := w
  have mk : ∀ p : ℤ, 1 ≤ p → p ≤ ps.length → ∃ (i : ℕ) (hi : i < ps.length), p = i + 1 ∧ (bare ps).mk' p = ps[i] := fun p h1 h2 =>
    ⟨(p - 1).toNat, by omega, by omega, by obtain ⟨i, rfl⟩ : ∃ i : ℕ, p = i + 1 := ⟨(p - 1).toNat, by omega⟩; simpa using bare_get (ps := ps) (i := i) (by omega)⟩
  have ins : ∀ p : ℤ, 1 ≤ p → p ≤ ps.length → t.X₀ < ((bare ps).mk' p).2 ∧ ((bare ps).mk' p).2 ≤ t.C₁ := fun p h1 h2 => by
    obtain ⟨i, hi, -, e⟩ := mk p h1 h2; rw [e]; exact inside _ (List.getElem_mem hi)
  have cl : ∀ p : ℤ, 1 ≤ p → p ≤ ps.length → r.G.I.a ≤ ((bare ps).mk' p).1 ∧ ((bare ps).mk' p).1 ≤ r.G.I.b := fun p h1 h2 => m.col p h1 (by rw [w']; exact h2)
  obtain ⟨n1, n2, n3⟩ := numbers (F := r.fin k) (g := r.G.N.g) (a := r.G.N.g ^ 2) hω hK (seen W r.G.I (r.saved k) (r.date k) t.X₀ t.C₁)
  obtain ⟨o1, o2, o3⟩ := H.one
  have hb' := hb
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb'
  refine ⟨m, fun p q h1 hpq h2 => ?_, fun p h1 h2 => ins p h1 (by rwa [w] at h2), ?_, ?_⟩
  · rw [w] at h2
    obtain ⟨i, hi, e1, e2⟩ := mk p h1 (by omega)
    obtain ⟨j, hj, e3, e4⟩ := mk q (by omega) h2
    show ((bare ps).mk' p).2 < ((bare ps).mk' q).2
    rw [e2, e4]; exact List.pairwise_iff_getElem.1 up i j hi hj (by omega)
  · have g := chair_good (k := k) (B := fun r => 1 + r.G.Z.length + r.G.N.g * (r.G.src.length + 1)) H.legs (G := fstG r.G t ps) (fun u u' e => legs_flat e _ _) o1 o3 (sits_fst H hb few m up inside) hk
    dsimp only at g
    rw [seen_turn H.ok hb] at g
    have g := g.mirror (w := ps.length) (n := W.n)
    have sn : ((r.G.sd.n : ℕ) : ℤ) = W.n := by rw [H.ok.right.seed]; rfl
    have ln : (fstG r.G t ps).src.length = ps.length := by show (ps.reverse.map _).length = _; rw [List.length_map, List.length_reverse]
    have i1 : (fstG r.G t ps).i₀ = 1 := rfl
    have i2 : (fstG r.G t ps).I.e = (W.n : ℤ) - t.X₀ := by rw [← sn]; rfl
    have i3 : (fstG r.G t ps).I.d = (W.n : ℤ) - t.C₁ := by rw [← sn]; rfl
    rw [w]
    refine Side.Good.congr' (g.cut (a := t.X₀) (b := t.X₁) (c := 1) (d := ps.length) (by rw [i2]; omega) (by rw [i3]; omega) (by rw [i1, ln]; omega) (by rw [i1]; omega) (by omega) n1 n2 n3) (fun x p f => ?_) fun x p f => ?_ <;>
      · obtain ⟨⟨f1, f2⟩, f3, f4⟩ : (t.X₀ ≤ x ∧ x ≤ t.X₁) ∧ 1 ≤ p ∧ p ≤ (ps.length : ℤ) := by have := feas_full.1 f; omega
        exact first_mirror H.ok hb f3 f4 ⟨(cl p f3 f4).2, (ins p f3 f4).2⟩ f1
  · have g := chair_good (k := k) (B := fun r => 1 + r.G.Z.length + r.G.N.g * (r.G.src.length + 1)) H.legs (G := sndG r.G t ps) (fun u u' e => legs_flat e _ _) o1 o3 (sits_snd H hb few m up inside) hk
    dsimp only at g
    have se : ((sndG r.G t ps).I.own W (r.saved k) (r.date k)).length = seen W r.G.I (r.saved k) (r.date k) t.X₀ t.C₁ := seen_box hb.lo hb.hi _ _
    rw [se] at g
    rw [w]
    refine Side.Good.congr' (g.cut (a := 1) (b := ps.length) (c := t.C₀) (d := t.C₁) le_rfl (by show (ps.length : ℤ) ≤ 1 + (ps.length : ℤ) - 1; omega) (by show t.X₀ ≤ t.C₀; omega) le_rfl (by omega) ((Nat.le_add_right _ 3).trans n1) n2 n3) (fun p z f => ?_) fun p z f => ?_ <;>
      · obtain ⟨⟨f1, f2⟩, f3, f4⟩ : (1 ≤ p ∧ p ≤ (ps.length : ℤ)) ∧ t.C₀ ≤ z ∧ z ≤ t.C₁ := by have := feas_full.1 f; omega
        exact second_box H.ok.truth hb.lo hb.hi f1 ⟨(cl p f1 f2).1, (ins p f1 f2).1.le⟩ f4

open Classical in
/-- **A rectangle is a right term after each command.** -/
theorem cell_good (H : Station' W E h ω₁ ω₂ K B Lw r) (hc : c.Ok W r ωc) (hω : ω₁ + 3 ≤ ω) (hω₂ : ω₂ + 3 ≤ ω) (hω₃ : ωc ≤ ω) (hK : K + 3 ≤ K') (hk : k ≤ r.cs.length) :
    (termAt B Lw W r k c).Good W r.G.I (r.saved k) (r.date k) ω (if r.fin k then ω else K') (if r.fin k then ω else K' * r.G.N.g) (if r.fin k then ω else K' * K' * r.G.N.g ^ 2) (r.fin k) := by
  have hb := hc.inBox
  obtain ⟨d1, d2, d3⟩ := H.ok.right.dates' hk
  have ho := H.one
  have hb' := hb
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb'
  have box : c.box.In r.G.I.d r.G.I.e ∧ c.box.C₀ ≤ c.box.C₁ := ⟨⟨b1, b2, by omega, by omega, b5⟩, b4⟩
  cases l : c.layers with
  | none =>
    rw [termAt_low l]
    refine ⟨box, b3, fun s e => ?_, fun ls e => (by cases e), fun ls e => (by cases e), ?_, hc.points.2⟩
    · cases e
      obtain ⟨⟨a1, a2⟩, a3⟩ := hc.low l
      have g := chair_good (k := k) (B := fun r => 1 + r.G.Z.length + r.G.N.g ^ 2 * r.G.N.S * r.G.x) H.lows (G := lowG r.G c.box) (fun u u' e => trans_flat e) ho.2.1 ho.2.2 (sits_low H hb a3) hk
      dsimp only at g
      have se : ((lowG r.G c.box).I.own W (r.saved k) (r.date k)).length = seen W r.G.I (r.saved k) (r.date k) c.box.X₀ c.box.C₁ := seen_box hb.lo hb.hi _ _
      rw [se] at g
      obtain ⟨n1, n2, n3⟩ := numbers (F := r.fin k) (g := r.G.N.g) (a := r.G.N.g ^ 2) hω₂ hK (seen W r.G.I (r.saved k) (r.date k) c.box.X₀ c.box.C₁)
      refine Side.Good.congr' (g.cut (a := c.box.X₀) (b := c.box.X₁) (c := c.box.C₀) (d := c.box.C₁) le_rfl (by show c.box.X₁ ≤ c.box.C₀ - 1; omega) le_rfl le_rfl (by omega) ((Nat.le_add_right _ 3).trans n1) n2 n3) (fun x z f => ?_) fun x z f => ?_ <;>
        · obtain ⟨⟨f1, f2⟩, f3, f4⟩ : (c.box.X₀ ≤ x ∧ x ≤ c.box.X₁) ∧ c.box.C₀ ≤ z ∧ z ≤ c.box.C₁ := by have := feas_full.1 f; omega
          exact (trans_box H.ok.truth hb.lo hb.hi H.ok.right.place.slab.2.1 f1 f4).symm
    · show 1 ≤ c.count; unfold Cell.count; rw [l]
  | some ls =>
    rw [termAt_high l]
    refine ⟨box, b3, fun s e => (by cases e), fun ls' e => ?_, fun ls' e => ?_, ?_, hc.points.2⟩
    · cases e
      obtain ⟨m1, m2⟩ := hc.many ls l
      refine ⟨rfl, by rwa [List.length_map], by rw [List.length_map]; omega, fun y hy => ?_, dense_ps (fun _ => rfl) (hc.dense ls l _ d1 (d2.trans d3)), dense_ps (fun _ => rfl) (hc.dense ls l _ (d1.trans d2) d3)⟩
      obtain ⟨ps, hp, rfl⟩ := List.mem_map.1 hy
      obtain ⟨p1, p2, p3, p4⟩ := hc.pivots ls l ps hp
      exact layer_good H hb p1 p2 p3 p4 hω hK hk
    · cases e
      obtain ⟨Λ, -, t1, t2⟩ := hc.thin ls l
      refine ⟨Λ, ⟨t1 _ d1 (d2.trans d3), t1 _ (d1.trans d2) d3⟩, fun y hy => ?_⟩
      obtain ⟨ps, hp, rfl⟩ := List.mem_map.1 hy
      show ps.toArray.size * Λ ≤ _
      rw [List.size_toArray]
      exact (t2 ps hp).trans (Nat.mul_le_mul_right _ hω₃)
    · show 1 + ((ls.map (layerV B W r c.box k)).map fun l => l.ps.size).sum ≤ c.count
      unfold Cell.count; rw [l, List.map_map]
      refine le_of_eq (congrArg _ (congrArg _ (List.map_congr_left fun ps _ => ?_)))
      show ps.toArray.size = _; rw [List.size_toArray]

end RangeLIS.Short
