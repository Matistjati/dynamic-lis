import RangeLIS.Short.QueryPast

/-!
# lem:query: one term

**Paper:** `lem:query`: "Then the answer in a high term is the largest offer of its `Q ≲ 1` layers."

* `RecOk`: what is said of the record of a term: the selectors are right for the legs at a date `u₀`, and the finished periods lead from `u₀` to the last save `u`.
* **`best_layers`**: the largest offer of all layers; **`high_ok`**: this is the score, if the term is dense.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open Pass (Term)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve (Exact Masks full)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Rates (Largest maxO Selector Built)
open RangeLIS.Curve.Text (L)

variable {b : ℕ} {W : Truth} {I : Place} {t : Term} {ω ℓ : ℕ}

/-- One layer with its selector, for the legs at the date `u₀`. -/
structure LayOk (W : Truth) (I : Place) (t : Term) (ω ℓ u₀ : ℕ) (l : LayerView) (b : LayerView × Selector) : Prop where
  ps : b.1.ps = l.ps
  fst : Curve.Entry.Reads b.1.fst.old (full t.X₀ t.X₁ 1 l.W) (l.at_ W I u₀).fl ω
  snd : Curve.Entry.Reads b.1.snd.old (full 1 l.W t.C₀ t.C₁) (l.at_ W I u₀).sl ω
  sel : ℓ < l.ps.size → Built (geoOf t l.W) (ht l) (l.at_ W I u₀).fl (l.at_ W I u₀).sl W.n b.2.m b.2.low b.2.up

/-- **The record of a term** with the layers `ls`, and the finished periods `Hs` until the date `u`; all of them after the date `v`. -/
def RecOk (W : Truth) (I : Place) (t : Term) (ω ℓ v u : ℕ) (ls : List LayerView) (lays : List (LayerView × Selector)) (Hs : List (List LayerView)) : Prop :=
  ∃ u₀, v ≤ u₀ ∧ List.Forall₂ (LayOk W I t ω ℓ u₀) ls lays ∧ Past W I t ω (ls.map LayerView.ps) u₀ u Hs

/-- The price of one layer, with `c` events in the finished periods. -/
def oneC (n ω ℓ κ c φ ρ : ℕ) : ℕ := (2 * κ + 2 * ω + 4) * (ℓ + 1) + 2 * ρ + (4 * (c + 1) + layerC n (2 * L n) ω κ c φ ρ) + 1

theorem best_layers (hW : W.Ok b) (hI : I.Ok W) (box : t.In I.d I.e ∧ t.C₀ ≤ t.C₁) (sep : t.X₁ < t.C₀) (hω : 1 ≤ ω) {u D κ cφ cρ k u₀ c : ℕ} {fin : Prop} {x z : ℤ} (hx : t.X₀ ≤ x ∧ x ≤ t.X₁) (hz : t.C₀ ≤ z ∧ z ≤ t.C₁) (hc : u - u₀ ≤ c) :
    ∀ (ls : List LayerView) (lays : List (LayerView × Selector)) (Hs : List (List LayerView)), (∀ l ∈ ls, l.Good W I u D ω κ cφ cρ fin t k) → List.Forall₂ (LayOk W I t ω ℓ u₀) ls lays → Past W I t ω (ls.map LayerView.ps) u₀ u Hs →
      Largest (fun v => ∃ l ∈ ls, ∃ p, Fit l x z p ∧ (l.at_ W I D).fl x p + (l.at_ W I D).sl p z = v) id (bestLayerT ℓ (2 * L W.n) t x z ls lays Hs).val ∧
        (bestLayerT ℓ (2 * L W.n) t x z ls lays Hs).cost ≤ ls.length * oneC W.n ω ℓ κ c (cφ * k) (cρ * k) + 1
  | [], [], _, _, .nil, _ => ⟨(by rintro v ⟨l, hl, -⟩; exact absurd hl List.not_mem_nil), (by simp [bestLayerT])⟩
  | l :: ls, b' :: lays, Hs, hg, .cons hb hbs, hp => by
    obtain ⟨i1, i2⟩ := best_layers hW hI box sep hω hx hz hc ls lays (Hs.map List.tail) (fun l' hl => hg l' (List.mem_cons_of_mem _ hl)) hbs (past_tail hp)
    have g := hg l List.mem_cons_self
    have few := hp.dates.2
    obtain ⟨o, ho⟩ : ∃ o, o = (if l.ps.size ≤ ℓ then smallT l x z else largeT (2 * L W.n) t l b' (Hs.map fun h => h.headD l) x z) := ⟨_, rfl⟩
    have key : Largest (Fit l x z) (fun p => (l.at_ W I D).fl x p + (l.at_ W I D).sl p z) o.val ∧ o.cost ≤ (2 * κ + 2 * ω + 4) * (ℓ + 1) + 2 * (cρ * k) + (2 * (c + 1) + layerC W.n (2 * L W.n) ω κ c (cφ * k) (cρ * k)) := by
      rw [ho]
      split_ifs with s
      · obtain ⟨s1, s2⟩ := small_ok hx hz g.fst.old g.snd.old g.fst.diff g.snd.diff
        refine ⟨s1, s2.trans ?_⟩
        have := Nat.mul_le_mul_left (2 * κ + 2 * ω + 4) (Nat.succ_le_succ s)
        simp only [Nat.succ_eq_add_one] at this
        omega
      · have W1 : 1 ≤ l.W := by unfold LayerView.W; omega
        have pv := LayerView.Good.piv g
        have room := room_ok hI pv box sep
        have two : 2 * (l.W - 1) + 2 ≤ 2 ^ (2 * L W.n) := by
          have h1 := Curve.Text.lt_L W.n
          have h2 : 2 ^ L W.n ≤ 2 ^ (2 * L W.n) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h3 : ((64 * (W.n + 2) : ℕ) : ℤ) ≤ ((2 ^ (2 * L W.n) : ℕ) : ℤ) := by exact_mod_cast h1.trans h2
          have h4 := room.r
          simp only [geoOf] at h4
          push_cast at h3
          omega
        obtain ⟨tA, tC⟩ := told_head (d := l) hp
        have up : ∀ {S : BelowHalf.Meet.Shape} {B₀ B₁ : Mat} {ts : List Curve.BoxTest}, Told S B₀ B₁ ω (u - u₀) ts → Told S B₀ B₁ ω c ts := fun ⟨Ds, a, e, f⟩ => ⟨Ds, a, e.trans hc, f⟩
        obtain ⟨s1, s2⟩ := large_ok (Λ := (transAt W I u₀ t.X₀ t.C₁).toNat) hω hx hz hb.ps W1 (geo_ok pv box sep) (scores_ok hW hI pv box sep (Int.self_le_toNat _)) room (hb.sel (by omega)) two hb.fst hb.snd
          (up tA) (up tC) g.fst.diff g.snd.diff
        rw [List.length_map] at s2
        exact ⟨s1, s2.trans (by omega)⟩
    have e1 : (bestLayerT ℓ (2 * L W.n) t x z (l :: ls) (b' :: lays) Hs).val = maxO o.val (bestLayerT ℓ (2 * L W.n) t x z ls lays (Hs.map List.tail)).val := by
      rw [ho]; simp only [bestLayerT, val_bind, val_mapL, val_pure]; split_ifs <;> rfl
    have e2 : (bestLayerT ℓ (2 * L W.n) t x z (l :: ls) (b' :: lays) Hs).cost = 1 + ((Hs.length + 1) + ((Hs.length + 1) + (o.cost + (bestLayerT ℓ (2 * L W.n) t x z ls lays (Hs.map List.tail)).cost))) := by
      rw [ho]; simp only [bestLayerT, val_bind, cost_bind, cost_tick, cost_mapL, val_mapL, val_pure, cost_pure, add_zero]; split_ifs <;> simp only [val_bind, cost_bind, cost_pure, add_zero]
    rw [e1, e2]
    constructor
    · refine largest_congr (key.1.values.max i1) (fun v => ?_) fun _ _ => rfl
      constructor
      · rintro ⟨l', hl, p, h1, h2⟩
        rcases List.mem_cons.1 hl with rfl | hl
        · exact Or.inl ⟨p, h1, h2⟩
        · exact Or.inr ⟨l', hl, p, h1, h2⟩
      · rintro (⟨p, h1, h2⟩ | ⟨l', hl, p, h1, h2⟩)
        · exact ⟨l, List.mem_cons_self, p, h1, h2⟩
        · exact ⟨l', List.mem_cons_of_mem _ hl, p, h1, h2⟩
    · have one : 1 + ((Hs.length + 1) + ((Hs.length + 1) + o.cost)) ≤ oneC W.n ω ℓ κ c (cφ * k) (cρ * k) := by
        have := key.2
        unfold oneC; omega
      rw [List.length_cons, Nat.succ_mul ls.length]
      omega

open Classical in
/-- **A high term**: the largest offer is the score. -/
theorem high_ok (hW : W.Ok b) (hI : I.Ok W) (hω : 1 ≤ ω) {u D κ cφ cρ v c : ℕ} {fin : Prop} {τ : TermView} (g : τ.Good W I u D ω κ cφ cρ fin) {ls : List LayerView} (hb : τ.body = .high ls)
    {lays : List (LayerView × Selector)} {Hs : List (List LayerView)} (hr : RecOk W I τ.box ω ℓ v u ls lays Hs) (hc : u - v ≤ c) {x z : ℤ} (hx : τ.box.Site x) (hz : τ.box.End z) :
    (bestLayerT ℓ (2 * L W.n) τ.box x z ls lays Hs).val = some (transAt W I D x z) ∧
      (bestLayerT ℓ (2 * L W.n) τ.box x z ls lays Hs).cost ≤ ω * oneC W.n ω ℓ κ c (cφ * seen W I u D τ.box.X₀ τ.box.C₁) (cρ * seen W I u D τ.box.X₀ τ.box.C₁) + 1 := by
  obtain ⟨u₀, hv, h1, h2⟩ := hr
  obtain ⟨lf, len, lω, lg, -, dense⟩ := g.high ls hb
  have sep : τ.box.X₁ < τ.box.C₀ := by have := g.kind; rw [lf] at this; simpa using this
  obtain ⟨a1, a2⟩ := best_layers hW hI g.box sep hω hx hz (by omega : u - u₀ ≤ c) ls lays Hs lg h1 h2
  refine ⟨?_, a2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ lω) 1)⟩
  -- one layer hits
  have hit : ∃ l ∈ ls, (l.at_ W I D).Hits (transAt W I D) x z := by
    by_contra no
    push_neg at no
    have d := dense x z hx hz
    have all : ls.countP (fun l => decide (¬ (l.at_ W I D).Hits (transAt W I D) x z)) = ls.length := List.countP_eq_length.2 fun l hl => decide_eq_true (no l hl)
    have six : 2 ≤ L W.n ^ 3 := le_trans (by norm_num : 2 ≤ 6 ^ 3) (Nat.pow_le_pow_left (Curve.Text.six_le W.n) 3)
    have d' : L W.n ^ 3 * ls.length ≤ ls.length := by
      refine le_trans (le_of_eq ?_) d
      congr 1
      rw [← all]
    nlinarith
  obtain ⟨l, hl, p, hp, e⟩ := hit
  have fit := (offer_ok hW hI (LayerView.Good.piv (lg l hl)) g.box sep D hx hz hp).2 e
  generalize (bestLayerT ℓ (2 * L W.n) τ.box x z ls lays Hs).val = o at a1
  rcases o with _ | w
  · exact absurd ⟨l, hl, p, fit, e⟩ (a1 _)
  · obtain ⟨⟨w', ⟨l', hl', p', f', e'⟩, h3⟩, h4⟩ := a1
    have le := (offer_ok hW hI (LayerView.Good.piv (lg l' hl')) g.box sep D hx hz f'.1).1
    have ge := h4 _ ⟨l, hl, p, fit, e⟩
    simp only [id] at h3 ge
    congr 1; omega

end RangeLIS.Short.Query
