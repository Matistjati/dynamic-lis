import RangeLIS.Curve.KSizeHighStep

/-!
# The size of the stored numbers, high cells 12: the life of a cell

**Paper:** `sec:formal`, "The size of the numbers".

`CellKept`: what is stored in the cell, with what the groups were told. It holds at every date of a legal life (`cell_kept`): at the birth (`cell_start`), after an event with or without an adoption (`cell_event`), after a date without event (`run_rest`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size.High

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (bits Ev)
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Tall
open RangeLIS.Curve.Little (Log)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {st : Stage} {k : ℕ × ℕ} {κ₀ b κ K K₁ K' v t : ℕ} {I : Ind.Place} {q : Plot} {B : ℤ} {c : Tall.Cell A}

/-- **What is stored in a cell, and what its groups were told.** -/
structure CellKept (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ : ℕ) (I : Ind.Place) (q : Plot) (B : ℤ) (t : ℕ) (c : Tall.Cell A) : Prop where
  lays : ∀ L ∈ c.lays, LayKept B W.n t L ∧ LayTold Z W p k κ₀ L (tms W I q) t
  pts : LogIn' B t c.pts.size (ShelfIn (12 * W.n)) c.pts
  fin : c.fin = []
  age : c.age ≤ q.per

/-- The constants of the birth. -/
theorem picked_ok (B : ℕ) : ∃ e₀, ∀ e ≥ e₀, ∃ b₀, ∀ b ≥ b₀, ∀ (p : Par) (st : Stage) (k : ℕ × ℕ) (κ₀ K K₁ K' : ℕ) (A : Maker) (Z : Spec A) (W : Truth) (I : Ind.Place) (q : Plot) (v : ℕ), Env B b p st k κ₀ K K₁ K' A Z W I q v →
    Fitting W B p k κ₀ (small W e) st.N q.p (B - 1) ∧ ∀ P ∈ picks q, Picked W I q P ∧ Thin W st.N (B - 1) P := by
  obtain ⟨e₀, h₀⟩ := main_mild B
  obtain ⟨b₁, h₁⟩ := ready_mild B
  obtain ⟨e₂, g⟩ := picksOk B
  obtain ⟨b₂, g₂⟩ := g e₂ le_rfl
  refine ⟨e₀, fun e he => ⟨max 7 (max b₁ b₂), fun b hb p st k κ₀ K K₁ K' A Z W I q v E => ?_⟩⟩
  have L1 := one_le_bits W.n
  have hκ : mainC B W.n ≤ small W e := by
    have := h₀ W.n 1 le_rfl
    rw [Nat.one_pow, Nat.mul_one] at this
    exact this.trans (small_mono he)
  have hr : readyC B W.n ≤ (2 * bits W.n) ^ b := by
    have := h₁ W.n 1 le_rfl
    rw [Nat.one_pow, Nat.mul_one] at this
    exact this.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have pk := (g₂ p st k κ₀ K K₁ K' A Z W I q v (E.less (by omega))).2
  unfold mainC at hκ
  obtain ⟨fit, thin⟩ := env_fit E (by omega) hr (κ := small W e) ⟨by omega, by omega⟩
  exact ⟨fit, fun P hP => by
    obtain ⟨⟨ne, few, chain⟩, sub, -⟩ := pk P hP
    exact ⟨⟨List.length_pos_iff.2 ne, chain, sub⟩, thin P hP⟩⟩

/-- **The birth of a cell.** -/
theorem cell_start (hW : W.Ok b) (hS : Site W I st.N q v) (S1 : 1 ≤ st.N.S) (R : Room W.n B) (hF : Fitting W b p k κ₀ κ st.N q.p (b - 1)) (hP : ∀ P ∈ picks q, Picked W I q P ∧ Thin W st.N (b - 1) P) :
    CellKept Z W p k κ₀ I q B q.D (Tall.birthT (A := A) q).val := by
  obtain ⟨r1, -, -⟩ := R.facts
  have hX := hW.pos.2
  obtain ⟨hm, h0⟩ := tms_birth hS S1
  have sl : 0 ≤ I.a ∧ I.a ≤ I.b ∧ I.b ≤ W.X := (home_ok hS).slab
  have lab : 0 ≤ q.dom.r₁ ∧ q.dom.r₁ ≤ q.dom.c₂ ∧ q.dom.c₂ ≤ W.n := (home_ok hS).labels
  have eI : q.fx.I = I := by rw [hS.fix]
  have en : q.fx.sd.n = W.n := by rw [hS.fix]; rfl
  rw [birth_val]
  refine ⟨fun L hL => ?_, ?_, rfl, Nat.zero_le _⟩
  · obtain ⟨P, h, rfl⟩ := List.mem_map.1 hL
    obtain ⟨p1, p2⟩ := hP P h
    exact ⟨lay_start hS hW p1 p2 hF R, lay_told_start hS hW p1 p2 hF hm h0⟩
  · dsimp only
    refine log_start (by rw [en]; omega) (shelf_fill (by rw [eI, abs_le]; omega) (by rw [eI, abs_le]; omega) _ fun z hz => ?_)
    have := mem_home ((hS.list.1 z).1 hz)
    rw [abs_le]; omega

/-- What happens to one layer at an event. -/
theorem layer_event {b₀ e : ℕ} (hM : ∀ (L : Tall.Layer A) (T T' : ℕ → ℕ) (D : ℕ), D ≤ v → L.Good Z W p k κ₀ b (small W e) I q T D → (StrictMono T' ∧ (∀ m ≤ L.two.log.size, T' m = T m) ∧ T' (L.two.log.size + 1) = D ∧ T L.two.log.size < D ∧ L.two.log.size + 1 ≤ W.n) →
      ((home I q).own W (T L.two.log.size) D).length = q.per → ∀ two, ∃ κ P Φ nn N N', Moving Z W p k κ₀ b q.fx.N.F D K κ P Φ nn q.fx.b (L.side two) T T' N N')
    (E : Env b b₀ p st k κ₀ K K₁ K' A Z W I q v) (hb : 1 ≤ b₀) (H : Hits (A := A) Z W p k κ₀ b (small W e) I q v) (R : Room W.n B) {u : ℕ} (hu : q.D ≤ u) (hv : u + 1 ≤ v) {w : Ev} (hw : (home I q).own W u (u + 1) = [w]) (h12 : |w.c.1| ≤ 12 * W.n)
    {L : Tall.Layer A} (g : L.Good Z W p k κ₀ b (small W e) I q (tms W I q) u) (h : LayKept B W.n u L) (l : LayTold Z W p k κ₀ L (tms W I q) u) (hs : L.two.log.size + 1 ≤ W.n) :
    let L₁ := (L.hitT q.fx (u + 1) w).val
    (LayKept B W.n (u + 1) L₁ ∧ LayTold Z W p k κ₀ L₁ (tms W I q) (u + 1)) ∧
      ((home I q).loc W (u + 1) = (L.two.log.size + 1) * q.per → LayKept B W.n (u + 1) (L₁.adoptT q.fx q.dom (u + 1)).val ∧ LayTold Z W p k κ₀ (L₁.adoptT q.fx q.dom (u + 1)).val (tms W I q) (u + 1)) := by
  intro L₁
  have hW := E.truth.1
  have hS := E.site
  have hn' := hv.trans hS.dates.2.2
  have k1 : LayKept B W.n (u + 1) L₁ := lay_hit R (h.later (Nat.le_succ u)) g hW (E.back (by omega) hv).site (E.fan_le hb).2 le_rfl h12
  refine ⟨⟨k1, lay_told_hit E hb hu hv hw g l⟩, fun hc => ?_⟩
  obtain ⟨m1, m2⟩ := layer_dates g
  have w1 := wait_mono m1 (m2.trans (by omega))
  have old : ∀ i ≤ L.two.log.size, wait W I q L.two.log.size i = tms W I q i := fun i hi => if_pos hi
  have g₀ := g.redate w1 old (wait_due m1 m2 (by omega))
  have l₀ := l.redate g.size old
  have hD : q.D < u + 1 := by omega
  obtain ⟨a1, ⟨a2, a3⟩, -⟩ := H L (wait W I q L.two.log.size) (u + 1) w hD hv hw g₀ (wait_due m1 (m2.trans (Nat.le_succ u)) hn')
  obtain ⟨o1, o2⟩ := due_past hD hn' (show tms W I q L.two.log.size ≤ u + 1 - 1 from m2)
  have l₁ : LayTold Z W p k κ₀ L₁ (wait W I q L.two.log.size) (u + 1) := lay_told_hit E hb hu hv hw g₀ l₀
  have M := hM L₁ (wait W I q L.two.log.size) (tms W I q) (u + 1) hv a1 ⟨m1, fun i hi => (old i (hi.trans a3.le)).symm,
    by rw [a3]; exact due_now hD hn' (by rw [show (home I q).own W (u + 1 - 1) (u + 1) = [w] from hw]; rfl) hc, by rw [a3, old _ le_rfl]; omega, by rw [a3]; exact hs⟩
    (by rw [a3, old _ le_rfl, o2, hc, Nat.add_mul, Nat.one_mul]; omega)
  exact ⟨lay_adopt R k1 a1 hW E.truth.2 E.kids hS le_rfl (by rw [a3]; exact hs), lay_told_adopt hW hS a1 l₁ M⟩

/-- **A cell at every date of a legal life.** -/
theorem cell_kept (B : ℕ) : ∃ e₀, ∀ e ≥ e₀, ∃ b₀, ∀ b ≥ b₀, ∀ (p : Par) (st : Stage) (k : ℕ × ℕ) (κ₀ K K₁ K' : ℕ) (A : Maker) (Z : Spec A) (W : Truth) (I : Ind.Place) (q : Plot) (v : ℕ), Env B b p st k κ₀ K K₁ K' A Z W I q v →
    ∀ M : ℤ, Room W.n M → ∀ u, q.D ≤ u → u ≤ v → (run A W I q u).val.Good Z W p k κ₀ B (small W e) I q u ∧ CellKept Z W p k κ₀ I q M u (run A W I q u).val := by
  obtain ⟨e₁, f₁⟩ := hitOk B
  obtain ⟨e₂, f₂⟩ := birthOk B
  obtain ⟨e₃, f₃⟩ := eventOk B (hitOk B) (adoptOk (picksOk B))
  obtain ⟨e₄, f₄⟩ := restOk B
  obtain ⟨e₅, f₅⟩ := picked_ok B
  refine ⟨e₁ + e₂ + e₃ + e₄ + e₅, fun e he => ?_⟩
  obtain ⟨b₁, f₁⟩ := f₁ e (by omega)
  obtain ⟨b₂, f₂⟩ := f₂ e (by omega)
  obtain ⟨b₃, f₃⟩ := f₃ e (by omega)
  obtain ⟨b₄, f₄⟩ := f₄ e (by omega)
  obtain ⟨b₅, f₅⟩ := f₅ e (by omega)
  obtain ⟨b₆, f₆⟩ := moving_ok B e
  refine ⟨7 + b₁ + b₂ + b₃ + b₄ + b₅ + b₆, fun b hb p st k κ₀ K K₁ K' A Z W I q v E M R => ?_⟩
  have hW := E.truth.1
  have hS := E.site
  have S1 : 1 ≤ st.N.S := by rw [E.big.place.num.same.1]; exact E.big.par.one.1
  have hV := env_bins E (show 7 ≤ b by omega)
  have H : Hits (A := A) Z W p k κ₀ B (small W e) I q v := f₁ p st k κ₀ K K₁ K' A Z W I q v (E.less (by omega))
  have good := fun u h1 h2 => (alive_of S1 (f₂ p st k κ₀ K K₁ K' A Z W I q v (E.less (by omega))) (f₃ p st k κ₀ K K₁ K' A Z W I q v (E.less (by omega))) (f₄ p st k κ₀ K K₁ K' A Z W I q v (E.less (by omega))) rfl u h1 h2).1
  obtain ⟨fit, pk⟩ := f₅ b (by omega) p st k κ₀ K K₁ K' A Z W I q v E
  have mv := f₆ b (by omega) p st k κ₀ K K₁ K' A Z W I q v E
  have short := E.short (show 1 ≤ b by omega)
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact fun h => ⟨good q.D le_rfl h, by rw [run_birth.1]; exact cell_start hW hS S1 R fit pk⟩
  | succ u hu ih =>
    intro hv
    refine ⟨good (u + 1) (by omega) hv, ?_⟩
    obtain ⟨G, C⟩ := ih (by omega)
    rcases e : (home I q).own W u (u + 1) with _ | ⟨w, L⟩
    · rw [run_rest hu e]
      exact ⟨fun L hL => ⟨(C.lays L hL).1.later (Nat.le_succ u), lay_told_rest hS (hv.trans hS.dates.2.2) e (G.each L hL) (C.lays L hL).2⟩, C.pts.mono (Nat.le_succ u) le_rfl, C.fin, C.age⟩
    · obtain rfl : L = [] := by have one := Place.own_one (W := W) (I := home I q) u; rw [e, List.length_cons] at one; exact List.eq_nil_of_length_eq_zero (by omega)
      rw [(run_event (A := A) hu e).1]
      generalize (run A W I q u).val = c at G C ⊢
      have h12 : |w.c.1| ≤ 12 * W.n ∧ |w.c.2| ≤ 12 * W.n := by
        have m : w ∈ (home I q).own W u (u + 1) := by rw [e]; exact List.mem_singleton_self w
        have x := of_decide_eq_true (List.mem_filter.1 m).2
        have sl : 0 ≤ I.a ∧ I.a ≤ I.b ∧ I.b ≤ W.X := (home_ok hS).slab
        have lab : 0 ≤ q.dom.r₁ ∧ q.dom.r₁ ≤ q.dom.c₂ ∧ q.dom.c₂ ≤ W.n := (home_ok hS).labels
        have hX := hW.pos.2
        dsimp only [Ev.InBox, home, Ind.Place.sub] at x
        exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩
      obtain ⟨s1, s2, s3⟩ := G.same
      obtain ⟨s, t1, -⟩ := Shelved.push hW hS hV hu hv e G.shelf
      have hs := C.pts.top t1
      have pts : LogIn' M (u + 1) (c.pts.size + 1) (ShelfIn (12 * W.n)) (c.pts.push (u + 1) (s.put w.c w.ins).val).val := (C.pts.mono (Nat.le_succ u) le_rfl).push le_rfl (hs.put w.c w.ins h12.2)
      have l : (home I q).loc W (u + 1) = (home I q).loc W u + ((home I q).own W u (u + 1)).length := Place.loc_add (W := W) (I := home I q) hu (Nat.le_succ u)
      rw [e, List.length_singleton] at l
      have mono := Place.loc_mono (W := W) (I := home I q) (show q.D ≤ u + 1 by omega) hv
      have step := fun L hL => layer_event mv E (by omega) H R hu hv e h12.1 (G.each L hL) (C.lays L hL).1 (C.lays L hL).2 (by
        have := (G.clock L hL).1
        have hH := (per_large hS S1).2
        have := Nat.le_mul_of_pos_right L.two.log.size hH
        omega)
      by_cases h : c.age + 1 < c.H
      · rw [(event_hit t1 h).1]
        refine ⟨fun L hL => ?_, pts, C.fin, by rw [← s3]; exact h.le⟩
        obtain ⟨L₀, l₀, rfl⟩ := List.mem_map.1 hL
        rw [s1]; exact (step L₀ l₀).1
      · rw [(event_adopt t1 h).1]
        refine ⟨fun L hL => ?_, pts, C.fin, Nat.zero_le _⟩
        obtain ⟨L₀, l₀, rfl⟩ := List.mem_map.1 hL
        rw [s1, s2]
        refine (step L₀ l₀).2 ?_
        obtain ⟨g1, g2⟩ := G.clock L₀ l₀
        rw [l, g1, Nat.add_mul, Nat.one_mul]; omega

end RangeLIS.Curve.Size.High
