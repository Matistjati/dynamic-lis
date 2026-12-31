import RangeLIS.Curve.ODivide

/-!
# One low crossing: its numbers and its groups

**Paper:** `lem:low-step`.

| here | who supplies it |
|---|---|
| `Cell` | `Comp.Living` and `Comp.CellFacts` for a low cell (`cell_of`): D2, T4, B2, the points of the birth |
| `Env` | `env_of`: the cuts of B1, the bound for the scores at **every** date of the life, and the induction hypothesis with the rank of each group |

No price is a hypothesis.  `top_low`: at a later date the scores have grown by at most one for each event of the span, so `S V y` at the birth gives `5 S V y` later; this uses `1 ≤ V` from `Num.Ok.one`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Rates (divideT)
open RangeLIS.PaperText.Below (Ev turnPt evsAt ptsAt tr OkRun runEv bits)

/-- **One low crossing `C` of a large generation** with `p = S² y` records, born at the date `u`; `now` is the last date of its life so far, the closing date included. -/
structure Cell (W : Truth) (I : Ind.Place) (N : Ind.Num) (C : Box) (p u now : ℕ) (Z : List PaperText.Below.Pt) : Prop where
  place : I.Ok W
  dates : u ≤ now ∧ now ≤ W.es.length
  box : (C.r₁ ≤ C.r₂ ∧ C.r₂ < C.c₁ ∧ C.c₁ ≤ C.c₂) ∧ I.d ≤ C.r₁ ∧ C.c₂ ≤ I.e
  large : N.S ^ 2 < p
  list : (∀ c, c ∈ Z ↔ c ∈ (span I C u).pop W u) ∧ Z.Pairwise fun c c' => c.1 < c'.1
  held : Z.length ≤ p
  /-- "`⌊S y⌋` new events", the last one included -/
  quota : (span I C u).loc W now * N.S ≤ p
  /-- B2 at the birth: all scores of the low part are `≲ S V y`, `y = p / S²` -/
  low : (I.score W u C.r₁ C.c₂).toNat * N.S ≤ 4 * (N.V * p)

variable {A : Maker} {Y : Spec A} {B : ℕ} {W : Truth} {I : Ind.Place} {N : Ind.Num} {C : Box} {p u now : ℕ} {Z : List PaperText.Below.Pt}

theorem tr_run_in (a b x z : ℤ) : ∀ (es : List Ev) (P : Finset PaperText.Below.Pt), OkRun P es → tr (runEv P es) a b x z ≤ tr P a b x z + es.countP fun e => decide (Ev.InBox a b x z e)
  | [], _, _ => le_rfl
  | e :: es, P, h => by
    have ih := tr_run_in a b x z es (e.app P) h.2
    show tr (runEv (e.app P) es) a b x z ≤ _
    rw [List.countP_cons]
    by_cases hb : Ev.InBox a b x z e
    · have := PaperText.Below.ch_app_le e P (a, x) (b, z)
      have e1 : (if decide (Ev.InBox a b x z e) = true then 1 else 0) = 1 := by simp [hb]
      rw [e1]
      refine ih.trans ?_
      unfold tr; omega
    · have := PaperText.Below.tr_event h.1 (a := a) (b := b) (s := x) (z := z) hb
      rw [this] at ih; omega

/-- The bound for all scores of the crossing. -/
def vb (N : Ind.Num) (p n : ℕ) : ℕ := min (5 * (N.V * p) / N.S) n

theorem Cell.top (h : Cell W I N C p u now Z) (hW : W.Ok B) (hV : 1 ≤ N.V) (hS : 1 ≤ N.S) {D : ℕ} (h1 : u ≤ D) (h2 : D ≤ now) : I.score W D C.r₁ C.c₂ ≤ (vb N p W.n : ℕ) := by
  have pl := h.place
  have bx := h.box
  have up : tr (I.file W D) I.a I.b C.r₁ C.c₂ ≤ tr (I.file W u) I.a I.b C.r₁ C.c₂ + (span I C u).loc W D := by
    obtain ⟨-, r2, r3⟩ := file_run (I := I) hW.one hW.run h1
    rw [r3]
    refine (tr_run_in I.a I.b C.r₁ C.c₂ _ _ r2).trans (Nat.add_le_add_left (le_of_eq ?_) _)
    rw [List.countP_eq_length_filter]; rfl
  have lc : (span I C u).loc W D ≤ (span I C u).loc W now := Ind.Place.loc_mono (I := span I C u) h1 h2
  have lo : tr (I.file W u) I.a I.b C.r₁ C.c₂ * N.S ≤ 4 * (N.V * p) := h.low
  have q := h.quota
  have pv : p ≤ N.V * p := Nat.le_mul_of_pos_left _ hV
  have hh : (tr (I.file W D) I.a I.b C.r₁ C.c₂ : ℤ) ≤ C.c₂ - C.r₁ := PaperText.Below.tr_le_heights (by omega)
  show ((tr (I.file W D) I.a I.b C.r₁ C.c₂ : ℕ) : ℤ) ≤ _
  rw [Int.ofNat_le]
  refine le_min ((Nat.le_div_iff_mul_le hS).2 ?_) (by have := pl.labels; omega)
  calc _ ≤ (tr (I.file W u) I.a I.b C.r₁ C.c₂ + (span I C u).loc W now) * N.S := Nat.mul_le_mul_right _ (up.trans (Nat.add_le_add_left lc _))
    _ ≤ _ := by rw [Nat.add_mul]; omega

/-- The division of one row. -/
def rowR (W : Truth) (I : Ind.Place) (N : Ind.Num) (C : Box) (p : ℕ) (Z : List PaperText.Below.Pt) (back : Bool) : List Rates.Range :=
  if back then (divideT N.S N.L p (W.X - I.b) (W.X - I.a) (backPts W C Z)).val else (divideT N.S N.L p I.a I.b Z).val

/-- The cuts of one row. -/
def rowC (W : Truth) (I : Ind.Place) (N : Ind.Num) (C : Box) (p : ℕ) (Z : List PaperText.Below.Pt) (back : Bool) : ℕ → ℤ := cutOf (rowR W I N C p Z back) (if back then W.X - I.a else I.b)

/-- The number of groups in one row. -/
def rowG (W : Truth) (I : Ind.Place) (N : Ind.Num) (C : Box) (p : ℕ) (Z : List PaperText.Below.Pt) (back : Bool) : ℕ := (rowR W I N C p Z back).length

theorem backPts_len : (backPts W C Z).length ≤ Z.length := by
  unfold backPts; rw [List.length_reverse, List.length_map]; exact List.length_filter_le _ _

theorem card_list {Q : Finset PaperText.Below.Pt} {l : List PaperText.Below.Pt} (h : ∀ c, c ∈ l ↔ c ∈ Q) (hs : l.Pairwise fun c c' => c.1 < c'.1) : Q.card = l.length := by
  classical
  have nd : l.Nodup := hs.imp fun {x y} h e => by rw [e] at h; omega
  rw [← List.toFinset_card_of_nodup nd]
  congr 1; ext c; rw [List.mem_toFinset, h]

/-- **What a division gives**: consecutive groups with their points, their number and their sizes. -/
theorem Cell.division (h : Cell W I N C p u now Z) (hL : 1 ≤ N.L) (hS : 2 ≤ N.S) :
    Cuts W I (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) ∧
    ∀ back, (1 ≤ rowG W I N C p Z back ∧ (rowG W I N C p Z back - 1) * N.S ^ 2 ≤ 8 * p ∧ rowG W I N C p Z back ≤ 1 + 8 * N.L) ∧
      ∀ k (hk : k < rowG W I N C p Z back), (((rowR W I N C p Z back)[k]).a = rowC W I N C p Z back k ∧ ((rowR W I N C p Z back)[k]).b = rowC W I N C p Z back (k + 1)) ∧
        ((∀ c, c ∈ ((rowR W I N C p Z back)[k]).pts ↔ c ∈ (seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k).pop W u) ∧ ((rowR W I N C p Z back)[k]).pts.Pairwise fun c c' => c.1 < c'.1) ∧
        4 * N.L * ((seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k).pop W u).card ≤ max (N.L * N.S ^ 2) p := by
  have pl := h.place.slab
  have bx := h.box
  have s0 := front_sorted h.list.1 h.list.2
  have s1 := back_sorted (W := W) (C := C) h.list.1 h.list.2
  obtain ⟨a1, a2, a3, -⟩ := Rates.divide_spec (p := p) hL hS pl.2.1 s0
  obtain ⟨b1, b2, b3, -⟩ := Rates.divide_spec (p := p) hL hS (show (W.X : ℤ) - I.b ≤ W.X - I.a by omega) s1
  obtain ⟨n1, n2⟩ := Rates.divide_number (p := p) hL hS pl.2.1 s0 h.held
  obtain ⟨m1, m2⟩ := Rates.divide_number (p := p) hL hS (show (W.X : ℤ) - I.b ≤ W.X - I.a by omega) s1 (backPts_len.trans h.held)
  obtain ⟨c1, c2, c3, c4⟩ := row_cuts a1
  obtain ⟨d1, d2, d3, d4⟩ := row_cuts b1
  have rg := (Rates.range_points a1 fun g hg => (a3 g hg).2).2
  have rg' := (Rates.range_points b1 fun g hg => (b3 g hg).2).2
  rw [a2] at rg
  rw [b2] at rg'
  refine ⟨⟨⟨c1, c2⟩, fun k hk => (c4 k hk).2.2, ⟨d1, d2⟩, fun k hk => (d4 k hk).2.2⟩, fun back => ?_⟩
  cases back
  · refine ⟨⟨c3, n1, n2⟩, fun k hk => ?_⟩
    have hk' : k < (divideT N.S N.L p I.a I.b Z).val.length := hk
    have mem := List.getElem_mem hk'
    obtain ⟨⟨r1, r2⟩, r3⟩ := rg _ mem
    obtain ⟨t1, t2⟩ := a3 _ mem
    have e := c4 k hk'
    have P : ∀ c, c ∈ ((rowR W I N C p Z false)[k]).pts ↔ c ∈ (seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u false k).pop W u := fun c => by
      show c ∈ ((divideT N.S N.L p I.a I.b Z).val[k]).pts ↔ _
      rw [← r3, front_pts h.list.1 r1 r2 c, e.1, e.2.1]; rfl
    refine ⟨⟨e.1, e.2.1⟩, ⟨P, t2.slots⟩, ?_⟩
    rw [card_list P t2.slots]
    exact (Nat.mul_le_mul_left _ t1).trans (Rates.cap_le hL)
  · refine ⟨⟨d3, m1, m2⟩, fun k hk => ?_⟩
    have hk' : k < (divideT N.S N.L p (W.X - I.b) (W.X - I.a) (backPts W C Z)).val.length := hk
    have mem := List.getElem_mem hk'
    obtain ⟨⟨r1, r2⟩, r3⟩ := rg' _ mem
    obtain ⟨t1, t2⟩ := b3 _ mem
    have e := d4 k hk'
    have P : ∀ c, c ∈ ((rowR W I N C p Z true)[k]).pts ↔ c ∈ (seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u true k).pop W u := fun c => by
      show c ∈ ((divideT N.S N.L p (W.X - I.b) (W.X - I.a) (backPts W C Z)).val[k]).pts ↔ _
      rw [← r3, back_mem h.list.1 bx.1.2.2 r1 r2 c, e.1, e.2.1]; rfl
    refine ⟨⟨e.1, e.2.1⟩, ⟨P, t2.slots⟩, ?_⟩
    rw [card_list P t2.slots]
    exact (Nat.mul_le_mul_left _ t1).trans (Rates.cap_le hL)

/-- A group sees no more events than the span. -/
theorem seat_own {g g' : ℕ} {cut cut' : ℕ → ℤ} (hc : Cuts W I g g' cut cut') (ho : C.c₁ ≤ C.c₂) (m0 : ∀ {i m : ℕ}, i ≤ m → m ≤ g → cut i ≤ cut m) (m1 : ∀ {i m : ℕ}, i ≤ m → m ≤ g' → cut' i ≤ cut' m) {back : Bool} {k : ℕ} (hk : k < ar g g' back) (v s : ℕ) :
    ((seat W I C cut cut' u back k).own W v s).length ≤ ((span I C u).own W v s).length := by
  cases back
  · have hk : k < g := hk
    refine Ind.Place.own_le (C := lane I C u (cut k) (cut (k + 1))) (I := span I C u) ⟨rfl, ⟨?_, ?_⟩, ⟨le_rfl, le_rfl⟩, le_rfl⟩
    · show I.a ≤ cut k
      rw [← hc.first.1]; exact m0 (Nat.zero_le k) hk.le
    · show cut (k + 1) ≤ I.b
      rw [← hc.first.2]; exact m0 hk le_rfl
  · have hk : k < g' := hk
    exact flip_own hc ho (m1 (Nat.zero_le k) hk.le) (m1 hk le_rfl)

theorem mono_of {cut : ℕ → ℤ} {g : ℕ} (h : ∀ k < g, cut k ≤ cut (k + 1)) {i m : ℕ} (hm : i ≤ m) : m ≤ g → cut i ≤ cut m := by
  induction m, hm using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ m _ ih => exact fun q => (ih (by omega)).trans (h m (by omega))

/-- **The environment of the crossing**, from the induction hypothesis: every group has the rank that `Stage.Ok.low` asks for. -/
theorem Cell.env (h : Cell W I N C p u now Z) (hW : W.Ok B) (hV : 1 ≤ N.V) (hL : 1 ≤ N.L) (hS : 2 ≤ N.S) (hLS : 4 * N.L ≤ N.S) {q : Par} {j : ℕ × ℕ} {κ₀ K : ℕ} (hn : W.n = q.n) (hq : q.S = N.S)
    (rank : ∀ X', (X' ≤ N.S ^ 2 ∨ 2 * N.L * X' ≤ p) → q.Within X' j) (hold : Ind.Holds B q (q.num j.2) j κ₀ K A Y) :
    Env Y W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) (q.num j.2) u now (vb N p W.n) N.S κ₀ K := by
  obtain ⟨d1, d2⟩ := h.division hL hS
  have bx := h.box
  have lb := h.place.labels
  refine ⟨hW.one, hW.run, h.place, h.dates, d1, ⟨by omega, bx.1.2.2⟩, ⟨by omega, by omega⟩, fun D h1 h2 => h.top hW hV (by omega) h1 h2, Nat.min_le_right _ _, fun back k hk r e hr R => ?_⟩
  refine hold W hW hn r (by rw [hq]; exact R) (rank _ ?_)
  have hk' : k < rowG W I N C p Z back := by cases back <;> exact hk
  obtain ⟨-, -, sz⟩ := (d2 back).2 k hk'
  rw [e]
  have D0 : (seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k).D₀ = u := by cases back <;> rfl
  have ur : u ≤ r.now := by have := R.span.1; rw [e, D0] at this; exact this
  unfold Ind.Place.cap
  rw [D0]
  refine role_size hL hLS sz ?_
  refine (Nat.mul_le_mul_right _ ?_).trans h.quota
  have := seat_own (C := C) (u := u) d1 bx.1.2.2 (mono_of d1.mono) (mono_of d1.mono') hk u r.now
  unfold Ind.Place.loc
  rw [D0]
  exact this.trans (by have := Ind.Place.loc_mono (W := W) (I := span I C u) ur hr; exact this)

end RangeLIS.Curve.Low
