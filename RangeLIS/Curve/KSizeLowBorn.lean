import RangeLIS.Curve.KSizeLowRun

/-!
# The size of the stored numbers, low crossings 5: the birth and the whole life

**Paper:** `sec:formal`, "The size of the numbers".

`born_said`: after the birth with its first opening the state is as `Say` says.  `life_said`: after the birth and all events until `now`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Low
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.PaperText.Below (Ev bits)

variable {A : Maker} {P : InnerIn} {MM : ℤ} {Y : Spec A} {W : Truth} {I : Ind.Place} {N : Ind.Num} {C : Box} {p u now : ℕ} {Z : List PaperText.Below.Pt} {M' : Ind.Num} {V S κ₀ K κ nn : ℕ} {X M : ℤ}

set_option maxHeartbeats 400000 in
theorem born_said (h : Low.Cell W I N C p u now Z) (hL : 1 ≤ N.L) (hS : 2 ≤ N.S) (hD : 1 ≤ N.D)
    (Q : Calm P MM X M Y W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) M' u now V S κ₀ K (period N p) (p + 1) κ nn) : let x := bornT A N W.seed (bits W.n) p I C u Z
    ∃ O kl rs, Live Y W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) u V S κ₀ (bits W.n) (period N p) (p + 1) κ (periodGood.1.unit nn 0) u x.val O kl rs ∧
      Say P MM X M Y W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) u V S κ₀ u x.val O kl := by
  intro x
  have E := Q.env
  have hn := Q.hn
  have hn' := Q.hn'
  obtain ⟨O, kl', rs', L, -, -⟩ := born_spec (κ := κ) h hL hS hD E Q.hK Q.hM hn hn' Q.kap Q.cheap
  refine ⟨O, kl', rs', L, ?_⟩
  obtain ⟨d1, d2⟩ := h.division hL hS
  set g := rowG W I N C p Z false with eg
  set g' := rowG W I N C p Z true with eg'
  set cut := rowC W I N C p Z false with ecut
  set cut' := rowC W I N C p Z true with ecut'
  set R := rowR W I N C p Z false with eR
  set R' := rowR W I N C p Z true with eR'
  set F := kidsOf A W.seed I.g C.r₁ C.c₂ u R with eF
  set F' := kidsOf A W.seed (!I.g) (W.n - C.c₁) (W.n - C.r₁) u R' with eF'
  have lF : F.length = g := by rw [eF]; unfold kidsOf; rw [List.length_map]; rfl
  have lF' : F'.length = g' := by rw [eF']; unfold kidsOf; rw [List.length_map]; rfl
  have s0 := (rep_start (α := Kid A) (c := g) (n := g) le_rfl).1
  have s0' := (rep_start (α := Kid A) (c := g') (n := g') le_rfl).1
  have so := (rep_start (α := Low.Begin) (c := p + 1) (n := p + 1) le_rfl).1
  have t0 := (Low.fill_spec le_rfl F (by omega) s0).1
  have t0' := (Low.fill_spec le_rfl F' (by omega) s0').1
  have q0 := tidy_fill le_rfl F [] _ (tidy_start _ _) s0 (by simp; omega)
  have q0' := tidy_fill le_rfl F' [] _ (tidy_start _ _) s0' (by simp; omega)
  -- the state before the first opening
  set x₀ : Low.Cross A := ⟨W.X, W.n, C.r₁, C.c₁, C.c₂, bits W.n, period N p, g, g', (Low.fillT 0 F (Table.start 0 g).val).val, (Low.fillT 0 F' (Table.start 0 g').val).val, 0, 0, (Table.start 0 ((p + 1 : ℕ) : ℤ)).val⟩ with ex₀
  obtain ⟨r₀, a1, -⟩ := row_born (x := x₀) (S := S) (κ₀ := κ₀) (Y := Y) false (R := R) (g := g) (g' := g') rfl (fun k hk => E.seat_ok hk) (o := I.g) (d := C.r₁) (e := C.c₂) fun k hk => by
    obtain ⟨e1, e2, -⟩ := (d2 false).2 k hk
    exact ⟨by rw [e1.1, e1.2]; rfl, e2⟩
  obtain ⟨r₁, b1, -⟩ := row_born (x := x₀) (S := S) (κ₀ := κ₀) (Y := Y) true (R := R') (g := g) (g' := g') rfl (fun k hk => E.seat_ok hk) (o := !I.g) (d := W.n - C.c₁) (e := W.n - C.r₁) fun k hk => by
    obtain ⟨e1, e2, -⟩ := (d2 true).2 k hk
    exact ⟨by rw [e1.1, e1.2]; rfl, e2⟩
  have i₀ : Inv Y W I C g g' cut cut' u V S κ₀ (bits W.n) (period N p) (p + 1) κ u x₀ [] (fun b => if b then F' else F) (fun b => if b then r₁ else r₀) :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨so, rfl, List.Pairwise.nil⟩, fun back => by cases back; exacts [⟨t0, lF⟩, ⟨t0', lF'⟩], fun back k hk => by cases back; exacts [a1 k hk, b1 k hk], fun o ho => absurd ho List.not_mem_nil, fun o ho => absurd ho List.not_mem_nil⟩
  have s₀ : Say P MM X M Y W I C g g' cut cut' u V S κ₀ u x₀ [] (fun b => if b then F' else F) := by
    refine ⟨fun back k hk => ?_, ⟨fun back => by cases back; exacts [q0, q0'], tidy_start _ _⟩, fun o ho => absurd ho List.not_mem_nil⟩
    obtain ⟨d, e1, e2, e3⟩ := i₀.kids back k hk
    exact ⟨d, _, e1, e2, e3, said_born e3⟩
  -- the program
  have f1 := Low.kidsT_spec (A := A) W.seed I.g C.r₁ C.c₂ u R
  have f2 := Low.kidsT_spec (A := A) W.seed (!I.g) (W.n - C.c₁) (W.n - C.r₁) u R'
  have tp1 := (turnPts_spec W.X W.n (Z.filter fun c => decide (c.2 ≤ C.c₁)) []).1
  have tp1 : (turnPtsT W.X W.n (Z.filter fun c => decide (c.2 ≤ C.c₁)) []).val = backPts W C Z := by rw [tp1, List.append_nil]; rfl
  have xv : x.val = (x₀.openT u).val := by
    show ((do
      let F₁ ← Low.kidsT A W.seed I.g C.r₁ C.c₂ u R
      let B₁ ← Low.kidsT A W.seed (!I.g) (W.n - C.c₁) (W.n - C.r₁) u (Rates.divideT N.S N.L p (W.X - I.b) (W.X - I.a) (turnPtsT W.X W.n (Z.filter fun c => decide (c.2 ≤ C.c₁)) []).val).val
      let g ← lenL F₁
      let g' ← lenL B₁
      let T₀ ← Table.start 0 g
      let T ← Low.fillT 0 F₁ T₀
      let T₀' ← Table.start 0 g'
      let T' ← Low.fillT 0 B₁ T₀'
      let O ← Table.start 0 (p + 1)
      let x : Low.Cross A := ⟨W.X, W.n, C.r₁, C.c₁, C.c₂, bits W.n, period N p, g, g', T, T', 0, 0, O⟩
      x.openT u : Steps (Low.Cross A))).val = _
    rw [tp1]
    show ((do
      let F₁ ← Low.kidsT A W.seed I.g C.r₁ C.c₂ u R
      let B₁ ← Low.kidsT A W.seed (!I.g) (W.n - C.c₁) (W.n - C.r₁) u R'
      let g ← lenL F₁
      let g' ← lenL B₁
      let T₀ ← Table.start 0 g
      let T ← Low.fillT 0 F₁ T₀
      let T₀' ← Table.start 0 g'
      let T' ← Low.fillT 0 B₁ T₀'
      let O ← Table.start 0 (p + 1)
      let x : Low.Cross A := ⟨W.X, W.n, C.r₁, C.c₁, C.c₂, bits W.n, period N p, g, g', T, T', 0, 0, O⟩
      x.openT u : Steps (Low.Cross A))).val = _
    simp only [val_bind, f1.1, f2.1, val_lenL]
    rw [← eF, ← eF', lF, lF']
    rfl
  have i₁ := L.inv
  rw [xv] at i₁ ⊢
  exact Q.opening i₀ ⟨le_rfl, h.dates.1⟩ (fun o ho => absurd ho List.not_mem_nil) (Nat.zero_le _) s₀ i₁

/-- **The birth and all events until `now`.** -/
theorem life_said (h : Low.Cell W I N C p u now Z) (hL : 1 ≤ N.L) (hS : 2 ≤ N.S) (hD : 1 ≤ N.D)
    (Q : Calm P MM X M Y W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) M' u now V S κ₀ K (period N p) (p + 1) κ nn) :
    let y := (do let x ← bornT A N W.seed (bits W.n) p I C u Z; Comp.runT ev₁ ((span I C u).dated W u now) x : Steps (Low.Cross A))
    ∃ O kl rs, Live Y W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) u V S κ₀ (bits W.n) (period N p) (p + 1) κ (periodGood.1.unit nn 0) now y.val O kl rs ∧
      Say P MM X M Y W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) u V S κ₀ now y.val O kl := by
  intro y
  obtain ⟨O, kl, rs, a, b⟩ := born_said h hL hS hD Q
  exact run_said Q a b h.dates.1 le_rfl

end RangeLIS.Curve.Size
