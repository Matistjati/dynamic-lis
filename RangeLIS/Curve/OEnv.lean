import RangeLIS.Curve.OLent
import RangeLIS.Curve.OShift
import RangeLIS.Curve.OScript

/-!
# One low crossing: what does not change in its life

**Paper:** `lem:low-step`.

`seat back k`: the place of a group (`back`: of the turned row).  `famOf back k`: its artificial family at every date.  `Page`: a kept opening is right.  `Env`: the crossing, its cuts and bounds, and the claims of the induction for its groups.
`famOf_ok`, `lent_right`: what the crossing lends is what a group may assume.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx)
open RangeLIS.PaperText.Below (Ev OneEach OkRun)

section defs

variable (W : Truth) (I : Ind.Place) (C : Box) (g g' : ℕ) (cut cut' : ℕ → ℤ) (u : ℕ)

def ar (back : Bool) : ℕ := if back then g' else g

/-- The place of the group `k` of a row. -/
def seat (back : Bool) (k : ℕ) : Ind.Place := if back then flip W I C u (cut' k) (cut' (k + 1)) else lane I C u (cut k) (cut (k + 1))

/-- The families at the cut `k` at the date `v`, in local coordinates. -/
def fwdF (v k : ℕ) : Mat := (at_ W I C g cut v v).row.F k false
def bwdF (v k : ℕ) : Mat := ((at_ W I C g cut v v).back g' (local_ W cut')).row.F k false

/-- **The artificial family of a group**: `f π` is frozen at the opening `π`. -/
def famOf (back : Bool) (k : ℕ) : Fam := if back then ⟨false, 0, 0, fun _ => W.n - C.c₁, fun π i x => bwdF W I C g g' cut cut' π k i (x - (W.n - C.c₁))⟩
  else ⟨false, C.r₁, C.c₁, fun _ => C.r₁, fun π => fwdF W I C g cut π k⟩

/-- **A kept opening is right.** -/
structure Page (V κ : ℕ) (o : Begin) : Prop where
  back : ∀ k ≤ g', ∃ B, o.back[k]? = some B ∧ (famReadT B).Reads (full 0 0 0 (C.c₁ - C.r₁)) (bwdF W I C g g' cut cut' o.date k) κ
  front : ∀ k ≤ g, ∃ B, o.front[k]? = some B ∧ (famReadT B).Reads (full C.r₁ C.c₁ C.r₁ C.c₂) (fwdF W I C g cut o.date k) κ
  exit : (famReadT o.exit).Reads (full C.r₁ C.c₁ C.r₁ C.c₂) (fwdF W I C g cut o.date g) κ
  boxes : (∀ x ∈ o.rects, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) ∧ o.rects.length ≤ 2 * V + 1
  rects : ∀ i j, (full C.r₁ C.c₁ C.c₁ C.c₂).Feas i j → rectSum o.rects i j = I.score W o.date i j

end defs

/-- **The crossing and its groups**; `M'` are the numbers of the groups, `now` is the last date, `V` bounds all scores. -/
structure Env {A : Maker} (Y : Spec A) (W : Truth) (I : Ind.Place) (C : Box) (g g' : ℕ) (cut cut' : ℕ → ℤ) (M' : Ind.Num) (u now V S κ₀ K : ℕ) : Prop where
  one : OneEach W.P
  run : OkRun W.P W.es
  place : I.Ok W
  dates : u ≤ now ∧ now ≤ W.es.length
  cuts : Cuts W I g g' cut cut'
  order : C.r₁ < C.c₁ ∧ C.c₁ ≤ C.c₂
  labels : 0 ≤ C.r₁ ∧ C.c₂ ≤ W.n
  low : ∀ D, u ≤ D → D ≤ now → I.score W D C.r₁ C.c₂ ≤ V
  small : V ≤ W.n
  /-- the induction hypothesis with its rank -/
  kids : ∀ back k, k < ar g g' back → ∀ r : Script A, r.I = seat W I C cut cut' u back k → r.now ≤ now → r.Right Y W S κ₀ → Claims M' K A Y W r

variable {A : Maker} {Y : Spec A} {W : Truth} {I : Ind.Place} {C : Box} {g g' : ℕ} {cut cut' : ℕ → ℤ} {M' : Ind.Num} {u now V S κ₀ K : ℕ}

namespace Env

variable (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K)
include E

theorem ok {v s : ℕ} (h : v ≤ s) : (at_ W I C g cut v s).Ok := at_ok E.one E.run h E.cuts E.order

theorem turned (v s : ℕ) : Turned (at_ W I C g cut v s) g' (local_ W cut') := at_turned E.cuts

theorem top {v s : ℕ} (h1 : u ≤ v) (h2 : v ≤ s) (h3 : s ≤ now) (d : Bool) : (at_ W I C g cut v s).T d C.r₁ C.c₂ ≤ V := by
  rw [at_T E.one E.run h2 E.cuts]
  cases d
  · exact E.low v h1 (h2.trans h3)
  · exact E.low s (h1.trans h2) h3

theorem cut_mono' : ∀ {i m : ℕ}, i ≤ m → m ≤ g' → cut' i ≤ cut' m := fun {i m} hm => by
  induction m, hm using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ m _ ih => exact fun q => (ih (by omega)).trans (E.cuts.mono' m (by omega))

theorem cut_mono : ∀ {i m : ℕ}, i ≤ m → m ≤ g → cut i ≤ cut m := fun {i m} hm => by
  induction m, hm using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ m _ ih => exact fun q => (ih (by omega)).trans (E.cuts.mono m (by omega))

theorem seat_ok {back : Bool} {k : ℕ} (hk : k < ar g g' back) : (seat W I C cut cut' u back k).Ok W := by
  have p := E.place.slab
  have o := E.order
  have l := E.labels
  have c1 := E.cuts.first
  have c2 := E.cuts.first'
  have dd := E.dates
  cases back
  · have hk : k < g := hk
    have a := E.cut_mono (Nat.zero_le k) hk.le
    have b := E.cut_mono (show k + 1 ≤ g from hk) le_rfl
    have m := E.cuts.mono k hk
    refine ⟨?_, ?_, dd.1.trans dd.2⟩
    · show 0 ≤ cut k ∧ cut k ≤ cut (k + 1) ∧ cut (k + 1) ≤ W.X
      omega
    · show 0 ≤ C.r₁ ∧ C.r₁ ≤ C.c₂ ∧ C.c₂ ≤ W.n
      omega
  · have hk : k < g' := hk
    have a := E.cut_mono' (Nat.zero_le k) hk.le
    have b := E.cut_mono' (show k + 1 ≤ g' from hk) le_rfl
    have m := E.cuts.mono' k hk
    refine ⟨?_, ?_, dd.1.trans dd.2⟩
    · show 0 ≤ cut' k ∧ cut' k ≤ cut' (k + 1) ∧ cut' (k + 1) ≤ W.X
      omega
    · show (0 : ℤ) ≤ W.n - C.c₁ ∧ (W.n - C.c₁ : ℤ) ≤ W.n - C.r₁ ∧ (W.n - C.r₁ : ℤ) ≤ W.n
      omega

theorem fwd_bounds {v k : ℕ} (h1 : u ≤ v) (h2 : v ≤ now) (hk : k ≤ g) (i : ℤ) {x : ℤ} (hx : C.r₁ ≤ x ∧ x ≤ C.c₂) : -(V : ℤ) ≤ fwdF W I C g cut v k i x ∧ fwdF W I C g cut v k i x ≤ V :=
  Low.bounds (E.ok le_rfl) false (E.top h1 le_rfl h2 false) hk i hx

theorem bwd_bounds {v k : ℕ} (h1 : u ≤ v) (h2 : v ≤ now) (hk : k ≤ g') {i x : ℤ} (hx : x ≤ C.c₁ - C.r₁) : 0 ≤ bwdF W I C g g' cut cut' v k i x ∧ bwdF W I C g g' cut cut' v k i x ≤ V :=
  back_bounds (E.ok le_rfl) (E.turned v v) (E.top h1 le_rfl h2 false) hk hx

/-- **The family of a group is one that it may assume.** -/
theorem fam_ok {back : Bool} {k v : ℕ} (hk : k < ar g g' back) (h1 : u ≤ v) (h2 : v ≤ now) : (famOf W I C g g' cut cut' back k).Ok (seat W I C cut cut' u back k) W.n S v := by
  have o := E.order
  have l := E.labels
  have sm := E.small
  cases back
  · have hk : k < g := hk
    refine ⟨?_, fun h => (Bool.false_ne_true h).elim, fun _ _ => rfl, fun i i' _ _ _ => ?_, ?_, fun i x f f' => ?_, fun i x f => ?_⟩
    · show C.r₁ ≤ C.c₁ ∧ C.c₁ - C.r₁ ≤ W.n
      omega
    · show C.r₁ ≤ C.r₁ ∧ C.r₁ ≤ C.r₁ ∧ C.r₁ ≤ C.c₂
      omega
    · exact (Low.good (E.ok (le_refl v)) (Nat.le_refl _)).rises k hk.le false
    · exact Low.steps false k i f.2.1
    · have := E.fwd_bounds h1 h2 hk.le i (x := x) ⟨f.2.1, Int.lt_add_one_iff.1 f.2.2⟩
      show |fwdF W I C g cut v k i x| ≤ W.n
      rw [abs_le]; omega
  · have hk : k < g' := hk
    refine ⟨?_, fun h => (Bool.false_ne_true h).elim, fun _ _ => rfl, fun i i' _ _ _ => ?_, ?_, fun i x f f' => ?_, fun i x f => ?_⟩
    · show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) - 0 ≤ W.n
      omega
    · show (W.n - C.c₁ : ℤ) ≤ W.n - C.c₁ ∧ (W.n - C.c₁ : ℤ) ≤ W.n - C.c₁ ∧ (W.n - C.c₁ : ℤ) ≤ W.n - C.r₁
      omega
    · intro s t j j' hs st ft jj hj
      have e1 : s = 0 := by have a : (0 : ℤ) ≤ s := hs.1; have b : s < 0 + 1 := hs.2; omega
      have e2 : t = 0 := by have a : (0 : ℤ) ≤ t := ft.1.1; have b : t < 0 + 1 := ft.1.2; omega
      subst e1 e2; rw [add_comm]
    · obtain rfl : i = 0 := by have a : (0 : ℤ) ≤ i := f.1.1; have b : i < 0 + 1 := f.1.2; omega
      have := back_steps (Z := at_ W I C g cut v v) (g' := g') (cut' := local_ W cut') k false (x - (W.n - C.c₁))
      show bwdF W I C g g' cut cut' v k 0 (x - (W.n - C.c₁)) ≤ bwdF W I C g g' cut cut' v k 0 (x + 1 - (W.n - C.c₁)) ∧ bwdF W I C g g' cut cut' v k 0 (x + 1 - (W.n - C.c₁)) ≤ bwdF W I C g g' cut cut' v k 0 (x - (W.n - C.c₁)) + 1
      rw [show x + 1 - (W.n - C.c₁ : ℤ) = x - (W.n - C.c₁) + 1 by ring]; exact this
    · have e : x < W.n - C.r₁ + 1 := f.2.2
      have := E.bwd_bounds h1 h2 hk.le (i := i) (x := x - (W.n - C.c₁)) (by omega)
      show |bwdF W I C g g' cut cut' v k i (x - (W.n - C.c₁))| ≤ W.n
      rw [abs_le]; omega

/-- **What the crossing lends is right**, for every opening it has kept. -/
theorem lent_right {x : Cross A} {c n j κ : ℕ} {O : List Begin} (hb : Book x c O) (hc : c ≤ n) (hj : j < O.length) (hp : Page W I C g g' cut cut' V κ O[j]) (hx : x.a = C.r₁ ∧ x.μ = C.c₁ ∧ x.n = W.n) (hκ : ap n + tp n + κ ≤ κ₀)
    {back : Bool} {k : ℕ} (hk : k < ar g g' back) : (x.lent back k).Right (famOf W I C g g' cut cut' back k) W (seat W I C cut cut' u back k) κ₀ O[j].date := by
  obtain ⟨x1, x2, x3⟩ := hx
  have o := E.order
  have rd : ∀ {a : Entry} {S : Shape} {F : Mat} {κ κ' : ℕ}, a.Reads S F κ → κ ≤ κ' → a.Reads S F κ' := fun h q => Entry.Reads.mono h q
  cases back
  · have hk : k < g := hk
    obtain ⟨B, b1, b2⟩ := hp.front k hk.le
    obtain ⟨B', b1', b2'⟩ := hp.front (k + 1) hk
    refine ⟨⟨x1, x2⟩, fun i _ _ => ⟨x1, Nat.zero_le _⟩, rd (profile_spec hb hc hj (back := false) b1 b2 (fun i v f => f) fun i v f => rfl) hκ, rd (profile_spec hb hc hj (back := false) b1' b2' (fun i v f => f) fun i v f => ?_) hκ⟩
    have := (Low.good (E.ok (le_refl O[j].date)) (Nat.le_refl _)).next k hk false i v f
    refine Eq.trans ?_ this.symm
    show mx C.r₁ v _ = mx C.r₁ v _
    congr 1
  · have hk : k < g' := hk
    obtain ⟨B, b1, b2⟩ := hp.back k hk.le
    obtain ⟨B', b1', b2'⟩ := hp.back (k + 1) hk
    have dl : x.δ = W.n - C.c₁ := by unfold Cross.δ; rw [x3, x2]
    have fs : ∀ i v, ((famOf W I C g g' cut cut' true k).shape (seat W I C cut cut' u true k).e).Feas i v → (full 0 0 0 (C.c₁ - C.r₁)).Feas i (v - x.δ) := fun i v f => by
      have a : (0 : ℤ) ≤ i := f.1.1
      have b : i < 0 + 1 := f.1.2
      have c : (W.n - C.c₁ : ℤ) ≤ v := f.2.1
      have d : v < W.n - C.r₁ + 1 := f.2.2
      rw [feas_full']; omega
    refine ⟨⟨rfl, rfl⟩, fun i _ _ => ⟨dl, Nat.zero_le _⟩, rd (profile_spec hb hc hj (back := true) b1 b2 fs fun i v f => ?_) hκ, rd (profile_spec hb hc hj (back := true) b1' b2' fs fun i v f => ?_) hκ⟩
    · show bwdF W I C g g' cut cut' O[j].date k i (v - (W.n - C.c₁)) = bwdF W I C g g' cut cut' O[j].date k i (v - x.δ)
      rw [dl]
    · have f' := feas_full'.1 (fs i v f)
      rw [dl] at f'
      have gd := Src.Ok.good (backOk _ _ _ (E.ok (le_refl O[j].date)) (E.turned O[j].date O[j].date)) (Nat.le_refl _)
      have := gd.next k hk false i (v - (W.n - C.c₁)) ⟨⟨f'.1.1, Int.lt_add_one_iff.2 f'.1.2⟩, f'.2.1, Int.lt_add_one_iff.2 f'.2.2⟩
      show _ = bwdF W I C g g' cut cut' O[j].date (k + 1) i (v - x.δ)
      rw [dl]
      refine Eq.trans ?_ this.symm
      show mx (W.n - C.c₁) v _ = mx 0 (v - (W.n - C.c₁)) _
      rw [← Pass.mx_up (δ := (W.n - C.c₁ : ℤ)) f'.2.1]
      rw [zero_add, sub_add_cancel]
      congr 1; funext y
      show bwdF W I C g g' cut cut' O[j].date k i (y - (W.n - C.c₁)) + _ = bwdF W I C g g' cut cut' O[j].date k i (y - (W.n - C.c₁)) + ((at_ W I C g cut O[j].date O[j].date).back g' (local_ W cut')).row.M k false (y - (W.n - C.c₁)) (v - (W.n - C.c₁))
      rw [back_raw (u := u) E.one E.run le_rfl, sub_add_cancel, sub_add_cancel]; rfl

end Env

end RangeLIS.Curve.Low
