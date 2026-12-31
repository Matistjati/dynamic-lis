import RangeLIS.PaperText.EGeneralTime
import RangeLIS.PaperText.NContract

/-!
# `lem:general` (b) with the build of the text, `Õ(m+1)`, for any side of a layer with the contract `SideGoodT` (`NContract.lean`)

`SideGoodT` has the height `H` at the build only in its bound, and the program does not get it.  The height of a side is at most the number of its points, so `H = |Z|` is allowed, and the build of a side takes `Õ(|Z| + r + 1)` steps.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.PaperText.E DynLIS.CubeOuter DynLIS.CubeBlock
open RangeLIS.PaperText.Cube (SideGoodT)
open WaveLIS (Point Sorted)
open DirectLIS (Grid)
open DynLIS.CubeBlock.K9
open RangeLIS.Steps

variable {σ : Type} {O : SideOps σ} {inv : SideInv σ} {R : Price} {T n : ℕ} {l r : ℤ} {w : Win} {ps : List Point}

/-- The price of one point at the build. -/
def fast_price (R : Price) : {P : Price // ∀ n, 6 * R.unit (size n) 0 + 10 * lg n + 10 ≤ P.unit n 0} := unit_bound R 6 10

/-- One side: `H` is the number of its points. -/
theorem side_build_fast (h : SideGoodT O inv R) (hT : 1 ≤ T) (b : Wide n l r) {V : ℤ → ℤ} {src : List Point} (rd : Ready n (frame n l r) V src) (v : ℤ → Run ℤ) {Z : Grid}
    (hZ : InGrid (frame n l r).X (frame n l r).Y Z) (past : ∀ z ∈ Z, Past V z ∧ ∀ p ∈ src, z.1 ≠ p.1 ∧ z.2 ≠ p.2) :
    (O.build (size n) T (frame n l r).X (frame n l r).Y v src Z).cost ≤ R.unit (size n) 0 * (2 * Z.length + src.length + 1) := by
  have := h.build (size n) T Z.length _ _ V src hT b.zeroX b.zeroY b.fits rd.1 rd.2.1 rd.2.2.1 rd.2.2.2 v Z hZ past ((DynLIS.lis_le_length _).trans (List.length_map _).le)
  refine this.trans (Nat.mul_le_mul_left _ ?_)
  have := Nat.div_le_self Z.length T
  omega

/-- **The build of the legs in `Õ(m+1)` steps**: "the pivots are an antichain of points of `𝒫₀`, so that `r ≤ m`". -/
theorem leg_build_fast (h : SideGoodT O inv R) (hT : 1 ≤ T) {Y : Grid} (hY : Sorted Y) (sm : Small n l r Y) (_low : Low T w Y l r) (st : Stairs ps)
    (hp : ∀ p ∈ ps, p ∈ w.pts Y l r) (hn : (w.pts Y l r).length ≤ n) {P : Price} (hP : ∀ n, 6 * R.unit (size n) 0 + 10 * lg n + 10 ≤ P.unit n 0) :
    ((legOps O T n l r).build w (w.pts Y l r) ps).cost ≤ P.unit n 0 * ((w.pts Y l r).length + 1) := by
  have fit : ∀ z ∈ w.pts Y l r, Fit n z.2 := fun z hz => by
    obtain ⟨m, a, _⟩ := mem_pts.1 hz; exact sm.2.2 z m a.1 a.2
  have pts := pts_of hY fit
  have nd : ps.Nodup := st.imp fun h e => by rw [e] at h; exact lt_irrefl _ h.2
  have few := (List.subperm_of_subset nd hp).length_le
  have b : Base n l r w ps := ⟨⟨sm.1, sm.2.1⟩, st, few.trans hn, fun p m => ⟨(mem_pts.1 (hp p m)).2.1, fit p (hp p m), (mem_pts.1 (hp p m)).2.2⟩⟩
  have U := side_build_fast h hT b.toWide (up_ready b) (cutS (frame n l r) (ps.map (frame n l r).pivot)) (upper_grid pts.sorted pts.held) (upper_facts b pts hp)
  have D := side_build_fast h hT b.toWide (down_ready b) (turnS (frame n l r) (ps.map (frame n l r).pivot)) (lower_grid pts.sorted pts.held) (lower_facts b pts)
  have e : backs (frame n l r) ps = (K9.backS (frame n l r) ps []).val := by rw [(backS_run ps []).1, List.append_nil]; rfl
  have cu : (upper (frame n l r) ps (w.pts Y l r)).length ≤ (w.pts Y l r).length := by
    unfold upper; rw [List.length_map]; exact List.length_filter_le ..
  have cd : (lower (frame n l r) ps (w.pts Y l r)).length ≤ (w.pts Y l r).length := by
    unfold lower turned; rw [List.length_reverse, List.length_map, List.length_map]; exact List.length_filter_le ..
  have cb : (backs (frame n l r) ps).length = ps.length := by simp [backs]
  have cs := splitS_cost (F := frame n l r) b.len (w.pts Y l r) []
  simp only [legOps, legBuildS, cost_bind, cost_tick, val_toArrayL, cost_toArrayL, val_mapL, cost_mapL, splitS_val st, cost_pure,
    List.append_nil, (backS_run ps []).2, ← e]
  rw [List.length_map] at U; rw [cb] at D
  have hP := hP n
  generalize (w.pts Y l r).length = m at *
  generalize R.unit (size n) 0 = u at *
  have mu : u * (2 * (upper (frame n l r) ps (w.pts Y l r)).length + ps.length + 1) ≤ u * (3 * (m + 1)) := Nat.mul_le_mul_left _ (by omega)
  have md : u * (2 * (lower (frame n l r) ps (w.pts Y l r)).length + ps.length + 1) ≤ u * (3 * (m + 1)) := Nat.mul_le_mul_left _ (by omega)
  have fin := Nat.mul_le_mul_right (m + 1) hP
  have e1 : (6 * u + 10 * lg n + 10) * (m + 1) = 2 * (u * (3 * (m + 1))) + (2 * lg n + 2) * (m + 1) + 8 * (lg n * (m + 1)) + 8 * (m + 1) := by ring
  omega

/-- **`lem:general` (b)**: "A structure for the legs `a_i(x) = ch((a,x),p_i)` … and `b_i(z) = ch(p_i,(b,z))` … can be built in `Õ(m+1)` time and changed in `Õ(S+(r+1)(1+2^k))` time for an event.  The change returns for each `i`
the interval on which `a_i` changes and the one on which `b_i` changes. … a single value is read in `Õ(1)` time, in *every* state."
For every side `L` of a layer with the contract `SideGoodT` (`NContract.lean`).  Pivot `p_{i+1}` has the number `i`.  Difference to the text: none. -/
theorem lem_general_b_full {σ : Type} (L : SideOps σ) {inv₀ : SideInv σ} {R : Price} (hL : SideGoodT L inv₀ R) : ∃ C e : ℕ, ∀ (n S T k r : ℕ) (a b α β : ℤ) (P : ℕ → Finset E.Pt) (p : ℤ → E.Pt), 1 ≤ S → History a b α β S T P → len (P 0) ≤ 800 * 2 ^ k * S →
    Fits n a b α β (P 0) → Anti r p → (∀ i : ℤ, 1 ≤ i → i ≤ r → p i ∈ P 0) → ∀ X, E.Lists T P X → let O := legOps L S n a b
    ∃ s : ℕ → _, s 0 = (O.build (win α β k) (X 0) (pivList r p)).val ∧ (O.build (win α β k) (X 0) (pivList r p)).cost ≤ C * lg n ^ e * ((P 0).card + 1) ∧
      (∀ t ≤ T, ∀ i : ℕ, i < r →
        (∀ x, α ≤ x → x ≤ (p (i + 1)).2 → (O.readF (s t) i x).val = ch (P t) (a, x) (p (i + 1)) ∧ (O.readF (s t) i x).cost ≤ C * lg n ^ e) ∧
        ∀ z, (p (i + 1)).2 ≤ z → z ≤ β → (O.readB (s t) i z).val = ch (P t) (p (i + 1)) (b, z) ∧ (O.readB (s t) i z).cost ≤ C * lg n ^ e) ∧
      ∀ t < T, ∃ (c : E.Pt) (add : Bool), IsEvent P t c add ∧ let q := O.event (s t) c add
        s (t + 1) = q.val.2.1 ∧ q.cost ≤ C * lg n ^ e * (S + (r + 1) * (1 + 2 ^ k)) ∧ ∀ i : ℕ, i < r → ∃ o, q.val.2.2[i]? = some o ∧
          (∀ x, α ≤ x → x ≤ (p (i + 1)).2 → (ch (P t) (a, x) (p (i + 1)) ≠ ch (P (t + 1)) (a, x) (p (i + 1)) ↔ ∃ B ∈ o.1, B.Row x)) ∧
          ∀ z, (p (i + 1)).2 ≤ z → z ≤ β → (ch (P t) (p (i + 1)) (b, z) ≠ ch (P (t + 1)) (p (i + 1)) (b, z) ↔ ∃ I ∈ o.2, I.At z) := by
  classical
  obtain ⟨P₁, h₁⟩ := faceLegs L R
  obtain ⟨P₂, h₂⟩ := fast_price R
  obtain ⟨PL, hPL⟩ : K3.Cheap fun n κ => P₁.unit n κ + P₂.unit n κ := by cheap
  refine ⟨PL.c, PL.e, fun n S T k r a b α β P p hS hh hl hn hp hpP X hX => ?_⟩
  obtain ⟨read, build, event⟩ := h₁ inv₀ hL.good S n a b hS
  have unit : PL.unit n 0 = PL.c * lg n ^ PL.e := by rw [Price.unit, zero_add, mul_one]
  have le1 : P₁.unit n 0 ≤ PL.unit n 0 := (Nat.le_add_right _ _).trans (hPL n 0)
  have le2 : P₂.unit n 0 ≤ PL.unit n 0 := (Nat.le_add_left _ _).trans (hPL n 0)
  unfold LegReads at read
  rw [← unit]
  have len : (pivList r p).length = r := by simp [pivList]
  have key : ∀ i : ℕ, i < r → α < (p (i + 1)).2 ∧ (p (i + 1)).2 ≤ β := fun i hi => (hh.rect 0 (Nat.zero_le _) _ (hpP (i + 1) (by omega) (by omega))).2
  have st : Stairs (pivList r p) := by
    refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {i j} hi hj l => ?_)
    have hj := List.mem_range.1 hj
    have up := hp.up (i + 1) (j + 1) (by omega) (by omega) (by omega)
    have we := hp.west (i := i + 1) (j := j + 1) (by omega) (by omega) (by omega)
    refine ⟨up.le, lt_of_le_of_ne we fun e => ?_⟩
    have := hh.one 0 (Nat.zero_le _) _ (hpP (j + 1) (by omega) (by omega)) _ (hpP (i + 1) (by omega) (by omega)) (Or.inl e)
    rw [this] at up; exact lt_irrefl _ up
  have piv : ∀ q ∈ pivList r p, q ∈ (win α β k).pts (X 0) a b := fun q hq => by
    rw [hX.pts hh, (hX 0 (Nat.zero_le _)).2]
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
    have := List.mem_range.1 hi
    exact hpP _ (by omega) (by omega)
  have few : ((win α β k).pts (X 0) a b).length ≤ n := by rw [hX.pts hh, hX.length]; exact hn.points
  have low := hX.low hh (k := k) (by rw [mul_comm S, ← mul_assoc]; exact hl)
  obtain ⟨b1, -⟩ := build (win α β k) (X 0) (pivList r p) (hX 0 (Nat.zero_le _)).1 (hn.small hX hh) low st piv few
  have b2 := leg_build_fast hL hS (hX 0 (Nat.zero_le _)).1 (hn.small hX hh) low st piv few h₂
  rw [hX.pts hh] at b1 b2
  choose! cs ad g0 g1 g2 using fun t (ht : t < T) => hX.grew hh ht
  let s : ℕ → _ := fun t => Nat.rec (motive := fun _ => _) ((legOps L S n a b).build (win α β k) (X 0) (pivList r p)).val (fun t s => ((legOps L S n a b).event s (cs t) (ad t)).val.2.1) t
  have fit : ∀ t < T, Fit n (cs t).2 := fun t ht => ⟨hn.keys.1.trans (g1 t ht).1.le, (g1 t ht).2.trans hn.keys.2⟩
  have inv : ∀ t ≤ T, legInv inv₀ S n a b (s t) (win α β k) (X t) (pivList r p) t := by
    intro t
    induction t with
    | zero => exact fun _ => b1
    | succ t ih => exact fun ht => (event (s t) _ (X t) _ t (X (t + 1)) (cs t) (ad t) (ih (by omega)) (lt_of_lt_of_le ht hh.few) (win_holds.2 (g1 t ht)) (fit t ht) (g2 t ht)).2.1
  refine ⟨s, rfl, by rw [← hX.length]; exact b2.trans (Nat.mul_le_mul_right _ le2), fun t ht i hi => ?_, fun t ht => ⟨cs t, ad t, g0 t ht, rfl, ?_⟩⟩
  · obtain ⟨r1, r2⟩ := read (s t) _ (X t) _ t (inv t ht) i _ (pivList_get hi)
    refine ⟨fun x h1 h2 => ?_, fun z h1 h2 => ?_⟩
    · have := r1 x h2 (win_covers.2 ⟨h1, (key i hi).2⟩)
      rw [hX.score hh ht] at this
      exact ⟨this.1, this.2.trans le1⟩
    · have := r2 z h1 (win_covers.2 ⟨(key i hi).1.le, h2⟩)
      rw [hX.score hh ht] at this
      exact ⟨this.1, this.2.trans le1⟩
  · obtain ⟨-, -, e3, e4, e5⟩ := event (s t) _ (X t) _ t (X (t + 1)) (cs t) (ad t) (inv t ht.le) (lt_of_lt_of_le ht hh.few) (win_holds.2 (g1 t ht)) (fit t ht) (g2 t ht)
    rw [len] at e3 e5
    refine ⟨e5.trans (Nat.mul_le_mul_right _ le1), fun i hi => ?_⟩
    obtain ⟨o, ho⟩ : ∃ o, ((legOps L S n a b).event (s t) (cs t) (ad t)).val.2.2[i]? = some o := ⟨_, List.getElem?_eq_getElem (by rw [e3]; exact hi)⟩
    obtain ⟨f1, f2⟩ := e4 i _ o (pivList_get hi) ho
    refine ⟨o, ho, fun x h1 h2 => ?_, fun z h1 h2 => ?_⟩
    · have := f1 x h2 (win_covers.2 ⟨h1, (key i hi).2⟩)
      cases had : ad t <;> simp only [had, Bool.false_eq_true, ite_true, ite_false] at this <;> rw [hX.score hh ht.le, hX.score hh (t := t + 1) ht] at this
      · exact ⟨fun h => this.1 (by exact_mod_cast h), fun h => by exact_mod_cast this.2 h⟩
      · exact ⟨fun h => this.1 (by exact_mod_cast h.symm), fun h => by exact_mod_cast (this.2 h).symm⟩
    · have := f2 z h1 (win_covers.2 ⟨(key i hi).1.le, h2⟩)
      unfold bump at this
      cases had : ad t <;> simp only [had, Bool.false_eq_true, ite_true, ite_false] at this <;> rw [hX.score hh ht.le, hX.score hh (t := t + 1) ht] at this <;> split_ifs at this with q
      · exact ⟨fun _ => q, fun _ => by omega⟩
      · exact ⟨fun h => absurd (by omega) h, fun h => absurd h q⟩
      · exact ⟨fun _ => q, fun _ => by omega⟩
      · exact ⟨fun h => absurd (by omega) h, fun h => absurd h q⟩

end RangeLIS.PaperText.Below
