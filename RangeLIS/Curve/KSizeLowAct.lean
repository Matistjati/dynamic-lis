import RangeLIS.Curve.KSizeLowSeen

/-!
# The size of the stored numbers, low crossings 3: one opening of the life

**Paper:** `sec:formal`, "The size of the numbers".

`beginIn M`: all numbers of a kept opening.  `Say`: the state of a crossing with small openings, tidy tables, and groups that were told only small numbers.  `open_said`: `Cross.openT` keeps it.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Low
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.PaperText.Below (Ev)

variable {A : Maker} {P : InnerIn} {MM : ℤ} {Y : Spec A} {W : Truth} {I : Ind.Place} {C : Box} {g g' : ℕ} {cut cut' : ℕ → ℤ} {M' : Ind.Num} {u now V S κ₀ K L H c κ D : ℕ} {x : Low.Cross A} {O : List Low.Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A} {X M : ℤ}

/-- **All numbers of a kept opening**: its date, the direct stores at all cuts, the last family, the rectangles, the comparison with the opening before. -/
def beginIn (M : ℤ) : Low.Begin → Prop
  | ⟨date, back, front, exit, rects, diff⟩ => (date : ℤ) ≤ M ∧ ((∀ s ∈ back.toList, Sized M (sweepN s)) ∧ ∀ s ∈ front.toList, Sized M (sweepN s)) ∧ Sized M (sweepN exit) ∧ (∀ r ∈ rects, RectAt M M r) ∧ Sized M (indexN diff)

/-- **The state of a crossing in a life with small numbers.** -/
structure Say (P : InnerIn) (MM X M : ℤ) (Y : Spec A) (W : Truth) (I : Ind.Place) (C : Box) (g g' : ℕ) (cut cut' : ℕ → ℤ) (u V S κ₀ D : ℕ) (x : Low.Cross A) (O : List Low.Begin) (kl : Bool → List (Kid A)) : Prop where
  rows : ∀ back, RowSaid P MM Y W I C g g' cut cut' u S κ₀ D x (O.map Low.Begin.date) back (kl back)
  tidy : (∀ back, Tidy (x.kids back)) ∧ Tidy x.opens
  pages : ∀ o ∈ O, beginIn M o ∧ ∀ r ∈ o.rects, RectAt X (V + 1) r

theorem rect_mono {H H' w w' : ℤ} {r : Rect} (h : RectAt H w r) (h1 : H ≤ H') (h2 : w ≤ w') : RectAt H' w' r := ⟨h.1.mono h1, h.2.trans h2⟩

theorem keep_in (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hX : Above W X) (hM : 6 * X ≤ M) (hD : (D : ℤ) ≤ X)
    (s : ∀ o ∈ O, ∀ r ∈ o.rects, RectAt X (V + 1) r) (l : ∀ o ∈ O, o.rects.length ≤ 2 * V + 1) {o : Low.Opening Ver} (ho : OpIn X X X X (2 * V * W.n ^ 4) (V + 1) o) (lo : o.rects.length ≤ 2 * V + 1) :
    beginIn M (x.keepT D o).val ∧ ∀ r ∈ (x.keepT D o).val.rects, RectAt X (V + 1) r := by
  obtain ⟨x1, x2, x3⟩ := h.ends
  have la := E.labels
  have od := E.order
  have sm : (V : ℤ) ≤ W.n := by exact_mod_cast E.small
  have a1 := hX.small
  have a4 := hX.square
  obtain ⟨back, front, exit, turn, rects, ind⟩ := o
  obtain ⟨⟨o1, o2⟩, ⟨o3, o4⟩, o5⟩ := ho
  have bd : ∀ q : ℤ, 0 ≤ q → q ≤ W.n → |q| ≤ X := fun q q1 q2 => by rw [abs_of_nonneg q1]; omega
  have sw : ∀ {q : Sweep}, SweepIn X X q → Sized M (sweepN q) := fun hq => (hq.sized (by omega) (by omega)).mono (by omega)
  have prev : ∀ {Q : List Rect}, Q.length ≤ 2 * V + 1 → (∀ r ∈ Q, RectAt X (V + 1) r) → Sized M (indexN (Low.periodT x.a x.μ x.b Q rects).val) := fun {Q} q1 q2 => by
    refine (period_in (V := V) ⟨by rw [x1]; exact bd _ (by omega) (by omega), by rw [x2]; exact bd _ (by omega) (by omega), by rw [x3]; exact bd _ (by omega) (by omega)⟩ ⟨q1, lo⟩ q2 o5).mono ?_
    have : (4 * (V : ℤ) + 2) * (4 * V + 12) ≤ (4 * W.n + 2) * (4 * W.n + 12) := mul_le_mul (by omega) (by omega) (by positivity) (by positivity)
    omega
  have store : ∀ {R : List (Low.Kept Ver)} {t : Sweep}, (∀ K ∈ R, KeptIn X X X X (2 * V * W.n ^ 4) K) → SweepIn X X t → ∀ q ∈ ((R.map Low.Kept.store) ++ [t]).toArray.toList, Sized M (sweepN q) := fun h1 h2 q hq => by
    rw [List.toList_toArray] at hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hq
      exact sw (h1 K hK).1
    · rw [List.mem_singleton] at hq; subst hq; exact sw h2
  have get := (h.book.rep.get le_rfl (k := x.m - 1) (by have := h.book.rep.len; have := h.book.num; omega)).1
  have er : (x.keepT D ⟨back, front, exit, turn, rects, ind⟩).val = ⟨D, ((back.map Low.Kept.store) ++ [turn]).toArray, ((front.map Low.Kept.store) ++ [exit]).toArray, exit, rects,
      (Low.periodT x.a x.μ x.b (match O[x.m - 1]? with | none => rects | some q => q.rects) rects).val⟩ := by
    rw [← get]; rfl
  rw [er]
  refine ⟨⟨by omega, ⟨store o1 o4, store o2 o3⟩, sw o3, fun r hr => rect_mono (o5 r hr) (by omega) (by omega), ?_⟩, o5⟩
  cases hq : O[x.m - 1]? with
  | none => exact prev lo o5
  | some q => exact prev (l q (List.mem_of_getElem? hq)) (s q (List.mem_of_getElem? hq))

/-- The versions that an opening tells. -/
theorem kept_vers {G : ℕ} {K : Low.Kept Ver} (h : KeptIn X X X X G K) (h0 : 3 ≤ X) (hG : (G : ℤ) ≤ X) : VersIn (6 * X) K.vers := h.2.vers (by omega) (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 400000 in
/-- **One opening keeps the state small.** -/
theorem open_said (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hK : 1 ≤ K) (hM : M'.S = S ∧ 1 ≤ S ∧ 1 ≤ M'.save) (hD : u ≤ D ∧ D ≤ now) (hO : ∀ o ∈ O, o.date < D) (hc : O.length ≤ c)
    {nn : ℕ} (hn : W.n ^ 4 ≤ nn ∧ W.n ≤ nn ∧ g ≤ nn ∧ g' ≤ nn) (hn' : c ≤ nn) (hκ : openGood.1.unit nn 0 ≤ κ) (hκ₀ : ap nn + tp nn + κ ≤ κ₀)
    (bl : BlocksAt X Y W I C g g' cut cut' u S κ₀ now) (hX : Above W X) (hXM : 6 * X ≤ M) (dX : (D : ℤ) ≤ X) (pv : ∀ Vs, VersIn (6 * X) Vs → ∃ m ≤ MM, P.vers m Vs) (s : Say P MM X M Y W I C g g' cut cut' u V S κ₀ D x O kl)
    {O' : List Low.Begin} {kl' : Bool → List (Kid A)} {rs' : Bool → ℕ → Script A} (h' : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D (x.openT D).val O' kl' rs') : Say P MM X M Y W I C g g' cut cut' u V S κ₀ D (x.openT D).val O' kl' := by
  obtain ⟨⟨v1, v2, v3, v4⟩, seen, -⟩ := view_spec h E hK hM hD.2 hn hκ (t := D) hD.1 le_rfl
  have sin := seen_in h E hK hM hD.2 hD.1 le_rfl bl hX
  set v := x.viewT D with ev
  obtain ⟨p1, p2, -, -⟩ := keep_spec h E hD ⟨hn.2.1, hn'⟩ seen
  obtain ⟨q1, q2⟩ := keep_in h E hX hXM dX (fun o ho => (s.pages o ho).2) (fun o ho => (h.pages o ho).boxes.2) sin seen.boxes.2
  set r := x.keepT D v.val.op with er
  have T1 := (h.book.rep.push le_rfl hc r.val).1
  have T3 := s.tidy.2.at h.book.rep (k := O.length) hc r.val
  rw [← h.book.num] at T1 T3
  set z : Low.Cross A := { x with opens := (x.opens.put x.m r.val).val, m := x.m + 1, run := 0 } with ez
  have bz : Book z c (O ++ [r.val]) := ⟨T1, by show x.m + 1 = _; rw [h.book.num]; simp, by
    rw [List.map_append, List.pairwise_append]
    refine ⟨h.book.dates, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
    rw [List.map_singleton, List.mem_singleton, p1] at hb
    subst hb; exact hO o ho⟩
  have pgs : ∀ o ∈ O ++ [r.val], Page W I C g g' cut cut' V κ o := fun o ho => (List.mem_append.1 ho).elim (h.pages o) fun a => by rw [List.mem_singleton] at a; subst a; exact p2
  have dts : (O ++ [r.val]).map Low.Begin.date = O.map Low.Begin.date ++ [D] := by rw [List.map_append, List.map_singleton, p1]
  have right : ∀ back k, k < ar g g' back → ∀ π ∈ O.map Low.Begin.date ++ [D], (z.lent back k).Right (famOf W I C g g' cut cut' back k) W (seat W I C cut cut' u back k) κ₀ π := fun back k hk π hπ => by
    rw [← dts] at hπ
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hπ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
    exact E.lent_right (u := u) bz hn' hj (pgs _ (List.getElem_mem hj)) ⟨h.ends.1, h.ends.2.1, h.grid.2⟩ hκ₀ hk
  have a1 := hX.small
  have G0 : ((2 * V * W.n ^ 4 : ℕ) : ℤ) ≤ X := le_trans (by exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 E.small)) hX.prod
  -- each group
  have each : ∀ back k, k < ar g g' back → ∃ p d r', (rowOf v.val.op back)[k]? = some p ∧ (kl back)[k]? = some d ∧ d.I = seat W I C cut cut' u back k ∧
      Follows Y W S κ₀ r' (seat W I C cut cut' u back k) (famOf W I C g g' cut cut' back k) D (z.lent back k) (told z back D k d (A.capture d.st D).val p).st (O.map Low.Begin.date ++ [D]) ∧ SaidIn P MM r' := fun back k hk => by
    obtain ⟨p, d, b1, b2, b3⟩ := seen.kid hk
    obtain ⟨d', r₀, c1, c2, c3, c4⟩ := s.rows back k hk
    obtain rfl : d = d' := by rw [b2] at c1; exact Option.some.inj c1
    obtain ⟨f1, -⟩ := c3.opening (q' := z.lent back k) (fun π hπ => by obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hπ; exact hO o ho) (right back k hk) (E.fam_ok hk hD.1 hD.2) (by cases back <;> rfl) (b3.dear (by omega))
    refine ⟨p, d, _, b1, b2, c2, f1, said_snoc c4 (fun C₁ V₁ e => ?_) fun _ e => by cases e⟩
    have e : Cmd.open_ (A.capture d.st D).val p.vers = Cmd.open_ C₁ V₁ := e
    injection e with e1 e2
    subst e2
    have hp : p ∈ rowOf v.val.op back := List.mem_of_getElem? b1
    refine pv _ (kept_vers (G := 2 * V * W.n ^ 4) ?_ (by omega) G0)
    cases back
    · exact sin.1.2 p hp
    · exact sin.1.1 p hp
  have ln : ∀ back, (kl back).length = ar g g' back := fun back => (h.rows back).2
  have ol : ∀ back, (rowOf v.val.op back).length = ar g g' back := fun back => by cases back; exacts [seen.len.2, seen.len.1]
  have ey : (x.openT D).val = { z with fwd := (z.tellT false D 0 (kl false) (caps D (kl false)) (rowOf v.val.op false) (x.kids false)).val, bwd := (z.tellT true D 0 (kl true) (caps D (kl true)) (rowOf v.val.op true) (x.kids true)).val } := by
    rw [← v3, ← v4, ← v1, ← v2]; rfl
  have kd : ∀ back, (x.openT D).val.kids back = (z.tellT back D 0 (kl back) (caps D (kl back)) (rowOf v.val.op back) (x.kids back)).val := fun back => by rw [ey]; cases back <;> rfl
  have O2 : O' = O ++ [r.val] := by
    have := h'.book.rep
    rw [show (x.openT D).val.opens = (x.opens.put x.m r.val).val by rw [ey]] at this
    exact rep_same this T1
  refine ⟨fun back k hk => ?_, ⟨fun back => ?_, ?_⟩, fun o ho => ?_⟩
  · obtain ⟨p, d, r', b1, b2, b3, b4, b5⟩ := each back k hk
    obtain ⟨R', a1, -, -, a4, -⟩ := tellT_spec (x := z) (back := back) (D := D) (c := ar g g' back) (n := ar g g' back) le_rfl (q := fun k => ∑ d ∈ (Finset.range (ar g g' back)), ((kl back)[d]?.elim 0 fun d' => ((rowOf v.val.op back)[d]?.elim 0 fun p => (A.act (z.lent back d) d'.st D (.open_ (A.capture d'.st D).val p.vers)).cost)))
      (kl back) (caps D (kl back)) (rowOf v.val.op back) 0 (x.kids back) (kl back) (h.rows back).1 (fun i => by rw [Nat.zero_add]) (by rw [caps, List.length_map]) (by rw [ln, ol]) fun i d Cp p e1 e2 e3 => by
        have hi : i < ar g g' back := by rw [← ln]; exact (List.getElem?_eq_some_iff.1 e1).1
        rw [caps, List.getElem?_map, e1] at e2
        obtain rfl := Option.some.inj e2
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun d => ((kl back)[d]?.elim 0 fun d' => ((rowOf v.val.op back)[d]?.elim 0 fun p => (A.act (z.lent back d) d'.st D (.open_ (A.capture d'.st D).val p.vers)).cost))) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi))
        rw [e1, e3, Nat.zero_add]; rfl
    have same : kl' back = R' := rep_same (by have := (h'.rows back).1; rw [kd] at this; exact this) a1
    have := a4 k d _ p b2 (by rw [caps, List.getElem?_map, b2]; rfl) b1
    rw [Nat.zero_add, ← same] at this
    refine ⟨_, r', this, b3, ?_, b5⟩
    rw [O2, dts, ey]; exact b4
  · rw [kd]
    exact tell_tidy _ _ _ 0 _ _ (h.rows back).1 (s.tidy.1 back) (by omega)
  · rw [ey]; exact T3
  · rw [O2] at ho
    rcases List.mem_append.1 ho with ho | ho
    · exact s.pages o ho
    · rw [List.mem_singleton] at ho; subst ho; exact ⟨q1, q2⟩

end RangeLIS.Curve.Size
