import RangeLIS.Curve.OKeep

/-!
# One opening of the life

**Paper:** `lem:low-step`.

`open_spec`: `Cross.openT` at the present date: the new state is right again, with one more page; every group has got its new family with its own direct data, and this is no work of the groups.  Its price is the one of (32), `openU · (rowQ + (1 + g + g')(V + 1))`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Store (Table)

variable {A : Maker} {Y : Spec A} {W : Truth} {I : Ind.Place} {C : Box} {g g' : ℕ} {cut cut' : ℕ → ℤ} {M' : Ind.Num} {u now V S κ₀ K L H c κ D : ℕ} {x : Cross A} {O : List Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A}

/-- The work of a group until now. -/
def wk (W : Truth) (r : Script A) : ℕ := r.work W.seed r.cs.length

/-- The constant of an opening. -/
noncomputable def openU (nn K : ℕ) : ℕ := 40 * (openGood.1.unit nn K + periodGood.1.unit nn 0 + tp nn + 1) * (K + 1)

/-- The rows of an opening. -/
def rowOf (o : Opening Ver) (back : Bool) : List (Kept Ver) := if back then o.back else o.front

theorem Seen.kid {o : Opening Ver} {t : ℕ} (h : Seen Y W I C g g' cut cut' V κ t kl o) {back : Bool} {k : ℕ} (hk : k < ar g g' back) : ∃ p d, (rowOf o back)[k]? = some p ∧ (kl back)[k]? = some d ∧
    p.vers.Is (A.block (A.capture d.st t).val) (Y.means (A.capture d.st t).val) (famOf W I C g g' cut cut' back k).n₀ (famOf W I C g g' cut cut' back k).n₁ ((famOf W I C g g' cut cut' back k).f t) κ := by
  cases back
  · obtain ⟨p, d, a, b, -, e⟩ := h.front k hk
    exact ⟨p, d, a, b, e⟩
  · obtain ⟨p, d, a, b, -, e⟩ := h.back k hk
    exact ⟨p, d, a, b, e⟩

theorem open_total {a k τ' t₀ t₁ Po Pp τ K q₀ q₁ g g' V : ℕ} (h1 : a ≤ 8 * (Po + τ + 1) * (K + 1) * (q₀ + q₁ + (1 + g + g') * (V + 1))) (h2 : k ≤ 10 * (Pp + τ + 1) * ((1 + g + g') * (V + 1))) (h3 : τ' ≤ τ)
    (h4 : t₀ ≤ q₀ + (τ + 1) * (g + 1)) (h5 : t₁ ≤ q₁ + (τ + 1) * (g' + 1)) : a + (k + (τ' + (t₀ + (t₁ + 0)))) ≤ 40 * (Po + Pp + τ + 1) * (K + 1) * (q₀ + q₁ + (1 + g + g') * (V + 1)) := by
  set T := q₀ + q₁ + (1 + g + g') * (V + 1) with eT
  have t0 : 1 + g + g' ≤ (1 + g + g') * (V + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos V)
  have t1 : T ≤ (K + 1) * T := Nat.le_mul_of_pos_left _ (Nat.succ_pos K)
  have a1 : a ≤ 8 * (Po + τ + 1) * ((K + 1) * T) := h1.trans (le_of_eq (by ring))
  have a2 : k ≤ 10 * (Pp + τ + 1) * ((K + 1) * T) := h2.trans (Nat.mul_le_mul_left _ (by omega))
  have a3 : (τ + 1) * (g + 1) + (τ + 1) * (g' + 1) ≤ (τ + 1) * (2 * ((K + 1) * T)) := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have a4 : τ ≤ τ * ((K + 1) * T) := Nat.le_mul_of_pos_right _ (by omega)
  calc _ ≤ 8 * (Po + τ + 1) * ((K + 1) * T) + 10 * (Pp + τ + 1) * ((K + 1) * T) + τ * ((K + 1) * T) + (τ + 1) * (2 * ((K + 1) * T)) + (K + 1) * T := by omega
    _ = (8 * (Po + τ + 1) + 10 * (Pp + τ + 1) + τ + 2 * (τ + 1) + 1) * ((K + 1) * T) := by ring
    _ ≤ 40 * (Po + Pp + τ + 1) * ((K + 1) * T) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- **One opening.** -/
theorem open_spec (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hK : 1 ≤ K) (hM : M'.S = S ∧ 1 ≤ S ∧ 1 ≤ M'.save) (hD : u ≤ D ∧ D ≤ now) (hO : ∀ o ∈ O, o.date < D) (hc : O.length ≤ c)
    {nn : ℕ} (hn : W.n ^ 4 ≤ nn ∧ W.n ≤ nn ∧ g ≤ nn ∧ g' ≤ nn) (hn' : c ≤ nn) (hκ : openGood.1.unit nn 0 ≤ κ) (hκ₀ : ap nn + tp nn + κ ≤ κ₀) : let y := x.openT D
    ∃ o kl' rs', Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D y.val (O ++ [o]) kl' rs' ∧ o.date = D ∧ y.val.run = 0 ∧
      (∀ q, O.getLast? = some q → Exact o.diff.testT (full C.r₁ C.c₁ C.c₁ C.c₂) (fun i j => I.score W D i j - I.score W q.date i j) (periodGood.1.unit nn 0)) ∧
      (∀ back k, k < ar g g' back → wk W (rs' back k) = wk W (rs back k)) ∧ y.cost ≤ openU nn K * (rowQ W I C cut cut' u now S M'.save K g g' + (1 + g + g') * (V + 1)) := by
  intro y
  obtain ⟨⟨v1, v2, v3, v4⟩, seen, vc⟩ := view_spec h E hK hM hD.2 hn hκ (t := D) hD.1 le_rfl
  set v := x.viewT D with ev
  obtain ⟨p1, p2, p3, p4⟩ := keep_spec h E hD ⟨hn.2.1, hn'⟩ seen
  set r := x.keepT D v.val.op with er
  obtain ⟨T1, T2⟩ := h.book.rep.push hn' hc r.val
  rw [← h.book.num] at T1 T2
  -- the state with the new page
  set z : Cross A := { x with opens := (x.opens.put x.m r.val).val, m := x.m + 1, run := 0 } with ez
  have bz : Book z c (O ++ [r.val]) := ⟨T1, by show x.m + 1 = _; rw [h.book.num]; simp, by
    rw [List.map_append, List.pairwise_append]
    refine ⟨h.book.dates, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
    rw [List.map_singleton, List.mem_singleton, p1] at hb
    subst hb; exact hO o ho⟩
  have pgs : ∀ o ∈ O ++ [r.val], Page W I C g g' cut cut' V κ o := fun o ho => (List.mem_append.1 ho).elim (h.pages o) fun a => by rw [List.mem_singleton] at a; subst a; exact p2
  have pst : ∀ o ∈ O ++ [r.val], u ≤ o.date ∧ o.date ≤ D := fun o ho => (List.mem_append.1 ho).elim (h.past o) fun a => by rw [List.mem_singleton] at a; subst a; rw [p1]; exact ⟨hD.1, le_rfl⟩
  have dts : (O ++ [r.val]).map Begin.date = O.map Begin.date ++ [D] := by rw [List.map_append, List.map_singleton, p1]
  have right : ∀ back k, k < ar g g' back → ∀ π ∈ O.map Begin.date ++ [D], (z.lent back k).Right (famOf W I C g g' cut cut' back k) W (seat W I C cut cut' u back k) κ₀ π := fun back k hk π hπ => by
    rw [← dts] at hπ
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hπ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
    exact E.lent_right (u := u) bz hn' hj (pgs _ (List.getElem_mem hj)) ⟨h.ends.1, h.ends.2.1, h.grid.2⟩ hκ₀ hk
  -- each group
  have each : ∀ back k, k < ar g g' back → ∃ p d r', (rowOf v.val.op back)[k]? = some p ∧ (kl back)[k]? = some d ∧ d.I = seat W I C cut cut' u back k ∧
      Follows Y W S κ₀ r' (seat W I C cut cut' u back k) (famOf W I C g g' cut cut' back k) D (z.lent back k) (told z back D k d (A.capture d.st D).val p).st (O.map Begin.date ++ [D]) ∧ wk W r' = wk W (rs back k) ∧
      (A.act (z.lent back k) d.st D (.open_ (A.capture d.st D).val p.vers)).cost ≤ kidQ W I C cut cut' u now S M'.save K back k := fun back k hk => by
    obtain ⟨p, d, a1, a2, a3⟩ := seen.kid hk
    obtain ⟨d', b1, b2, b3⟩ := h.kids back k hk
    obtain rfl : d = d' := by rw [a2] at b1; exact Option.some.inj b1
    obtain ⟨f1, f2⟩ := b3.opening (q' := z.lent back k) (fun π hπ => by obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hπ; exact hO o ho) (right back k hk) (E.fam_ok hk hD.1 hD.2) (by cases back <;> rfl) (a3.dear (by omega))
    refine ⟨p, d, _, a1, a2, b2, f1, ?_, ?_⟩
    · unfold wk; rw [Script.snoc_len]; exact f2
    · have cl := E.kids back k hk _ f1.place (f1.now_.le.trans hD.2) f1.right
      have := cl.family hK hM.2.2 (now := now) (k := (rs back k).cs.length) (D := D) Script.snoc_last (by rw [f1.place]; exact (le_of_eq (show (seat W I C cut cut' u back k).D₀ = u by cases back <;> rfl)).trans hD.1) hD.2
      rw [Script.snoc_price_last, b3.state, hM.1, f1.place] at this
      exact (Nat.le_div_iff_mul_le hM.2.1).2 this
  -- the rows
  have ln : ∀ back, (kl back).length = ar g g' back := fun back => (h.rows back).2
  have an : ∀ back, ar g g' back ≤ nn := fun back => by cases back; exacts [hn.2.2.1, hn.2.2.2]
  have ol : ∀ back, (rowOf v.val.op back).length = ar g g' back := fun back => by cases back; exacts [seen.len.2, seen.len.1]
  have row : ∀ back, ∃ R', Rep (z.tellT back D 0 (kl back) (caps D (kl back)) (rowOf v.val.op back) (x.kids back)).val (ar g g' back) R' ∧ R'.length = ar g g' back ∧
      (∀ k p d, (rowOf v.val.op back)[k]? = some p → (kl back)[k]? = some d → R'[k]? = some (told z back D k d (A.capture d.st D).val p)) ∧
      (z.tellT back D 0 (kl back) (caps D (kl back)) (rowOf v.val.op back) (x.kids back)).cost ≤ ∑ k ∈ Finset.range (ar g g' back), kidQ W I C cut cut' u now S M'.save K back k + (tp nn + 1) * (ar g g' back + 1) := fun back => by
    have cp : ∀ {i : ℕ} {d : Kid A} {Cp : A.Cap}, (kl back)[i]? = some d → (caps D (kl back))[i]? = some Cp → Cp = (A.capture d.st D).val := fun {i d Cp} a b => by
      rw [caps, List.getElem?_map, a] at b; exact (Option.some.inj b).symm
    obtain ⟨R', a1, a2, -, a4, a5⟩ := tellT_spec (x := z) (back := back) (D := D) (an back) (q := kidQ W I C cut cut' u now S M'.save K back) (kl back) (caps D (kl back)) (rowOf v.val.op back) 0 (x.kids back) (kl back) (h.rows back).1 (fun i => by rw [Nat.zero_add]) (by rw [caps, List.length_map])
      (by rw [ln, ol]) fun i d Cp p e1 e2 e3 => by
        obtain ⟨p', d', r', b1, b2, -, -, -, b6⟩ := each back i (by rw [← ln]; exact (List.getElem?_eq_some_iff.1 e1).1)
        obtain rfl : d = d' := by rw [e1] at b2; exact Option.some.inj b2
        obtain rfl : p = p' := by rw [e3] at b1; exact Option.some.inj b1
        rw [cp e1 e2, Nat.zero_add]; exact b6
    refine ⟨R', a1, by rw [a2, ln], fun k p d e1 e2 => ?_, ?_⟩
    · have := a4 k d _ p e2 (by rw [caps, List.getElem?_map, e2]; rfl) e1
      rwa [Nat.zero_add] at this
    · rw [ln] at a5; simpa only [Nat.zero_add] using a5
  choose kl' k1 k2 k3 k4 using row
  have each' : ∀ back k, ∃ r', k < ar g g' back → ∃ d', (kl' back)[k]? = some d' ∧ d'.I = seat W I C cut cut' u back k ∧ Follows Y W S κ₀ r' (seat W I C cut cut' u back k) (famOf W I C g g' cut cut' back k) D (z.lent back k) d'.st (O.map Begin.date ++ [D]) ∧ wk W r' = wk W (rs back k) := fun back k => by
    by_cases hk : k < ar g g' back
    · obtain ⟨p, d, r', b1, b2, b3, b4, b5, -⟩ := each back k hk
      exact ⟨r', fun _ => ⟨_, k3 back k p d b1 b2, b3, b4, b5⟩⟩
    · exact ⟨rs back k, fun a => absurd a hk⟩
  choose rs' hrs using each'
  have ey : y.val = { z with fwd := (z.tellT false D 0 (kl false) (caps D (kl false)) (rowOf v.val.op false) (x.kids false)).val, bwd := (z.tellT true D 0 (kl true) (caps D (kl true)) (rowOf v.val.op true) (x.kids true)).val } := by
    rw [← v3, ← v4, ← v1, ← v2]; rfl
  have ec : y.cost = v.cost + (r.cost + ((x.opens.put x.m r.val).cost + ((z.tellT false D 0 (kl false) (caps D (kl false)) (rowOf v.val.op false) (x.kids false)).cost + ((z.tellT true D 0 (kl true) (caps D (kl true)) (rowOf v.val.op true) (x.kids true)).cost + 0)))) := by
    rw [← v3, ← v4, ← v1, ← v2]; rfl
  refine ⟨r.val, kl', rs', ⟨?_, ?_, ?_, ?_, fun back => ?_, fun back k hk => ?_, pgs, pst⟩, p1, by rw [ey], p3, fun back k hk => ?_, ?_⟩
  · rw [ey]; exact h.grid
  · rw [ey]; exact h.ends
  · rw [ey]; exact h.nums
  · rw [ey]; exact ⟨bz.rep, bz.num, bz.dates⟩
  · rw [ey]; cases back
    · exact ⟨k1 false, k2 false⟩
    · exact ⟨k1 true, k2 true⟩
  · obtain ⟨d', a1, a2, a3, -⟩ := hrs back k hk
    refine ⟨d', a1, a2, ?_⟩
    rw [ey, dts]; exact a3
  · obtain ⟨d', -, -, -, a4⟩ := hrs back k hk
    exact a4
  · rw [ec]
    exact open_total vc p4 T2 (k4 false) (k4 true)

end RangeLIS.Curve.Low
