import RangeLIS.Curve.PCellGood
import RangeLIS.Curve.QHServed

/-!
# D4, "For each source follow its route, starting at its own vertex. Use P3 on the full feasible line at each group"

**Paper:** `lem:high-step`, `lem:frozen`, `lem:group-line`.

`Flank.pass_spec`: `passT b (tms m) t i` has, for each cut of the way of `i`, the runs of the change of the score between the adoption date `tms m` and the date `t`, at most `2 H + 1` of them, with the variation `≤ 2 H`, for the `H` events of the span in between; the price is a sum over the groups of the route: `H + 1` and their loads at the two dates.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role Linked)
open RangeLIS.Curve.Low (scores)
open DynLIS.CubeOuter (Price lg)
open Steps

namespace Pass

/-- The services of a role for one of its names on its way: the name alone is a row. -/
theorem Served.single {ν : Type} {W : Field} {Note : Role → ℤ → ℤ → ν → Prop} {κ φ : ℕ} {w : ℤ} {r : Role} {Q : Desk ν} {P D : ℕ} (h : Served W Note κ φ w r Q P) {g : ℕ} {cut : ℕ → ℤ} {i : ℤ} {k : ℕ}
    (hi : r.p ≤ i ∧ i ≤ r.q) (h1 : cut k = r.x) (h2 : cut (k + 1) = r.y) (hD : W.count w r.y ≤ D) :
    Q.Good (W.src g cut (fun _ => i) i).row (Note r) k κ φ D (W.count r.x r.y) P := by
  obtain ⟨id, x, y, p, q⟩ := r
  simp only at hi h1 h2 hD
  subst h1 h2
  have sh : ∀ {a j : ℤ}, ((W.src g cut (fun _ => i) i).row.shape k).Feas a j → ((Low.Src.row ⟨1, fun k' => if k' = 0 then cut k else cut (k + 1), W.d, W.e, q, fun _ => p, W.p, W.P, W.es⟩).shape 0).Feas a j := fun {a j} f =>
    ⟨⟨hi.1.trans f.1.1, lt_of_lt_of_le f.1.2 (by show i + 1 ≤ q + 1; omega)⟩, f.2.1, f.2.2⟩
  refine ⟨fun L o hL => ?_, fun L o hL => h.frozen L o fun x hx => sh (hL x hx), fun a j f => h.before a j (sh f), ⟨fun L hL o => h.screen.points L (fun x hx => sh (hL x hx)) o, fun L hL o => h.screen.test L (fun b hb => ⟨(hL b hb).1, fun a j x => sh ((hL b hb).2 a j x)⟩) o⟩⟩
  obtain ⟨h1, h2⟩ := h.points L o fun p hp => ⟨sh (hL p hp).pair, (hL p hp).sites, (hL p hp).holds, (hL p hp).runs⟩
  refine ⟨h1, h2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hD _) _) _

end Pass

/-- The cuts of a chain of roles. -/
theorem linked_cut : ∀ {L : List Role} {c z : ℤ}, Linked c L z → (∀ (k : ℕ) (r : Role), L[k]? = some r → (c :: L.map Role.y).getD k 0 = r.x ∧ (c :: L.map Role.y).getD (k + 1) 0 = r.y ∧ r.x ≤ r.y) ∧ (c :: L.map Role.y).getD L.length 0 = z
  | [], c, z, h => ⟨fun k r e => by simp at e, h⟩
  | r :: L, c, z, h => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨a, b⟩ := linked_cut h3
    refine ⟨fun k r' e => ?_, by simpa using b⟩
    match k with
    | 0 => obtain rfl : r = r' := by simpa using e
           exact ⟨h1.symm, rfl, h2⟩
    | k + 1 => exact a k r' (by simpa using e)

/-- A chain of roles goes to the east. -/
theorem linked_west : ∀ {L : List Role} {c z : ℤ}, Linked c L z → ∀ r ∈ L, c ≤ r.x
  | r :: L, c, z, h, r', hr => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases List.mem_cons.1 hr with rfl | hr
    · exact h1.ge
    · exact (h1.ge.trans h2).trans (linked_west h3 r' hr)

theorem sum_getD {α : Type} (f : α → ℕ) (x : α) : ∀ L : List α, ∑ k ∈ Finset.range L.length, f (L.getD k x) = (L.map f).sum
  | [] => rfl
  | a :: L => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← sum_getD f x L, Nat.add_comm]; rfl

namespace Ind.Tall.Flank

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D K κg : ℕ} {F : Flank A} {tms : ℕ → ℕ} {N : Num} {scr : Role → Script A}

/-- The laws of the roles of a flank. -/
theorem Good.net (h : F.Good Z W p k κ₀ B fan tms D) (hW : W.Ok B) {π t : ℕ} (ht : π ≤ t) : (F.net.net (F.field W π t) F.J.b F.n₀ F.n₁).Good F.m (F.net.width + F.m * fan) :=
  Pass.netGood _ _ _ _ _ _ _ _ (h.field_good hW ht) h.tree_at h.below.1 h.below.2

/-- The events of the span and those of the field. -/
theorem field_count (π t : ℕ) : (F.field W π t).count F.J.a F.J.b = (F.J.own W π t).length := by
  unfold Pass.Field.count Place.own; rw [List.countP_eq_length_filter]; rfl

/-- What a passage costs at one role. -/
def fare (Z : Spec A) (W : Truth) (F : Flank A) (scr : Role → Script A) (K κ H π t : ℕ) (r : Role) : ℕ := (κ + 1) * (K + 1) * (H + 1) + K * (F.load Z W scr π r + F.load Z W scr t r)

theorem pass_spec {n : ℕ} (h : F.Good Z W p k κ₀ B fan tms D) (hW : W.Ok B) (hT : F.Team N K Z W p k κ₀ κg tms D scr) {m t : ℕ} (ht : F.Within tms D m t) {b : ℕ} (hb : F.J.e - F.J.d < 2 ^ b ∧ b ≤ lg n + 1)
    {i : ℤ} (hi : F.n₀ ≤ i ∧ i ≤ F.n₁) (hw : (F.way i).roles = F.net.route i) :
    let r := F.passT b (tms m) t i
    let H := (F.J.own W (tms m) t).length
    let C := (F.at_ i).1 :: (F.net.route i).map Role.y
    r.val.length = C.length ∧ (∀ j < C.length, Runs (fun x => F.kept W t (C.getD j 0) i x - F.kept W (tms m) (C.getD j 0) i x) (F.at_ i).2 F.J.e (r.val.getD j []) ∧ (r.val.getD j []).length ≤ 2 * H + 1 ∧
        vary (fun x => F.kept W t (C.getD j 0) i x - F.kept W (tms m) (C.getD j 0) i x) (F.at_ i).2 F.J.e ≤ 2 * H) ∧
      r.cost ≤ Pass.legGood.1.unit n 0 * ((F.net.route i).map (F.fare Z W scr K (K + κg + κ₀) H (tms m) t)).sum + (F.net.route i).length + 3 := by
  intro r H C
  have hπ := ht.since
  have net := h.net hW hπ
  have lab := h.labels i hi.1 hi.2
  obtain ⟨c1, c2⟩ := linked_cut (net.route i hi.1 hi.2)
  have now : runEv (F.J.file W (tms m)) (evsAt W.X W.n W.es F.J.g (tms m) t) = F.J.file W t := (Low.file_run hW.one hW.run hπ).2.2.symm
  set L := F.net.route i with hL
  set cut : ℕ → ℤ := fun k => C.getD k 0 with hcut
  have mem : ∀ {j : ℕ} {r : Role}, L[j]? = some r → r ∈ F.net.roles ∧ r.p ≤ i ∧ i ≤ r.q := fun {j r} e => (net.whole i hi.1 hi.2 r).1 (List.mem_of_getElem? e)
  have f := h.field_good hW hπ
  have cuts : ∀ j < L.length, cut j ≤ cut (j + 1) := fun j hj => by
    obtain ⟨a, b, c⟩ := c1 j _ (List.getElem?_eq_getElem hj)
    show C.getD j 0 ≤ C.getD (j + 1) 0
    rw [show C.getD j 0 = _ from a, show C.getD (j + 1) 0 = _ from b]; exact c
  have ok : ((F.field W (tms m) t).src L.length cut (fun _ => i) i).Ok F.J.a := by
    refine ⟨f.one, f.run, cuts, fun _ _ => le_rfl, fun j hj i' a b => ?_, fun i' i'' a b c => ?_, fun i' a b => ?_, fun i' a b => ?_⟩
    · obtain rfl : i' = i := le_antisymm b a
      exact Pass.up_all (c := cut) (g := L.length) cuts (Nat.zero_le j) hj
    · obtain rfl : i' = i := le_antisymm (b.trans c) a
      obtain rfl : i'' = i' := le_antisymm c b
      exact ⟨le_rfl, le_rfl⟩
    · obtain rfl : i' = i := le_antisymm b a
      exact lab.2
    · obtain rfl : i' = i := le_antisymm b a
      exact lab.1.1
  have cn : ∀ a b : ℤ, F.J.a ≤ a → b ≤ F.J.b → (F.field W (tms m) t).count a b ≤ H := fun a b ha hb => (Pass.Field.count_mono ha hb).trans_eq (field_count _ _)
  have row : ((F.field W (tms m) t).src L.length cut (fun _ => i) i).row.Good H := ok.good (cn _ _ le_rfl (show cut L.length ≤ _ from (show cut L.length = F.J.b from c2).le))
  set R := ((F.field W (tms m) t).src L.length cut (fun _ => i) i).row with hR
  have turn : ∀ j x, R.turn j i x = F.kept W t (cut j) i x - F.kept W (tms m) (cut j) i x := fun j x =>
    congrArg (fun P => scores P F.at_ (cut j) i x - scores (F.J.file W (tms m)) F.at_ (cut j) i x) now
  have zero : Runs (R.turn 0 i) (F.at_ i).2 F.J.e [((F.at_ i).2, F.J.e, 0)] := by
    refine ⟨?_, List.isChain_singleton _⟩
    have : ∀ x, R.turn 0 i x = 0 := fun x => by
      show scores _ F.at_ (F.at_ i).1 i x - scores _ F.at_ (F.at_ i).1 i x = 0
      rw [Pass.scores_start rfl, Pass.scores_start rfl, sub_zero]
    exact ⟨⟨rfl, lab.2.2, le_rfl⟩, fun x _ _ => this x, Int.lt_succ _⟩
  let ro : Role := ⟨0, 0, 0, 0, 0⟩
  set PG : ℕ → ℕ := fun j => K * (F.load Z W scr (tms m) (L.getD j ro) + F.load Z W scr t (L.getD j ro)) with hPG
  let s : Pass.Leg (Notes ℕ) := ⟨i, (F.at_ i).2, F.J.e, L.map (F.desk (tms m) t), [((F.at_ i).2, F.J.e, 0)]⟩
  have hs : s.Good R (fun j => note Z W scr t (L.getD j ro)) (K + κg + κ₀) K H PG := by
    refine ⟨row, ⟨rfl, fun _ => rfl, rfl, rfl⟩, zero, by show (L.map _).length = _; rw [List.length_map]; rfl, fun j hj => ?_⟩
    have hj' : j < L.length := by have : j < (L.map (F.desk (tms m) t)).length := hj; rwa [List.length_map] at this
    have e := List.getElem?_eq_getElem hj'
    have e' : L.getD j ro = L[j] := by rw [List.getD_eq_getElem?_getD, e]; rfl
    obtain ⟨m1, m2, m3⟩ := mem e
    obtain ⟨a1, a2, a3⟩ := c1 j _ e
    have so := net.solid _ m1
    obtain ⟨⟨q1, qq, q2⟩, q3, q4⟩ := Pass.Nest.Ok.role (h.tree_at (π := tms m) (t := t)) _ m1
    refine ⟨(F.field W (tms m) t).count L[j].x L[j].y, cn _ _ q1 q2, ?_⟩
    show ((L.map (F.desk (tms m) t))[j]).Good R _ j _ _ _ _ (K * (F.load Z W scr (tms m) (L.getD j ro) + F.load Z W scr t (L.getD j ro)))
    rw [List.getElem_map, e']
    exact (hT.desk h hW ht m1 so q3 q4 (w := F.J.a) (fun i' b1 b2 => ⟨(h.labels i' (q3.trans b1) (b2.trans q4)).1.1, linked_west (net.route i' (q3.trans b1) (b2.trans q4)) _ ((net.whole i' (q3.trans b1) (b2.trans q4) _).2 ⟨m1, b1, b2⟩)⟩)).single ⟨m2, m3⟩ a1 a2 (cn _ _ le_rfl q2)
  obtain ⟨g1, g2, g3⟩ := Pass.legGood.2 _ s R _ _ _ _ n b PG hs hb.1 hb.2
  have ev : r.val = (Pass.legT b s.i s.l s.e s.route s.start).val := by
    show (Pass.legT b i (F.at_ i).2 F.J.e (mapL (F.desk (tms m) t) (F.way i).roles).val [((F.at_ i).2, F.J.e, 0)]).val = _
    rw [val_mapL, hw]
  have ec : r.cost = 1 + ((L.length + 1) + (Pass.legT b s.i s.l s.e s.route s.start).cost) := by
    show 1 + ((mapL (F.desk (tms m) t) (F.way i).roles).cost + (Pass.legT b i (F.at_ i).2 F.J.e (mapL (F.desk (tms m) t) (F.way i).roles).val [((F.at_ i).2, F.J.e, 0)]).cost) = _
    rw [val_mapL, hw, cost_mapL]
  have cl : C.length = L.length + 1 := by show (_ :: L.map _).length = _; rw [List.length_cons, List.length_map]
  refine ⟨by rw [ev, g1, cl]; rfl, fun j hj => ?_, ?_⟩
  · obtain ⟨a, b⟩ := g2 j (by show j ≤ L.length; omega)
    rw [ev]
    have : (fun x => F.kept W t (C.getD j 0) i x - F.kept W (tms m) (C.getD j 0) i x) = R.turn j i := funext fun x => (turn j x).symm
    rw [this]
    exact ⟨a, b, (row.runs_one (show j ≤ L.length by omega) ⟨le_rfl, le_rfl⟩ a).2⟩
  · rw [ec]
    have : ∑ k ∈ Finset.range R.g, ((K + κg + κ₀ + 1) * (K + 1) * (H + 1) + PG k) = (L.map (F.fare Z W scr K (K + κg + κ₀) H (tms m) t)).sum := by
      show ∑ k ∈ Finset.range L.length, F.fare Z W scr K (K + κg + κ₀) H (tms m) t (L.getD k ro) = _
      exact sum_getD _ _ L
    rw [this] at g3
    omega

end Ind.Tall.Flank

end RangeLIS.Curve
