import RangeLIS.Short.ShortSizeTri
import RangeLIS.Short.ShortSizeBottom
import RangeLIS.Short.LeafLives

/-!
# Short proof, sizes 10: the leaf unit

**Paper:** `lem:small`, `lem:small-lists`, `sec:limits`.

`leafIn B t m s`: the numbers of the state of a leaf unit: the site, both dates, all terms with their logs (at most `m` versions of a term, dates at most `t`), the names, the fixed parts (box, rows, size, points), the marks, and the tables of the changes.

**`leaf_in`**: in every life all states are `leafIn B r.now (k · terms)` with `B = 20 (C+3)³ + C²`, for every kit `K`.

**Not covered**: what the kits store in a version (as in the finished proof), and the lists of rectangles and tests inside of the changes (`Acc`), which come from the kits.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Little (Kit Site Tri triBuildT triEventT partOf)
open RangeLIS.Curve.Size (TabIn PtIn siteIn itemIn triIn tab_start)
open RangeLIS.BelowHalf (incidentS)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Short.Size

variable {σs σl : Type} {B : ℤ}

def infoIn (B : ℤ) (i : Info) : Prop := ((|i.box.X₀| ≤ B ∧ |i.box.X₁| ≤ B) ∧ |i.box.C₀| ≤ B ∧ |i.box.C₁| ≤ B) ∧ (∀ x ∈ i.rows, |x| ≤ B) ∧ (i.size : ℤ) ≤ B ∧ (i.points : ℤ) ≤ B

/-- **The state**, one conjunct for each field. -/
def leafIn (B : ℤ) (t m : ℕ) (s : St σs σl) : Prop :=
  (siteIn B s.q ∧ s.u ≤ t ∧ s.now ≤ t) ∧ triIn B t m s.tri ∧ (∀ j ∈ s.ids, (j : ℤ) ≤ B) ∧ (∀ i ∈ s.info.toList, infoIn B i) ∧ TabIn B (fun _ => True) s.gaps₀ ∧ TabIn B (fun _ => True) s.gaps ∧ ∀ j ∈ s.marks, (j : ℤ) ≤ B

/-! ### The birth -/

theorem rows_in {l h : ℤ} {Z : List WaveLIS.Point} (hl : |l| ≤ B) (hh : |h| ≤ B) : ∀ x ∈ (rowsT l h Z).val, |x| ≤ B := fun x hx => by
  simp only [rowsT, val_bind, val_mapL, val_filterL, val_appendL] at hx
  rcases List.mem_append.1 hx with hx | hx
  · have hx := (sortT_spec _ _).1.mem_iff.1 hx
    have := of_decide_eq_true (List.mem_filter.1 hx).2
    rw [abs_le] at hl hh ⊢; omega
  · rw [List.mem_singleton.1 hx]; exact hh

theorem pivots_in {X : ℕ} {c : Option (Curve.Little.Cell σs σl)} (h : ∀ x, c = some x → pivsIn X x) : (cellPivotsT c).val ≤ X := by
  match c, h with
  | none, _ => exact Nat.zero_le _
  | some (.ord _), _ => exact Nat.zero_le _
  | some (.high c), h => exact (pivots_spec c.lays).1.trans_le (h _ rfl)

theorem info_in {D : Tri σs σl} {e : Curve.Little.Item} {X : ℕ} (he : itemIn B e) (hn : (e.pts.length : ℤ) ≤ B) (hc : TabIn B (pivsIn X) D.cells) (hX : (X : ℤ) + 1 ≤ B) : infoIn B (infoT D e).val := by
  obtain ⟨-, ⟨h1, h2, h3, h4⟩, -⟩ := he
  have p := pivots_in (c := (D.cells.get e.id).val) fun x hx => hc.get hx
  simp only [infoT, val_bind, val_pure, val_lenL]
  exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, rows_in h1 h2, by push_cast; omega, hn⟩

section
variable (K : Kit σs σl) {C : ℤ} {G : Given}

/-- **The birth.** -/
theorem birth_in (hq : siteIn C (siteOf G)) (hZ : Pts G.Z G.I.a G.I.b G.I.d G.I.e) (hs : G.I.a ≤ G.I.b ∧ G.I.d ≤ G.I.e) (hl : (G.Z.length : ℤ) ≤ C) (hw : (G.sd.χ.toList.length : ℤ) ≤ C) (hC : 0 ≤ C) (hB : 20 * (C + 3) ^ 3 ≤ B) :
    leafIn B G.I.D₀ 0 (birthT K siteOf G).val ∧ (birthT K siteOf G).val.tri.part = partOf (siteOf G) G.Z := by
  have T := tri_birth_in K G.I.D₀ hq hZ hs hl hC hB
  have C3 : (C + 3) ^ 3 = C ^ 3 + 9 * C ^ 2 + 27 * C + 27 := by ring
  have c2 : 0 ≤ C ^ 2 := by positivity
  have c3 : 0 ≤ C ^ 3 := by positivity
  have X : (((siteOf G).ws.length * G.Z.length : ℕ) : ℤ) + 1 ≤ B := by
    have : (((siteOf G).ws.length * G.Z.length : ℕ) : ℤ) ≤ C * C := by push_cast; exact mul_le_mul hw hl (by positivity) hC
    have e : C * C = C ^ 2 := by ring
    omega
  have CB : 2 * C + 5 ≤ B := by omega
  have hqB : siteIn B (siteOf G) := by
    obtain ⟨⟨q1, q2, q3⟩, q4, ⟨q5, q6, q7, q8, q9⟩, q10, q11, q12⟩ := hq
    exact ⟨⟨q1.trans (by omega), q2.trans (by omega), q3.trans (by omega)⟩, fun w hw => (q4 w hw).trans (by omega), ⟨q5.trans (by omega), q6.trans (by omega), q7.trans (by omega), q8.trans (by omega), q9.trans (by omega)⟩, q10.trans (by omega), q11.trans (by omega), q12.trans (by omega)⟩
  have hws : List.map id G.sd.χ.toList = (siteOf G).ws := by rw [List.map_id]; rfl
  have eta : ∀ q : Site, (⟨q.n, q.S, q.M, q.ws, q.a, q.b, q.d, q.e, q.L, q.η, q.deep, q.span⟩ : Site) = q := fun _ => rfl
  have items : (Curve.Little.itemsT (partOf (siteOf G) G.Z) []).val = (partOf (siteOf G) G.Z).entries := by rw [(Curve.Little.items_spec _ _).1, List.append_nil]
  have start : TabIn B (fun _ => True) (Table.start (α := Gap) 0 ((partOf (siteOf G) G.Z).entries.length : ℤ)).val :=
    tab_start (by simp; omega) (by rw [abs_of_nonneg (by positivity)]; have := T.few; omega) (by have := T.few; omega) (by omega)
  simp only [birthT, val_bind, val_pure, val_mapL, hws, eta, val_traverseL, val_toArrayL, val_lenL, T.part, items]
  refine ⟨⟨⟨hqB, le_rfl, le_rfl⟩, T.tri, fun j hj => ?_, fun i hi => ?_, start, start, fun j hj => absurd hj List.not_mem_nil⟩, trivial⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hj
    exact (T.ent e he).1.1
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
    obtain ⟨a, -, b, -⟩ := T.ent e he
    exact info_in a (by omega) T.pivs X
end

/-! ### The commands -/

variable (K : Kit σs σl)

theorem gaps_in (q : Site) (up : Bool) (z : WaveLIS.Point) (old new : Table (Curve.Little.Cell σs σl)) : ∀ (es : List Curve.Little.Item) (T : Table Gap × List ℕ), (∀ e ∈ es, itemIn B e) → TabIn B (fun _ => True) T.1 → (∀ j ∈ T.2, (j : ℤ) ≤ B) →
    TabIn B (fun _ => True) (gapsT K q up z old new es T).val.1 ∧ ∀ j ∈ (gapsT K q up z old new es T).val.2, (j : ℤ) ≤ B
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | e :: es, T, he, h1, h2 => by
    simp only [gapsT, val_bind]
    refine gaps_in q up z old new es _ (fun x hx => he x (List.mem_cons_of_mem _ hx)) (h1.put _ trivial) fun j hj => ?_
    dsimp only at hj
    split_ifs at hj
    · exact (List.mem_cons.1 hj).elim (fun a => a ▸ (he e List.mem_cons_self).1) (h2 j)
    · exact h2 j hj

theorem closes_in (cells : Table (Curve.Little.Cell σs σl)) : ∀ (js : List ℕ) (T : Table Gap), TabIn B (fun _ => True) T → TabIn B (fun _ => True) (closesT cells js T).val
  | [], _, h => h
  | j :: js, T, h => by
    simp only [closesT, val_bind]
    split
    · exact closes_in cells js T h
    · simp only [val_bind]
      exact closes_in cells js _ (h.put _ trivial)

/-- **One command.** -/
theorem act_in {t m D : ℕ} (hD : D ≤ t) {s : St σs σl} (h : leafIn B t m s) (c : Cmd) (hc : ∀ v, c = .event v → PtIn B v.c) :
    leafIn B t (m + s.tri.part.entries.length) (s.act K D c).val ∧ (s.act K D c).val.tri.part = s.tri.part := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8, h9⟩ := h
  have up := h4.mono le_rfl (Nat.le_add_right m s.tri.part.entries.length)
  cases c with
  | event v =>
    obtain ⟨a, b⟩ := tri_event_in hD K s.q v.ins (hc v rfl) h4
    obtain ⟨g1, g2⟩ := gaps_in K s.q v.ins v.c s.tri.cells (triEventT K s.q D v.ins v.c s.tri).val.cells (incidentS v.c.2 s.tri.part).val (s.gaps, s.marks) (incident_in _ _ h4.2.1) h8 h9
    simp only [St.act, val_bind, val_pure]
    exact ⟨⟨⟨h1, h2, hD⟩, a, h5, h6, h7, g1, g2⟩, b⟩
  | finish =>
    simp only [St.act, val_bind, val_pure]
    exact ⟨⟨⟨h1, h2, hD⟩, up, h5, h6, h7, closes_in _ _ _ h8, h9⟩, trivial⟩
  | renew => exact ⟨⟨⟨h1, hD, hD⟩, up, h5, h6, h7, h7, fun j hj => absurd hj List.not_mem_nil⟩, rfl⟩

/-! ### The whole life -/

variable {b : ℕ} {W : Truth} {r : Life}

/-- An event of a place is inside of the place. -/
theorem event_inside (hr : r.Right W) {k D : ℕ} {v : Ev} (e : r.cs[k]? = some (D, .event v)) : (r.G.I.a < v.c.1 ∧ v.c.1 ≤ r.G.I.b) ∧ r.G.I.d < v.c.2 ∧ v.c.2 ≤ r.G.I.e := by
  obtain ⟨t, -, -, -, h⟩ := hr.event_step e
  have m : v ∈ r.G.I.own W t D := by rw [h]; exact List.mem_singleton_self _
  unfold Place.own at m
  obtain ⟨a, b, c, d⟩ := of_decide_eq_true (List.mem_filter.1 m).2
  exact ⟨⟨a, b⟩, c, d⟩

/-- **The leaf unit through its life.**  `C`: a bound for what is given and for the numbers of the site. -/
theorem leaf_in (hW : W.Ok b) (hr : r.Right W) {C : ℕ} (hG : givenIn C r.G) (hq : siteIn C (siteOf r.G)) (hw : r.G.sd.χ.size ≤ C) (hC : 12 * W.n + 5 ≤ C) (hB : 20 * ((C : ℤ) + 3) ^ 3 ≤ B) :
    ∀ k ≤ r.cs.length, leafIn B r.now (k * (partOf (siteOf r.G) r.G.Z).entries.length) (r.gplay (leafOf K siteOf) k : St σs σl) ∧ (r.gplay (leafOf K siteOf) k : St σs σl).tri.part = partOf (siteOf r.G) r.G.Z := by
  have s1 := hr.place.slab; have s2 := hr.place.labels; have s3 := hW.pos.2
  have CB : (C : ℤ) ≤ B := by nlinarith [pow_pos (show (0 : ℤ) < (C : ℤ) + 3 by omega) 2]
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨p1, -⟩ := Bottom.points_in hW hr hG hC r.G.I.D₀
    rw [← hr.list] at p1
    obtain ⟨a, c⟩ := birth_in (B := B) K hq (by rw [hr.list]; exact Bottom.pts_fit hW _ _) ⟨s1.2.1, s2.2.1⟩ (by omega) (by rw [Array.length_toList]; omega) (by omega) hB
    obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := a
    rw [Nat.zero_mul]
    exact ⟨⟨⟨a1, a2.trans hr.span.1, a3.trans hr.span.1⟩, a4.mono hr.span.1 le_rfl, a5⟩, c⟩
  | succ k ih =>
    intro hk
    obtain ⟨a, c⟩ := ih (by omega)
    have e : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨x, y⟩ := act_in K (hr.inside _ (List.mem_of_getElem? e)).2 a r.cs[k].2 fun v hv => by
      have := event_inside hr (k := k) (D := r.cs[k].1) (v := v) (by rw [e, ← hv])
      constructor <;> rw [abs_le] <;> omega
    rw [c] at x y
    simp only [Life.gplay, e, Nat.add_mul, Nat.one_mul]
    exact ⟨x, y⟩

/-- The numbers of the site: the largest are the slope `Ω = 8 (n+2)²`, the bins and `L³`. -/
theorem site_in (hr : r.Right W) (hW : W.Ok b) {C : ℕ} (hG : givenIn C r.G) (h1 : Om W.n ≤ C) (h2 : 12 * W.n + W.Q ≤ C) (h3 : Sample.bins W.n ≤ C) (h4 : PaperText.Below.bits W.n ^ 3 ≤ C) (h5 : 12 * W.n + 5 ≤ C) : siteIn C (siteOf r.G) := by
  obtain ⟨⟨g1, -, -⟩, ⟨-, -, g2⟩, ⟨⟨g3, g4⟩, ⟨g5, g6⟩, -⟩, -⟩ := hG
  have s1 := hr.place.slab; have s2 := hr.place.labels; have s3 := hW.pos.2
  have lg_le : ∀ x : ℕ, DynLIS.CubeOuter.lg x ≤ x + 2 := fun x => by
    have := Nat.log_lt_self 2 (x := x + 2) (by omega)
    unfold DynLIS.CubeOuter.lg; omega
  have l1 := lg_le (r.G.I.b - r.G.I.a).toNat
  have l2 := lg_le (r.G.I.e - r.G.I.d).toNat
  have o0 := (Om_big W.n).2
  unfold siteOf siteIn
  dsimp only
  refine ⟨⟨?_, by exact_mod_cast g1, ?_⟩, fun w hw => by exact_mod_cast g2 w (Array.mem_toList_iff.1 hw), ⟨g3, g4, g5, g6, ?_⟩, ?_, by omega, by omega⟩ <;> rw [hr.seed] <;> simp only [Truth.seed, Array.size_ofFn]
  · exact_mod_cast h2
  · exact_mod_cast h3
  · rw [abs_of_nonneg (by omega)]; exact h1
  · exact_mod_cast h4

end RangeLIS.Short.Leaf
