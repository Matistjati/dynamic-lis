import RangeLIS.Curve.QHRole

/-!
# The services and the raw tests of all roles, from the induction hypothesis

**Paper:** `lem:row-screen`, `cor:row-long`.

| P5, P6 ask | here |
|---|---|
| `Nest.Served` at both dates: "assume the services of the groups" | `Team.served`: `Serves.desk` of the group, for every date of the period, its closing date included |
| the raw test of a touched role: "Apply T5 once per such list, so that it receives its own event count" | `Team.test`: `Serves.test` of the group (S2 with T5), for any two dates |
| the slab of a role | the place of the group (`Kid.Is.place`) |

So nothing about the other parts of the same step is used: **the services come from the groups one level below** (`Holds`).
A role without a name has no group; its programs answer the empty list only.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.BelowHalf.Store (Table tableGood)
open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Low (scores)
open Steps

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D K κg : ℕ} {F : Flank A} {tms : ℕ → ℕ} {N : Num} {scr : Role → Script A}

namespace Flank

/-- The load of the group of a role at a date, (25). -/
def load (Z : Spec A) (W : Truth) (F : Flank A) (scr : Role → Script A) (t : ℕ) (r : Role) : ℕ := if r.p ≤ r.q then (Z.of W (scr r)).load W (F.spot r) t else 0

/-- The right notes of a role at a date. -/
def note (Z : Spec A) (W : Truth) (scr : Role → Script A) (t : ℕ) (r : Role) (x j : ℤ) (a : Notes ℕ) : Prop := r.p ≤ r.q ∧ (Z.of W (scr r)).note t x j a

/-- **The groups of all roles have the claims**; `scr r` is the life of the group in the role `r`. -/
def Team (N : Num) (K : ℕ) (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ κg : ℕ) (F : Flank A) (tms : ℕ → ℕ) (D : ℕ) (scr : Role → Script A) : Prop :=
  ∀ r ∈ F.net.roles, (F.kids.get r.id).cost ≤ κg ∧ (r.q < r.p → (F.kids.get r.id).val = none) ∧
    (r.p ≤ r.q → ∃ G, (F.kids.get r.id).val = some G ∧ G.Is Z W p k κ₀ F tms D r (scr r) ∧ Claims N K A Z W (scr r))

theorem Good.team (h : F.Good Z W p k κ₀ B fan tms D) (hW : W.Ok B) (hn : W.n = p.n) (H : Holds B p N k κ₀ K A Z) : ∃ scr, F.Team N K Z W p k κ₀ (tableGood.1.unit (16 * W.n) 0) tms D scr := by
  classical
  obtain ⟨G, g1, g2, g3⟩ := h.kids
  have : ∀ r : Role, ∃ s : Script A, r ∈ F.net.roles → r.p ≤ r.q → ∃ X, G r.id = some X ∧ X.Is Z W p k κ₀ F tms D r s := fun r => by
    by_cases a : r ∈ F.net.roles ∧ r.p ≤ r.q
    · obtain ⟨X, s, e⟩ := (g3 r a.1).2.2 a.2
      exact ⟨s, fun _ _ => ⟨X, e⟩⟩
    · exact ⟨⟨F.J, F.fam W r, fun _ => F.lend r, [], [], 0⟩, fun b c => absurd ⟨b, c⟩ a⟩
  choose scr hs using this
  refine ⟨scr, fun r hr => ?_⟩
  obtain ⟨⟨b1, b2⟩, b3, -⟩ := g3 r hr
  obtain ⟨t1, t2⟩ := ((tableGood.2 (Kid A) (16 * W.n) F.kids.lo F.kids.hi (b1.trans b2) (by exact_mod_cast g1)).2 _ _ g2 r.id b1 b2).1
  refine ⟨t2, fun q => t1.trans (b3 q), fun q => ?_⟩
  obtain ⟨X, x1, x2⟩ := hs r hr q
  exact ⟨X, t1.trans x1, x2, H W hW hn _ x2.right (by rw [x2.now]; exact x2.rank)⟩

/-- A state is good until its last date. -/
theorem _root_.RangeLIS.Curve.Ind.Script.Right.upto {s : Script A} {S : ℕ} (h : s.Right Z W S κ₀) : s.Upto s.cs.length s.now :=
  ⟨⟨le_rfl, h.span.1, le_rfl⟩, fun c hc => (h.inside c (List.mem_of_mem_take hc)).2, fun c hc => by rw [List.drop_length] at hc; exact absurd hc List.not_mem_nil⟩

theorem pay {a c X Y P : ℕ} (h1 : a ≤ κg) (h2 : c ≤ K * X + (K * Y + P)) (hX : 1 ≤ X) : a + c ≤ (K + κg + κ₀) * X + ((K + κg + κ₀) * Y + P) := by
  have : κg ≤ κg * X := Nat.le_mul_of_pos_right _ hX
  nlinarith [Nat.zero_le (κ₀ * X), Nat.zero_le (κg * Y), Nat.zero_le (κ₀ * Y)]

theorem pay' {a c X P : ℕ} (h1 : a ≤ κg) (h2 : c ≤ K * X + P) (hX : 1 ≤ X) : a + c ≤ (K + κg + κ₀) * X + P := by
  have : κg ≤ κg * X := Nat.le_mul_of_pos_right _ hX
  nlinarith [Nat.zero_le (κ₀ * X)]

/-- `t` is a date of the period that starts at the adoption number `m`, its closing date included. -/
structure Within (F : Flank A) (tms : ℕ → ℕ) (D m t : ℕ) : Prop where
  le : m ≤ F.log.size
  since : tms m ≤ t
  now : t ≤ D
  until_ : m + 1 ≤ F.log.size → t ≤ tms (m + 1)

theorem period {G : Kid A} {s : Script A} {r : Role} (h : G.Is Z W p k κ₀ F tms D r s) {m t : ℕ} (ht : F.Within tms D m t) : ∃ π', s.Period s.cs.length D (tms m) π' ∧ t ≤ π' := by
  have get : ∀ i ≤ F.log.size, (s.starts s.cs.length)[i]? = some (tms i) := fun i hi => by rw [h.starts, List.getElem?_map, List.getElem?_range (by omega)]; rfl
  refine ⟨_, ⟨m, get m ht.le, rfl⟩, ?_⟩
  by_cases q : m + 1 ≤ F.log.size
  · rw [get _ q]; exact ht.until_ q
  · rw [h.starts, List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; omega)]; exact ht.now

theorem Good.field_good (h : F.Good Z W p k κ₀ B fan tms D) (hW : W.Ok B) {π t : ℕ} (ht : π ≤ t) : (F.field W π t).Good F.n₀ F.n₁ :=
  have f := Low.file_run (I := F.J) hW.one hW.run ht
  ⟨f.1, f.2.1, h.order, fun i a b => (h.labels i a b).2⟩

theorem Good.tree_at (h : F.Good Z W p k κ₀ B fan tms D) {π t : ℕ} : F.net.Ok (F.field W π t) F.J.a F.J.b F.n₀ F.n₁ :=
  Pass.ok_same (W := F.field W F.J.D₀ F.J.D₀) (W' := F.field W π t) rfl h.tree

variable (hT : F.Team N K Z W p k κ₀ κg tms D scr) (h : F.Good Z W p k κ₀ B fan tms D) (hW : W.Ok B)
include hT h hW

theorem Team.desk {m t : ℕ} (ht : F.Within tms D m t) {r : Role} (hr : r ∈ F.net.roles) {w : ℤ} (r1 : r.x < r.y) (r2 : F.n₀ ≤ r.p) (r3 : r.q ≤ F.n₁) (r4 : ∀ i, r.p ≤ i → i ≤ r.q → w ≤ (F.at_ i).1 ∧ (F.at_ i).1 ≤ r.x) :
    Pass.Served (F.field W (tms m) t) (note Z W scr t) (K + κg + κ₀) K w r (F.desk (tms m) t r) (K * (F.load Z W scr (tms m) r + F.load Z W scr t r)) := by
  obtain ⟨c, no, yes⟩ := hT r hr
  by_cases q : r.p ≤ r.q
  · obtain ⟨G, g, is, cl⟩ := yes q
    obtain ⟨π', per, le⟩ := period is ht
    have w0 : w ≤ r.x := (r4 r.p le_rfl q).1.trans (r4 r.p le_rfl q).2
    have ok := line_ok hW.one hW.run ht.since r1 r4 (fun i i' a b c => h.order i i' (r2.trans a) b (c.trans r3)) fun i a b => (h.labels i (r2.trans a) (b.trans r3)).2
    have fit := fits hW.one hW.run ht.since ok w0 r1
    have up := is.right.upto
    rw [is.now] at up
    have d := (cl.serves _ _ up).desk _ _ per t ht.since le (F.line W (tms m) t r).row 0 ((F.field W (tms m) t).count w r.y) (by rw [is.place.1, is.place.2]; exact fit)
    rw [is.lent, ← is.state, is.place.1] at d
    have own : ((F.spot r).own W (tms m) t).length = (F.field W (tms m) t).count r.x r.y := (List.countP_eq_length_filter).symm
    rw [own] at d
    have l1 : ∀ t', F.load Z W scr t' r = (Z.of W (scr r)).load W (F.spot r) t' := fun t' => if_pos q
    rw [l1, l1]
    refine ⟨fun L a b => ?_, fun L a b => ?_, fun i j f => ?_, ⟨fun L a b => ?_, fun L a b => ?_⟩⟩
    · obtain ⟨d1, d2⟩ := d.points L a b
      simp only [Flank.desk, val_bind, cost_bind, g]
      exact ⟨d1.imp fun _ _ x => ⟨x.1, x.2.1, q, x.2.2⟩, pay' c d2 (by omega)⟩
    · obtain ⟨d1, d2⟩ := d.frozen L a b
      simp only [Flank.desk, val_bind, cost_bind, g]
      exact ⟨d1.imp fun _ _ x => ⟨x.1, x.2.1, q, x.2.2⟩, pay' c d2 (by omega)⟩
    · have i1 : r.p ≤ i := f.1.1
      have i2 : i ≤ r.q := Int.lt_add_one_iff.1 f.1.2
      have wh := (Pass.netGood (F.field W (tms m) t) F.m fan F.net F.J.a F.J.b F.n₀ F.n₁ (h.field_good hW ht.since) (h.tree_at) h.below.1 h.below.2).whole i (r2.trans i1) (i2.trans r3) r
      obtain ⟨s1, s2⟩ := h.score m ht.le i (r2.trans i1) (i2.trans r3) r.y (List.mem_cons_of_mem _ (List.mem_map_of_mem (wh.2 ⟨hr, i1, i2⟩))) j f.2.1 (Int.lt_add_one_iff.1 f.2.2)
      exact ⟨s1, s2.trans (by omega)⟩
    · obtain ⟨d1, d2⟩ := d.screen.points L a b
      simp only [Flank.desk, val_bind, cost_bind, g]
      exact ⟨d1, pay c d2 (by omega)⟩
    · obtain ⟨d1, d2, d3⟩ := d.screen.test L a b
      simp only [Flank.desk, val_bind, cost_bind, g]
      exact ⟨d1, d2, pay c d3 (by omega)⟩
  · have no' := no (not_le.1 q)
    have out : ∀ {i : ℤ}, r.p ≤ i → i < r.q + 1 → False := fun h1 h2 => q (h1.trans (Int.lt_add_one_iff.1 h2))
    refine ⟨fun L a b => ?_, fun L a b => ?_, fun i j f => absurd f.1.2 fun h' => out f.1.1 h', ⟨fun L a b => ?_, fun L a b => ?_⟩⟩
    · obtain rfl : L = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => out (b x hx).pair.1.1 (b x hx).pair.1.2
      simp only [Flank.desk, val_bind, cost_bind, no', val_pure, cost_pure]
      exact ⟨.nil, pay' (K := K) c (Nat.zero_le _) (by omega)⟩
    · obtain rfl : L = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => out (b x hx).1.1 (b x hx).1.2
      simp only [Flank.desk, val_bind, cost_bind, no', val_pure, cost_pure]
      exact ⟨.nil, pay' (K := K) c (Nat.zero_le _) (by omega)⟩
    · obtain rfl : L = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => out (a x hx).1.1 (a x hx).1.2
      simp only [Flank.desk, val_bind, cost_bind, no', val_pure, cost_pure]
      exact ⟨rfl, pay (K := K) c (Nat.zero_le _) (by omega)⟩
    · obtain rfl : L = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
        have e := (a x hx).2 x.r₁ x.c₁ ⟨⟨le_rfl, (a x hx).1.1⟩, le_rfl, (a x hx).1.2⟩
        exact out e.1.1 e.1.2
      simp only [Flank.desk, val_bind, cost_bind, no', val_pure, cost_pure]
      exact ⟨.nil, Nat.zero_le _, pay (K := K) c (Nat.zero_le _) (by omega)⟩

/-- **The services of the whole tree.** -/
theorem Team.served {m t : ℕ} (ht : F.Within tms D m t) : F.net.Served (F.field W (tms m) t) (note Z W scr t) (K + κg + κ₀) K (F.desk (tms m) t) fun r => K * (F.load Z W scr (tms m) r + F.load Z W scr t r) :=
  Pass.Nest.Served.of_roles (h.tree_at) fun _ hr _ r1 r2 r3 r4 => hT.desk h hW ht hr r1 r2 r3 r4

omit h hW in
/-- **The raw test of a role between any two dates.** -/
theorem Team.test {u t : ℕ} (h1 : F.J.D₀ ≤ u) (h2 : u ≤ t) (h3 : t ≤ D) {r : Role} (hr : r ∈ F.net.roles) :
    TestGood (fun _ => (⟨fun x j => F.J.d ≤ x ∧ x ≤ j ∧ j ≤ F.J.e, fun s x j => (tr (F.J.file W (if s then t else u)) r.x r.y x j : ℤ)⟩ : Factor)) (fun _ s => note Z W scr (if s then t else u) r) 0
      (fun L => do
        let k ← F.kids.get r.id
        match k with
        | none => return []
        | some k => A.test k.st u t L)
      (K * ((F.spot r).own W u t).length) (K + κg) (K * (((F.spot r).own W u t).length + 1) + K * (F.load Z W scr u r + F.load Z W scr t r)) := by
  obtain ⟨c, no, yes⟩ := hT r hr
  intro L hL o
  by_cases q : r.p ≤ r.q
  · obtain ⟨G, g, is, cl⟩ := yes q
    have up := is.right.upto
    rw [is.now] at up
    have d := (cl.serves _ _ up).test u t (by rw [is.place.1]; exact h1) h2 h3
    rw [← is.state, is.place.1] at d
    obtain ⟨d1, d2, d3⟩ := d L (fun x hx => ⟨(hL x hx).ends, fun s => ((hL x hx).low s).2, fun s => ((hL x hx).high s).2⟩) o
    have l1 : ∀ t', F.load Z W scr t' r = (Z.of W (scr r)).load W (F.spot r) t' := fun t' => if_pos q
    rw [l1, l1]
    simp only [val_bind, cost_bind, g]
    exact ⟨d1, d2, pay' (κ₀ := 0) c d3 (by omega)⟩
  · obtain rfl : L = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => q ((hL x hx).low false).1
    simp only [val_bind, cost_bind, no (not_le.1 q), val_pure, cost_pure]
    exact ⟨.nil, Nat.zero_le _, pay' (κ₀ := 0) (K := K) c (Nat.zero_le _) (by omega)⟩

end Flank

end RangeLIS.Curve.Ind.Tall
