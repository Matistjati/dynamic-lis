import RangeLIS.Curve.QHFlank
import RangeLIS.Curve.OFit

/-!
# A role of a tree as a row of its group (`Fits`)

**Paper:** `lem:row-screen`, `cor:row-long`.

`Serves.desk` gives the services of a group for every row that has the group at one of its places (`Fits`).  Here: **the role `r`, as a row with one group, fits** for the period from `π`, at the date `t`.  The masks between the two families come from the physical events (`Src.Ok.near`), the steps from one label more.
`Nest.Served.of_roles`: the services of a tree are those of its roles.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Low (scores)

namespace Pass

/-- **The services of a tree are those of its roles**; `w`: a slot to the left of all names of the role. -/
theorem Nest.Served.of_roles {ν : Type} {W : Field} {Note : Role → ℤ → ℤ → ν → Prop} {κ φ : ℕ} {desk : Role → Desk ν} {PG : Role → ℕ} : ∀ {m : ℕ} {N : Nest m} {w y lo hi : ℤ}, N.Ok W w y lo hi →
    (∀ r ∈ N.roles, ∀ w', r.x < r.y → lo ≤ r.p → r.q ≤ hi → (∀ i, r.p ≤ i → i ≤ r.q → w' ≤ (W.p i).1 ∧ (W.p i).1 ≤ r.x) → Pass.Served W Note κ φ w' r (desk r) (PG r)) → N.Served W Note κ φ desk PG
  | _, .zero, _, _, _, _, _, _ => trivial
  | _, .row w' g cut a n₁ id kid, w, y, lo, hi, h, H => by
    have c := h.cuts
    obtain ⟨⟨rfl, rfl, rfl, rfl, h0, h0'⟩, h1, h2⟩ := h
    refine ⟨fun k hk => H _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hk))) _ (h1 k hk).1 (down_all (a := a) c.names hk.le le_rfl) le_rfl fun i i1 i2 => ?_, fun k hk => ?_⟩
    · have a1 := c.all ((down_all (a := a) c.names hk.le le_rfl).trans i1) i2
      obtain ⟨k', k1, k2, k3, k4⟩ := start_exists c.names ((down_all (a := a) c.names hk.le le_rfl).trans i1) i2
      refine ⟨a1.1, (c.slots k' k1 i k2 k3).2.trans (up_all (c := cut) c.cuts ?_ hk.le)⟩
      by_contra q
      exact absurd i1 (not_le.2 (k4 k (not_le.1 q)))
    · refine of_roles (h2 k hk) fun r hr w'' q1 q2 q3 q4 => H r (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), hr⟩)) w'' q1 ((down_all (a := a) c.names hk le_rfl).trans q2) (q3.trans (top_le c.names h0' hk)) q4

/-- More steps and more flags are allowed. -/
theorem Desk.Good.looser {ν : Type} {Q : Desk ν} {R : Row} {Note : ℤ → ℤ → ν → Prop} {k κ κ' φ D c P P' : ℕ} (h : Q.Good R Note k κ φ D c P) (hκ : κ ≤ κ') (hP : P ≤ P') : Q.Good R Note k κ' φ D c P' where
  points L a b := ⟨(h.points L a b).1, (h.points L a b).2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hκ) hP)⟩
  frozen L a b := ⟨(h.frozen L a b).1, (h.frozen L a b).2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hκ) hP)⟩
  before i j f := ⟨(h.before i j f).1, (h.before i j f).2.trans hκ⟩
  screen := h.screen.looser hκ le_rfl (Nat.add_le_add (Nat.mul_le_mul_right _ hκ) hP)

end Pass

namespace Ind.Tall.Flank

variable {A : Maker} {F : Flank A} {W : Truth} {π t : ℕ} {r : Role} {w : ℤ}

/-- The role as a row. -/
def line (F : Flank A) (W : Truth) (π t : ℕ) (r : Role) : Low.Src := ⟨1, fun k => if k = 0 then r.x else r.y, F.J.d, F.J.e, r.q, fun _ => r.p, F.at_, F.J.file W π, evsAt W.X W.n W.es F.J.g π t⟩

theorem line_ok (h1 : OneEach W.P) (h2 : OkRun W.P W.es) (h : π ≤ t) (hr : r.x < r.y) (hw : ∀ i, r.p ≤ i → i ≤ r.q → w ≤ (F.at_ i).1 ∧ (F.at_ i).1 ≤ r.x)
    (ho : ∀ i i', r.p ≤ i → i < i' → i' ≤ r.q → (F.at_ i).2 ≤ (F.at_ i').2 ∧ (F.at_ i').1 < (F.at_ i).1) (hl : ∀ i, r.p ≤ i → i ≤ r.q → F.J.d ≤ (F.at_ i).2 ∧ (F.at_ i).2 ≤ F.J.e) : (F.line W π t r).Ok w := by
  obtain ⟨f1, f2, -⟩ := Low.file_run (I := F.J) h1 h2 h
  refine ⟨f1, f2, fun k hk => ?_, fun _ _ => le_rfl, fun k hk i i1 i2 => ?_, fun i i' a b c => ?_, hl, fun i a b => (hw i a b).1⟩
  · have : k = 0 := Nat.lt_one_iff.1 hk
    subst this; exact hr.le
  · refine (hw i i1 i2).2.trans ?_
    show r.x ≤ if k = 0 then r.x else r.y
    split_ifs
    · exact le_rfl
    · exact hr.le
  · rcases b.eq_or_lt with rfl | b
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨(ho i i' a b c).1, (ho i i' a b c).2.le⟩

/-- **The role fits.** -/
theorem fits (h1 : OneEach W.P) (h2 : OkRun W.P W.es) (h : π ≤ t) (ok : (F.line W π t r).Ok w) (hw : w ≤ r.x) (hr : r.x < r.y) : Fits (F.line W π t r).row 0 W (F.spot r) (F.fam W r) π t ((F.field W π t).count w r.y) := by
  have e : runEv (F.J.file W π) (evsAt W.X W.n W.es F.J.g π t) = F.J.file W t := (Low.file_run h1 h2 h).2.2.symm
  have c0 : (F.line W π t r).count w r.x ≤ (F.field W π t).count w r.y := (F.field W π t).count_mono le_rfl hr.le
  have good : (F.line W π t r).row.Good ((F.field W π t).count w r.y) := ok.good le_rfl
  refine ⟨good, ⟨Nat.one_pos, rfl, rfl⟩, ⟨rfl, rfl, fun _ _ _ => rfl⟩, fun _ _ _ => rfl, fun x j _ => ⟨rfl, ?_⟩, ((ok.near (Nat.zero_le _)).more c0).way (good.rises 0 (Nat.zero_le _) true), fun i x f f' => ?_, ?_⟩
  · show ((tr (runEv _ _) r.x r.y x j : ℕ) : ℤ) = tr (F.J.file W t) r.x r.y x j
    exact congrArg (fun P => ((tr P r.x r.y x j : ℕ) : ℤ)) e
  · show ((ch (runEv (F.J.file W π) (evsAt W.X W.n W.es F.J.g π t)) (F.at_ i) (r.x, x + 1) : ℕ) : ℤ) ≤ ch (runEv (F.J.file W π) (evsAt W.X W.n W.es F.J.g π t)) (F.at_ i) (r.x, x) + 1
    exact_mod_cast ch_le_add_one (P := runEv (F.J.file W π) (evsAt W.X W.n W.es F.J.g π t)) (u := F.at_ i) (v := (r.x, x + 1)) (u' := F.at_ i) (v' := (r.x, x)) (x + 1) fun c h1 h2 h3 => ⟨h1, h2.1, Int.lt_add_one_iff.1 (lt_of_le_of_ne h2.2 h3)⟩
  · refine le_add_left ((List.countP_le_length).trans ?_)
    show (evsAt W.X W.n W.es F.J.g π t).length ≤ _
    unfold evsAt
    split_ifs <;> simp only [List.length_map, List.length_drop, List.length_take] <;> omega

end Ind.Tall.Flank

end RangeLIS.Curve
