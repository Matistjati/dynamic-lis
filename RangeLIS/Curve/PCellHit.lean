import RangeLIS.Curve.PCellScript
import RangeLIS.Curve.PCellStatements
import RangeLIS.Curve.PCellPass
import RangeLIS.Curve.QHLog

/-!
# D6, one event on the span of a flank: "update physical children before their parent"

**Paper:** `lem:setup`.

* `hits_spec`: the loop over the roles above the slot.
* `Kid.step`: at every group either the event, if its slab contains the slot, or nothing (`Kid.Is.event`, `Kid.Is.wait`).
* `Flank.hit_spec`: `Flank.hitT` keeps `Flank.Good` and `Flank.Own`; its cost is what the groups have spent, and `≲ 1` more.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.PaperText.Below (Ev evsAt)
open RangeLIS.BelowHalf.Store (Table tableGood)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log)
open DynLIS.CubeOuter (Price)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D : ℕ} {F : Flank A} {T : ℕ → ℕ} {v : Ev}

/-- The group in the role `r` after the event, and what it costs. -/
def Kid.next (F : Flank A) (D : ℕ) (v : Ev) (r : Role) (K : Kid A) : Kid A := ⟨r, (A.act (F.lend r) K.st D (.event v)).val⟩
def Kid.toll (F : Flank A) (D : ℕ) (v : Ev) (r : Role) (K : Kid A) : ℕ := (A.act (F.lend r) K.st D (.event v)).cost

theorem hits_spec {lo hi : ℤ} {m : ℕ} (hm : hi - lo ≤ m) : ∀ (R : List Role) (K : Table (Kid A)) (G : ℤ → Option (Kid A)), Table.Is lo hi K G → (R.map Role.id).Nodup → (∀ r ∈ R, lo ≤ r.id ∧ (r.id : ℤ) ≤ hi) →
    let x := F.hitsT D v R K
    (∃ G', Table.Is lo hi x.val G' ∧ (∀ i : ℤ, (∀ r ∈ R, (r.id : ℤ) ≠ i) → G' i = G i) ∧ ∀ r ∈ R, G' r.id = (G r.id).map (Kid.next F D v r)) ∧
      x.cost ≤ (2 * tableGood.1.unit m 0 + 1) * R.length + 1 + (R.map fun r => ((G r.id).map (Kid.toll F D v r)).getD 0).sum
  | [], K, G, h, _, _ => ⟨⟨G, h, fun _ _ => rfl, fun r hr => absurd hr List.not_mem_nil⟩, by simp [Flank.hitsT]⟩
  | r :: R, K, G, h, nd, hR => by
    intro x
    obtain ⟨r1, r2⟩ := hR r List.mem_cons_self
    rw [List.map_cons, List.nodup_cons] at nd
    have ne : ∀ r' ∈ R, (r'.id : ℤ) ≠ r.id := fun r' hr e => nd.1 (by rw [← Int.ofNat_inj.1 e]; exact List.mem_map_of_mem hr)
    obtain ⟨⟨g1, g2⟩, put⟩ := (tableGood.2 (Kid A) m lo hi (r1.trans r2) hm).2 K G h r.id r1 r2
    rcases e : G r.id with _ | c
    · obtain ⟨⟨G', i1, i2, i3⟩, i4⟩ := hits_spec hm R K G h nd.2 fun r hr => hR r (List.mem_cons_of_mem _ hr)
      have ev : x.val = (F.hitsT D v R K).val := by
        show (Flank.hitsT F D v (r :: R) K).val = _
        rw [Flank.hitsT]; simp only [val_bind, g1, e]
      have ec : x.cost = 1 + ((K.get r.id).cost + (F.hitsT D v R K).cost) := by
        show (Flank.hitsT F D v (r :: R) K).cost = _
        rw [Flank.hitsT]; simp only [cost_bind, val_bind, cost_tick, g1, e]
      refine ⟨⟨G', by rw [ev]; exact i1, fun i hi => i2 i fun r' hr => hi r' (List.mem_cons_of_mem _ hr), fun r' hr => ?_⟩, ?_⟩
      · rcases List.mem_cons.1 hr with rfl | hr
        · rw [i2 _ ne, e]; rfl
        · exact i3 r' hr
      · rw [ec, List.length_cons, List.map_cons, List.sum_cons, e, Nat.mul_succ]
        simp only [Option.map_none, Option.getD_none]
        omega
    · obtain ⟨p1, p2⟩ := put (Kid.next F D v r c)
      obtain ⟨⟨G', i1, i2, i3⟩, i4⟩ := hits_spec hm R _ _ p1 nd.2 fun r hr => hR r (List.mem_cons_of_mem _ hr)
      have ev : x.val = (F.hitsT D v R (K.put r.id (Kid.next F D v r c)).val).val := by
        show (Flank.hitsT F D v (r :: R) K).val = _
        rw [Flank.hitsT]; simp only [val_bind, g1, e]; rfl
      have ec : x.cost = 1 + ((K.get r.id).cost + (Kid.toll F D v r c + ((K.put r.id (Kid.next F D v r c)).cost + (F.hitsT D v R (K.put r.id (Kid.next F D v r c)).val).cost))) := by
        show (Flank.hitsT F D v (r :: R) K).cost = _
        rw [Flank.hitsT]; simp only [cost_bind, val_bind, cost_tick, g1, e]; rfl
      refine ⟨⟨G', by rw [ev]; exact i1, fun i hi => ?_, fun r' hr => ?_⟩, ?_⟩
      · rw [i2 i fun r' hr => hi r' (List.mem_cons_of_mem _ hr), if_neg (Ne.symm (hi r List.mem_cons_self))]
      · rcases List.mem_cons.1 hr with rfl | hr
        · rw [i2 _ ne, if_pos rfl, e]; rfl
        · rw [i3 r' hr, if_neg (ne r' hr)]
      · have same : (R.map fun r' => (((if (r'.id : ℤ) = r.id then some (Kid.next F D v r c) else G r'.id)).map (Kid.toll F D v r')).getD 0) = R.map fun r' => ((G r'.id).map (Kid.toll F D v r')).getD 0 :=
          List.map_congr_left fun r' hr => by rw [if_neg (ne r' hr)]
        rw [same] at i4
        rw [ec, List.length_cons, List.map_cons, List.sum_cons, e, Nat.mul_succ]
        simp only [Option.map_some, Option.getD_some]
        omega

/-! ### One group -/

/-- The events of a group of the flank at one date. -/
theorem Flank.own_spot (F : Flank A) (hv : F.J.own W D (D + 1) = [v]) {r : Role} (h1 : F.J.a ≤ r.x) (h2 : r.y ≤ F.J.b) : (F.spot r).own W D (D + 1) = if r.Holds v.c.1 then [v] else [] := by
  have h := hv
  unfold Place.own at h ⊢
  have e : (evsAt W.X W.n W.es F.J.g D (D + 1)).filter (fun v => decide (v.InBox r.x r.y F.J.d F.J.e)) = ((evsAt W.X W.n W.es F.J.g D (D + 1)).filter fun v => decide (v.InBox F.J.a F.J.b F.J.d F.J.e)).filter fun v => decide (r.Holds v.c.1) := by
    rw [List.filter_filter]
    refine List.filter_congr fun e _ => ?_
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    unfold Ev.InBox Role.Holds
    omega
  show (evsAt W.X W.n W.es F.J.g D (D + 1)).filter (fun v => decide (v.InBox r.x r.y F.J.d F.J.e)) = _
  rw [e, h]
  by_cases c : r.Holds v.c.1
  · rw [if_pos c]; simp [c]
  · rw [if_neg c]; simp [c]

/-- The reference construction of the group in the role `r` one date later. -/
def _root_.RangeLIS.Curve.Ind.Script.step (F : Flank A) (D : ℕ) (v : Ev) (r : Role) (s : Script A) : Script A := if r.Holds v.c.1 then s.snoc (F.lend r) (D + 1, .event v) (D + 1) else { s with now := D + 1 }

theorem Kid.Is.step {F' : Flank A} {r : Role} {K : Kid A} {s : Script A} (h : K.Is Z W p k κ₀ F T D r s) (hs : F.Same F') (hl : F'.lend r = F.lend r) (hL : F'.log.size = F.log.size) (h1 : D + 1 ≤ W.es.length) (hv : F.J.own W D (D + 1) = [v]) (a : F.J.a ≤ r.x) (b : r.y ≤ F.J.b)
    (h3 : ∀ m ≤ F.log.size, T m ≤ D) (hr : (F.spot r).Rank W p k (D + 1)) :
    (if r.Holds v.c.1 then Kid.next F (D + 1) v r K else K).Is Z W p k κ₀ F' T (D + 1) r (s.step F D v r) ∧
      (s.step F D v r).spent W.seed = s.spent W.seed + if r.Holds v.c.1 then Kid.toll F (D + 1) v r K else 0 := by
  have o := F.own_spot hv a b
  unfold Script.step
  by_cases c : r.Holds v.c.1
  · rw [if_pos c] at o
    simp only [if_pos c]
    exact h.event hs hl hL h1 o h3 hr
  · rw [if_neg c] at o
    simp only [if_neg c, Nat.add_zero]
    exact h.wait hs hl hL h1 o

theorem sum_filter {α : Type} (P : α → Prop) [DecidablePred P] (f : α → ℕ) : ∀ L : List α, ((L.filter fun a => decide (P a)).map f).sum = (L.map fun a => if P a then f a else 0).sum
  | [] => rfl
  | a :: L => by
    rw [List.map_cons, List.sum_cons, ← sum_filter P f L]
    by_cases h : P a
    · rw [List.filter_cons_of_pos (by simpa using h), if_pos h, List.map_cons, List.sum_cons]
    · rw [List.filter_cons_of_neg (by simpa using h), if_neg h, Nat.zero_add]

/-- The roles above a slot with their costs. -/
theorem sum_holds {R Rs : List Role} (nd : R.Nodup) (nds : Rs.Nodup) (h : ∀ r, r ∈ R ↔ r ∈ Rs ∧ r.Holds v.c.1) (f : Role → ℕ) : (R.map f).sum = (Rs.map fun r => if r.Holds v.c.1 then f r else 0).sum := by
  rw [← sum_filter]
  refine List.Perm.sum_eq (List.Perm.map _ ((List.perm_ext_iff_of_nodup nd (nds.filter _)).2 fun r => ?_))
  rw [h r, List.mem_filter, decide_eq_true_eq]

end RangeLIS.Curve.Ind.Tall
