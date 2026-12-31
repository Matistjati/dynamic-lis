import RangeLIS.Curve.KBirthProf
import RangeLIS.Curve.PCellScript

/-!
# D4, the birth of a high cell: the child groups

**Paper:** `lem:high-step`.

"Each source in an incident family starts at its true height."

| lemma | content |
|---|---|
| `Geo` | the names of a flank with their vertices |
| `Geo.fam_ok` | the first family of a role is right |
| `Geo.lent` | the direct profiles at the two cuts of a role are right readers |
| `kidT_spec` | the birth of one group with its first family: `Kid.Is`, and the price is `Script.spent` with the listing of its points |
| `kidsT_spec` | all groups; a role without a name has none |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (OneEach ch_le_add_one ch_mono_box ch_zero)
open RangeLIS.BelowHalf.Store (Table tableGood)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Low (scores Fan)
open DynLIS.CubeOuter (lg)

variable {A : Maker} {W : Truth} {B : ℕ}

/-- **The names of a flank**: at most `S` of them, with increasing heights and decreasing slots. -/
structure Geo (F : Flank A) (W : Truth) (S : ℕ) : Prop where
  place : F.J.Ok W
  names : F.n₀ ≤ F.n₁ ∧ F.n₁ - F.n₀ ≤ W.n ∧ F.n₁ + 1 - F.n₀ ≤ S
  order : ∀ i i', F.n₀ ≤ i → i < i' → i' ≤ F.n₁ → (F.at_ i).2 ≤ (F.at_ i').2 ∧ (F.at_ i').1 < (F.at_ i).1
  labels : ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → (F.J.a ≤ (F.at_ i).1 ∧ (F.at_ i).1 ≤ F.J.b) ∧ F.J.d ≤ (F.at_ i).2 ∧ (F.at_ i).2 ≤ F.J.e

/-- A role of the flank with a name: its names begin west of it. -/
structure Named (F : Flank A) (r : Role) : Prop where
  names : F.n₀ ≤ r.p ∧ r.p ≤ r.q ∧ r.q ≤ F.n₁
  slots : F.J.a ≤ r.x ∧ r.x ≤ r.y ∧ r.y ≤ F.J.b
  west : ∀ i, r.p ≤ i → i ≤ r.q → (F.at_ i).1 ≤ r.x

namespace Geo

variable {F : Flank A} {S : ℕ} {r : Role}

theorem fan (h : Geo F W S) (hr : Named F r) : Fan ((F.fam W r).shape F.J.e) F.at_ r.x where
  adm _ _ := rfl
  west i hi := hr.west i hi.1 (Int.lt_add_one_iff.1 hi.2)
  nw i i' hi hi' l := by
    rcases l.eq_or_lt with rfl | l
    · exact ⟨le_rfl, le_rfl⟩
    · have := h.order i i' (hr.names.1.trans hi.1) l ((Int.lt_add_one_iff.1 hi'.2).trans hr.names.2.2)
      exact ⟨this.2.le, this.1⟩

/-- One label more: at most one point more. -/
theorem step (F : Flank A) (W : Truth) (t : ℕ) (c i x : ℤ) : F.kept W t c i x ≤ F.kept W t c i (x + 1) ∧ F.kept W t c i (x + 1) ≤ F.kept W t c i x + 1 := by
  unfold Flank.kept scores
  constructor
  · exact_mod_cast ch_mono_box (P := F.J.file W t) (u := F.at_ i) le_rfl (show ((c, x) : Point) ≤ (c, x + 1) from ⟨le_rfl, by change x ≤ x + 1; omega⟩)
  · exact_mod_cast ch_le_add_one (P := F.J.file W t) (u := F.at_ i) (v := (c, x + 1)) (u' := F.at_ i) (v' := (c, x)) (x + 1) fun c h1 h2 h3 => ⟨h1, h2.1, Int.lt_add_one_iff.1 (lt_of_le_of_ne h2.2 h3)⟩

theorem size (F : Flank A) (W : Truth) (t : ℕ) (c i : ℤ) : ∀ x, (F.at_ i).2 ≤ x → 0 ≤ F.kept W t c i x ∧ F.kept W t c i x ≤ x - (F.at_ i).2 := by
  intro x hx
  refine ⟨Int.natCast_nonneg _, ?_⟩
  induction x, hx using Int.leInduction with
  | base =>
    have : F.kept W t c i (F.at_ i).2 = 0 := by
      unfold Flank.kept scores; exact_mod_cast ch_zero (P := F.J.file W t) (u := F.at_ i) (v := (c, (F.at_ i).2)) fun h => lt_irrefl _ h.2
    omega
  | succ x hx ih => have := (step F W t c i x).2; omega

/-- **The family of a role at a date.** -/
theorem fam_ok (h : Geo F W S) (hW : W.Ok B) (hr : Named F r) (π : ℕ) : (F.fam W r).Ok (F.spot r) W.n S π := by
  obtain ⟨r1, r2, r3⟩ := hr.names
  have hn := h.names
  have hl := h.place.labels
  refine ⟨⟨r2, by show r.q - r.p ≤ _; omega⟩, fun _ => by show r.q + 1 - r.p ≤ _; omega, fun e => absurd e (by simp [Flank.fam]), fun i i' a b c => ?_, ?_, fun i x _ _ => step F W π r.x i x, fun i x f => ?_⟩
  · have a' : r.p ≤ i := a
    have c' : i' ≤ r.q := c
    refine ⟨(h.labels i (r1.trans a') (b.trans (c'.trans r3))).2.1, ?_, (h.labels i' (r1.trans (a'.trans b)) (c'.trans r3)).2.2⟩
    rcases b.eq_or_lt with rfl | b
    · exact le_rfl
    · exact (h.order i i' (r1.trans a') b (c'.trans r3)).1
  · exact (h.fan hr).rising (file_one hW F.J π).slotInj
  · have f1 : r.p ≤ i ∧ i < r.q + 1 := f.1
    have f2 : (F.at_ i).2 ≤ x := f.2.1
    have f3 : x < F.J.e + 1 := f.2.2
    have l := (h.labels i (r1.trans f1.1) (by omega)).2.1
    obtain ⟨s1, s2⟩ := size F W π r.x i x f2
    show |F.kept W π r.x i x| ≤ _
    rw [abs_of_nonneg s1]; omega

/-- **What the flank lends to a role.** -/
theorem lent (h : Geo F W S) (hW : W.Ok B) (hr : Named F r) {κ₀ π : ℕ} (hκ : 1 ≤ κ₀)
    (hs : ∀ i, r.p ≤ i → i ≤ r.q → ∀ c, c = r.x ∨ c = r.y → ∀ x, (F.at_ i).2 ≤ x → x ≤ F.J.e → (F.scoreT π c i x).val = F.kept W π c i x ∧ (F.scoreT π c i x).cost ≤ κ₀) : (F.lend r).Right (F.fam W r) W (F.spot r) κ₀ π := by
  refine ⟨⟨rfl, rfl⟩, fun i _ _ => ⟨rfl, by simpa [Flank.lend, Flank.lowT] using hκ⟩, fun i x f => ?_, fun i j f => ?_⟩
  · exact hs i f.1.1 (Int.lt_add_one_iff.1 f.1.2) _ (Or.inl rfl) x f.2.1 (Int.lt_add_one_iff.1 f.2.2)
  · have i1 : r.p ≤ i := f.1.1
    have i2 : i ≤ r.q := Int.lt_add_one_iff.1 f.1.2
    obtain ⟨s1, s2⟩ := hs i i1 i2 _ (Or.inr rfl) j f.2.1 (Int.lt_add_one_iff.1 f.2.2)
    refine ⟨s1.trans ?_, s2⟩
    exact Low.ch_next (file_one hW F.J π).slotInj (hr.west i i1 i2) hr.slots.2.1 f.2.1

end Geo

/-! ### One group -/

section
variable {Z : Spec A} {p : Par} {k : ℕ × ℕ} {F : Flank A} {S κ₀ : ℕ} {tms : ℕ → ℕ} {r : Role} {Q : List Point}

/-- The life of a group until its first family. -/
def fresh (F : Flank A) (W : Truth) (Q : List Point) (r : Role) : Script A :=
  ⟨F.spot r, F.fam W r, fun _ => F.lend r, Q.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y), [(F.J.D₀, .expose [])], F.J.D₀⟩

theorem fresh_spent (sd : Seed) : (fresh F W Q r).spent sd = (A.birth sd (F.spot r) (Q.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y))).cost +
    (A.act (F.lend r) (A.birth sd (F.spot r) (Q.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y))).val F.J.D₀ (.expose [])).cost := by
  unfold Script.spent Script.work
  have e1 : (Finset.range (fresh F W Q r).cs.length).filter (fun m => ∃ c ∈ (fresh F W Q r).cs[m]?, c.2.change = false) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun m hm => ?_
    obtain rfl : m = 0 := by simpa [fresh] using hm
    simp [fresh, Cmd.change]
  have e2 : (Finset.range (fresh F W Q r).cs.length).filter (fun m => (fresh F W Q r).starts m = [] ∧ ∃ c ∈ (fresh F W Q r).cs[m]?, c.2.change = true) = {0} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    refine ⟨fun h => by simpa [fresh] using h.1, fun h => ?_⟩
    subst h; simp [fresh, Script.starts, Cmd.change]
  rw [e1, e2, Finset.sum_empty, Finset.sum_singleton, Nat.add_zero]
  rfl

/-- **The birth of one group with its first family.** -/
theorem kid_is (h : Geo F W S) (hW : W.Ok B) (hr : Named F r) (hS : S = p.S) (hκ : 1 ≤ κ₀) (hQ : (∀ c, c ∈ Q ↔ c ∈ F.J.pop W F.J.D₀) ∧ Q.Pairwise fun c c' => c.1 < c'.1)
    (hs : ∀ i, r.p ≤ i → i ≤ r.q → ∀ c, c = r.x ∨ c = r.y → ∀ x, (F.at_ i).2 ≤ x → x ≤ F.J.e → (F.scoreT F.J.D₀ c i x).val = F.kept W F.J.D₀ c i x ∧ (F.scoreT F.J.D₀ c i x).cost ≤ κ₀)
    (hl : F.log.size = 0) (ht : tms 0 = F.J.D₀) (hk : p.Within ((F.spot r).pop W F.J.D₀).card k) :
    (⟨r, (A.act (F.lend r) (A.birth W.seed (F.spot r) (Q.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y))).val F.J.D₀ (.expose [])).val⟩ : Kid A).Is Z W p k κ₀ F tms F.J.D₀ r (fresh F W Q r) := by
  have sl := hr.slots
  have pl := h.place
  have st : ∀ k, ∀ π ∈ (fresh F W Q r).starts k, π = F.J.D₀ := fun k π hπ => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hπ
    have := List.mem_of_mem_take (List.mem_of_mem_filter hc)
    rw [show (fresh F W Q r).cs = [(F.J.D₀, .expose [])] from rfl, List.mem_singleton] at this
    rw [this]
  subst hS
  refine ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨⟨⟨pl.slab.1.trans sl.1, sl.2.1, sl.2.2.trans pl.slab.2.2⟩, pl.labels, pl.birth⟩, ⟨fun c => ?_, hQ.2.filter _⟩, ⟨le_rfl, pl.birth⟩, List.pairwise_singleton _ _, fun c hc => ?_, ?_, fun c hc _ => ?_, fun k π hπ => ?_, fun m D L e => ?_, fun m D C V e => ?_⟩, rfl, ?_, rfl, ?_⟩
  · show c ∈ Q.filter _ ↔ c ∈ Finset.filter _ (F.J.file W F.J.D₀)
    rw [List.mem_filter, hQ.1, Place.pop, Finset.mem_filter, Finset.mem_filter, decide_eq_true_eq]
    show (_ ∧ _ ∧ _) ∧ _ ↔ _ ∧ (r.x < c.1 ∧ c.1 ≤ r.y) ∧ F.J.d < c.2 ∧ c.2 ≤ F.J.e
    constructor
    · rintro ⟨⟨a, _, b⟩, c⟩; exact ⟨a, c, b⟩
    · rintro ⟨a, c, b⟩; exact ⟨⟨a, ⟨by omega, by omega⟩, b⟩, c⟩
  · obtain rfl := List.mem_singleton.1 hc; exact ⟨le_rfl, le_rfl⟩
  · exact (Place.dated_birth _ _).symm
  · obtain rfl := List.mem_singleton.1 hc; exact h.fam_ok hW hr _
  · rw [st k π hπ]; exact h.lent hW hr hκ hs
  · have hm : m < 1 := (List.getElem?_eq_some_iff.1 e).1
    obtain rfl : m = 0 := Nat.lt_one_iff.1 hm
    have e' : (F.J.D₀, Cmd.expose []) = (D, (Cmd.expose L : Cmd A.Cap)) := Option.some_inj.1 e
    injection e' with e1 e2
    injection e2 with e2
    exact ⟨rfl, Or.inl ⟨rfl, e2.symm, e1.symm⟩⟩
  · have hm : m < 1 := (List.getElem?_eq_some_iff.1 e).1
    obtain rfl : m = 0 := Nat.lt_one_iff.1 hm
    have e' : (F.J.D₀, Cmd.expose []) = (D, (Cmd.open_ C V : Cmd A.Cap)) := Option.some_inj.1 e
    injection e' with _ e2; cases e2
  · rw [hl]; show [F.J.D₀] = _; simp [ht]
  · show p.Within (_ + (F.spot r).loc W (F.spot r).D₀) k
    rw [Place.loc_birth]; exact hk

theorem kidT_eq (fx : Fix) (hq : Q.Pairwise fun c c' => c.1 < c'.1) {n : ℕ} (hn : Q.length ≤ n) (hr : r.x ≤ r.y) :
    (F.kidT fx Q.toArray r).val = ⟨r, (A.act (F.lend r) (A.birth fx.sd (F.spot r) (Q.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y))).val F.J.D₀ (.expose [])).val⟩ ∧
      (F.kidT fx Q.toArray r).cost ≤ (fresh F W Q r).spent fx.sd + (Q.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y)).length + (2 * lg n + 3) := by
  obtain ⟨a1, a2⟩ := sliceT_spec hq hn hr
  refine ⟨by simp only [Flank.kidT, val_bind, val_pure, a1]; rfl, ?_⟩
  rw [fresh_spent]
  simp only [Flank.kidT, cost_bind, cost_pure, a1]
  have key : ∀ s b c l t : ℕ, s ≤ l + t → s + (b + (c + 0)) ≤ b + c + l + t := fun s b c l t h => by omega
  exact key _ _ _ _ _ a2

/-! ### All groups -/

/-- **The groups of all roles** with their price: `Σ spent` over the roles with a name, the points of each group, and `≲ 1` for each role. -/
theorem kidsT_spec (fx : Fix) (hq : Q.Pairwise fun c c' => c.1 < c'.1) {n : ℕ} (hn : Q.length ≤ n) {lo hi : ℤ} {N : ℕ} (hN : lo ≤ hi ∧ hi - lo ≤ N) : ∀ (R : List Role) (K : Table (Kid A)) (G : ℤ → Option (Kid A)), Table.Is lo hi K G →
    (∀ r ∈ R, r.x ≤ r.y ∧ lo ≤ r.id ∧ (r.id : ℤ) ≤ hi) → (R.map Role.id).Nodup →
    (∃ G', Table.Is lo hi (F.kidsT fx Q.toArray R K).val G' ∧ (∀ j, (∀ r ∈ R, (r.id : ℤ) ≠ j) → G' j = G j) ∧ ∀ r ∈ R, G' r.id = if r.q < r.p then G r.id else some (F.kidT fx Q.toArray r).val) ∧
      (F.kidsT fx Q.toArray R K).cost ≤ ((R.filter fun r => decide (r.p ≤ r.q)).map fun r => (fresh F W Q r).spent fx.sd).sum + (R.map fun r => (Q.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y)).length).sum +
        R.length * (2 * lg n + 4 + tableGood.1.unit N 0) + 1
  | [], K, G, hK, _, _ => ⟨⟨G, hK, fun _ _ => rfl, fun r hr => absurd hr List.not_mem_nil⟩, by simp [Flank.kidsT]⟩
  | r :: R, K, G, hK, hR, hd => by
    obtain ⟨r1, r2, r3⟩ := hR r List.mem_cons_self
    obtain ⟨d1, d2⟩ := List.nodup_cons.1 (by simpa using hd : (r.id :: R.map Role.id).Nodup)
    have hR' : ∀ r ∈ R, r.x ≤ r.y ∧ lo ≤ r.id ∧ (r.id : ℤ) ≤ hi := fun r' h' => hR r' (List.mem_cons_of_mem _ h')
    have ne : ∀ r' ∈ R, (r'.id : ℤ) ≠ r.id := fun r' h' e => d1 (List.mem_map.2 ⟨r', h', by exact_mod_cast e⟩)
    by_cases q : r.q < r.p
    · obtain ⟨⟨G', g1, g2, g3⟩, g4⟩ := kidsT_spec fx hq hn hN R K G hK hR' d2
      have e : F.kidsT fx Q.toArray (r :: R) K = (do tick; F.kidsT fx Q.toArray R K) := by simp only [Flank.kidsT, q, ite_true]
      have f : (r :: R).filter (fun r => decide (r.p ≤ r.q)) = R.filter fun r => decide (r.p ≤ r.q) := List.filter_cons_of_neg (by simpa using q)
      refine ⟨⟨G', by rw [e]; exact g1, fun j hj => g2 j fun r' h' => hj r' (List.mem_cons_of_mem _ h'), fun r' h' => ?_⟩, ?_⟩
      · rcases List.mem_cons.1 h' with rfl | h'
        · rw [ite_eq_left q]; exact g2 _ ne
        · exact g3 r' h'
      · rw [e, f]
        simp only [cost_bind, cost_tick, List.map_cons, List.sum_cons, List.length_cons]
        nlinarith
    · obtain ⟨p1, p2⟩ := ((tableGood.2 (Kid A) N lo hi hN.1 hN.2).2 K G hK r.id r2 r3).2 (F.kidT fx Q.toArray r).val
      obtain ⟨⟨G', g1, g2, g3⟩, g4⟩ := kidsT_spec fx hq hn hN R _ _ p1 hR' d2
      have k2 := (kidT_eq (F := F) (W := W) fx hq hn r1).2
      have e : F.kidsT fx Q.toArray (r :: R) K = (do tick; let k ← F.kidT fx Q.toArray r; let K' ← K.put r.id k; F.kidsT fx Q.toArray R K') := by simp only [Flank.kidsT, q, ite_false]
      have f : (r :: R).filter (fun r => decide (r.p ≤ r.q)) = r :: R.filter fun r => decide (r.p ≤ r.q) := List.filter_cons_of_pos (by simpa using q)
      refine ⟨⟨G', by rw [e]; exact g1, fun j hj => ?_, fun r' h' => ?_⟩, ?_⟩
      · rw [g2 j fun r' h' => hj r' (List.mem_cons_of_mem _ h'), ite_eq_right fun e => hj r List.mem_cons_self e.symm]
      · rcases List.mem_cons.1 h' with rfl | h'
        · rw [ite_eq_right q, g2 _ ne, ite_eq_left rfl]
        · rw [g3 r' h', ite_eq_right (ne r' h')]
      · rw [e, f]
        simp only [cost_bind, val_bind, cost_tick, List.map_cons, List.sum_cons, List.length_cons]
        nlinarith

end

end RangeLIS.Curve.Ind.Tall
