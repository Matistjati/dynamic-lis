import RangeLIS.Short.FixedDated

/-!
# lem:fixed, part 9: few points

**Paper:** `lem:fixed`, "Few points": "Let `m ≤ S`. As long as `k ≤ S`, we compute after each event …. This takes `≲ 1 + m + p + k ≲ S` time. For `k > S` we do this only when the helper is asked, in `≲ 1 + m + p + k ≲ k` time, which is within the price."

`bst_event`, `bst_finish`: the state of any body, command by command.  **`few_ok`**: the contract of the body `few`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono six_le)
open RangeLIS.BelowHalf.Meet (Mat Shape)

variable {b : ℕ} {W : Truth} {r : Life} {leg : Bool} {X : Body} {k D : ℕ}

theorem log_event (h : r.Right W) {v : PaperText.Below.Ev} (e : r.cs[k]? = some (D, .event v)) : logAt W r (k + 1) = v :: logAt W r k := by
  obtain ⟨t, rfl, t1, t2, t3⟩ := h.event_step e
  have sl := (h.dates k).1.1
  unfold logAt
  rw [Life.date_succ e, Place.own_split (sl.trans t1) (Nat.le_succ t), Place.own_split sl t1, t2, t3]; simp

theorem log_finish (h : r.Right W) (e : r.cs[k]? = some (D, .finish)) : logAt W r (k + 1) = logAt W r k := by
  unfold logAt
  rw [Life.date_succ e, Place.own_split (h.dates k).1.1 (h.le_succ e), h.calm_step e rfl, List.append_nil]

theorem log_zero : logAt W r 0 = [] := by
  unfold logAt
  rw [Life.date_zero, (own_nil_iff le_rfl).1 (Curve.Little.dated_self _)]; rfl

section
variable (h : r.Right W) (hW : W.Ok b) (o : Once r) (g : Right leg W r.G)
include h hW o g

theorem bst_zero : bst leg X r 0 = (X.birth (baseOf leg W r.G)).val := by
  rw [← (base_ok.choose_spec hW g h.list).1]; rfl

theorem bst_event {v : PaperText.Below.Ev} (e : r.cs[k]? = some (D, .event v)) :
    bst leg X r (k + 1) = (X.event (baseOf leg W r.G) (bst leg X r k) D v (logAt W r (k + 1)) (logAt W r (k + 1)).length).val := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := play_dated (X := X) h hW o g k (List.getElem?_eq_some_iff.1 e).1.le
  have st : r.splay (dated leg X) (k + 1) = ((r.splay (dated leg X) k).act leg D (.event v)).val := by simp only [Life.splay, e]; rfl
  unfold bst
  rw [st, log_event h e, List.length_cons]
  change (X.event (r.splay (dated leg X) k).B _ D v (v :: (r.splay (dated leg X) k).log) ((r.splay (dated leg X) k).k + 1)).val = _
  rw [h1, h2, h3]; rfl

omit hW o g h in
theorem bst_finish (e : r.cs[k]? = some (D, .finish)) : bst leg X r (k + 1) = bst leg X r k := by
  have st : r.splay (dated leg X) (k + 1) = ((r.splay (dated leg X) k).act leg D .finish).val := by simp only [Life.splay, e]; rfl
  unfold bst
  rw [st]; rfl

omit hW o g in
theorem bprice_event {v : PaperText.Below.Ev} (e : r.cs[k]? = some (D, .event v)) :
    bprice leg X W r k = (X.event (baseOf leg W r.G) (bst leg X r k) D v (logAt W r (k + 1)) (logAt W r (k + 1)).length).cost := by
  unfold bprice; rw [e, log_event h e]; rfl

/-- The state for few points: the index of the difference, for `1 ≤ k ≤ S`. -/
theorem few_state : ∀ k ≤ r.cs.length, bst leg (few leg) r k = if 1 ≤ (logAt W r k).length ∧ (logAt W r k).length ≤ r.G.N.S then some ((baseOf leg W r.G).freshT leg (logAt W r k)).val.2 else none
  | 0, _ => by rw [bst_zero h hW o g, log_zero]; rfl
  | k + 1, hk => by
    have ih := few_state k (by omega)
    have e : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    generalize r.cs[k] = c at e
    obtain ⟨D, c⟩ := c
    cases c with
    | event v =>
      rw [bst_event h hW o g e]
      have p : 1 ≤ (logAt W r (k + 1)).length := by rw [log_event h e]; simp
      change (if _ ≤ r.G.N.S then _ else _ : Steps (Option RectIndex)).val = _
      by_cases q : (logAt W r (k + 1)).length ≤ r.G.N.S
      · rw [if_pos q, if_pos ⟨p, q⟩]; rfl
      · rw [if_neg q, if_neg (by tauto)]; rfl
    | finish => rw [bst_finish e, log_finish h e, ih]
    | renew => exact (o _ (List.mem_of_getElem? e) rfl).elim
end

/-- A helper that is made when it is asked. -/
theorem late_good {A : Steps RectIndex} {S : Shape} {M : Mat} {κ φ ρ c : ℕ} (h : (gapScreen A.val).Good S M κ φ ρ) (hc : A.cost ≤ c) : (lateScreen A).Good S M κ φ (ρ + c) := by
  refine ⟨fun l h1 h2 => ?_, fun l h1 h2 => ?_⟩
  · obtain ⟨a1, a2⟩ := h.points l h1 h2
    refine ⟨by simpa only [lateScreen, val_bind] using a1, ?_⟩
    simp only [lateScreen, cost_bind]; omega
  · obtain ⟨a1, a2, a3⟩ := h.test l h1 h2
    refine ⟨by simpa only [lateScreen, val_bind] using a1, by simpa only [lateScreen, val_bind] using a2, ?_⟩
    simp only [lateScreen, cost_bind]; omega

/-- **Few points.** -/
theorem few_ok (b : ℕ) : ∃ a, ∀ (leg : Bool) (n H K : ℕ), 5 * L n ^ a ≤ K → BodyOk leg (few leg) ⟨b, n, H⟩ K (4 * L n ^ a) (fun _ r => r.G.Z.length ≤ r.G.N.S) := by
  obtain ⟨a, ha⟩ := fresh_ok b
  refine ⟨a, fun leg n H K hK => ?_⟩
  have o1 := L_one n a
  have src : ∀ {W : Truth} {r : Life}, r.Ok W ⟨b, n, H⟩ → 2 * r.G.src.length ≤ r.G.N.S ∧ r.G.N.g ≥ 16 := fun {W r} hr => by
    have g16 : 16 ≤ r.G.N.g := hr.nums.2.g16
    have := hr.right.few
    exact ⟨by nlinarith, g16⟩
  have fr : ∀ {W : Truth} {r : Life}, r.Ok W ⟨b, n, H⟩ → Right leg W r.G → ∀ k, 1 ≤ (logAt W r k).length → _ := fun {W r} hr g k h1 =>
    ha hr.truth g hr.right.list (hr.right.dates k).1.1 (by rw [logAt, List.length_reverse] at h1; exact h1)
  refine ⟨fun W r hr o g p => Nat.zero_le _, fun W r hr o g p k => ?_, fun W r hr o g p k hk f => ?_⟩
  · have hW : W.n = n := hr.size
    have R := hr.right
    obtain ⟨s1, -⟩ := src hr
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have e : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
      generalize r.cs[k] = c at e
      obtain ⟨D, c⟩ := c
      rw [Finset.sum_range_succ, Life.events_succ e]
      cases c with
      | event v =>
        have p1 : 1 ≤ (logAt W r (k + 1)).length := by rw [log_event R e]; simp
        have c1 := (fr hr g (k + 1) p1).1
        rw [hW] at c1
        have le : bprice leg (few leg) W r k ≤ 4 * L n ^ a * r.G.N.S := by
          rw [bprice_event R e]
          change (if _ ≤ r.G.N.S then _ else _ : Steps (Option RectIndex)).cost ≤ _
          by_cases q : (logAt W r (k + 1)).length ≤ r.G.N.S
          · rw [if_pos q]
            simp only [cost_bind, cost_pure, Nat.add_zero]
            refine le_trans (show _ ≤ _ from c1) ?_
            rw [Nat.mul_assoc, Nat.mul_left_comm]
            refine Nat.mul_le_mul_left _ ?_
            rw [logAt, List.length_reverse] at q p1
            have p : r.G.Z.length ≤ r.G.N.S := p
            omega
          · rw [if_neg q]; exact Nat.zero_le _
        simp only [Cmd.event?, Option.isSome_some, if_true]
        have : 4 * L n ^ a * ((r.events k + 1) * r.G.N.S) = 4 * L n ^ a * (r.events k * r.G.N.S) + 4 * L n ^ a * r.G.N.S := by ring
        omega
      | finish =>
        have : bprice leg (few leg) W r k = 0 := by unfold bprice; rw [e]
        simp only [this, Cmd.event?, Option.isSome_none, Bool.false_eq_true, if_false, Nat.add_zero]; exact ih
      | renew => exact (o _ (List.mem_of_getElem? e) rfl).elim
  · intro e e1
    have hW : W.n = n := hr.size
    obtain ⟨s1, s2⟩ := src hr
    obtain ⟨c1, -, -, c4⟩ := fr hr g k e1
    have ee : (r.G.I.own W r.G.I.D₀ (r.date k)).length = e := by simp only [e, logAt, List.length_reverse]
    rw [hW, ee] at c1 c4
    have G1 : 1 ≤ r.G.N.g := by omega
    have x1 : 5 * L n ^ a * e ≤ K * r.G.N.g * e := Nat.mul_le_mul_right _ (hK.trans (Nat.le_mul_of_pos_right _ G1))
    have x2 : 5 * L n ^ a * e ≤ K * K * r.G.N.g ^ 2 * e := by
      refine Nat.mul_le_mul_right _ (hK.trans ?_)
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (Nat.pow_pos G1))
    have x3 : 5 * L n ^ a * e = 5 * (L n ^ a * e) := Nat.mul_assoc _ _ _
    rw [few_state hr.right hr.truth o g k hk]
    by_cases q : e ≤ r.G.N.S
    · rw [if_pos ⟨e1, q⟩]
      exact Curve.Little.good_mono c4 (fun _ _ _ => rfl) (by omega) (by omega) (by omega)
    · rw [if_neg (fun x => q x.2)]
      have p : r.G.Z.length ≤ r.G.N.S := p
      have c1' := c1.trans (Nat.mul_le_mul_left _ (show 1 + r.G.Z.length + r.G.src.length + e ≤ 4 * e by omega))
      have x4 : L n ^ a * (4 * e) = 4 * (L n ^ a * e) := by ring
      refine Curve.Little.good_mono (late_good (A := (do let f ← (baseOf leg W r.G).freshT leg (logAt W r k); return f.2)) c4 (c := 4 * (L n ^ a * e)) ?_) (fun _ _ _ => rfl) (by omega) (by omega) (by omega)
      simp only [cost_bind, cost_pure, Nat.add_zero]
      exact x4 ▸ c1'

end RangeLIS.Short.Fixed
