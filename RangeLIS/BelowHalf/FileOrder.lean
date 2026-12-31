module

public import RangeLIS.BelowHalf.FilePhases
public import RangeLIS.TreeAlgStoreBuild

/-!
# Range LIS with both operations below `√n`, part 2: the place of a key, and one rewrite

* `Keeps A ks F`: the file `F` holds the indices `ks` of the array `A`, sorted by key, perhaps not all of them (between the two rewrites of an
  assignment one index is missing).
* **`rankS_spec`**: binary search over the ranks returns the number of elements with a smaller key, in at most `lg² n + 3 lg n + 2` steps.
* **`rewriteS_spec`**: one insertion or deletion: the new file, its phases (clears, then fills; legal; from the old slots to the new ones), their
  number, and the steps, with the potential `File.pot`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps Gap
open PivotAlg (lg)

/-- The potential of the file: how much fuller the parts of the tree are than after an even distribution, times twice the slots of a
leaf. It is a measure for the proof; no program computes it. -/
def File.pot (F : File) : ℕ := 2 * F.gap.s * Gap.pot F.gap.s F.gap.H F.gap.lay

/-- The file holds the indices `ks` of `A`, in this order; `ks` need not be all indices. -/
structure Keeps (A : List ℤ) (ks : List ℕ) (F : File) : Prop where
  keys : F.keys = A.toArray
  own : F.slots = (Gap.slots (slotS A.length) F.gap.lay).map decode
  gap : GInv A.length (slotS A.length) (slotH A.length) (ks.map Nat.cast) F.gap
  sorted : ks.Pairwise (KeyLt A)
  lt : ∀ p ∈ ks, p < A.length

theorem owners_decode (S : Arr) : owners (S.map decode) = (vals S).map Int.toNat := by
  induction S with
  | nil => rfl
  | cons c S ih =>
    rw [List.map_cons, owners_cons, ih]
    cases c <;> rfl

theorem toNat_cast (ks : List ℕ) : (ks.map (Nat.cast : ℕ → ℤ)).map Int.toNat = ks := by simp [Function.comp_def]

theorem KeyLt.irrefl (A : List ℤ) (p : ℕ) : ¬ KeyLt A p p := by unfold KeyLt; omega

theorem KeyLt.trans {A : List ℤ} {p q r : ℕ} (h : KeyLt A p q) (h' : KeyLt A q r) : KeyLt A p r := by unfold KeyLt at *; omega

theorem KeyLt.total (A : List ℤ) {p q : ℕ} (h : p ≠ q) : KeyLt A p q ∨ KeyLt A q p := by unfold KeyLt; omega

variable {A : List ℤ} {ks : List ℕ} {F : File}

theorem Keeps.nodup (h : Keeps A ks F) : ks.Nodup :=
  List.Pairwise.imp (fun {p q} (hpq : KeyLt A p q) (e : p = q) => KeyLt.irrefl A p (e.symm ▸ hpq)) h.sorted

theorem Keeps.owners (h : Keeps A ks F) : owners F.slots = ks := by
  rw [h.own, owners_decode, vals_slots, h.gap.elems_eq, toNat_cast]

theorem Keeps.proper (h : Keeps A ks F) : Proper A.length F.slots := by
  rw [Proper, h.owners]; exact ⟨h.nodup, h.lt⟩

/-! ### Search -/

theorem probeS_spec (h : Keeps A ks F) (v : ℤ) (p m : ℕ) (hm : m < ks.length) :
    ((probeS F v p m).val = true ↔ v < A.getD ks[m] 0 ∨ (v = A.getD ks[m] 0 ∧ ks[m] ≤ p)) ∧ (probeS F v p m).cost ≤ slotH A.length + 2 := by
  have hc : m < F.gap.lay.cnt := by rw [h.gap.cnt, List.length_map]; exact hm
  obtain ⟨⟨X, x, Y, a1, a2, a3⟩, a4⟩ := findLay_spec 0 m h.gap.good hc
  rw [Nat.zero_add] at a3
  have hx : x = (ks[m] : ℤ) := by
    have e1 : ks.map (Nat.cast : ℕ → ℤ) = (ks.map (Nat.cast : ℕ → ℤ)).take m ++ x :: vals Y := by
      conv_lhs => rw [← h.gap.elems_eq, ← vals_slots (slotS A.length), a1, vals_append, a2, h.gap.elems_eq]
      rfl
    have e2 := congrArg (fun l => l[m]?) e1
    simp only [List.getElem?_map, List.getElem?_eq_getElem hm, Option.map_some] at e2
    rw [List.getElem?_append_right (by simp), List.length_take, List.length_map, min_eq_left hm.le, Nat.sub_self] at e2
    simpa using e2.symm
  have ho : F.own.toList = X.map decode ++ decode (some x) :: Y.map decode := by
    have := h.own
    rw [a1] at this
    simpa [File.slots] using this
  have hg : F.own.getD X.length none = some ks[m] := by
    have := getD_mid ho
    rw [List.length_map] at this
    rw [this, hx]; rfl
  have hk : F.keys.getD ks[m] 0 = A.getD ks[m] 0 := by rw [h.keys]; simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  simp only [probeS, h.gap.s_eq, h.gap.w_eq, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a3, hg, Option.getD_some, hk, decide_eq_true_eq]
  exact ⟨trivial, by omega⟩

/-- **The number of smaller keys.** `p` need not be in the file; its key is that of `A`. -/
theorem rankS_spec (h : Keeps A ks F) (p : ℕ) :
    (rankS F (A.getD p 0) p).val ≤ ks.length ∧
      (∀ (m : ℕ) (hm : m < ks.length), m < (rankS F (A.getD p 0) p).val ↔ KeyLt A ks[m] p) ∧
      (rankS F (A.getD p 0) p).cost ≤ lg A.length ^ 2 + 3 * lg A.length + 2 := by
  have hcnt : F.gap.lay.cnt = ks.length := by rw [h.gap.cnt, List.length_map]
  have hle : ks.length ≤ A.length := by simpa using h.gap.len
  have hP : ∀ (m : ℕ) (hm : m < ks.length), (probeS F (A.getD p 0) p m).val = true ↔ ¬ KeyLt A ks[m] p := fun m hm => by
    rw [(probeS_spec h _ p m hm).1]; unfold KeyLt; omega
  obtain ⟨a1, a2⟩ := TreeAlg.searchS_spec (probeS F (A.getD p 0) p) 0 ks.length (slotH A.length + 2) A.length
    (fun i _ hi => (probeS_spec h _ p i hi).2) (by omega)
  obtain ⟨-, b2, b3, b4⟩ := bsearch_spec (fun i => (probeS F (A.getD p 0) p i).val) (Nat.zero_le ks.length) fun x y _ hxy hy hx => by
    rcases Nat.lt_or_ge x y with hlt | hge
    · refine (hP y hy).2 fun hk => (hP x (by omega)).1 hx ?_
      exact (List.pairwise_iff_getElem.1 h.sorted x y (by omega) hy hlt).trans hk
    · obtain rfl : x = y := by omega
      exact hx
  have hv : (rankS F (A.getD p 0) p).val = (bsearch (fun i => (probeS F (A.getD p 0) p i).val) 0 ks.length).1 := by
    simp only [rankS, val_bind, hcnt, a1]
  rw [hv]
  set r := (bsearch (fun i => (probeS F (A.getD p 0) p i).val) 0 ks.length).1 with hr
  refine ⟨b2, fun m hm => ⟨fun hlt => ?_, fun hk => ?_⟩, ?_⟩
  · by_contra hk
    have h1 := (hP m hm).2 hk
    have h2 := b4 m (Nat.zero_le _) hlt
    simp only [h1] at h2; exact absurd h2 (by decide)
  · by_contra hge
    have hrm : r ≤ m := not_lt.1 hge
    have h1 := (hP r (by omega)).1 (b3 (by omega))
    rcases Nat.lt_or_ge r m with hlt | hge'
    · exact h1 ((List.pairwise_iff_getElem.1 h.sorted r m (by omega) hm hlt).trans hk)
    · have e : r = m := by omega
      simp only [e] at h1; exact h1 hk
  · have h1 := slotH_le A.length
    have h2 : Nat.log 2 A.length + 1 ≤ lg A.length := Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    simp only [rankS, cost_bind, cost_tick, hcnt]
    calc _ ≤ 1 + ((Nat.log 2 A.length + 1) * (slotH A.length + 2 + 1) + 1) := Nat.add_le_add_left a2 1
      _ ≤ 1 + (lg A.length * (lg A.length + 3) + 1) :=
        Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul h2 (by omega)) 1) 1
      _ = _ := by ring

/-! ### One rewrite -/

/-- **One insertion or deletion.** `ks'` are the indices afterwards; `w` is the number of rewritten slots. -/
theorem rewriteS_spec (h : Keeps A ks F) (o : SqrtIndel.Op) {ks' : List ℕ} (e : applyOp A.length (ks.map Nat.cast) o = ks'.map Nat.cast)
    (hs : ks'.Pairwise (KeyLt A)) (hl : ∀ p ∈ ks', p < A.length) :
    let R := rewriteS F o
    Keeps A ks' R.val.1 ∧ Legal A.length F.slots R.val.2 ∧ after F.slots R.val.2 = R.val.1.slots ∧
      (∃ c f, R.val.2 = c ++ f ∧ (∀ z ∈ c, z.fill = false) ∧ (∀ z ∈ f, z.fill = true) ∧ c.length ≤ ks.length ∧ f.length ≤ ks'.length) ∧
      ∃ w, R.val.2.length ≤ 2 * w ∧ w + R.val.1.pot ≤ F.pot + (2 * slotH A.length + 1) * slotS A.length ∧
        R.cost ≤ 20 * w + slotH A.length + 5 := by
  intro R
  obtain ⟨a1, -, a3, a4⟩ := gapStep_spec (fits A.length) h.gap o
  obtain ⟨X, old, new, Y, b1, b2, b3, b4⟩ := gapStep_turns (fits A.length) h.gap o
  rw [Nat.zero_add] at b4
  rw [e] at a1
  have ho : F.own.toList = X.map decode ++ old.map decode ++ Y.map decode := by
    have := h.own
    rw [b1] at this
    simpa [File.slots] using this
  have hlen : (old.map decode).length = new.length := by rw [List.length_map, b3]
  have hx : X.length = (X.map decode).length := (List.length_map ..).symm
  rw [hx] at b4
  obtain ⟨c1, c2⟩ := fillsS_spec F.own _ [] new _ _ hlen ho
  obtain ⟨d1, d2⟩ := clearsS_spec F.own _ (come (X.map decode).length (old.map decode) (new.map decode)) new _ _ hlen ho
  obtain ⟨e1, e2⟩ := ownS_spec _ new F.own _ _ hlen ho
  rw [List.append_nil] at c1
  have v : R.val = (⟨(gapStep F.gap o).val.1, (ownS F.own (wr (X.map decode).length new)).val, F.keys⟩,
      gone (X.map decode).length (old.map decode) (new.map decode) ++ come (X.map decode).length (old.map decode) (new.map decode)) := by
    simp only [R, rewriteS, val_bind, val_pure, b4, c1, d1]
  have k : R.cost = 1 + ((gapStep F.gap o).cost + (new.length + 1 + (new.length + 1 + (2 * new.length + 1)))) := by
    simp only [R, rewriteS, cost_bind, cost_tick, cost_pure, b4, c1, c2, d2, e2, Nat.add_zero]
  have hw : (gapStep F.gap o).val.2.length = new.length := by rw [b4, length_wr]
  have hK : Keeps A ks' R.val.1 := by
    rw [v]
    refine ⟨h.keys, ?_, a1, hs, hl⟩
    change (ownS F.own (wr (X.map decode).length new)).val.toList = _
    rw [e1, b2]; simp
  have hnew : R.val.1.slots = X.map decode ++ new.map decode ++ Y.map decode := by rw [v]; exact e1
  have hold : F.slots = X.map decode ++ old.map decode ++ Y.map decode := ho
  have hlen' : (old.map decode).length = (new.map decode).length := by rw [hlen, List.length_map]
  obtain ⟨f1, f2⟩ := gone_legal A.length (Y.map decode) _ _ (X.map decode) hlen'
  obtain ⟨g1, g2⟩ := come_legal (Y.map decode) _ _ (X.map decode) hlen' (hnew ▸ hK.proper)
  have part : ∀ {f g : Slots} {l : List ℕ}, owners (f ++ g ++ Y.map decode) = l → (owners g).length ≤ l.length := fun e => by
    rw [← e, owners_append, owners_append, List.length_append, List.length_append]; omega
  have l1 := length_gone (old.map decode) (new.map decode) (X.map decode).length
  have l2 := length_come (old.map decode) (new.map decode) (X.map decode).length
  rw [show (new.map decode).length = new.length from List.length_map ..] at l1 l2
  refine ⟨hK, ?_, ?_, ⟨_, _, by rw [v], gone_fill _ _ _, come_fill _ _ _, l1.1.trans (part (hold ▸ h.owners)),
    l2.1.trans (part (hnew ▸ hK.owners))⟩, new.length, ?_, ?_, ?_⟩
  · rw [v, hold]
    exact f1.append (by rw [f2]; exact g1)
  · rw [hnew, v, hold, after_append, f2, g2]
  · rw [v, List.length_append]; omega
  · rw [hw] at a3
    have p1 : R.val.1.pot = 2 * slotS A.length * Gap.pot (slotS A.length) (slotH A.length) (gapStep F.gap o).val.1.lay := by
      rw [v, File.pot]; simp only [a1.s_eq, a1.H_eq]
    have p2 : F.pot = 2 * slotS A.length * Gap.pot (slotS A.length) (slotH A.length) F.gap.lay := by
      rw [File.pot, h.gap.s_eq, h.gap.H_eq]
    rw [p1, p2]; exact a3
  · rw [hw] at a4
    omega

end RangeLIS.BelowHalf
