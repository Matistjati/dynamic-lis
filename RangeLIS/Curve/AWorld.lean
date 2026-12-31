import RangeLIS.Curve.ADue
import RangeLIS.Curve.BWorld

/-!
# The logs and the true history (T4, D2)

**Paper:** `lem:regions`, `def:group`.

The logs are a machine on the points `Q s` and the dated events `v s` of one group.  Here both come from the file: `qW s`: the points at the date at which the clock is `s`; `vW s`: the event number `s + 1` with its date.
`live_of`: they are a life in the sense of `Live`.  `recs_of`: the records.  `event_mask`: "one event: one more or one less on a mask", inside the labels of the group.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Logs

open WaveLIS (Point Sorted score Changed changed_dom score_erase_unit score_erase_le)
open RangeLIS.BelowHalf (strip)
open RangeLIS.BelowHalf.Meet (Boxed)
open RangeLIS.BelowHalf.Ord
open RangeLIS.BelowHalf.Piece (Turns)
open RangeLIS.PaperText.Below (Ev bits)
open Little (listOf one_own listOf_sorted dated_succ dated_self mem_listOf)

variable {W : Truth} {I : Place} {B now : ℕ}

noncomputable def qW (W : Truth) (I : Place) (s : ℕ) : List Point := listOf W I (I.date W s)

def noEv : ℕ × Ev := (0, ⟨(0, 0), true⟩)

def vW (W : Truth) (I : Place) (now s : ℕ) : ℕ × Ev := (I.dated W I.D₀ now).getD s noEv

/-! ### The list of dated events -/

theorem dated_own {u t : ℕ} (h : u ≤ t) : (I.dated W u t).map Prod.snd = I.own W u t := by
  induction t, h using Nat.le_induction with
  | base => rw [dated_self, Place.own_self]; rfl
  | succ t h ih => rw [dated_succ h, List.map_append, ih, Place.own_split h (Nat.le_succ t), List.map_map]; congr 1; exact List.map_id _

theorem dated_len {u t : ℕ} (h : u ≤ t) : (I.dated W u t).length = (I.own W u t).length := by rw [← dated_own h, List.length_map]

theorem dated_cut {u v t : ℕ} (h : u ≤ v) (h' : v ≤ t) : I.dated W u t = I.dated W u v ++ I.dated W v t := by
  induction t, h' using Nat.le_induction with
  | base => rw [dated_self, List.append_nil]
  | succ t h' ih => rw [dated_succ (h.trans h'), ih, dated_succ h', List.append_assoc]

/-- No event, no change. -/
theorem list_same (hW : W.Ok B) {u t : ℕ} (h : u ≤ t) (e : I.own W u t = []) : listOf W I t = listOf W I u := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    rw [Place.own_split h (Nat.le_succ t), List.append_eq_nil_iff] at e
    rcases one_own hW I t with ⟨_, a⟩ | ⟨x, a, _⟩
    · rw [a, ih e.1]
    · rw [e.2] at a; exact absurd a (by simp)

/-- **The points at any date** are those of the clock reading. -/
theorem list_loc (hW : W.Ok B) {D : ℕ} (h : I.D₀ ≤ D) : listOf W I D = qW W I (I.loc W D) := by
  obtain ⟨a, b, c⟩ := Place.date_spec (I := I) (W := W) h le_rfl
  refine list_same hW b (List.length_eq_zero_iff.1 ?_)
  have := Place.loc_add a b (W := W); omega

/-- **The event number `s + 1`**: its date, and what it does. -/
theorem step_at (hW : W.Ok B) (h : I.D₀ ≤ now) {s : ℕ} (hs : s < I.loc W now) : (I.dated W I.D₀ now)[s]? = some (vW W I now s) ∧ (vW W I now s).1 = I.date W (s + 1) ∧ I.date W s < I.date W (s + 1) ∧
    (vW W I now s).2.InBox I.a I.b I.d I.e ∧ Turns (vW W I now s).2.ins (vW W I now s).2.c (qW W I s) (qW W I (s + 1)) := by
  obtain ⟨a, b, c⟩ := Place.date_spec (I := I) (W := W) h (show s + 1 ≤ I.loc W now from hs)
  obtain ⟨a', b', c'⟩ := Place.date_spec (I := I) (W := W) h hs.le
  have ne : I.D₀ ≠ I.date W (s + 1) := fun e => by rw [← e, Place.loc_birth] at c; omega
  obtain ⟨D, hD⟩ : ∃ D, I.date W (s + 1) = D + 1 := ⟨I.date W (s + 1) - 1, by omega⟩
  have hD0 : I.D₀ ≤ D := by omega
  have lt : I.loc W D < s + 1 := by
    by_contra q
    have := Place.date_le hD0 (not_lt.1 q); omega
  have one := Place.own_one (W := W) (I := I) D
  have add : I.loc W (D + 1) = I.loc W D + (I.own W D (D + 1)).length := Place.loc_add hD0 (Nat.le_succ D)
  rw [hD] at c
  have l : I.loc W D = s := by omega
  have lts : I.date W s ≤ D := Place.date_le hD0 l.ge
  rcases one_own hW I D with ⟨x, _⟩ | ⟨e, x, y, z⟩
  · rw [x, List.length_nil] at add; omega
  have get : (I.dated W I.D₀ now)[s]? = some (D + 1, e) := by
    rw [dated_cut (show I.D₀ ≤ D + 1 by omega) (by omega : D + 1 ≤ now), dated_succ hD0, x]
    have len : (I.dated W I.D₀ D).length = s := by rw [dated_len hD0]; exact l
    rw [List.append_assoc, List.getElem?_append_right (by omega), len, Nat.sub_self]; rfl
  have ev : vW W I now s = (D + 1, e) := by unfold vW; rw [List.getD_eq_getElem?_getD, get]; rfl
  rw [ev]
  refine ⟨get, hD.symm, by omega, y, ?_⟩
  have e1 : qW W I s = listOf W I D := by rw [list_loc hW hD0, l]
  have e2 : qW W I (s + 1) = listOf W I (D + 1) := by unfold qW; rw [hD]
  rw [e1, e2]; exact z

/-! ### The life -/

/-- **The group is a life of the logs.** -/
theorem live_of (hW : W.Ok B) (hI : I.Ok W) (h : I.D₀ ≤ now) (N : Num) : Live (12 * W.n) (I.loc W now) ⟨N, W.seed, bits W.n, I⟩ (qW W I) (vW W I now) where
  slab := by
    have a := hI.slab; have b := hW.pos
    refine ⟨a.2.1, ?_⟩
    show I.b - I.a ≤ ((12 * W.n : ℕ) : ℤ)
    omega
  labels := by
    have a := hI.labels
    have b := lt_two_pow W.n
    refine ⟨⟨a.1, a.2.1⟩, ?_, ?_⟩
    · show I.e - I.d ≤ ((12 * W.n : ℕ) : ℤ); omega
    · show I.e < 2 ^ bits W.n
      have : ((W.n : ℕ) : ℤ) < 2 ^ bits W.n := by exact_mod_cast (by omega : W.n < 2 ^ bits W.n)
      omega
  pts s _ := by
    refine ⟨⟨listOf_sorted hW I _, ?_, fun c hc => (mem_listOf.1 hc).2⟩, (Little.listOf_length hW hI _).trans hW.pos.2⟩
    exact (List.nodup_map_iff_inj_on (Little.listOf_nodup W I _)).2 fun c hc d hd e => Little.file_each hW I _ c (mem_listOf.1 hc).1 d (mem_listOf.1 hd).1 (.inr e)
  turn s hs := by
    obtain ⟨-, -, -, a, b⟩ := step_at hW h hs
    exact ⟨b, ⟨a.1, a.2.1⟩, a.2.2.1, a.2.2.2⟩

theorem vW_mono (hW : W.Ok B) (h : I.D₀ ≤ now) {i j : ℕ} (hij : i ≤ j) (hj : j < I.loc W now) : (vW W I now i).1 ≤ (vW W I now j).1 := by
  rw [(step_at hW h (lt_of_le_of_lt hij hj)).2.1, (step_at hW h hj).2.1]
  exact Place.date_mono h (by omega) hj

/-- **The records** of the logs are those of the group. -/
theorem recs_of (h : I.D₀ ≤ now) {s : ℕ} (hs : s ≤ I.loc W now) : recOf (qW W I) (vW W I now) s = I.recs W now s := by
  unfold recOf Place.recs
  congr 1
  · ext y
    rw [List.mem_toFinset, List.mem_map, Finset.mem_image]
    unfold qW; rw [Place.date_birth]
    unfold listOf
    exact exists_congr fun c => and_congr_left fun _ => RangeLIS.PaperText.Below.mem_pl
  · congr 1
    refine List.ext_getElem ?_ fun i h1 h2 => ?_
    · rw [List.length_map, List.length_range, List.length_map, List.length_take]; exact (min_eq_left hs).symm
    · rw [List.length_map, List.length_range] at h1
      have h3 : i < (I.dated W I.D₀ now).length := by rw [dated_len h]; exact lt_of_lt_of_le h1 hs
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, vW, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3, Option.getD_some]
      simp only [← dated_own h, List.getElem_map]

/-- **The clock** at a date. -/
theorem reads_of (hW : W.Ok B) (h : I.D₀ ≤ now) {m t : ℕ} (hm : m ≤ I.loc W now) (h1 : I.D₀ ≤ t) (h2 : I.loc W t ≤ m) : Reads (vW W I now) m t (I.loc W t) := by
  refine ⟨h2, fun i hi => ?_, fun i hi him => ?_⟩
  · rw [(step_at hW h (by omega : i < I.loc W now)).2.1]; exact Place.date_le h1 hi
  · have hi' : i < I.loc W now := lt_of_lt_of_le him hm
    rw [(step_at hW h hi').2.1]
    by_contra q
    have a := (Place.date_spec (I := I) (W := W) h (show i + 1 ≤ I.loc W now from hi'))
    have := Place.loc_mono (W := W) a.1 (not_lt.1 q); omega

/-! ### The scores -/

/-- The scores inside the labels, zero elsewhere. -/
def clip (I : Place) (M : ℤ → ℤ → ℤ) (x j : ℤ) : ℤ := if I.d ≤ x ∧ j ≤ I.e then M x j else 0

theorem clip_list (hW : W.Ok B) {D : ℕ} (h : I.D₀ ≤ D) : clip I (I.score W D) = clip I (strip (qW W I (I.loc W D)) I.a I.b) := by
  funext x j
  unfold clip
  split_ifs with q
  · rw [← list_loc hW h]; exact (Little.strip_list hW D q.1 q.2).symm
  · rfl

/-- **One event.** -/
theorem event_mask {Z Z' : List Point} (hZ : Sorted Z) (hZ' : Sorted Z') {z : Point} {up : Bool} (t : Turns up z Z Z') : ∃ A : ℤ → ℤ → Prop, Boxed A ∧ (∀ x j, A x j → x < z.2 ∧ z.2 ≤ j) ∧
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ x j, (A x j → clip I (strip Z' I.a I.b) x j = clip I (strip Z I.a I.b) x j + e) ∧ (¬ A x j → clip I (strip Z' I.a I.b) x j = clip I (strip Z I.a I.b) x j) := by
  have key : ∀ Y : List Point, Sorted Y → ∃ A : ℤ → ℤ → Prop, Boxed A ∧ (∀ x j, A x j → x < z.2 ∧ z.2 ≤ j) ∧
      ∀ x j, (A x j → clip I (strip Y I.a I.b) x j = clip I (strip (Y.erase z) I.a I.b) x j + 1) ∧ (¬ A x j → clip I (strip Y I.a I.b) x j = clip I (strip (Y.erase z) I.a I.b) x j) := by
    intro Y hY
    refine ⟨gridMask Y z (fun x => I.d ≤ x) (fun j => j ≤ I.e) (fun x => (I.a, x)) fun j => (I.b, j), ?_, ?_, ?_⟩
    · intro s t j k x p h1 h2 h3 h4 h5 h6
      exact gridMat_box hY z (fun _ _ _ a _ b _ => a.trans b) (fun _ _ _ _ a _ b => b.trans a) (column_nw _ _) (column_nw _ _) h1 h2 h3 h4 h5 h6
    · intro x j h
      obtain ⟨h1, h2⟩ := changed_dom hY h.2
      exact ⟨h1.2, h2.2⟩
    · intro x j
      have u := score_erase_unit hY z (I.a, x) (I.b, j)
      have u' := score_erase_le hY z (I.a, x) (I.b, j)
      unfold clip strip gridMask Changed; beta_reduce
      constructor
      · rintro ⟨q, c⟩; rw [if_pos q, if_pos q]; omega
      · intro n
        split_ifs with q
        · have c := fun c => n ⟨q, c⟩
          omega
        · rfl
  unfold Turns at t
  cases up with
  | true =>
    rw [if_pos rfl] at t
    obtain ⟨A, a, b, c⟩ := key Z' hZ'
    rw [t.2]; exact ⟨A, a, b, 1, Or.inl rfl, c⟩
  | false =>
    rw [if_neg Bool.false_ne_true] at t
    obtain ⟨A, a, b, c⟩ := key Z hZ
    rw [t.2]; exact ⟨A, a, b, -1, Or.inr rfl, fun x j => ⟨fun h => by have := (c x j).1 h; omega, fun h => ((c x j).2 h).symm⟩⟩

end RangeLIS.Curve.Ind.Logs
