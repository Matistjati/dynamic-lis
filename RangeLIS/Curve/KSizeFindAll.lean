import RangeLIS.Curve.USStepped
import RangeLIS.Curve.KSizeFindSt

/-!
# The size of the stored numbers, searches 11: after every command

**Paper:** `sec:formal`, "The size of the numbers".

**`found_all`**: after every command, for every generation, all covered numbers of its searches are small (`StIn`).  The induction is the one of `searched_all`; where a program runs, `ready_start`, `ready_move`, `ready_set` say that its reads are right.
`U`: the units of one new family.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake deskAt meaning)
open DynLIS.CubeOuter (Price)
open RangeLIS.Curve.Quest

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {κ₀ K : ℕ} {P : Price} {k D : ℕ} {T H Y G : ℤ} {t b₀ U : ℕ}

/-- The present key of a generation, not after its last one. -/
noncomputable abbrev keyNow (Z : Spec A) (Z' : Spec A') (W : Ind.Truth) (r : Script (composeMake (withNames T₀ B) B N A A')) (κ₀ K : ℕ) (P : Price) (k D k' D' : ℕ) (g : Gen) : ℕ := min (keyAt r k' D') (2 * (labN Z Z' W r κ₀ K P k D g).L + 1)

/-- **After `k'` commands, at the date `D'`**: the searches of every generation are small. -/
def FoundIn (T H Y G : ℤ) (t b₀ : ℕ) (Z : Spec A) (Z' : Spec A') (W : Ind.Truth) (r : Script (composeMake (withNames T₀ B) B N A A')) (κ₀ K : ℕ) (P : Price) (k D k' D' : ℕ) : Prop :=
  ∀ s ≤ r.I.loc W D', ∀ g ∈ (meaning W r).G.V s, Has r W k' g → ∀ n, (r.play W.seed k').searches g.name = some n → StIn T H Y G t b₀ (keyNow Z Z' W r κ₀ K P k D k' D' g) n

/-- What the induction needs of the state. -/
structure FitsFind (T H Y G : ℤ) (t b₀ U : ℕ) (Z : Spec A) (Z' : Spec A') (W : Ind.Truth) (r : Script (composeMake (withNames T₀ B) B N A A')) (κ₀ K : ℕ) (P : Price) (k D : ℕ) : Prop where
  space : ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning W r).G.V s, Space T H Y G t b₀ U (labN Z Z' W r κ₀ K P k D g) g
  units : ∀ (m d : ℕ) (L : List Shift), r.cs[m]? = some (d, Cmd.expose L) → unitsOf L ≤ U
  one : 0 ≤ Y
  tags : 0 ≤ G
  bits : bits W.n ≤ b₀
  date : D ≤ t

theorem units_cut (L : List Shift) (g : Gen) : unitsOf (Comp.cutting L g) ≤ unitsOf L := (List.Sublist.map _ List.filter_sublist).sum_le_sum fun _ _ => Nat.zero_le _

section
variable (h : Body (sense (withNames T₀ B) B) N K Z Z' W r) (hr : r.Right ((sense (withNames T₀ B) B).of N Z Z') W N.S κ₀) (hW : W.Ok B) (hc : Calls W r) (hP : ∀ n κ, clipBirthGood.1.unit n κ + flatPickPrf.1.unit n κ ≤ P.unit n κ) (h₀ : r.Upto k D) (F : FitsFind T H Y G t b₀ U Z Z' W r κ₀ K P k D)
include h hr hW hc h₀ F

/-- **A call of `start`.** -/
theorem started {m d : ℕ} {c : Cmd (composeMake (withNames T₀ B) B N A A').Cap} (hk : m + 1 ≤ k) (hd : d ≤ D) (hm : r.cs[m]? = some (d, c)) {π : ℕ} (hπ : (r.starts (m + 1)).getLast? = some π) {g : Gen} (hg : g ∈ (meaning W r).G.V (r.I.loc W d)) (hb : r.I.date W g.birth = d) :
    StIn T H Y G t b₀ (keyOf π d) (startT (deskAt W r m) B r.φ.real π g d).val := by
  have R := ready_start (P := P) h hr hW hc hk hd h₀ hm hπ hg hb
  have h' := upto_at hr hm
  obtain ⟨i, hi, c', e, -⟩ := mem_starts.1 (List.mem_of_getLast? hπ)
  have p := past_at h' hi e
  obtain ⟨ok, rfl, desk, lends, per, room⟩ := R
  have b : (deskAt W r m).kit.b = bits W.n := (h.frame.slopes (m + 1) _ h').1
  exact start_in clipBirthGood.2 ok desk lends room (F.space _ (Ind.Place.loc_mono h'.le.2.1 hd) g hg) (by rw [b]; exact F.bits) (by have := F.date; omega)

include hP

/-- **After an event.** -/
theorem found_event {m v : ℕ} {e : Ev} (hm : r.cs[m]? = some (v + 1, .event e)) (hk : m + 1 ≤ k) (hD : v + 1 ≤ D) (Q : FoundIn T H Y G t b₀ Z Z' W r κ₀ K P k D m v) : FoundIn T H Y G t b₀ Z Z' W r κ₀ K P k D (m + 1) (v + 1) := by
  intro s hs g hg has n en
  have hG := h.frame.good
  have h₁ := pre_event hr hm
  have h₂ := upto_at hr hm
  have h0 := h₁.le.2.1
  have es := starts_event hm
  have ne : r.starts m ≠ [] := fun c => by
    unfold Has at has; rw [es, c] at has; split_ifs at has
    · exact has rfl
    · obtain ⟨π, hπ, -⟩ := has; simp at hπ
  obtain ⟨π, hπ⟩ := last_some ne
  have hπ' : (r.starts (m + 1)).getLast? = some π := by rw [es]; exact hπ
  have lk := last_key h₁ hπ
  have half := keyAt_half r m v
  have key : keyAt r (m + 1) (v + 1) = 2 * (v + 1) := by rw [keyAt_last hπ']; unfold keyOf; exact if_neg (by omega)
  obtain ⟨b1, b2, b3⟩ := born_in hG h₂.le.2.1 hs hg
  have uL : g ∈ (meaning W r).G.V (r.I.loc W (v + 1)) → v + 1 ≤ (labN Z Z' W r κ₀ K P k D g).L := fun q => le_useOf hG h₂.le.2.1 hD q
  rcases b3.eq_or_lt with c | c
  · rw [c] at b1
    have e2 := hc.born m _ e hm π hπ g b1 c
    obtain rfl := Option.some.inj (en.symm.trans e2)
    have st := started h hr hW hc h₀ F hk hD hm hπ' b1 c
    have := uL b1
    unfold keyNow
    rw [key, min_eq_left (by omega)]
    rwa [show keyOf π (v + 1) = 2 * (v + 1) from if_neg (by omega)] at st
  · have hin : g.birth ≤ r.I.loc W v := by
      have := (life_ends (I := r.I) (W := W) hG h₂.le.2.1 hs hg).1.2
      rw [← this]; exact Ind.Place.loc_mono b2 (by omega)
    have hbb := hG.since hg le_rfl (hG.birth_le hg)
    have has' : Has r W m g := by unfold Has at has ⊢; rw [es] at has; exact has
    have old := Q _ hin g hbb has'
    obtain ⟨c1, c2⟩ := hc.moved m _ e hm s hs g hg c
    have later : keyNow Z Z' W r κ₀ K P k D m v g ≤ keyNow Z Z' W r κ₀ K P k D (m + 1) (v + 1) g := min_le_min_right _ (by omega)
    by_cases a : g.dom.Sees e.c.2 ∧ g ∈ (meaning W r).G.V (r.I.loc W (v + 1))
    · have e2 := en.symm.trans (c1 a.1 a.2)
      obtain ⟨n', q1, rfl⟩ := Option.map_eq_some_iff.1 e2.symm
      cases hre : r.φ.real with
      | true =>
        have R := ready_move (P := P) h hr hW hk hD h₀ hm hre ne a.2 (by omega) (searched_of h hr hW hc hP h₀ m (by omega) v (by omega) h₁) q1
        have := uL a.2
        have r1 := move_in R.ok R.desk R.use.2 R.row R.old R.lends R.turns R.keys R.finds R.quiet (F.space s (hs.trans (Ind.Place.loc_mono h₂.le.2.1 hD)) g hg) (old n' q1)
        unfold keyNow
        rw [key, min_eq_left (by omega)]
        exact r1
      | false =>
        obtain ⟨n₁, i1, i2, -⟩ := searched_of h hr hW hc hP h₀ m (by omega) v (by omega) h₁ _ hin g hbb has'
        obtain rfl : n' = n₁ := Option.some.inj (q1.symm.trans i1)
        have e3 : ((withNames T₀ B).name.move (deskAt W r m) g (v + 1) e n').val = n' := by
          show (moveT _ _ _ _ _).val = n'
          have := i2.real
          rw [hre] at this
          simp only [moveT, val_bind, this, Bool.false_eq_true, if_false, val_pure]; rfl
        exact e3.symm ▸ (old n' q1).wait F.tags later
    · exact (old n ((c2 a).symm.trans en)).wait F.tags later

/-- **After a new real family.** -/
theorem found_expose {m d : ℕ} {L : List Shift} (hm : r.cs[m]? = some (d, .expose L)) (hk : m + 1 ≤ k) (hD : d ≤ D) (Q : FoundIn T H Y G t b₀ Z Z' W r κ₀ K P k D m d) : FoundIn T H Y G t b₀ Z Z' W r κ₀ K P k D (m + 1) d := by
  intro s hs g hg has n en
  have hG := h.frame.good
  have h₂ := upto_at hr hm
  have sc := starts_change (c := .expose L) rfl hm
  have last : (r.starts (m + 1)).getLast? = some d := by rw [sc]; simp
  have hre := (hr.exposed m d L hm).1
  have k1 : keyAt r (m + 1) d = 2 * d + 1 := by rw [keyAt_last last]; exact if_pos rfl
  by_cases c : r.starts m = []
  · obtain ⟨-, ⟨-, -, e⟩ | ⟨π, q, -⟩⟩ := hr.exposed m d L hm
    swap
    · rw [c] at q; cases q
    have l0 : r.I.loc W d = 0 := by rw [e]; exact Ind.Place.loc_birth
    obtain rfl : s = 0 := by omega
    have bd : r.I.date W g.birth = d := by rw [hG.born g hg, e]; exact Ind.Place.date_birth
    have hg' : g ∈ (meaning W r).G.V (r.I.loc W d) := by rw [l0]; exact hg
    obtain rfl := Option.some.inj (en.symm.trans (hc.first m d L hm c g hg'))
    have st := started h hr hW hc h₀ F hk hD hm last hg' bd
    have uL : d ≤ (labN Z Z' W r κ₀ K P k D g).L := le_useOf hG h₂.le.2.1 hD hg'
    unfold keyNow
    rw [k1, min_eq_left (by omega)]
    rw [hre, show keyOf d d = 2 * d + 1 from if_pos rfl] at st
    exact st
  · have h₁ := pre_change hr (c := .expose L) rfl hm
    have has' : Has r W m g := by unfold Has; rw [if_pos hre]; exact c
    have old := Q s hs g hg has'
    have half := keyAt_half r m d
    obtain ⟨c1, c2⟩ := hc.next m d L hm c s hs g hg
    have later : keyNow Z Z' W r κ₀ K P k D m d g ≤ keyNow Z Z' W r κ₀ K P k D (m + 1) d g := min_le_min_right _ (by omega)
    by_cases a : g ∈ (meaning W r).G.V (r.I.loc W d) ∧ Comp.cutting L g ≠ []
    · obtain ⟨n', q1, rfl⟩ := Option.map_eq_some_iff.1 (en.symm.trans (c1 a.1 a.2)).symm
      have R := ready_set (P := P) h hr hW hk hD h₀ hm c a.1 (searched_of h hr hW hc hP h₀ m (by omega) d hD h₁) q1
      have uL : d ≤ (labN Z Z' W r κ₀ K P k D g).L := le_useOf hG h₂.le.2.1 hD a.1
      have o := old n' q1
      have k0 : keyAt r m d = 2 * d := by
        obtain ⟨π, hπ⟩ := last_some c
        have := start_lt hr hm (List.mem_of_getLast? hπ)
        unfold keyAt; rw [hπ, if_neg (fun q => this.ne (Option.some.inj q)), add_zero]
      unfold keyNow at o ⊢
      rw [k0, min_eq_left (by omega)] at o
      rw [k1, min_eq_left (by omega)]
      exact set_in BelowHalf.Store.tableGood.2 R.ok R.desk R.use R.row R.old R.lends.1 R.lends.2 R.per R.finds R.box ((units_cut L g).trans (F.units m d L hm)) F.one R.change (F.space s (hs.trans (Ind.Place.loc_mono h₂.le.2.1 hD)) g hg) o
    · exact (old n ((c2 a).symm.trans en)).wait F.tags later

/-- **After every command** until the late state `(k, D)`. -/
theorem found_all : ∀ k' ≤ k, ∀ D' ≤ D, r.Upto k' D' → FoundIn T H Y G t b₀ Z Z' W r κ₀ K P k D k' D' := by
  intro k'
  induction k' with
  | zero =>
    intro _ D' _ _ s _ g _ has
    exfalso
    unfold Has Script.starts at has
    split_ifs at has
    · exact has (by simp)
    · obtain ⟨π, hπ, -⟩ := has; simp at hπ
  | succ m ih =>
    intro hk D' hD' h₂
    have hl : m < r.cs.length := h₂.le.1
    obtain ⟨⟨d, c⟩, hm⟩ : ∃ c, r.cs[m]? = some c := ⟨_, List.getElem?_eq_getElem hl⟩
    have hd : d ≤ D' := past_at h₂ (Nat.lt_succ_self m) hm
    have up := upto_at hr hm
    have hD := hd.trans hD'
    -- a later date without a command
    suffices Q : FoundIn T H Y G t b₀ Z Z' W r κ₀ K P k D (m + 1) d by
      intro s hs g hg has n en
      rw [loc_quiet hr up h₂ hd] at hs
      have q := keyAt_half r (m + 1) d
      have q' := keyAt_half r (m + 1) D'
      refine (Q s hs g hg has n en).wait F.tags (min_le_min_right _ ?_)
      rcases hd.eq_or_lt with c | c
      · rw [c]
      · omega
    cases c with
    | event e =>
      obtain ⟨v, rfl, -⟩ := event_file hr hm
      exact found_event h hr hW hc hP h₀ F hm hk hD (ih (by omega) v (by omega) (pre_event hr hm))
    | expose L => exact found_expose h hr hW hc hP h₀ F hm hk hD (ih (by omega) d hD (pre_change hr (c := .expose L) rfl hm))
    | open_ C V =>
      -- an opening leaves all searches as they are
      have h₁ := pre_change hr (c := .open_ C V) rfl hm
      have hre := (hr.opened m d C V hm).1
      have sc := starts_change (c := .open_ C V) rfl hm
      intro s hs g hg has n en
      obtain ⟨-, -, b3⟩ := born_in h.frame.good up.le.2.1 hs hg
      have has' : Has r W m g := by
        unfold Has at has ⊢
        rw [hre] at has ⊢
        simp only [Bool.false_eq_true, if_false] at has ⊢
        obtain ⟨π, p1, p2⟩ := has
        rw [sc, List.mem_append, List.mem_singleton] at p1
        rcases p1 with p1 | p1
        · exact ⟨π, p1, p2⟩
        · omega
      refine (ih (by omega) d hD h₁ s hs g hg has' n ((hc.opened m d C V hm g.name).symm.trans en)).wait F.tags (min_le_min_right _ ?_)
      have last : (r.starts (m + 1)).getLast? = some d := by rw [sc]; simp
      rw [keyAt_last last, show keyOf d d = 2 * d + 1 from if_pos rfl]; unfold keyAt; split_ifs <;> omega

end

end RangeLIS.Curve.Size
