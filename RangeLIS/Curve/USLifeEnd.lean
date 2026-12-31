import RangeLIS.Curve.USLifeAll
import RangeLIS.Curve.WELifeFirst

/-!
# The next family, an opening; `searched_all`

**Paper:** `lem:joint`, `lem:layer-solvers`.

The first family and a generation that a new family does not touch: `searched_first`, `next_quiet` (`WELifeFirst.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake deskAt meaning)
open DynLIS.CubeOuter (Price)

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {κ₀ K : ℕ} {P : Price} {k D m d s k' D' S w v : ℕ} {g : Gen}
variable {Z₀ : Spec (composeMake (withNames T₀ B) B N A A')} (hr : r.Right Z₀ W S κ₀) (hG : (meaning W r).G.Good w) (ok : ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning W r).G.V s, (labN Z Z' W r κ₀ K P k D g).Ok g P) (hc : Calls W r) (st : Stepped Z Z' W r κ₀ K P k D)
include hr hG ok hc st

/-- **After the next real family.** -/
theorem searched_next {L : List Shift} (hm : r.cs[m]? = some (d, .expose L)) (hs : r.starts m ≠ []) (hk : m + 1 ≤ k) (hD : d ≤ D) (Q : Searched Z Z' W r κ₀ K P k D m d) : Searched Z Z' W r κ₀ K P k D (m + 1) d := by
  intro s hs' g hg has
  have hre := (hr.exposed m d L hm).1
  have has' : Has r W m g := by unfold Has; rw [if_pos hre]; exact hs
  obtain ⟨n, e1, is, pi⟩ := Q s hs' g hg has'
  have sc := starts_change (c := .expose L) rfl hm
  have last : (r.starts (m + 1)).getLast? = some d := by rw [sc]; simp
  obtain ⟨c1, c2⟩ := hc.next m d L hm hs s hs' g hg
  by_cases a : g ∈ (meaning W r).G.V (r.I.loc W d) ∧ Comp.cutting L g ≠ []
  · have e2 := (c1 a.1 a.2).trans (congrArg (Option.map _) e1)
    obtain ⟨t1, t2⟩ := st.set m d L hm hk hD hs Q g a.1 n e1
    have uL : d ≤ (labN Z Z' W r κ₀ K P k D g).L := le_useOf hG (upto_at hr hm).le.2.1 hD a.1
    refine ⟨_, e2, ?_, ?_⟩
    · rw [keyAt_last last, show keyOf d d = 2 * d + 1 from if_pos rfl, min_eq_left (show 2 * d + 1 ≤ 2 * (labN Z Z' W r κ₀ K P k D g).L + 1 by omega), hre]; exact t1
    · rw [if_pos hre]; exact t2 ▸ List.mem_of_getLast? last
  · have ok' := ok s (hs'.trans (Ind.Place.loc_mono (upto_at hr hm).le.2.1 hD)) g hg
    obtain ⟨n', q1, q2, q3⟩ := next_quiet hr hG ok' hc hm hs hk hD Q hs' hg a
    exact ⟨n', q1, q2, by rw [if_pos hre]; exact q3⟩

/-- **After an opening.** -/
theorem searched_open {C : (composeMake (withNames T₀ B) B N A A').Cap} {V : Low.Versions Low.Ver} (hm : r.cs[m]? = some (d, .open_ C V)) (hD : d ≤ D) (Q : Searched Z Z' W r κ₀ K P k D m d) : Searched Z Z' W r κ₀ K P k D (m + 1) d := by
  intro s hs g hg has
  have hre := (hr.opened m d C V hm).1
  have h₂ := upto_at hr hm
  have h₁ := pre_change hr (c := .open_ C V) rfl hm
  have sc := starts_change (c := .open_ C V) rfl hm
  obtain ⟨b1, b2, b3⟩ := born_in hG h₂.le.2.1 hs hg
  have has' : Has r W m g := by
    unfold Has at has ⊢
    rw [hre] at has ⊢
    simp only [Bool.false_eq_true, if_false] at has ⊢
    obtain ⟨π, p1, p2⟩ := has
    rw [sc, List.mem_append, List.mem_singleton] at p1
    rcases p1 with p1 | p1
    · exact ⟨π, p1, p2⟩
    · omega
  obtain ⟨n, e1, is, pi⟩ := Q s hs g hg has'
  have ok' := ok s (hs.trans (Ind.Place.loc_mono h₂.le.2.1 hD)) g hg
  have no : ¬ r.φ.real = true := by rw [hre]; simp
  refine ⟨n, (hc.opened m d C V hm g.name).trans e1, move_on hG hr ok' h₁ hD hs hg has' is ?_ (fun q => absurd q no) fun q => absurd q no, ?_⟩
  · have last : (r.starts (m + 1)).getLast? = some d := by rw [sc]; simp
    rw [keyAt_last last, show keyOf d d = 2 * d + 1 from if_pos rfl]; unfold keyAt; split_ifs <;> omega
  · rw [if_neg no] at pi ⊢; exact pi

/-- **THE INVARIANT holds after every command** until the late state `(k, D)`. -/
theorem searched_all (h : r.Upto k D) : ∀ k' ≤ k, ∀ D' ≤ D, r.Upto k' D' → Searched Z Z' W r κ₀ K P k D k' D' := by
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
    refine searched_later hr hG ok hk up h₂ hd hD' ?_
    have hD := hd.trans hD'
    cases c with
    | event e =>
      obtain ⟨v, rfl, -⟩ := event_file hr hm
      exact searched_event hr hG ok hc st hm hk hD (ih (by omega) v (by omega) (pre_event hr hm))
    | expose L =>
      by_cases c : r.starts m = []
      · exact searched_first hr hG hc st hm c hk hD
      · exact searched_next hr hG ok hc st hm c hk hD (ih (by omega) d hD (pre_change hr (c := .expose L) rfl hm))
    | open_ C V => exact searched_open hr hG ok hc st hm hD (ih (by omega) d hD (pre_change hr (c := .open_ C V) rfl hm))

end RangeLIS.Curve.Quest
