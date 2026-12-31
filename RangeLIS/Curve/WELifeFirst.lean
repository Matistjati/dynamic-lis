import RangeLIS.Curve.USLife

/-!
# The searches at a family of real names

**Paper:** `thm:levels`.

* `searched_first`: the first family comes at the birth of the group; every generation gets a search.
* `next_quiet`: a later family, for a generation that has closed or that no change cuts: the search stays, and it is right for the new weights too.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake deskAt meaning)
open DynLIS.CubeOuter (Price)

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {κ₀ K : ℕ} {P : Price} {k D m d s k' D' S w v : ℕ} {g : Gen}

/-- No change cuts the generation: none cuts its terms. -/
theorem uncut {b : Box} {L : List Shift} (h : g.dom.r₁ ≤ b.r₁ ∧ b.r₂ ≤ g.dom.r₂) (no : Comp.cutting L g = []) : cutting b.r₁ b.r₂ L = [] := by
  refine List.filter_eq_nil_iff.2 fun u hu c => ?_
  have c := of_decide_eq_true c
  refine List.filter_eq_nil_iff.1 no u hu ?_
  unfold Comp.cuts
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  unfold Cuts at c; omega

variable {Z₀ : Spec (composeMake (withNames T₀ B) B N A A')} (hr : r.Right Z₀ W S κ₀) (hG : (meaning W r).G.Good w)
include hr hG

/-- **After the first real family**, at the birth of the group. -/
theorem searched_first (hc : Calls W r) (st : Stepped Z Z' W r κ₀ K P k D) {L : List Shift} (hm : r.cs[m]? = some (d, .expose L)) (hs : r.starts m = []) (hk : m + 1 ≤ k) (hD : d ≤ D) : Searched Z Z' W r κ₀ K P k D (m + 1) d := by
  obtain ⟨re, ⟨-, -, e⟩ | ⟨π, h, -⟩⟩ := hr.exposed m d L hm
  swap
  · rw [hs] at h; cases h
  have new : r.starts (m + 1) = [d] := by rw [starts_change rfl hm, hs]; rfl
  have last : (r.starts (m + 1)).getLast? = some d := by rw [new]; rfl
  have l0 : r.I.loc W d = 0 := by rw [e]; exact Ind.Place.loc_birth
  intro s hs' g hg has
  obtain rfl : s = 0 := by omega
  have b0 : g.birth = 0 := hG.born g hg
  have bd : r.I.date W g.birth = d := by rw [b0, e]; exact Ind.Place.date_birth
  have hg' : g ∈ (meaning W r).G.V (r.I.loc W d) := by rw [l0]; exact hg
  obtain ⟨is, pi⟩ := st.start m d _ hm hk hD d last g hg' bd
  have use := born_use (Z := Z) (Z' := Z') (κ₀ := κ₀) (K := K) (P := P) (k := k) hG e.ge hD (Nat.zero_le _) hg
  rw [bd] at use
  have k1 : keyOf d d = 2 * d + 1 := if_pos rfl
  have k2 : keyBorn r W g = keyOf d d := by unfold keyBorn; rw [if_pos ⟨re, bd.trans e⟩, bd, k1]
  have k3 : min (keyAt r (m + 1) d) (2 * (labN Z Z' W r κ₀ K P k D g).L + 1) = keyOf d d := by
    rw [keyAt_last last, k1]; exact min_eq_left (by omega)
  have f := hc.first m d L hm hs g hg'
  rw [re] at is pi
  refine ⟨_, f, ?_, ?_⟩
  · dsimp only
    rw [k2, re]
    exact k3.symm ▸ is
  · rw [if_pos re, new]
    exact List.mem_singleton.2 pi

/-- **A family that does not touch the generation**: it has closed, or no change cuts it. -/
theorem next_quiet (ok : (labN Z Z' W r κ₀ K P k D g).Ok g P) (hc : Calls W r) {L : List Shift} (hm : r.cs[m]? = some (d, .expose L)) (hs : r.starts m ≠ []) (hk : m + 1 ≤ k) (hD : d ≤ D) (Q : Searched Z Z' W r κ₀ K P k D m d) (hs' : s ≤ r.I.loc W d) (hg : g ∈ (meaning W r).G.V s)
    (no : ¬ (g ∈ (meaning W r).G.V (r.I.loc W d) ∧ Comp.cutting L g ≠ [])) :
    ∃ n : St, (r.play W.seed (m + 1)).searches g.name = some n ∧ (labN Z Z' W r κ₀ K P k D g).StIs g r.φ.real (keyBorn r W g) (min (keyAt r (m + 1) d) (2 * (labN Z Z' W r κ₀ K P k D g).L + 1)) n ∧ n.π ∈ r.starts (m + 1) := by
  obtain ⟨re, ⟨h, -⟩ | ⟨π, last, dif⟩⟩ := hr.exposed m d L hm
  · exact (hs h).elim
  have up := pre_change hr rfl hm
  have up' := upto_at hr hm
  have h0 := up.le.2.1
  have has : Has r W m g := by unfold Has; rw [if_pos re]; exact hs
  obtain ⟨n, e, is, pi⟩ := Q s hs' g hg has
  rw [if_pos re] at pi
  have new := starts_change (r := r) rfl hm
  have last' : (r.starts (m + 1)).getLast? = some d := by rw [new]; exact List.getLast?_concat
  have q := keyAt_half r m d
  have k2 : keyAt r (m + 1) d = 2 * d + 1 := by rw [keyAt_last last']; exact if_pos rfl
  refine ⟨n, ((hc.next m d L hm hs s hs' g hg).2 no).trans e, ?_, by rw [new]; exact List.mem_append_left _ pi⟩
  refine move_on hG hr ok up hD hs' hg has is (by omega) (fun _ _ _ v v1 v2 => absurd v2 (by omega)) fun _ C hC κ κ1 κ2 κ3 => ?_
  -- only the key `2 d + 1` is new, and `g` is in use at the date `d`
  obtain rfl : κ = 2 * d + 1 := by omega
  obtain ⟨-, b2, b3⟩ := born_in hG h0 hs' hg
  have use : g ∈ (meaning W r).G.V (r.I.loc W d) := alive hG (h0.trans hD) (hs'.trans (Ind.Place.loc_mono h0 hD)) hg b3 (by change _ ≤ 2 * useOf W r.I (meaning W r).G g D + 1 at κ3; show d ≤ useOf W r.I (meaning W r).G g D; omega) hD
  have cut : Comp.cutting L g = [] := by by_contra c; exact no ⟨use, c⟩
  have p1 : perOf (r.starts k) (2 * d + 1) = d := per_key hr hk up' last' le_rfl k2.ge
  have p2 : perOf (r.starts k) (keyAt r m d) = π := per_key hr ((Nat.le_succ m).trans hk) up last (last_key up last) le_rfl
  obtain ⟨i1, i2, -, i4⟩ := in_group hG hg hC
  have fam : r.φ.Ok r.I W.n S π := by
    obtain ⟨i, -, c, c1, c2⟩ := mem_starts.1 (List.mem_of_getLast? last)
    exact hr.fam _ (List.mem_of_getElem? c1) c2
  have rows := (hG.cut s g hg).sub C hC
  show SameOn C.dom r.φ (wts r.φ _ C.dom.r₁ (perOf (r.starts k) (2 * d + 1))) (wts r.φ _ C.dom.r₁ (perOf (r.starts k) (keyAt r m d)))
  rw [p1, p2]
  have i4 : C.dom.c₂ ≤ r.I.e := i4
  have own := rows C.dom.r₂ C.dom.c₂ ⟨⟨⟨i1.1.1, le_rfl⟩, i1.1.2, le_rfl⟩, i1.2.2⟩
  exact wts_same fam dif (i1.2.2.trans i4) (uncut ⟨i2.1, own.1.1.2⟩ cut)

end RangeLIS.Curve.Quest
