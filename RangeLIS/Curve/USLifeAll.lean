import RangeLIS.Curve.USLife

/-!
# The invariant of the searches holds after every command: `searched_all`

**Paper:** `lem:joint`, `lem:layer-solvers`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake deskAt meaning)
open DynLIS.CubeOuter (Price)

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {κ₀ K : ℕ} {P : Price} {k D m d s k' D' S w v : ℕ} {g : Gen}

theorem phi_same {κ κ' : ℕ} (h : perOf (r.starts k) κ = perOf (r.starts k) κ') (C : Term) (φ : Fam) : SameOn C.dom φ ((labN Z Z' W r κ₀ K P k D g).Φ C κ) ((labN Z Z' W r κ₀ K P k D g).Φ C κ') := fun i y _ => by
  show wts r.φ _ C.dom.r₁ (perOf (r.starts k) κ) i y = wts r.φ _ C.dom.r₁ (perOf (r.starts k) κ') i y
  rw [h]

variable {Z₀ : Spec (composeMake (withNames T₀ B) B N A A')} (hr : r.Right Z₀ W S κ₀) (hG : (meaning W r).G.Good w) (ok : ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning W r).G.V s, (labN Z Z' W r κ₀ K P k D g).Ok g P) (hc : Calls W r) (st : Stepped Z Z' W r κ₀ K P k D)
include hr hG ok

/-- **A later date without a command.** -/
theorem searched_later (hk : k' ≤ k) (h₁ : r.Upto k' d) (h₂ : r.Upto k' D') (h : d ≤ D') (hD : D' ≤ D) (Q : Searched Z Z' W r κ₀ K P k D k' d) : Searched Z Z' W r κ₀ K P k D k' D' := by
  intro s hs g hg has
  rw [loc_quiet hr h₁ h₂ h] at hs
  obtain ⟨n, e, is, pi⟩ := Q s hs g hg has
  have ok' := ok s (hs.trans (Ind.Place.loc_mono h₁.le.2.1 (h.trans hD))) g hg
  have h1 := keyAt_half r k' d
  have h2 := keyAt_half r k' D'
  refine ⟨n, e, move_on hG hr ok' h₁ (h.trans hD) hs hg has is ?_ (fun _ C _ v v1 v2 _ => seen_quiet (own_quiet hr h₁ h₂ v1 v2) C.dom) fun hr' C _ κ κ1 κ2 _ => phi_same ?_ C _, pi⟩
  · rcases h.eq_or_lt with c | c
    · rw [c]
    · omega
  · unfold Has at has
    rw [if_pos hr'] at has
    obtain ⟨π, hπ⟩ : ∃ π, (r.starts k').getLast? = some π := ⟨_, List.getLast?_eq_some_getLast has⟩
    have l := last_key h₁ hπ
    rw [per_key hr hk h₂ hπ (by omega) κ2, per_key hr hk h₁ hπ l le_rfl]

include hc st

/-- **After an event.** -/
theorem searched_event {e : Ev} (hm : r.cs[m]? = some (v + 1, .event e)) (hk : m + 1 ≤ k) (hD : v + 1 ≤ D) (Q : Searched Z Z' W r κ₀ K P k D m v) : Searched Z Z' W r κ₀ K P k D (m + 1) (v + 1) := by
  intro s hs g hg has
  have h₁ := pre_event hr hm
  have h₂ := upto_at hr hm
  have h0 := h₁.le.2.1
  have es := starts_event hm
  have hs' := hs.trans (Ind.Place.loc_mono h₂.le.2.1 hD)
  have ok' := ok s hs' g hg
  have ne : r.starts m ≠ [] := fun c => by
    unfold Has at has; rw [es, c] at has; split_ifs at has
    · exact has rfl
    · obtain ⟨π, hπ, -⟩ := has; simp at hπ
  obtain ⟨π, hπ⟩ : ∃ π, (r.starts m).getLast? = some π := ⟨_, List.getLast?_eq_some_getLast ne⟩
  have hπ' : (r.starts (m + 1)).getLast? = some π := by rw [es]; exact hπ
  have lk := last_key h₁ hπ
  have half := keyAt_half r m v
  have key : keyAt r (m + 1) (v + 1) = 2 * (v + 1) := by rw [keyAt_last hπ']; unfold keyOf; exact if_neg (by omega)
  obtain ⟨b1, b2, b3⟩ := born_in hG h₂.le.2.1 hs hg
  rcases b3.eq_or_lt with c | c
  · -- a birth
    rw [c] at b1
    obtain ⟨t1, t2⟩ := st.start m (v + 1) _ hm hk hD π hπ' g b1 c
    have uL : v + 1 ≤ (labN Z Z' W r κ₀ K P k D g).L := le_useOf hG h₂.le.2.1 hD b1
    have kb : keyBorn r W g = 2 * (v + 1) := by unfold keyBorn; rw [if_neg (by omega), c, Nat.add_zero]
    have ko : keyOf π (v + 1) = 2 * (v + 1) := if_neg (by omega)
    refine ⟨_, hc.born m _ e hm π hπ g b1 c, ?_, ?_⟩
    · rw [key, kb, min_eq_left (show 2 * (v + 1) ≤ 2 * (labN Z Z' W r κ₀ K P k D g).L + 1 by omega)]
      rw [ko] at t1; exact t1
    · split_ifs
      · exact t2 ▸ List.mem_of_getLast? hπ'
      · refine t2.trans ?_
        rw [kb]
        exact (per_key hr hk h₂ hπ' (by omega) key.ge).symm
  · -- an older generation
    have hin : g.birth ≤ r.I.loc W v := by
      have := (life_ends (I := r.I) (W := W) hG h₂.le.2.1 hs hg).1.2
      rw [← this]; exact Ind.Place.loc_mono b2 (by omega)
    have hbb := hG.since hg le_rfl (hG.birth_le hg)
    have has' : Has r W m g := by unfold Has at has ⊢; rw [es] at has; exact has
    obtain ⟨n, e1, is, pi⟩ := Q _ hin g hbb has'
    obtain ⟨c1, c2⟩ := hc.moved m _ e hm s hs g hg c
    have uL : g ∈ (meaning W r).G.V (r.I.loc W (v + 1)) → v + 1 ≤ (labN Z Z' W r κ₀ K P k D g).L := fun q => le_useOf hG h₂.le.2.1 hD q
    have quiet : ¬ (g.dom.Sees e.c.2 ∧ g ∈ (meaning W r).G.V (r.I.loc W (v + 1))) ∨ r.φ.real = false →
        (labN Z Z' W r κ₀ K P k D g).StIs g r.φ.real (keyBorn r W g) (min (keyAt r (m + 1) (v + 1)) (2 * (labN Z Z' W r κ₀ K P k D g).L + 1)) n := fun q => by
      refine move_on hG hr ok' h₁ (by omega) hin hbb has' is (by omega) (fun hr' C hC u u1 u2 u3 => ?_) fun _ C _ κ κ1 κ2 _ => phi_same ?_ C _
      · obtain rfl : u = v := by omega
        have al := alive hG (h₂.le.2.1.trans hD) hs' hg b3 (show u + 1 ≤ useOf W r.I (meaning W r).G g D from u3) hD
        have ns : ¬ g.dom.Sees e.c.2 := fun z => by rcases q with q | q; exacts [q ⟨z, al⟩, by rw [hr'] at q; simp at q]
        have ib := (in_group hG hg hC).2.1
        obtain ⟨u', eu, -, -, h⟩ := event_file hr hm
        obtain rfl : u' = u := by omega
        rw [seen_event h, if_neg fun z => ns ⟨by have := z.1; omega, by have := z.2; omega⟩]
      · rw [per_key hr hk h₂ hπ' (by omega) κ2, per_key hr (by omega) h₁ hπ lk le_rfl]
    by_cases a : g.dom.Sees e.c.2 ∧ g ∈ (meaning W r).G.V (r.I.loc W (v + 1))
    · have e2 := (c1 a.1 a.2).trans (congrArg (Option.map _) e1)
      cases hre : r.φ.real with
      | true =>
        obtain ⟨t1, t2⟩ := st.move m v e hm hk hD hre ne Q g a.2 a.1 (by omega) n e1
        have := uL a.2
        rw [hre] at pi
        refine ⟨_, e2, ?_, ?_⟩
        · rw [key, min_eq_left (show 2 * (v + 1) ≤ 2 * (labN Z Z' W r κ₀ K P k D g).L + 1 by omega)]; exact t1
        · rw [if_pos rfl] at pi ⊢; rw [es]; exact t2 ▸ pi
      | false =>
        have q := quiet (.inr hre)
        rw [hre] at pi q
        have e3 : ((withNames T₀ B).name.move (deskAt W r m) g (v + 1) e n).val = n := by
          show (moveT _ _ _ _ _).val = n
          simp only [moveT, val_bind, q.real, Bool.false_eq_true, if_false, val_pure]
        exact ⟨n, e2.trans (congrArg some e3), q, by simpa using pi⟩
    · exact ⟨n, (c2 a).trans e1, quiet (.inl a), by rw [es]; exact pi⟩

end RangeLIS.Curve.Quest
