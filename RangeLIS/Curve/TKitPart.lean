import RangeLIS.Curve.TKitTest
import RangeLIS.Curve.TMild
import RangeLIS.Curve.IStep

/-!
# S2 on T5 for a group of the induction: `test_kit` and **`testPart`**

**Paper:** `thm:two-dates`, `lem:dates`.  `testPart` belongs to `lem:dates`.

`testPart`: the part `TestPart` of the step, for every step whose test is `testProg` on its logs and its terms.  At most `≲ c` places of a list fail, for `c` events of the group between the two dates; the price is `≲ 1` for each place, and once `≲ 1 + c + Σ P_C` over the large terms in use at the two dates.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open Steps
open DynLIS.CubeOuter (Price lg)
open RangeLIS.PaperText.Below (bits)

/-! ### The constant -/

/-- The size at which the raw test runs: the labels, and the events with their terms. -/
def testSize (B nW K : ℕ) : ℕ := 4 * nW + 1 + nW ^ B * K * (K + 1)
def testF (K : ℕ) : ℕ := sideF K + K + 2
def testR (P₁ P₂ : Price) (B nW K : ℕ) : ℕ := sideK P₁ nW (testSize B nW K) K + serveK P₁ P₂ nW K
/-- the layers of a cell, and the length of a note -/
def testQ (B nW K : ℕ) : ℕ := K + Sample.draws B nW
def testV (P₁ P₂ : Price) (B nW K : ℕ) : ℕ := (⟨2000, 1⟩ : Price).unit (testSize B nW K) (testR P₁ P₂ B nW K) * (testQ B nW K + 1) ^ 2
def testK (P₁ P₂ : Price) (B nW K : ℕ) : ℕ := 40 * (testQ B nW K + 1) * (testF K + 1) * (K * (K + 1)) + testV P₁ P₂ B nW K * (K * (K + 1) + 1) + 2 * K

theorem testK_mild (P₁ P₂ : Price) (B : ℕ) : Mild (testK P₁ P₂ B) := by
  have s : Mild fun n K => lg (testSize B n K) := by unfold testSize; mild
  have q : Mild fun n _ => Sample.draws B n := by
    have : Mild fun n _ => bits n := ⟨1, fun n K hK => by rw [pow_one, pow_one]; exact (Nat.le_mul_of_pos_left _ (by norm_num)).trans (Nat.le_mul_of_pos_right _ hK)⟩
    unfold Sample.draws; mild
  unfold testK testV testR testQ testF sideF sideK serveK
  mild

variable {B : ℕ} {N : Num} {K : ℕ} {W : Truth} {I : Place} {M : Meaning} {Y : Depth} {T : TermKit} {L : LogKit} {D now : ℕ} {P₁ P₂ : Price}

theorem Place.loc_le (W : Truth) (I : Place) (t : ℕ) : I.loc W t ≤ W.es.length := by
  refine (List.length_filter_le _ _).trans ?_
  have : ((W.es.take t).drop I.D₀).length ≤ W.es.length := by rw [List.length_drop, List.length_take]; omega
  unfold PaperText.Below.evsAt; split_ifs
  · rwa [List.length_map]
  · exact this

/-- "Small terms have no additive price": the touched terms are paid by the large generations. -/
theorem used_le_load (h : Named W I M Y T D) {u v s s' : ℕ} {G : History} (e : G.V s = M.G.V s') : G.used M.PC u v s ≤ High4.load M.G M.PC s' := by
  classical
  have hs := h.small s'
  unfold History.used High4.load
  rw [e]
  revert hs
  generalize M.G.V s' = V
  intro hs
  induction V with
  | nil => simp
  | cons g V ih =>
    have ih := ih fun g' hg' => hs g' (List.mem_cons_of_mem _ hg')
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases c : g.dom.Small
    · have z : ((g.terms.filter fun C => decide (0 < G.count C.dom u v)).map M.PC).sum = 0 := List.sum_eq_zero fun x hx => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hx
        exact hs g List.mem_cons_self C (List.mem_of_mem_filter hC) c
      rw [z, if_neg (by simpa using c)]
      omega
    · rw [if_pos (by simpa using c), List.map_cons, List.sum_cons]
      exact Nat.add_le_add ((List.Sublist.map _ List.filter_sublist).sum_le_sum fun _ _ => Nat.zero_le _) ih

/-- The raw factor of the group between the two dates, on the clock. -/
theorem Scene.between {w : ℕ} (h : Scene B N K W I M Y L T D now w) {s t : ℕ} (h1 : I.D₀ ≤ s) (h2 : s ≤ t) (h3 : t ≤ D) : Between (I.raw W s t) (M.G.stop (I.loc W D)) (I.loc W s) (I.loc W t) := by
  obtain ⟨e1, e2⟩ := h.shows.ends
  refine ⟨fun x j => ?_, fun x j hx => ?_, fun x j hx => ?_⟩
  · show I.d ≤ x ∧ x ≤ j ∧ j ≤ I.e ↔ M.G.d ≤ x ∧ x ≤ j ∧ j ≤ M.G.e
    rw [e1, e2]
  · show I.score W s x j = _
    rw [stop_score (Place.loc_mono h1 (h2.trans h3)), h.shows.raw h1 (h2.trans (h3.trans h.dates.2)) hx]
  · show I.score W t x j = _
    rw [stop_score (Place.loc_mono (h1.trans h2) h3), h.shows.raw (h1.trans h2) (h3.trans h.dates.2) hx]

/-- **The raw test of a group between any two dates.** -/
theorem test_kit (h₁ : AcrossGood P₁) (h₂ : EdgesGood P₂) (h : Scene B N K W I M Y L T D now K) (hn : Named W I M Y T D) (hl : M.G.levels ≤ K) {s t : ℕ} (h1 : I.D₀ ≤ s) (h2 : s ≤ t) (h3 : t ≤ D) {K' : ℕ} (hK : testK P₁ P₂ B W.n K ≤ K') :
    let c := (I.own W s t).length
    TestGood (fun _ => I.raw W s t) (fun _ b => M.note (if b then t else s)) 0 (testProg L T s t) (K' * c) K' (K' * (c + 1) + K' * (M.load W I s + M.load W I t)) := by
  intro c
  have sD : I.loc W s ≤ I.loc W D := Place.loc_mono h1 (h2.trans h3)
  have tD : I.loc W t ≤ I.loc W D := Place.loc_mono (h1.trans h2) h3
  have hut : I.loc W s ≤ I.loc W t := Place.loc_mono h1 h2
  have hc : I.loc W t - I.loc W s = c := by rw [Place.loc_add h1 h2]; exact Nat.add_sub_cancel_left _ _
  have vs : (M.G.stop (I.loc W D)).V (I.loc W s) = M.G.V (I.loc W s) := by show M.G.V (min _ _) = _; rw [min_eq_left sD]
  have vt : (M.G.stop (I.loc W D)).V (I.loc W t) = M.G.V (I.loc W t) := by show M.G.V (min _ _) = _; rw [min_eq_left tD]
  obtain ⟨lay, hlay⟩ := hn.lay (I.loc W s) s t
  have hG := h.good.stop (I.loc W D)
  have nn : W.n ≤ testSize B W.n K := by unfold testSize; omega
  have hQ := (kit_services h₁ h nn).dearer (κ' := testR P₁ P₂ B W.n K) (φ' := testF K) (by unfold testR; omega) (by unfold testF; omega)
  have hserve : ∀ C, Lasting (M.G.stop (I.loc W D)) (I.loc W s) (I.loc W t) C → (serveT T s t C).cost ≤ testR P₁ P₂ B W.n K ∧
      TermOk (I.raw W s t) lay (testR P₁ P₂ B W.n K) (testF K) (testQ B W.n K) C (M.PC C) ((M.G.stop (I.loc W D)).count C.dom (I.loc W s) (I.loc W t)) (serveT T s t C).val := fun C hC => by
    obtain ⟨g, g1, g2, g3, -⟩ := hC
    rw [vs] at g1; rw [vt] at g2
    obtain ⟨a, b⟩ := serve_ok h₁ h₂ h h1 h2 h3 g1 g2 g3 fun _ => hlay g g1 C g3
    exact ⟨a.trans (by unfold testR; omega), b.dearer (by unfold testR; omega) (by unfold testF; omega) (Nat.le_add_right _ _)⟩
  have hsz : 4 * ((M.G.stop (I.loc W D)).e - (M.G.stop (I.loc W D)).d) + 1 ≤ (testSize B W.n K : ℕ) := by
    obtain ⟨e1, e2⟩ := h.shows.ends
    obtain ⟨l1, l2, l3⟩ := h.place.labels
    show 4 * (M.G.e - M.G.d) + 1 ≤ _
    rw [e1, e2]; unfold testSize; push_cast
    have : (0 : ℤ) ≤ (W.n : ℤ) ^ B * K * (K + 1) := by positivity
    omega
  have sn : seen (M.G.stop (I.loc W D)) K (I.loc W s) (I.loc W t) ≤ c * (K * (K + 1)) := by
    unfold seen; rw [hc, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)
  have cn : c ≤ W.n ^ B := by
    have a1 := Place.loc_le W I t
    have a2 := h.truth.short
    omega
  have hsn : seen (M.G.stop (I.loc W D)) K (I.loc W s) (I.loc W t) ≤ testSize B W.n K := by
    refine sn.trans ((Nat.mul_le_mul_right _ cn).trans ?_)
    unfold testSize; rw [← mul_assoc]; omega
  have key := group_test_good ℕ (fun _ => I.raw W s t) 0 (M.G.stop (I.loc W D)) K _ _ (testQ B W.n K) _ (I.loc W s) (I.loc W t) M.PC (kitServices L T) (serveT T s t) lay hG hQ hut (h.between h1 h2 h3) hserve hsz hsn
  intro cs ok ord
  obtain ⟨Cs, ⟨-, n2⟩, p1, -⟩ := listedT_spec (serve := serveT T s t) hG hQ hut hsn fun C hC => (hserve C hC).1
  -- the notes
  have ok' : ∀ x ∈ cs, x.Ok (fun _ => I.raw W s t) (fun _ => GroupNote (kitServices L T) (serveT T s t) (M.G.stop (I.loc W D)).y (I.loc W s) (I.loc W t) (I.raw W s t) lay (testQ B W.n K)) 0 := fun x hx => by
    have hR : ∀ z ∈ (listedT (kitServices L T) (serveT T s t) (M.G.stop (I.loc W D)).y (I.loc W s) (I.loc W t)).val.high, ∃ C, (∃ g ∈ M.G.V (I.loc W s), g ∈ M.G.V (I.loc W t) ∧ C ∈ g.terms) ∧ (serveT T s t C).val = .high z := fun z hz => by
      have m := p1.subset (List.mem_append_right _ (List.mem_map_of_mem hz))
      obtain ⟨C, hC, e⟩ := List.mem_map.1 m
      obtain ⟨g, g1, g2, g3, -⟩ := (n2 C).1 hC
      rw [vs] at g1; rw [vt] at g2
      exact ⟨C, ⟨g, g1, g2, g3⟩, e⟩
    obtain ⟨o1, o2, o3⟩ := ok x hx
    have hq : W.Q ≤ testQ B W.n K := by rw [h.truth.layers]; exact Nat.le_add_left _ _
    have up := fun {b : Bool} {x j : ℤ} {a : Notes ℕ} (ha : M.note (if b then t else s) x j a) => noted_ok hn h1 h2 h3 hlay hR ha
    exact ⟨o1, fun d => ⟨(up (o2 d)).1.trans hq, (up (o2 d)).2⟩, fun d => ⟨(up (o3 d)).1.trans hq, (up (o3 d)).2⟩⟩
  obtain ⟨a1, a2, a3⟩ := key cs ok' ord
  obtain ⟨c1, c2⟩ := h.log.clock s h1 (h2.trans h3)
  obtain ⟨c3, c4⟩ := h.log.clock t (h1.trans h2) h3
  have hy : ∀ m, I.loc W s < m → m ≤ I.loc W t → L.heightAt m = (M.G.stop (I.loc W D)).y m := fun m m1 m2 => h.height (by omega) (m2.trans tD)
  have ev : (testProg L T s t cs).val = (gapT (kitServices L T) (serveT T s t) (M.G.stop (I.loc W D)).y (I.loc W s) (I.loc W t) cs).val := by
    simp only [testProg, val_bind, c1, c3]; rw [gapT_congr hy]
  have ec : (testProg L T s t cs).cost = (L.clock s).cost + ((L.clock t).cost + (gapT (kitServices L T) (serveT T s t) (M.G.stop (I.loc W D)).y (I.loc W s) (I.loc W t) cs).cost) := by
    simp only [testProg, cost_bind, c1, c3]; rw [gapT_congr hy]
  rw [ev, ec]
  have u1 := used_le_load hn (u := I.loc W s) (v := I.loc W t) vs
  have u2 := used_le_load hn (u := I.loc W s) (v := I.loc W t) vt
  have k1 : 40 * (testQ B W.n K + 1) * (testF K + 1) * (K * (K + 1)) ≤ K' := by unfold testK at hK; omega
  have k2 : testV P₁ P₂ B W.n K * (K * (K + 1) + 1) + 2 * K ≤ K' := by unfold testK at hK; omega
  refine ⟨a1, a2.trans ?_, ?_⟩
  · calc _ ≤ 40 * (testQ B W.n K + 1) * (testF K + 1) * (c * (K * (K + 1))) := Nat.mul_le_mul_left _ sn
      _ = 40 * (testQ B W.n K + 1) * (testF K + 1) * (K * (K + 1)) * c := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ k1
  · set V := testV P₁ P₂ B W.n K with hV
    set l := M.load W I s + M.load W I t with hld
    have b1 : (gapT (kitServices L T) (serveT T s t) (M.G.stop (I.loc W D)).y (I.loc W s) (I.loc W t) cs).cost ≤ V * (cs.length + 1) + V * (c * (K * (K + 1)) + l + 1) := by
      refine a3.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ ?_))
      have e1 : High4.load M.G M.PC (I.loc W s) + High4.load M.G M.PC (I.loc W t) = l := rfl
      omega
    have v1 : V ≤ V * (K * (K + 1) + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have v2 : V * (c * (K * (K + 1)) + l + 1) ≤ V * (K * (K + 1) + 1) * (c + 1) + V * l := by
      have : V * (K * (K + 1) + 1) * (c + 1) + V * l = V * (c * (K * (K + 1)) + l + 1) + V * (K * (K + 1) + c) := by ring
      omega
    have v3 : V * (cs.length + 1) ≤ K' * (cs.length + 1) := Nat.mul_le_mul_right _ (by omega)
    have v4 : V * l ≤ K' * l := Nat.mul_le_mul_right _ (by omega)
    have v5 : (V * (K * (K + 1) + 1) + 2 * K) * (c + 1) ≤ K' * (c + 1) := Nat.mul_le_mul_right _ k2
    have v6 : V * (K * (K + 1) + 1) * (c + 1) + 2 * K ≤ (V * (K * (K + 1) + 1) + 2 * K) * (c + 1) := by
      rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _
    omega

/-- **The part `TestPart` of the step.** -/
theorem testPart (B : ℕ) (Φ : Step) (Ψ : Sense Φ) (hΦ : ∀ (N : Num) (A A' : Maker) (st : (Φ.make N A A').State), (Φ.make N A A').test st = testProg (Φ.log st) (Φ.terms st)) : TestPart B Φ Ψ := by
  obtain ⟨P₁, h₁⟩ := acrossGood
  obtain ⟨P₂, h₂⟩ := edgesGood
  obtain ⟨b, hb⟩ := testK_mild P₁ P₂ B
  refine ⟨b, fun p st κ₀ K₁ K' A A' Z Z' W r big set body => ?_⟩
  intro k D up s t h1 h2 h3
  let M := Ψ.m st.N Z Z' W r
  have k0 : 1 ≤ K₁ := (one_le_up (n := p.n) (K := 1) (b := b) le_rfl).trans (by rw [one_pow, mul_one]; exact big.read.1.trans big.read.2)
  have F := body.frame
  have G := F.kinds k D up
  have tm : ∀ s ≤ r.I.loc W D, ∀ g ∈ M.G.V s, ∀ C ∈ g.terms, if (r.kit W k).high C then HighTerm st.N K₁ W r.I M (Ψ.depth st.N Z Z' W r k) (r.kit W k) D g C else FlatTerm K₁ W r.I M (r.kit W k) D g C := fun s hs g hg C hC => by
    by_cases c : g.dom.Small
    · exact body.small.1.1 k D up s hs g hg C hC c
    · cases e : (r.kit W k).high C with
      | true => have := body.high.1.1 k D up s hs g hg C hC ⟨c, e⟩; rwa [e] at this
      | false => have := body.low.1.1 k D up s hs g hg C hC ⟨c, e⟩; rwa [e] at this
  have sc : Scene B st.N K₁ W r.I M (Ψ.depth st.N Z Z' W r k) (Φ.log (r.play W.seed k)) (r.kit W k) D r.now K₁ :=
    ⟨set.truth.1, set.right.place, F.shows, up.le.2, F.good, F.log k D up, tm⟩
  have nm : Named W r.I M (Ψ.depth st.N Z Z' W r k) (r.kit W k) D :=
    ⟨fun s g hg C hC c => (G.small s g hg C hC c).1, G.tags, fun t a b x j n hn => (F.note k D up t a b x j n).1 hn⟩
  have key := test_kit h₁ h₂ sc nm F.levels h1 h2 h3 (K' := K') (by rw [set.truth.2]; exact (hb _ _ k0).trans big.up)
  rw [hΦ]
  exact key

end RangeLIS.Curve.Ind
