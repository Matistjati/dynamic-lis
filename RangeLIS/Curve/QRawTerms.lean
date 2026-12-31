import RangeLIS.Curve.QRawLess

/-!
# The raw test of a group: the touched terms as a list for S2

**Paper:** `thm:two-dates`.

`listedT_spec`: the list has the services of every touched term of a generation that lives through, once each.  `raws_good`: it is right (`RawS.Good`) for the factor without the retired regions.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open DynLIS.CubeOuter (Price lg)
open Steps

variable {ι : Type} {G : History} {w κ φ q n u t : ℕ} {PC : Term → ℕ} {Q : Services} {serve : Term → Steps (TermS ι)} {f : Factor} {lay : ι → Layer}

def TermS.box : TermS ι → Box
  | .usual z => z.box
  | .high h => h.box

/-- Both kinds in one list. -/
def RawS.all (R : RawS ι) : List (TermS ι) := R.usual.map .usual ++ R.high.map .high

theorem termOk_box {C : Term} {p c : ℕ} : ∀ {z : TermS ι}, TermOk f lay κ φ q C p c z → z.box = C.dom
  | .usual _, h => h.1
  | .high _, h => h.1

/-! ### The terms that live through -/

theorem lasting_same (h : G.Good w) {C C' : Term} (hC : Lasting G u t C) (hC' : Lasting G u t C') {x j : ℤ} (h1 : C.dom.Owns x j) (h2 : C'.dom.Owns x j) : C = C' := by
  obtain ⟨g, a1, -, a3, -⟩ := hC
  obtain ⟨g', b1, -, b3, -⟩ := hC'
  have e : g = g' := h.same a1 b1 ((h.cut u g a1).sub C a3 x j h1) ((h.cut u g' b1).sub C' b3 x j h2)
  subst e
  exact eq_of_countP_one ((h.cut u g a1).one x j ((h.cut u g a1).sub C a3 x j h1)) a3 b3 (by simpa using h1) (by simpa using h2)

theorem lasting_proper (h : G.Good w) {C : Term} (hC : Lasting G u t C) : C.dom.Proper ∧ C.dom.Owns C.dom.r₁ C.dom.c₁ := by
  obtain ⟨g, a1, -, a3, -⟩ := hC
  have p := (h.cut u g a1).proper C a3
  exact ⟨p, ⟨⟨le_rfl, p.1.1⟩, le_rfl, p.1.2⟩, p.2.1⟩

/-- Their pairs are not in a retired region. -/
theorem lasting_lost (h : G.Good w) {C : Term} (hC : Lasting G u t C) {x j : ℤ} (hx : C.dom.Owns x j) : G.lost u t x j = 0 := by
  obtain ⟨g, a1, a2, a3, -⟩ := hC
  refine if_neg fun ⟨g', b1, b2, b3⟩ => b3 ?_
  rwa [← h.same a1 b1 ((h.cut u g a1).sub C a3 x j hx) b2]

open Classical in
/-- What belongs to the term with this domain. -/
noncomputable def onBox (G : History) (u t : ℕ) (P : Term → ℕ) (b : Box) : ℕ := if h : ∃ C, Lasting G u t C ∧ C.dom = b then P h.choose else 0

theorem onBox_eq (h : G.Good w) (P : Term → ℕ) {C : Term} (hC : Lasting G u t C) : onBox G u t P C.dom = P C := by
  have hh : ∃ C', Lasting G u t C' ∧ C'.dom = C.dom := ⟨C, hC, rfl⟩
  unfold onBox
  rw [dif_pos hh]
  obtain ⟨h1, h2⟩ := hh.choose_spec
  exact congrArg P (lasting_same h h1 hC (by rw [h2]; exact (lasting_proper h hC).2) (lasting_proper h hC).2)

/-- "Each event is in … polylogarithmically many terms": all their events together. -/
theorem count_sum (h : G.Good w) {Cs : List Term} (hn : (Cs.map Term.name).Nodup) (hC : ∀ C, C ∈ Cs ↔ Lasting G u t C) : (Cs.map fun C => G.count C.dom u t).sum ≤ (t - u) * G.levels * w := by
  classical
  let gen : Term → Gen := fun C => if hC : Lasting G u t C then hC.choose else ⟨0, C.dom, 0, []⟩
  have hg : ∀ C, Lasting G u t C → gen C ∈ G.V u ∧ gen C ∈ G.V t ∧ C ∈ (gen C).terms ∧ 0 < G.count C.dom u t := fun C hC => by
    simp only [gen, dif_pos hC]; exact ⟨hC.choose_spec.1, hC.choose_spec.2⟩
  have L : Listed G u t (Through G u t) (Cs.map fun C => (⟨gen C, C, false⟩ : Touched)) := by
    refine ⟨fun j hj => ?_, fun g b C h1 h2 => ?_, by simpa [List.map_map, Function.comp_def] using hn⟩
    · obtain ⟨C, hC', rfl⟩ := List.mem_map.1 hj
      obtain ⟨h1, h2, h3, h4⟩ := hg C ((hC C).1 hC')
      obtain ⟨s, hs, h5⟩ := G.count_pos.1 h4
      have h6 := Finset.mem_Ico.1 hs
      exact ⟨⟨rfl, h1, h2⟩, h3, s, hs, h.since h2 ((h.birth_le h1).trans h6.1) h6.2.le, h5⟩
    · obtain ⟨_, h3, h4⟩ := h1
      obtain ⟨h5, s, hs, _, h7⟩ := h2
      have hl : Lasting G u t C := ⟨g, h3, h4, h5, G.count_pos.2 ⟨s, hs, h7⟩⟩
      obtain ⟨g1, g2, g3, _⟩ := hg C hl
      exact ⟨_, List.mem_map.2 ⟨C, (hC C).2 hl, rfl⟩, (h.terms u u _ g1 _ h3 _ g3 _ h5 rfl).1, rfl⟩
  have := seen_sum h L
  rw [List.map_map] at this
  refine le_trans (le_of_eq (congrArg List.sum (List.map_congr_left fun C hC' => ?_))) this
  obtain ⟨h1, h2, -⟩ := hg C ((hC C).1 hC')
  show _ = G.count C.dom ((gen C).first u) (G.last (gen C) t)
  rw [show (gen C).first u = u from max_eq_left (h.birth_le h1), show G.last (gen C) t = t from if_pos h2]

/-! ### The list -/

theorem listedT_spec (h : G.Good w) (hQ : Q.Good G n κ φ PC) (hut : u ≤ t) (hs : seen G w u t ≤ n) (hc : ∀ C, Lasting G u t C → (serve C).cost ≤ κ) :
    ∃ Cs : List Term, ((Cs.map Term.name).Nodup ∧ ∀ C, C ∈ Cs ↔ Lasting G u t C) ∧ (listedT Q serve G.y u t).val.all.Perm (Cs.map fun C => (serve C).val) ∧ Cs.length ≤ seen G w u t ∧
      (∀ x j, G.d ≤ x → x ≤ j → j ≤ G.e → (∀ C ∈ Cs, ¬ C.dom.Owns x j) → ¬ G.Lost u t x j → G.T t x j = G.T u x j) ∧
        (listedT Q serve G.y u t).cost ≤ 102 * ((⟨1, 1⟩ : Price).unit n κ * (seen G w u t + 1)) := by
  obtain ⟨a1, a2, a3, -, a5, a6, a7⟩ := list_good G w κ φ n PC Q h hQ u t hut hs
  generalize hr : changedT Q G.y u t = r at *
  obtain ⟨b1, b2⟩ := each_spec (fun q : Touched => serve q.C) (C := κ) r.val.1 fun j hj => hc _ ((a1 _).1 (List.mem_map_of_mem hj))
  obtain ⟨c1, c2⟩ := sortOutT_perm (traverseL (fun q : Touched => serve q.C) r.val.1).val
  have ev : (listedT Q serve G.y u t).val = (sortOutT (traverseL (fun q : Touched => serve q.C) r.val.1).val).val := by simp [listedT, hr]
  have ec : (listedT Q serve G.y u t).cost = r.cost + ((traverseL (fun q : Touched => serve q.C) r.val.1).cost + (sortOutT (traverseL (fun q : Touched => serve q.C) r.val.1).val).cost) := by simp [listedT, hr]
  refine ⟨r.val.1.map Touched.C, ⟨by simpa [List.map_map, Function.comp_def] using a2, a1⟩, ?_, by rw [List.length_map]; unfold seen; omega, fun x j hx hxj hj h1 h2 => ?_, ?_⟩
  · rw [ev, List.map_map]
    rw [b1] at c1 ⊢
    exact c1
  · exact a5 x j hx hxj hj (fun q hq => h1 _ (List.mem_map_of_mem hq)) fun g hg ho => h2 ⟨g, ((a3 g).1 hg).1, ho, ((a3 g).1 hg).2⟩
  · rw [b1, List.length_map] at c2
    rw [ec]
    have hz := lg_one_le n
    have hU : (⟨100, 1⟩ : Price).unit n κ = 100 * ((κ + 1) * lg n) := by unfold Price.unit; ring
    have hU' : (⟨1, 1⟩ : Price).unit n κ = (κ + 1) * lg n := by unfold Price.unit; ring
    rw [hU, Nat.mul_assoc] at a7
    rw [hU', b1]
    have hl : r.val.1.length ≤ seen G w u t := by unfold seen; omega
    change r.cost ≤ 100 * ((κ + 1) * lg n * (seen G w u t + 1)) at a7
    have e1 : (κ + 1) * (r.val.1.length + 1) ≤ (κ + 1) * lg n * (seen G w u t + 1) := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hz) (by omega)
    have e2 : r.val.1.length + 1 ≤ (κ + 1) * (r.val.1.length + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos κ)
    omega

end RangeLIS.Curve
