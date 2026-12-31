module

public import RangeLIS.BelowHalf.PieceLayer

/-!
# Part 7: from the layers to the term

* `edit_term`: the scores of a term, for one name, change by an event (`Meet.Edit`).
* **`major`**: if each layer votes for the terminals where its own value grows, `most` returns the terminals where the maximum of the term grows. The certificate is needed before
  and after. `Zl` are the points without the point of the edit, `Zh` those with it.
* `sums_top`: right answers for all offers together, when some offers are the scores and none is more, are the maximum and the extreme sites.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open Ord (PMat)
open Meet (Shape Mat Rising Wins Edit Honest Sure Grows)

variable {q : Spot} {W : Inputs} {t : Term} {Zl Zh Z : List Point} {i : ℤ} {Ls : Array (Option LayerSt)} {Ms : List (List Point)} {b V V' : ℤ → ℤ}

theorem edit_in {S : Shape} {M M' : PMat} {A : ℤ → ℤ → Prop} (H : Ups M M' A) (hc : ∀ z x, S.Feas z x ↔ S.Row z ∧ M.ok z x) :
    Edit S M.val M'.val fun z x => A z x ∧ S.Row z where
  sub z x h := (hc z x).2 ⟨h.2, H.ok z x h.1⟩
  box := fun _ _ _ _ _ _ h1 h2 a1 a2 a3 a4 => ⟨H.box h1.1 h2.1 a1 a2 a3 a4, h1.2.1.trans a1, a2.trans_lt h2.2.2⟩
  gain z x h := H.gain z x h.1
  same z x f h := H.same z x ((hc z x).1 f).2 fun a => h ⟨a, f.1⟩

theorem feas_row (hq : q.x₀ ≤ q.x₁) (h1 : q.n0 ≤ i) (h2 : i ≤ q.n1) (z x : ℤ) : (t.shape (W.lo i)).Feas z x ↔ (t.shape (W.lo i)).Row z ∧ (q.matS Z t).ok z x := by
  rw [feas_term (W := W) hq h1 h2]
  have e : (t.shape (W.lo i)).Row z ↔ max (W.lo i) t.l ≤ z ∧ z < t.h + 1 := Iff.rfl
  have e' : (W.on q t).ok i z ↔ (q.n0 ≤ i ∧ i ≤ q.n1) ∧ (t.l ≤ z ∧ z ≤ t.h) ∧ W.lo i ≤ z := Iff.rfl
  rw [e, e']
  refine and_congr_left fun _ => ?_
  omega

theorem edit_term (hq : q.x₀ ≤ q.x₁) (h1 : q.n0 ≤ i) (h2 : i ≤ q.n1) {A : ℤ → ℤ → Prop} (H : Ups (q.matS Zl t) (q.matS Zh t) A) :
    Edit (t.shape (W.lo i)) (q.H Zl) (q.H Zh) fun z x => A z x ∧ (t.shape (W.lo i)).Row z := edit_in H (feas_row hq h1 h2)

/-- The maximum of the term grows on an interval, or not at all. -/
theorem grows_term (hq : q.x₀ ≤ q.x₁) (ht : q.Takes t) (h1 : q.n0 ≤ i) (h2 : i ≤ q.n1) (hs : W.lo i ≤ t.h) (hZ : Sorted Zh) {A : ℤ → ℤ → Prop}
    (H : Ups (q.matS Zl t) (q.matS Zh t) A) (hV : Meet.Top (t.shape (W.lo i)) b (q.H Zl) V) (hV' : Meet.Top (t.shape (W.lo i)) b (q.H Zh) V') :
    ∃ l r, Grows (t.shape (W.lo i)) V V' fun x => l ≤ x ∧ x < r :=
  Meet.grows_edit (shape_term ht _) (by have := ht.site; simp only [Term.shape]; omega) (edit_term hq h1 h2 H) (rising_term hq ht hZ h1 h2) hV hV'

/-! ### Votes -/

theorem card_range : ∀ (d : ℕ) (P : ℕ → Prop) [DecidablePred P], ((List.range d).filter fun k => decide (P k)).length = (Finset.univ.filter fun k : Fin d => P k).card
  | 0, P, _ => rfl
  | d + 1, P, _ => by
    have e := Fin.card_filter_univ_succ fun k : Fin (d + 1) => P k
    have ih := card_range d fun k => P (k + 1)
    rw [List.range_succ_eq_map, List.filter_cons]
    have e' : (List.filter (fun k => decide (P k)) (List.map Nat.succ (List.range d))).length = ((List.range d).filter fun k => decide (P (k + 1))).length := by
      rw [List.filter_map, List.length_map]; rfl
    refine Eq.trans ?_ e.symm
    simp only [Fin.val_zero, Fin.val_succ]
    rw [← ih, ← e']
    by_cases h : P 0 <;> simp [h]

open Classical in
/-- **The majority of the layers.** -/
theorem major (hl : Laid q Ls Ms) (hq : q.x₀ ≤ q.x₁) (ht : q.Takes t) (h1 : q.n0 ≤ i) (h2 : i ≤ q.n1) (hs : W.lo i ≤ t.h) (hZ : Sorted Zl) (hZ' : Sorted Zh)
    {A : ℤ → ℤ → Prop} (H : Ups (q.matS Zl t) (q.matS Zh t) A) (hV : Meet.Top (t.shape (W.lo i)) b (q.H Zl) V) (hV' : Meet.Top (t.shape (W.lo i)) b (q.H Zh) V')
    (hc : Cert Zl q.x₀ q.x₁ t Ms) (hc' : Cert Zh q.x₀ q.x₁ t Ms) {J : ℕ → ℤ × ℤ}
    (hJ : ∀ k, k < Ls.size → ∀ x, (J k).1 ≤ x ∧ x ≤ (J k).2 ↔ ∃ v, IsGreatest {v | ∃ z w, Bids q W t Ls Zl i k z x w ∧ v = b z + w} v ∧
      IsGreatest {v | ∃ z w, Bids q W t Ls Zh i k z x w ∧ v = b z + w} (v + 1)) :
    let r := (most ((List.range Ls.size).map J)).val
    (r.1 ≤ r.2 → (t.shape (W.lo i)).Col r.1 ∧ (t.shape (W.lo i)).Col r.2) ∧ ∀ x, (t.shape (W.lo i)).Col x → V' x = V x + if r.1 ≤ x ∧ x ≤ r.2 then 1 else 0 := by
  have ho := honest (W := W) (t := t) hl hZ hq h1 h2
  have ho' := honest (W := W) (t := t) hl hZ' hq h1 h2
  have good := shape_term (q := q) ht (W.lo i)
  have cnt : ∀ x, votes x ((List.range Ls.size).map J) = (Finset.univ.filter fun k : Fin Ls.size =>
      ∃ v, Meet.Best b (fun (k : Fin Ls.size) => Bids q W t Ls Zl i k) k x v ∧ Meet.Best b (fun (k : Fin Ls.size) => Bids q W t Ls Zh i k) k x (v + 1)).card := fun x => by
    unfold votes
    rw [List.filter_map, List.length_map]
    refine Eq.trans ?_ ((card_range Ls.size fun k => (J k).1 ≤ x ∧ x ≤ (J k).2).trans ?_)
    · rfl
    · exact congrArg Finset.card (Finset.filter_congr fun k _ => hJ k k.2 x)
  have len : ((List.range Ls.size).map J).length = Ls.size := by simp
  have maj : ∀ x, (t.shape (W.lo i)).Col x → (V' x = V x + 1 ↔ ((List.range Ls.size).map J).length < 2 * votes x ((List.range Ls.size).map J)) := fun x hx => by
    have := Meet.majority hV hV' ho ho' (sure hl hq h1 h2 hc) (sure hl hq h1 h2 hc') hx
    rw [this, len, cnt x, Fintype.card_fin]
  have col : ∀ x, ((List.range Ls.size).map J).length < 2 * votes x ((List.range Ls.size).map J) → (t.shape (W.lo i)).Col x := fun x h => by
    rw [cnt x] at h
    obtain ⟨k, hk⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero fun e => by rw [e] at h; omega)
    obtain ⟨v, ⟨⟨z, w, hw, -⟩, -⟩, -⟩ := (Finset.mem_filter.1 hk).2
    exact good.first (ho k z x w hw).1
  obtain ⟨l, r, hG⟩ := grows_term hq ht h1 h2 hs hZ' H hV hV'
  have inJ : ∀ x, (t.shape (W.lo i)).Col x → V' x = V x + 1 → l ≤ x ∧ x < r := fun x hx e => by
    by_contra h; have := (hG x hx).2 h; omega
  have m := (most_does ((List.range Ls.size).map J) fun x y z h1 h2 hx hz => by
    have cx := col x hx
    have cz := col z hz
    have cy : (t.shape (W.lo i)).Col y := ⟨cx.1.trans h1, h2.trans_lt cz.2⟩
    have a := inJ x cx ((maj x cx).2 hx)
    have b := inJ z cz ((maj z cz).2 hz)
    exact (maj y cy).1 ((hG y cy).1 ⟨a.1.trans h1, h2.trans_lt b.2⟩)).1
  refine ⟨fun h => ⟨col _ ((m _).1 ⟨le_rfl, h⟩), col _ ((m _).1 ⟨h, le_rfl⟩)⟩, fun x hx => ?_⟩
  split_ifs with h
  · exact (maj x hx).2 ((m x).1 h)
  · have n1 : ¬ V' x = V x + 1 := fun e => h ((m x).2 ((maj x hx).1 e))
    have := hG x hx
    by_cases j : l ≤ x ∧ x < r
    · exact absurd (this.1 j) n1
    · rw [this.2 j, add_zero]

/-! ### The answer of a term -/

theorem sums_top {S : Shape} {M : Mat} (hV : Meet.Top S b M V) {x : ℤ} (hx : S.Col x) {P : ℤ → ℤ → Prop} {r : Option (ℤ × ℤ × ℤ)} (hr : Sums P r)
    (ho : ∀ v z, P v z → S.Feas z x ∧ v ≤ b z + M z x) (hs : ∀ z, S.Feas z x → P (b z + M z x) z) :
    ∃ l g, r = some (V x, l, g) ∧ IsLeast {z | Wins S b M V z x} l ∧ IsGreatest {z | Wins S b M V z x} g := by
  obtain ⟨z, f, e⟩ := hV.hit x hx
  have p := hs z f
  rcases r with _ | ⟨v, l, g⟩
  · exact absurd p (hr _ _)
  obtain ⟨h1, h2, h3⟩ := hr
  simp only at h1 h2 h3
  have ev : v = V x := by
    have a := h1 _ _ p
    obtain ⟨f', c⟩ := ho _ _ h2.1
    have := hV.le _ _ f'
    omega
  subst ev
  have es : {z | P (V x) z} = {z | Wins S b M V z x} := by
    ext z
    constructor
    · intro h
      obtain ⟨f', c⟩ := ho _ _ h
      exact ⟨f', le_antisymm (hV.le _ _ f') c⟩
    · rintro ⟨f', c⟩
      have := hs z f'
      rw [c] at this; exact this
  rw [es] at h2 h3
  exact ⟨l, g, rfl, h2, h3⟩

end RangeLIS.BelowHalf.Piece
