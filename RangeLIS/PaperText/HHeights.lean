import RangeLIS.PaperText.HSearch
import RangeLIS.BelowHalf.PieceBPart

/-!
# `lem:terms` (d): the terms with a given start or end (a section of an earlier version of the text)

"Afterwards the term of a given pair, all terms that have a given height as a start or as an end, and all terms that an event at a given height concerns, can be found in `Õ(1)` time." Here is the middle part; the others are `lem_terms_d` and
`lem_terms_d_event`. An event at `y` does not concern a term whose first start is `y`, so this search is another one than `incidentS`.

It is the search of the small pieces (a section of an earlier version of the text), in the library (`Piece.ask`, `Piece.shift`) and in the program of the text (`askT`, `shiftT`, `KAsk.lean`, `KShift.lean`):

* *Reading* at the height `z`: `nearS z` lists the terms on one path of the tree, and `askOne` tests each of them for the end `z`.
* *A change of the input* on `[y₁,y₂]`: the same with `nearS y₁` and `nearS (y₂+1)`, and `shiftOne` tests for the start.

`lem_terms_d_heights`: the terms that pass the test are exactly those of the text. `askOne_other`, `shiftOne_other`: a term on the path that does not pass costs one step.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

open RangeLIS.BelowHalf RangeLIS.Steps
open DynLIS.CubeOuter (lg)

variable {P : Finset Pt} {X : List Pt} {a b : ℤ} {p V : ℕ}

/-- the test of a program: `y` is a start of the term -/
def hasStart (y : ℤ) (e : Entry) : Bool := decide (e.term.l ≤ y ∧ y ≤ e.term.h)

/-- the test of a program: `y` is an end of the term -/
def hasEnd (y : ℤ) (e : Entry) : Bool := decide (e.term.v ≤ y ∧ y ≤ e.term.w)

/-- **`lem:terms` (d), the search for a start or an end**: "all terms that have a given height as a start or as an end … can be found in `Õ(1)` time". `r` is the tree of `lem_terms_d`, `y` any height. The search is `nearS y`, one path of the tree: `Õ(1)` steps
for `Õ(1)` terms. Among them the test `hasStart y` finds exactly the terms of the text that have a pair `(y,z)`, each once, and `hasEnd y` those that have a pair `(x,y)`. Reason, as in the text: "if a height is a start or an end of a term, then the interval of its
node contains it" (`IsPart.near`). Difference: none. -/
theorem _root_.RangeLIS.PaperText.lem_terms_d_heights (hX : WaveLIS.Sorted X) (hm : ∀ c, c ∈ X ↔ c ∈ P) (hP : OnePer P) {xm xp : ℤ} (hx : xm ≤ xp) (rect : ∀ c ∈ P, (a < c.1 ∧ c.1 ≤ b) ∧ xm < c.2 ∧ c.2 ≤ xp)
    (hab : a ≤ b) (hp : 1 ≤ p) (hV : 1 ≤ V) {L : ℕ} (hL : 1 ≤ L) (h1 : xp - xm < 2 ^ L) (h2 : P.card < 2 ^ L) :
    let r := partS 256 V p ((xp - xm).toNat + 1) xm xp 0 X
    ∀ y, (nearS y r.val.1).cost ≤ 2 ^ 29 * L ^ 3 ∧ (nearS y r.val.1).val.length ≤ 2 ^ 29 * L ^ 3 ∧ (∀ e ∈ (nearS y r.val.1).val, e ∈ r.val.1.entries) ∧
      (∀ t, t ∈ ((nearS y r.val.1).val.filter (hasStart y)).map (fun e => hasSet e.term) ↔ t ∈ Terms P a b p V xm xp ∧ ∃ z, (y, z) ∈ t) ∧
      (((nearS y r.val.1).val.filter (hasStart y)).map fun e => hasSet e.term).Nodup ∧
      (∀ t, t ∈ ((nearS y r.val.1).val.filter (hasEnd y)).map (fun e => hasSet e.term) ↔ t ∈ Terms P a b p V xm xp ∧ ∃ x, (x, y) ∈ t) ∧
      (((nearS y r.val.1).val.filter (hasEnd y)).map fun e => hasSet e.term).Nodup := by
  intro r y
  have inside : ∀ z ∈ X, a < z.1 ∧ z.1 ≤ b := fun z hz => (rect z ((hm z).1 hz)).1
  have whole : band X xm xp = X := List.filter_eq_self.2 fun z hz => decide_eq_true (rect z ((hm z).1 hz)).2
  have len : X.length = P.card := by
    rw [← List.toFinset_card_of_nodup (sorted_nodup hX)]; exact congrArg _ (Finset.ext fun c => List.mem_toFinset.trans (hm c))
  have good := partS_spec (B := 256) (S := V) (P := p) (by norm_num) hV hX hab inside len.le ((xp - xm).toNat + 1) xm xp 0 hx (Nat.lt_succ_self _)
  rw [whole] at good
  change IsPart X a b 256 V p (perNode 256 P.card) xm xp r.val.1 at good
  obtain ⟨-, d2, -, -, -⟩ := lem_terms_d hX hm hP hx rect hab hp hV hL h1 h2
  change ∀ t, t ∈ Terms P a b p V xm xp ↔ ∃ e ∈ r.val.1.entries, hasSet e.term = t at d2
  have nd : (r.val.1.entries.map fun e => hasSet e.term).Nodup := (lem_terms_d_event hX hm hP hx rect hab hp hV hL h1 h2).1
  have bd : ∀ e ∈ r.val.1.entries, e.term.l ≤ e.term.h ∧ e.term.v ≤ e.term.w ∧ e.term.l ≤ e.term.v ∧ e.term.h ≤ e.term.w := fun e he => by
    have := (good.entry e he).bounds; omega
  have sub : ∀ e ∈ (nearS y r.val.1).val, e ∈ r.val.1.entries := fun e he => Piece.near_sub y r.val.1 e he
  -- one path is enough for a test that puts `y` between the least start and the greatest end
  have path : ∀ q : Entry → Bool, (∀ e ∈ r.val.1.entries, q e = true → e.term.l ≤ y ∧ y ≤ e.term.w) → (nearS y r.val.1).val.filter q = r.val.1.entries.filter q := fun q hq => by
    have cut : ∀ l : List Entry, (∀ e ∈ l, e ∈ r.val.1.entries) → l.filter q = l.filter fun e => q e && decide (e.term.l ≤ y ∧ y ≤ e.term.w) := fun l hl =>
      List.filter_congr fun e he => by
        cases h : q e with
        | false => rfl
        | true => rw [Bool.true_and, decide_eq_true (hq e (hl e he) h)]
    rw [cut _ sub, cut _ fun _ h => h]
    exact good.near y _ fun e he => by
      rw [Bool.and_eq_true, decide_eq_true_eq] at he
      exact he.2
  have s := path (hasStart y) fun e he h => by have := bd e he; have := of_decide_eq_true h; omega
  have t := path (hasEnd y) fun e he h => by have := bd e he; have := of_decide_eq_true h; omega
  obtain ⟨n1, n2⟩ := good.near_cost y L h1
  have lgb : lg P.card ≤ 3 * L := by
    have two : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
    have four : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
    have : Nat.log 2 (P.card + 2) < L + 2 := Nat.log_lt_of_lt_pow (by omega) (by rw [four]; omega)
    unfold lg; omega
  have l2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
  have l3 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ hL
  have per : perNode 256 P.card ≤ 1048577 * L ^ 2 := by
    have : (256 * (lg P.card + 1)) ^ 2 ≤ (256 * (4 * L)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : (256 * (4 * L)) ^ 2 = 1048576 * L ^ 2 := by ring
    unfold perNode; omega
  have small : (perNode 256 P.card + 2) * L + 1 ≤ 2 ^ 29 * L ^ 3 := by
    have : (perNode 256 P.card + 2) * L ≤ 1048579 * L ^ 2 * L := Nat.mul_le_mul_right L (by omega)
    have e : 1048579 * L ^ 2 * L = 1048579 * L ^ 3 := by ring
    omega
  have less : perNode 256 P.card * L ≤ (perNode 256 P.card + 2) * L := Nat.mul_le_mul_right L (by omega)
  refine ⟨n2.trans small, by omega, sub, fun u => ?_, ?_, fun u => ?_, ?_⟩
  · rw [s, d2, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨g1, g2⟩ := List.mem_filter.1 he
      have g2 := of_decide_eq_true g2
      have := bd e g1
      exact ⟨⟨e, g1, rfl⟩, e.term.w, g2.1, g2.2, this.2.1, le_rfl, g2.2.trans this.2.2.2⟩
    · rintro ⟨⟨e, he, rfl⟩, z, h⟩
      exact ⟨e, List.mem_filter.2 ⟨he, decide_eq_true ⟨h.1, h.2.1⟩⟩, rfl⟩
  · rw [s]; exact nd.sublist (List.filter_sublist.map _)
  · rw [t, d2, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨g1, g2⟩ := List.mem_filter.1 he
      have g2 := of_decide_eq_true g2
      have := bd e g1
      exact ⟨⟨e, g1, rfl⟩, e.term.l, le_rfl, this.1, g2.1, g2.2, this.2.2.1.trans g2.1⟩
    · rintro ⟨⟨e, he, rfl⟩, x, h⟩
      exact ⟨e, List.mem_filter.2 ⟨he, decide_eq_true ⟨h.2.2.1, h.2.2.2.1⟩⟩, rfl⟩
  · rw [t]; exact nd.sublist (List.filter_sublist.map _)

/-! ### The other terms of the path, in the piece of the library -/

variable {σs σl : Type} (K : Piece.Inner σs σl) (q : Piece.Spot) (I : Piece.Ink) (s : Piece.Inst σs σl) (g : Piece.Geo σs σl) (v : Piece.Name)

/-- *Reading* at `j`: a term that does not have the end `j` offers nothing and costs one step. -/
theorem askOne_other {j : ℤ} {e : Entry} (h : hasEnd j e = false) : (Piece.askOne K q I s g v j e).val = none ∧ (Piece.askOne K q I s g v j e).cost = 1 := by
  have n : ¬ (max v.lo e.term.l ≤ min e.term.h j ∧ e.term.v ≤ j ∧ j ≤ e.term.w) := fun c => of_decide_eq_false h c.2
  simp only [Piece.askOne, if_neg n]; exact ⟨rfl, rfl⟩

/-- *A change of the input*: a term that does not have the start `y` stays as it is and costs no step besides the one for each term of the list. -/
theorem shiftOne_other {up : Bool} {c d y : ℤ} {e : Entry} {T : Store.Table Piece.TermName} (h : hasStart y e = false) :
    (Piece.shiftOne K q I s g v up c d y e T).val = T ∧ (Piece.shiftOne K q I s g v up c d y e T).cost = 0 := by
  have n : ¬ (e.term.l ≤ y ∧ y ≤ e.term.h ∧ max v.lo e.term.l < y ∧ (y = c ∨ c ≤ max v.lo e.term.l)) := fun k => of_decide_eq_false h ⟨k.1, k.2.1⟩
  simp only [Piece.shiftOne, if_neg n]; exact ⟨rfl, rfl⟩

end E
end RangeLIS.PaperText
