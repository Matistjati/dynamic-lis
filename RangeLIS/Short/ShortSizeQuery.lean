import RangeLIS.Short.QuerySteps
import RangeLIS.Curve.KSizeFindSelLay

/-!
# Short proof, sizes 5: what a group shows, and the program for queries

**Paper:** `lem:query`, "Selectors on level 0", with `sec:limits` ("all numbers that we store are … polynomial in `n`").

| here | says |
|---|---|
| `viewIn M V` | rectangles, numbers of points, sizes and pivots of all terms that a group shows are at most `M` |
| `askerIn M Num q` | the state of `theAsker`: `n`, `ℓ_*`, both counters, the records (date of the build, pivots, selectors) at most `M`; `Num` for all states of the group that are kept |
| **`asker_in`** | after each command of a life, for each `M` that is at least `12 n + 5`, `ℓ_*` and the number of commands |

**Not covered**: `rows` of a term (the contract speaks of it for new terms only); the legs of the layers, which are programs.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open Pass (Term)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Rates (Selector Geo)
open RangeLIS.Curve.Text (L)

/-! ### Predicates -/

def ptsIn (M : ℕ) (ps : Array PaperText.Below.Pt) : Prop := ps.size ≤ M ∧ ∀ c ∈ ps, |c.1| ≤ (M : ℤ) ∧ |c.2| ≤ (M : ℤ)

def boxIn (M : ℕ) (t : Term) : Prop := (|t.X₀| ≤ (M : ℤ) ∧ |t.X₁| ≤ (M : ℤ)) ∧ |t.C₀| ≤ (M : ℤ) ∧ |t.C₁| ≤ (M : ℤ)

/-- **What a group shows.** -/
def viewIn (M : ℕ) (V : GView) : Prop := ∀ j τ, (V.term j).val = some τ → boxIn M τ.box ∧ (τ.points ≤ M ∧ τ.size ≤ M) ∧ ∀ ls, τ.body = .high ls → ls.length ≤ M ∧ ∀ l ∈ ls, ptsIn M l.ps

/-- All values of a dictionary. -/
def dicIn {β : Type} (P : β → Prop) : Dic β → Prop
  | .nil => True
  | .tip b => P b
  | .node l r => dicIn P l ∧ dicIn P r

/-- A record: a layer with its selector, which has no pending maps. -/
def recIn (M : ℕ) (R : Rec) : Prop := R.born ≤ M ∧ ∀ x ∈ R.lays, ptsIn M x.1.ps ∧ Curve.Size.selIn (M : ℤ) 0 x.2

def askerIn {σ : Type} (M : ℕ) (Num : σ → Prop) (q : St σ) : Prop :=
  (q.n ≤ M ∧ q.ℓ ≤ M ∧ q.count ≤ M ∧ q.cnt ≤ M) ∧ dicIn (recIn M) q.tab ∧ ∀ s ∈ q.hist, Num s

theorem recIn.mono {M M' : ℕ} (h : M ≤ M') {R : Rec} (H : R.born ≤ M ∧ ∀ x ∈ R.lays, ptsIn M' x.1.ps ∧ Curve.Size.selIn (M' : ℤ) 0 x.2) : recIn M' R := ⟨H.1.trans h, H.2⟩

/-! ### The dictionary -/

theorem dic_put {β : Type} {P : β → Prop} {b : β} (hb : P b) : ∀ (d k : ℕ) {T : Dic β}, dicIn P T → dicIn P (T.putT b d k).val
  | 0, _, _, _ => hb
  | d + 1, k, T, h => by
    have hl : dicIn P T.left := by cases T with
      | node l r => exact h.1
      | _ => trivial
    have hr : dicIn P T.right := by cases T with
      | node l r => exact h.2
      | _ => trivial
    simp only [Dic.putT, val_bind, val_ite]
    split_ifs
    · exact ⟨dic_put hb d (k / 2) hl, hr⟩
    · exact ⟨hl, dic_put hb d (k / 2) hr⟩

theorem scan_in {P : Rec → Prop} {n ℓ born : ℕ} {every : Bool} {V V' : GView} (h : ∀ j τ, (V'.term j).val = some τ → P (recOf ℓ born τ)) :
    ∀ (js : List ℕ) {T : Dic Rec}, dicIn P T → dicIn P (scanT n ℓ born every V V' js T).val
  | [], _, H => H
  | j :: js, T, H => by
    by_cases c : ∃ σ, (V'.term j).val = some σ ∧ Made every V j σ
    · obtain ⟨σ, s1, s2⟩ := c
      rw [((scan_cons j js T).1 σ s1 s2).1]
      exact scan_in h js (dic_put (h j σ s1) _ _ H)
    · rw [((scan_cons j js T).2 fun σ s m => c ⟨σ, s, m⟩).1]
      exact scan_in h js H

/-! ### One term -/

section
variable {b : ℕ} {W : Truth} {I : Place} {u D ω κ cφ cρ : ℕ} {fin : Prop} {τ : TermView}

/-- The pivots of a layer, and the numbers that its selector gets. -/
theorem layer_in (hW : W.Ok b) (hI : I.Ok W) {t : Term} (box : t.In I.d I.e ∧ t.C₀ ≤ t.C₁) {l : LayerView} (g : Piv I t l) {M : ℕ} (hM : 12 * W.n + 5 ≤ M) :
    ptsIn M l.ps ∧ Curve.Size.geoIn ((W.n : ℤ) + 1) (geoOf t l.W) := by
  obtain ⟨s1, s2, s3⟩ := hI.slab
  obtain ⟨l1, l2, l3⟩ := hI.labels
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, b6⟩ := box
  have X := hW.pos.2
  have w0 : 0 ≤ l.W := Int.natCast_nonneg _
  have few : l.W ≤ W.n := by
    rcases eq_or_lt_of_le w0 with e | e
    · omega
    · have := g.inside 1 le_rfl (by omega)
      have := g.few (by omega)
      omega
  have wd : l.W = (l.ps.size : ℤ) := rfl
  refine ⟨⟨by omega, fun c hc => ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, w0, ?_⟩⟩
  · obtain ⟨i, hi, e⟩ := Array.mem_iff_getElem.1 hc
    have m : l.mk' ((i : ℤ) + 1) = c := by
      unfold LayerView.mk'
      rw [show ((i : ℤ) + 1 - 1).toNat = i by omega, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some, e]
    have h1 := g.marks.col (i + 1) (by omega) (by omega)
    have h2 := g.inside (i + 1) (by omega) (by omega)
    unfold ht at h2
    rw [m] at h1 h2
    constructor <;> rw [abs_le] <;> omega
  all_goals simp only [geoOf]
  all_goals try rw [abs_le]
  all_goals omega

/-- **A term that a group shows.** -/
theorem term_in (hW : W.Ok b) (hI : I.Ok W) (g : τ.Good W I u D ω κ cφ cρ fin) {M : ℕ} (hM : 12 * W.n + 5 ≤ M) (hω : ω ≤ M) (hs : τ.size ≤ M) :
    boxIn M τ.box ∧ (τ.points ≤ M ∧ τ.size ≤ M) ∧ ∀ ls, τ.body = .high ls → ls.length ≤ M ∧ ∀ l ∈ ls, ptsIn M l.ps := by
  obtain ⟨l1, l2, l3⟩ := hI.labels
  have bx := g.box
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, b6⟩ := g.box
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨by have := g.size.2; omega, hs⟩, fun ls h => ?_⟩
  any_goals rw [abs_le]; omega
  obtain ⟨-, -, h2, h3, -⟩ := g.high ls h
  exact ⟨h2.trans hω, fun l hl => (layer_in hW hI bx (LayerView.Good.piv (h3 l hl)) hM).1⟩

theorem lays_in {M ℓ : ℕ} {t : Term} : ∀ (ls : List LayerView), (∀ l ∈ ls, ptsIn M l.ps ∧ Curve.Size.selIn (M : ℤ) 0 (Curve.Rates.buildT ℓ (legsOf l) (geoOf t l.W)).val) →
    ∀ x ∈ (laysT ℓ t ls).val, ptsIn M x.1.ps ∧ Curve.Size.selIn (M : ℤ) 0 x.2
  | [], _, x, hx => by cases hx
  | l :: ls, h, x, hx => by
    simp only [laysT, val_bind, val_pure, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h l List.mem_cons_self
    · exact lays_in ls (fun l' hl => h l' (List.mem_cons_of_mem _ hl)) x hx

/-- A selector after its build has no pending maps, whatever `ℓ_*` is. -/
theorem sel_empty {V : ℤ} {D : ℕ} (R : Curve.Rates.Legs) (g : Geo) (h : Curve.Size.selIn V D (Curve.Rates.buildT D R g).val) : Curve.Size.selIn V 0 (Curve.Rates.buildT D R g).val := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  refine ⟨h1, h2, h3, h4, le_of_eq ?_⟩
  simp only [Curve.Rates.buildT, val_bind, val_ite]
  split_ifs <;> rfl

/-- **The record of a term.** -/
theorem rec_in (hW : W.Ok b) (hI : I.Ok W) (g : τ.Good W I u D ω κ cφ cρ fin) {M ℓ born : ℕ} (hM : 12 * W.n + 5 ≤ M) (hb : born ≤ M) : recIn M (recOf ℓ born τ) := by
  refine ⟨hb, lays_in _ fun l hl => ?_⟩
  obtain ⟨t, a, bd, r, s, p⟩ := τ
  cases bd with
  | ord sd => cases hl
  | high ls =>
    obtain ⟨h1, h2⟩ := layer_in hW hI g.box (LayerView.Good.piv ((g.high ls rfl).2.2.2.1 l hl)) hM
    exact ⟨h1, sel_empty _ _ (Curve.Size.sel_new _ h2 (by push_cast at *; omega))⟩
end

/-! ### A life -/

/-- **The program for queries**, after each command. -/
theorem asker_in {b : ℕ} {A : GMaker} {W : Truth} {r : Life} (hW : W.Ok b) (R : r.Right W)
    (view : ∀ k ≤ r.cs.length, ∃ u D ω κ cφ cρ fin, (A.view (r.gplay A k)).Good W r.G.I u D ω κ cφ cρ fin (Pairs r.G.I) r.G.src r.G.i₀)
    {Num : A.State → Prop} (num : ∀ k ≤ r.cs.length, Num (r.gplay A k)) {M : ℕ} (hM : 12 * W.n + 5 ≤ M) (hℓ : (rootT W.n r.G.N.S).val ≤ M) (hl : r.cs.length ≤ M) :
    ∀ k ≤ r.cs.length, (r.qplay (theAsker A) k).count ≤ k ∧ (r.qplay (theAsker A) k).cnt ≤ k ∧ askerIn M Num (r.qplay (theAsker A) k) := by
  have hn : r.G.sd.n = W.n := by rw [R.seed]; rfl
  have recs : ∀ k ≤ r.cs.length, ∀ {ℓ born : ℕ}, born ≤ M → ∀ j τ, ((A.view (r.gplay A k)).term j).val = some τ → recIn M (recOf ℓ born τ) := fun k hk ℓ born hb j τ e => by
    obtain ⟨u, D, ω, κ, cφ, cρ, fin, V⟩ := view k hk
    exact rec_in hW R.place ((V.term j).2.2 τ e) hM hb
  intro k
  induction k with
  | zero =>
    intro _
    have e : r.qplay (theAsker A) 0 = ⟨W.n, (rootT W.n r.G.N.S).val, (scanT W.n (rootT W.n r.G.N.S).val 0 true (A.view (r.gplay A 0)) (A.view (r.gplay A 0)) (A.view (r.gplay A 0)).all.val .nil).val, [], 0, 0⟩ := by
      rw [← hn]; rfl
    rw [e]
    exact ⟨le_rfl, le_rfl, ⟨by dsimp only; omega, hℓ, Nat.zero_le _, Nat.zero_le _⟩, scan_in (recs 0 (Nat.zero_le _) (Nat.zero_le _)) _ trivial, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨c1, c2, ⟨a1, a2, a3, a4⟩, a5, a6⟩ := ih (by omega)
    obtain ⟨⟨d, c⟩, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem hk⟩
    have e : r.qplay (theAsker A) (k + 1) = ((theAsker A).act (r.qplay (theAsker A) k) (r.gplay A k) (r.gplay A (k + 1)) d c).val := by rw [Life.qplay, hc]
    rw [e]
    generalize r.qplay (theAsker A) k = q at c1 c2 a1 a2 a3 a4 a5 a6
    cases c with
    | event v => exact ⟨by show q.count ≤ _; omega, Nat.succ_le_succ c2, ⟨a1, a2, a3, by show q.cnt + 1 ≤ _; omega⟩, a5, a6⟩
    | finish =>
      refine ⟨Nat.succ_le_succ c1, by show q.cnt ≤ _; omega, ⟨a1, a2, by show q.count + 1 ≤ _; omega, a4⟩, scan_in (recs (k + 1) hk a3) _ a5, fun s hs => ?_⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact num (k + 1) hk
      · exact a6 s hs
    | renew =>
      by_cases big : q.ℓ ≤ q.cnt
      · have e2 : ((theAsker A).act q (r.gplay A k) (r.gplay A (k + 1)) d .renew).val =
            { q with tab := (scanT q.n q.ℓ 0 true (A.view (r.gplay A k)) (A.view (r.gplay A (k + 1))) (A.view (r.gplay A (k + 1))).all.val .nil).val, hist := [], count := 0, cnt := 0 } := by
          simp only [theAsker, val_bind, val_ite, big, if_true]; rfl
        rw [e2]
        exact ⟨Nat.zero_le _, Nat.zero_le _, ⟨a1, a2, Nat.zero_le _, Nat.zero_le _⟩, scan_in (recs (k + 1) hk (Nat.zero_le _)) _ trivial, by simp⟩
      · have e2 : ((theAsker A).act q (r.gplay A k) (r.gplay A (k + 1)) d .renew).val =
            { q with tab := (scanT q.n q.ℓ q.count false (A.view (r.gplay A k)) (A.view (r.gplay A (k + 1))) (A.view (r.gplay A (k + 1))).all.val q.tab).val } := by
          simp only [theAsker, val_bind, val_ite, big, if_false]; rfl
        rw [e2]
        exact ⟨by show q.count ≤ _; omega, by show q.cnt ≤ _; omega, ⟨a1, a2, a3, a4⟩, scan_in (recs (k + 1) hk a3) _ a5, a6⟩

end RangeLIS.Short.Query
