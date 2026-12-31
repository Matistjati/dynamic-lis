import RangeLIS.Curve.ETopDefs
import RangeLIS.PaperText.EAnswersRun

/-!
# The whole structure, part 2: the slots, the points, and the list for a new group

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.

* `Shown f P`: the points `P` are what the slots `f` hold; `shown_start`, `shown_act`: at the start, and after one event.
* `pointsT_spec`: the list of these points by slots; **`openT_spec`**: a new group is built exactly as in `rootScript`, for `X + 1` steps more.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open Steps
open RangeLIS.Gap (slotN)
open RangeLIS.BelowHalf (Phase Slots Proper buildS)
open RangeLIS.PaperText.Below (InGrid ptsAt)
open RangeLIS.PaperText.Below.Whole (toEv fileAt file_facts)
open RangeLIS.PaperText.E (arr gridPts)
open RangeLIS.Curve.Ind

/-- The points `P` are the contents of the slots `f`. -/
def Shown (f : Slots) (P : Finset PaperText.Below.Pt) : Prop := ∀ d, d ∈ P ↔ ∃ i p : ℕ, f[i]? = some (some p) ∧ d = ((i : ℤ) + 1, (p : ℤ) + 1)

theorem shown_start {n : ℕ} (hn : 1 ≤ n) (A : ℕ → ℤ) : Shown (buildS (arr n A)).val.slots (gridPts n (slotN n) (PaperText.E.cont (fileAt n A []).slots)) := fun d => by
  have hs := ((file_facts hn A).2 [] fun _ h => by cases h).1.1
  rw [PaperText.E.mem_gridPts hs]
  constructor
  · rintro ⟨j, h, e, rfl⟩
    obtain ⟨i, p, rfl, rfl, g⟩ := PaperText.E.cont_some.1 e
    exact ⟨i, p, g, by push_cast; rfl⟩
  · rintro ⟨i, p, g, rfl⟩
    exact ⟨i + 1, p + 1, PaperText.E.cont_some.2 ⟨i, p, rfl, rfl, g⟩, by push_cast; rfl⟩

/-- **One event.** -/
theorem shown_act {f : Slots} {P : Finset PaperText.Below.Pt} {n : ℕ} {z : Phase} (h : Shown f P) (hz : z.Ok n f) : Shown (Phase.act f z) ((toEv (PaperText.E.ev z)).app P) := fun d => by
  obtain ⟨k, q, b⟩ := z
  have hk : k < f.length := PaperText.E.ok_lt hz
  have get : ∀ i, (Phase.act f ⟨k, q, b⟩)[i]? = if k = i then some (if b then some q else none) else f[i]? := fun i => by
    unfold Phase.act; rw [List.getElem?_set]; dsimp only
    by_cases e : k = i
    · subst e; rw [if_pos rfl, if_pos rfl, if_pos hk]
    · rw [if_neg e, if_neg e]
  have ec : (toEv (PaperText.E.ev ⟨k, q, b⟩)).c = ((k : ℤ) + 1, (q : ℤ) + 1) := by unfold toEv PaperText.E.ev; push_cast; rfl
  have ei : (toEv (PaperText.E.ev ⟨k, q, b⟩)).ins = b := rfl
  unfold PaperText.Below.Ev.app
  rw [ec, ei]
  cases b with
  | true =>
    have hz : f[k]? = some none := hz.1
    simp only [if_true] at get
    simp only [if_true, Finset.mem_insert, h d]
    constructor
    · rintro (rfl | ⟨i, p, g, rfl⟩)
      · exact ⟨k, q, by rw [get, if_pos rfl], rfl⟩
      · have : k ≠ i := fun e => by rw [← e, hz] at g; cases g
        exact ⟨i, p, by rw [get, if_neg this]; exact g, rfl⟩
    · rintro ⟨i, p, g, rfl⟩
      rw [get] at g
      split_ifs at g with e
      · simp only [Option.some.injEq] at g; subst e; subst g; exact Or.inl rfl
      · exact Or.inr ⟨i, p, g, rfl⟩
  | false =>
    have hz : f[k]? = some (some q) := hz
    simp only [Bool.false_eq_true, if_false] at get
    simp only [Bool.false_eq_true, if_false, Finset.mem_erase, h d]
    constructor
    · rintro ⟨ne, i, p, g, rfl⟩
      have : k ≠ i := fun e => by rw [← e, hz] at g; cases g; subst e; exact ne rfl
      exact ⟨i, p, by rw [get, if_neg this]; exact g, rfl⟩
    · rintro ⟨i, p, g, rfl⟩
      rw [get] at g
      split_ifs at g with e
      · cases g
      · exact ⟨fun e' => e (by have := congrArg Prod.fst e'; dsimp only at this; omega), i, p, g, rfl⟩

theorem getD_list (M : Array (Option ℕ)) (k p : ℕ) : M.getD k none = some p ↔ M.toList[k]? = some (some p) := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList]
  cases M.toList[k]? with
  | none => simp
  | some x => simp

/-- **The walk through the slots.** -/
theorem pointsT_spec (M : Array (Option ℕ)) : ∀ (k : ℕ) (acc : List PaperText.Below.Pt), (pointsT M k acc).cost = k + 1 ∧ ∃ L : List PaperText.Below.Pt, (pointsT M k acc).val = L ++ acc ∧
    (∀ d, d ∈ L ↔ ∃ i p : ℕ, i < k ∧ M.toList[i]? = some (some p) ∧ d = ((i : ℤ) + 1, (p : ℤ) + 1)) ∧ L.Pairwise fun c c' => c.1 < c'.1
  | 0, acc => ⟨rfl, [], rfl, fun d => by simp, .nil⟩
  | k + 1, acc => by
    cases hk : M.getD k none with
    | none =>
      obtain ⟨c, L, v, m, s⟩ := pointsT_spec M k acc
      refine ⟨by simp only [pointsT, cost_bind, cost_tick, hk, c]; omega, L, by simp only [pointsT, val_bind, hk]; exact v, fun d => (m d).trans ⟨?_, ?_⟩, s⟩
      · rintro ⟨i, p, h, g⟩; exact ⟨i, p, by omega, g⟩
      · rintro ⟨i, p, h, g, e⟩
        refine ⟨i, p, lt_of_le_of_ne (by omega) fun e' => ?_, g, e⟩
        subst e'; rw [(getD_list M i p).2 g] at hk; cases hk
    | some q =>
      obtain ⟨c, L, v, m, s⟩ := pointsT_spec M k (((k : ℤ) + 1, (q : ℤ) + 1) :: acc)
      refine ⟨by simp only [pointsT, cost_bind, cost_tick, hk, c]; omega, L ++ [((k : ℤ) + 1, (q : ℤ) + 1)], by simp only [pointsT, val_bind, hk, v, List.append_assoc]; rfl, fun d => ?_, ?_⟩
      · rw [List.mem_append, List.mem_singleton, m d]
        constructor
        · rintro (⟨i, p, h, g⟩ | rfl)
          · exact ⟨i, p, by omega, g⟩
          · exact ⟨k, q, by omega, (getD_list M k q).1 hk, rfl⟩
        · rintro ⟨i, p, h, g, e⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
          · exact Or.inl ⟨i, p, h, g, e⟩
          · rw [(getD_list M i p).2 g] at hk; cases hk; exact Or.inr e
      · rw [List.pairwise_append]
        refine ⟨s, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
        obtain ⟨i, p, h, -, rfl⟩ := (m x).1 hx
        rw [List.mem_singleton.1 hy]
        dsimp only; omega

/-- Two lists by slots with the same points are equal. -/
theorem list_eq {L L' : List PaperText.Below.Pt} (h : L.Pairwise fun c c' => c.1 < c'.1) (h' : L'.Pairwise fun c c' => c.1 < c'.1) (e : ∀ c, c ∈ L ↔ c ∈ L') : L = L' := by
  have irr : ∀ c : PaperText.Below.Pt, ¬ c.1 < c.1 := fun c => lt_irrefl _
  have n1 : L.Nodup := h.imp fun {a b} k e => by rw [e] at k; exact irr _ k
  have n2 : L'.Nodup := h'.imp fun {a b} k e => by rw [e] at k; exact irr _ k
  exact ((List.perm_ext_iff_of_nodup n1 n2).2 e).eq_of_pairwise (fun a b _ _ k k' => absurd (k.trans k') (irr _)) h h'

/-- **A new group at the date `k E`** is built as the root of the epoch `k`. -/
theorem openT_spec (A : Maker) {W : Truth} {B E k : ℕ} (hW : W.Ok B) (hk : (k + 1) * E ≤ W.es.length) {M : Array (Option ℕ)} (hM : Shown M.toList (ptsAt W.X W.n W.P W.es false (k * E)))
    (grid : InGrid W.X W.n (ptsAt W.X W.n W.P W.es false (k * E))) : let r := rootScript A W E k
    (openT A W.seed M (k * E)).val = (A.birth W.seed r.I r.Z).val ∧ (openT A W.seed M (k * E)).cost = M.size + 1 + (A.birth W.seed r.I r.Z).cost := by
  intro r
  obtain ⟨c, L, v, m, s⟩ := pointsT_spec M M.size []
  obtain ⟨l1, l2⟩ := (root_right (A := A) (Z := ⟨fun _ _ => ⟨⟨0, 0, fun _ => 0, fun _ => [], fun _ _ _ => 0⟩, fun _ => ∅, fun _ => 0, fun _ => 0, fun _ => False, fun _ _ _ _ => False⟩, fun _ _ _ _ => False⟩) (κ₀ := 0) hW hk 0).list
  have e : L = r.Z := list_eq s l2 fun d => by
    rw [m d, l1 d]
    have : d ∈ (rootPlace W (k * E)).pop W (k * E) ↔ d ∈ ptsAt W.X W.n W.P W.es false (k * E) := by
      unfold Place.pop Place.file rootPlace
      rw [Finset.mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h, by have := grid d h; dsimp only; omega⟩⟩
    exact Iff.trans ⟨fun ⟨i, p, _, g⟩ => ⟨i, p, g⟩, fun ⟨i, p, g, e⟩ => ⟨i, p, by have := (List.getElem?_eq_some_iff.1 g).1; rwa [Array.length_toList] at this, g, e⟩⟩ ((hM d).symm.trans this.symm)
  rw [List.append_nil] at v
  simp only [openT, val_bind, cost_bind, c, v, e]
  exact ⟨rfl, rfl⟩

end RangeLIS.Curve.Top
