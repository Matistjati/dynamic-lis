import RangeLIS.Curve.OCrossDefs

/-!
# Tables that hold a list

**Paper:** `lem:low-step`.

`Rep T c L`: the table `T` with the places `0 … c` holds the list `L` at its first places.  `allT`, `fillT`, reading, writing and appending.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Store (Table tableGood)
open DynLIS.CubeOuter (Price lg)

variable {α : Type} {T : Table α} {c n k : ℕ} {L R : List α} {x : α}

/-- The price of one access. -/
noncomputable def tp (n : ℕ) : ℕ := tableGood.1.unit n 0

structure Rep (T : Table α) (c : ℕ) (L : List α) : Prop where
  len : L.length ≤ c + 1
  is : Table.Is 0 c T fun i => L[i.toNat]?

theorem Table.Is.congr {lo hi : ℤ} {F G : ℤ → Option α} (h : Table.Is lo hi T F) (e : ∀ i, lo ≤ i → i ≤ hi → F i = G i) : Table.Is lo hi T G :=
  ⟨h.lo_eq, h.hi_eq, h.wide, h.small, h.ok, h.dep, fun i a b => (h.val i a b).trans (e i a b)⟩

theorem rep_start (hc : c ≤ n) : Rep (Table.start (α := α) 0 c).val c [] ∧ (Table.start (α := α) 0 c).cost ≤ tp n := by
  obtain ⟨a, b⟩ := (tableGood.2 α n 0 c (by omega) (by omega)).1
  exact ⟨⟨Nat.zero_le _, a⟩, b⟩

theorem Rep.get (h : Rep T c L) (hc : c ≤ n) (hk : k ≤ c) : (T.get k).val = L[k]? ∧ (T.get k).cost ≤ tp n := by
  obtain ⟨a, b⟩ := ((tableGood.2 α n 0 c (by omega) (by omega)).2 T _ h.is k (by omega) (by omega)).1
  exact ⟨by simpa using a, b⟩

theorem Rep.push (h : Rep T c L) (hc : c ≤ n) (hk : L.length ≤ c) (x : α) : Rep (T.put L.length x).val c (L ++ [x]) ∧ (T.put L.length x).cost ≤ tp n := by
  obtain ⟨a, b⟩ := ((tableGood.2 α n 0 c (by omega) (by omega)).2 T _ h.is L.length (by omega) (by omega)).2 x
  refine ⟨⟨by simp; omega, Table.Is.congr a fun i i1 i2 => ?_⟩, b⟩
  split_ifs with e
  · subst e; simp
  · rcases Nat.lt_or_ge i.toNat L.length with l | l
    · rw [List.getElem?_append_left l]
    · rw [List.getElem?_eq_none l, List.getElem?_eq_none (by simp; omega)]

theorem Rep.set (h : Rep T c L) (hc : c ≤ n) (hk : k < L.length) (x : α) : Rep (T.put k x).val c (L.set k x) ∧ (T.put k x).cost ≤ tp n := by
  have := h.len
  obtain ⟨a, b⟩ := ((tableGood.2 α n 0 c (by omega) (by omega)).2 T _ h.is k (by omega) (by omega)).2 x
  refine ⟨⟨by simpa using h.len, Table.Is.congr a fun i i1 i2 => ?_⟩, b⟩
  split_ifs with e
  · subst e; simp [hk]
  · rw [List.getElem?_set_ne (by omega)]

theorem allT_spec (h : Rep T c L) (hc : c ≤ n) : ∀ (k : ℕ) (A : List α), k ≤ L.length → (allT T k A).val = L.take k ++ A ∧ (allT T k A).cost ≤ (tp n + 1) * (k + 1)
  | 0, A, _ => ⟨by simp [allT], by simp [allT]⟩
  | k + 1, A, hk => by
    have := h.len
    obtain ⟨a, b⟩ := h.get hc (k := k) (by omega)
    obtain ⟨a', b'⟩ := allT_spec h hc k (L[k] :: A) (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at a
    constructor
    · simp only [allT, val_bind, a, a']; rw [List.take_succ_eq_append_getElem (by omega), List.append_assoc]; rfl
    · simp only [allT, cost_bind, a, cost_tick]
      calc _ ≤ 1 + (tp n + (tp n + 1) * (k + 1)) := by omega
        _ = _ := by ring

theorem all_spec (h : Rep T c L) (hc : c ≤ n) (hk : k = L.length) : (allT T k []).val = L ∧ (allT T k []).cost ≤ (tp n + 1) * (L.length + 1) := by
  subst hk; simpa using allT_spec h hc _ [] le_rfl

theorem fillT_spec (hc : c ≤ n) : ∀ (R L : List α) (T : Table α), Rep T c L → L.length + R.length ≤ c + 1 → Rep (fillT L.length R T).val c (L ++ R) ∧ (fillT L.length R T).cost ≤ (tp n + 1) * (R.length + 1)
  | [], L, T, h, _ => ⟨by simpa [fillT] using h, by simp [fillT]⟩
  | x :: R, L, T, h, hl => by
    rw [List.length_cons] at hl
    obtain ⟨a, b⟩ := h.push hc (by omega) x
    obtain ⟨a', b'⟩ := fillT_spec hc R (L ++ [x]) _ a (by simp; omega)
    have e : (L ++ [x]).length = L.length + 1 := by simp
    rw [e] at a' b'
    constructor
    · simp only [fillT, val_bind]; simpa using a'
    · simp only [fillT, cost_bind, cost_tick, List.length_cons]
      calc _ ≤ 1 + (tp n + (tp n + 1) * (R.length + 1)) := by omega
        _ = _ := by ring

theorem fill_spec (hc : c ≤ n) (R : List α) (hl : R.length ≤ c + 1) {T : Table α} (h : Rep T c []) : Rep (fillT 0 R T).val c R ∧ (fillT 0 R T).cost ≤ (tp n + 1) * (R.length + 1) := by
  simpa using fillT_spec hc R [] T h (by simpa using hl)

/-- The numbers of the members of a list. -/
theorem numT_spec : ∀ (L : List α) (k : ℕ), (numT k L).val = (List.range' k L.length).zip L ∧ (numT k L).cost = L.length + 1
  | [], k => by simp [numT]
  | x :: L, k => by
    obtain ⟨a, b⟩ := numT_spec L (k + 1)
    constructor
    · simp only [numT, val_bind, val_pure, a, List.length_cons, List.range'_succ, List.zip_cons_cons]
    · simp only [numT, cost_bind, cost_tick, cost_pure, b, List.length_cons]; omega

end RangeLIS.Curve.Low
