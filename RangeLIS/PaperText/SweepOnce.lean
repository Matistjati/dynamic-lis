import RangeLIS.PaperText.SweepVals
import RangeLIS.PaperText.UniformNums

/-!
# At most one assignment for each position

**Paper**, `lem:sweeps`: "at most one for each position". The program of the sweeps writes two pages after every move, so it may write a position several times. Here a list of assignments becomes one with the same effect in which every position occurs once: the assignments are put into a binary tree (`Tr`, a digit of the position, the last
one first, at each level), where a later one replaces an earlier one, and then the tree is read.

| | |
|---|---|
| `onceS d ms` | the program, for positions below `2^d` |
| `onceS_spec` | the same effect on every array; positions pairwise different; not longer; every assignment is one of `ms` |
| `onceS_cost` | at most `(3d+2)·ms.length + 2` steps |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

/-- A binary tree with values at depth `d`. -/
inductive Tr (β : Type) where
  | nil : Tr β
  | leaf : β → Tr β
  | node : Tr β → Tr β → Tr β

namespace Tr
variable {β : Type}

def left : Tr β → Tr β
  | node l _ => l
  | _ => nil
def right : Tr β → Tr β
  | node _ r => r
  | _ => nil

/-- Write `v` at position `k`. -/
def put : ℕ → ℕ → β → Tr β → Steps (Tr β)
  | 0, _, v, _ => do tick; return leaf v
  | d + 1, k, v, t => do
    tick
    if k % 2 = 0 then
      let l ← put d (k / 2) v t.left
      return node l t.right
    else
      let r ← put d (k / 2) v t.right
      return node t.left r

/-- The value at position `k`. -/
def get : ℕ → ℕ → Tr β → Option β
  | 0, _, leaf v => some v
  | 0, _, _ => none
  | d + 1, k, t => if k % 2 = 0 then get d (k / 2) t.left else get d (k / 2) t.right

/-- All positions `off + st·k` with their values, in front of `acc`. -/
def flat : ℕ → ℕ → ℕ → Tr β → List (ℕ × β) → Steps (List (ℕ × β))
  | _, _, _, nil, acc => do tick; return acc
  | 0, off, _, leaf v, acc => do tick; return (off, v) :: acc
  | 0, _, _, node _ _, acc => do tick; return acc
  | _ + 1, _, _, leaf _, acc => do tick; return acc
  | d + 1, off, st, node l r, acc => do
    tick
    let a ← flat d (off + st) (st + st) r acc
    flat d off (st + st) l a

/-- The same as a list. -/
def lst : ℕ → Tr β → List (ℕ × β)
  | 0, leaf v => [(0, v)]
  | 0, _ => []
  | d + 1, node l r => (lst d l).map (fun m => (2 * m.1, m.2)) ++ (lst d r).map (fun m => (2 * m.1 + 1, m.2))
  | _ + 1, _ => []

theorem get_nil : ∀ d k, get d k (nil : Tr β) = none
  | 0, _ => rfl
  | d + 1, k => by unfold get; simp only [left, right, get_nil d, ite_self]

theorem get_put : ∀ (d k k' : ℕ) (v : β) (t : Tr β), k < 2 ^ d → k' < 2 ^ d → get d k' (put d k v t).val = if k' = k then some v else get d k' t
  | 0, k, k', v, t, h, h' => by
    rw [pow_zero] at h h'
    rw [if_pos (by omega)]; rfl
  | d + 1, k, k', v, t, h, h' => by
    rw [pow_succ] at h h'
    unfold put get
    by_cases q : k % 2 = 0 <;> by_cases q' : k' % 2 = 0 <;> simp only [val_bind, val_pure, if_pos, if_neg, q, q', not_false_eq_true, left, right]
    · rw [get_put d _ _ v _ (by omega) (by omega)]
      by_cases e : k' = k
      · rw [if_pos e, if_pos (by rw [e])]
      · rw [if_neg e, if_neg (by omega)]
    · rw [if_neg (by omega)]
    · rw [if_neg (by omega)]
    · rw [get_put d _ _ v _ (by omega) (by omega)]
      by_cases e : k' = k
      · rw [if_pos e, if_pos (by rw [e])]
      · rw [if_neg e, if_neg (by omega)]

theorem mem_lst : ∀ (d : ℕ) (t : Tr β) (k : ℕ) (v : β), (k, v) ∈ lst d t ↔ k < 2 ^ d ∧ get d k t = some v
  | 0, nil, k, v => by simp [lst, get]
  | 0, leaf w, k, v => by simp [lst, get, eq_comm]
  | 0, node l r, k, v => by simp [lst, get]
  | d + 1, nil, k, v => by simp [lst, get_nil]
  | d + 1, leaf w, k, v => by unfold get; simp [lst, left, right, get_nil]
  | d + 1, node l r, k, v => by
    unfold get
    simp only [lst, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists, left, right, pow_succ]
    constructor
    · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩) <;> obtain ⟨h1, h2⟩ := (mem_lst d _ _ _).1 h
      · exact ⟨by omega, by rw [if_pos (by omega), show 2 * a / 2 = a by omega]; exact h2⟩
      · exact ⟨by omega, by rw [if_neg (by omega), show (2 * a + 1) / 2 = a by omega]; exact h2⟩
    · rintro ⟨h1, h2⟩
      split_ifs at h2 with q
      · exact .inl ⟨k / 2, v, (mem_lst d _ _ _).2 ⟨by omega, h2⟩, by omega, rfl⟩
      · exact .inr ⟨k / 2, v, (mem_lst d _ _ _).2 ⟨by omega, h2⟩, by omega, rfl⟩

theorem lst_nodup : ∀ (d : ℕ) (t : Tr β), ((lst d t).map Prod.fst).Nodup
  | 0, nil => by simp [lst]
  | 0, leaf w => by simp [lst]
  | 0, node l r => by simp [lst]
  | d + 1, nil => by simp [lst]
  | d + 1, leaf w => by simp [lst]
  | d + 1, node l r => by
    have a : ((lst d l).map fun m => (2 * m.1, m.2)).map Prod.fst = ((lst d l).map Prod.fst).map (2 * ·) := by simp only [List.map_map]; rfl
    have b : ((lst d r).map fun m => (2 * m.1 + 1, m.2)).map Prod.fst = ((lst d r).map Prod.fst).map (2 * · + 1) := by simp only [List.map_map]; rfl
    rw [lst, List.map_append, a, b, List.nodup_append]
    refine ⟨(lst_nodup d l).map fun x y h => by omega, (lst_nodup d r).map fun x y h => by omega, fun x hx y hy e => ?_⟩
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy
    omega

theorem flat_val : ∀ (d off st : ℕ) (t : Tr β) (acc : List (ℕ × β)), (flat d off st t acc).val = (lst d t).map (fun m => (off + st * m.1, m.2)) ++ acc
  | 0, _, _, nil, _ => by simp [flat, lst]
  | _ + 1, _, _, nil, _ => by simp [flat, lst]
  | 0, _, _, leaf _, _ => by simp [flat, lst]
  | 0, _, _, node _ _, _ => by simp [flat, lst]
  | _ + 1, _, _, leaf _, _ => by simp [flat, lst]
  | d + 1, off, st, node l r, acc => by
    simp only [flat, val_bind, flat_val d, lst, List.map_append, List.map_map, List.append_assoc]
    congr 1
    · exact List.map_congr_left fun m _ => by simp only [Function.comp]; congr 1; ring
    · congr 1
      exact List.map_congr_left fun m _ => by simp only [Function.comp]; congr 1; ring

/-- The steps of `flat`. -/
def nodes : ℕ → Tr β → ℕ
  | d + 1, node l r => 1 + (nodes d r + nodes d l)
  | _, _ => 1

theorem flat_cost : ∀ (d off st : ℕ) (t : Tr β) (acc : List (ℕ × β)), (flat d off st t acc).cost = nodes d t
  | 0, _, _, nil, _ => by simp [flat, nodes]
  | _ + 1, _, _, nil, _ => by simp [flat, nodes]
  | 0, _, _, leaf _, _ => by simp [flat, nodes]
  | 0, _, _, node _ _, _ => by simp [flat, nodes]
  | _ + 1, _, _, leaf _, _ => by simp [flat, nodes]
  | d + 1, off, st, node l r, acc => by simp only [flat, cost_bind, cost_tick, flat_cost d, nodes]

theorem nodes_nil : ∀ d, nodes d (nil : Tr β) = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem put_cost : ∀ (d k : ℕ) (v : β) (t : Tr β), (put d k v t).cost = d + 1
  | 0, _, _, _ => rfl
  | d + 1, k, v, t => by unfold put; split_ifs <;> simp only [cost_bind, cost_tick, cost_pure, put_cost d] <;> omega

theorem put_size : ∀ (d k : ℕ) (v : β) (t : Tr β), nodes d (put d k v t).val ≤ nodes d t + 2 * d ∧ (lst d (put d k v t).val).length ≤ (lst d t).length + 1
  | 0, _, v, t => by constructor <;> cases t <;> simp [put, nodes, lst]
  | d + 1, k, v, t => by
    have a : 1 + (nodes d t.right + nodes d t.left) ≤ nodes (d + 1) t + 2 ∧ (lst d t.left).length + (lst d t.right).length ≤ (lst (d + 1) t).length := by
      cases t <;> simp [left, right, nodes, nodes_nil, lst]
      all_goals cases d <;> simp [lst]
    have l := put_size d (k / 2) v t.left
    have r := put_size d (k / 2) v t.right
    unfold put
    split_ifs <;> simp only [val_bind, val_pure, nodes, lst, List.length_append, List.length_map] <;> constructor <;> omega

end Tr

/-- All assignments, one after the other. -/
def putsT {β : Type} (d : ℕ) : List (ℕ × β) → Tr β → Steps (Tr β)
  | [], t => do tick; return t
  | m :: ms, t => do
    tick
    let t ← Tr.put d m.1 m.2 t
    putsT d ms t

/-- **Each position once**, with its last value. -/
def onceS (d : ℕ) (ms : Moves) : Steps Moves := do
  let t ← putsT d ms .nil
  t.flat d 0 1 []

theorem onceS_val (d : ℕ) (ms : Moves) : (onceS d ms).val = (putsT d ms .nil).val.lst d := by
  simp only [onceS, val_bind, Tr.flat_val, List.append_nil, Nat.zero_add, Nat.one_mul]; exact List.map_id _

theorem putsT_size {β : Type} (d : ℕ) : ∀ (ms : List (ℕ × β)) (t : Tr β), (putsT d ms t).cost = (d + 2) * ms.length + 1 ∧ (putsT d ms t).val.nodes d ≤ t.nodes d + 2 * d * ms.length ∧
    ((putsT d ms t).val.lst d).length ≤ (t.lst d).length + ms.length
  | [], t => by simp [putsT]
  | m :: ms, t => by
    obtain ⟨h1, h2, h3⟩ := putsT_size d ms (Tr.put d m.1 m.2 t).val
    obtain ⟨g1, g2⟩ := Tr.put_size d m.1 m.2 t
    simp only [putsT, val_bind, cost_bind, cost_tick, Tr.put_cost, List.length_cons, h1]
    refine ⟨by ring, h2.trans ?_, by omega⟩
    rw [Nat.mul_succ]; omega

theorem onceS_cost (d : ℕ) (ms : Moves) : (onceS d ms).cost ≤ (3 * d + 2) * ms.length + 2 ∧ (onceS d ms).val.length ≤ ms.length := by
  obtain ⟨h1, h2, h3⟩ := putsT_size d ms .nil
  rw [Tr.nodes_nil] at h2
  refine ⟨?_, by rw [onceS_val]; refine h3.trans ?_; cases d <;> simp [Tr.lst]⟩
  simp only [onceS, cost_bind, Tr.flat_cost, h1]
  calc _ ≤ (d + 2) * ms.length + 1 + (1 + 2 * d * ms.length) := Nat.add_le_add_left h2 _
    _ = _ := by ring

/-- The array `b` is `a` with the values of `t` written over it. -/
def Over (d : ℕ) (t : Tr (Option ℤ)) (a b : List (Option ℤ)) : Prop := b.length = a.length ∧ ∀ p < a.length, b[p]? = match t.get d p with
  | some v => some (XGap.cell v)
  | none => a[p]?

theorem putsT_over {d : ℕ} {a : List (Option ℤ)} (ha : a.length ≤ 2 ^ d) : ∀ (ms : Moves) (t : Tr (Option ℤ)) (b : List (Option ℤ)), (∀ m ∈ ms, m.1 < a.length) → Over d t a b →
    Over d (putsT d ms t).val a (opsApply b (ms.map XGap.readM))
  | [], _, _, _, h => h
  | m :: ms, t, b, hm, h => by
    have h0 := hm m (List.mem_cons_self ..)
    refine putsT_over ha ms _ (b.set m.1 (XGap.cell m.2)) (fun x hx => hm x (List.mem_cons_of_mem _ hx)) ⟨by rw [List.length_set]; exact h.1, fun p hp => ?_⟩
    rw [Tr.get_put d _ _ _ _ (h0.trans_le ha) (hp.trans_le ha), List.getElem?_set]
    by_cases e : p = m.1
    · subst e; rw [if_pos rfl, if_pos rfl, if_pos (h.1 ▸ hp)]
    · rw [if_neg (Ne.symm e), if_neg e]; exact h.2 p hp

theorem putsT_get {β : Type} {d : ℕ} {V : ℕ → β → Prop} : ∀ (ms : List (ℕ × β)) (t : Tr β), (∀ m ∈ ms, m.1 < 2 ^ d ∧ V m.1 m.2) → (∀ k < 2 ^ d, ∀ v, t.get d k = some v → V k v) → ∀ k < 2 ^ d, ∀ v, (putsT d ms t).val.get d k = some v → V k v
  | [], _, _, h => h
  | m :: ms, t, hm, h => putsT_get ms _ (fun x hx => hm x (List.mem_cons_of_mem _ hx)) fun k hk v hv => by
    obtain ⟨m1, m2⟩ := hm m (List.mem_cons_self ..)
    rw [Tr.get_put d _ _ _ _ m1 hk] at hv
    split_ifs at hv with e
    · subst e; cases hv; exact m2
    · exact h k hk v hv

/-- Assignments to different positions, in any order. -/
theorem ops_nodup : ∀ (ms : Moves) (b : List (Option ℤ)), (ms.map Prod.fst).Nodup → ∀ p, (opsApply b (ms.map XGap.readM)).length = b.length ∧ ((∀ v, (p, v) ∉ ms) → (opsApply b (ms.map XGap.readM))[p]? = b[p]?) ∧
    ∀ v, (p, v) ∈ ms → p < b.length → (opsApply b (ms.map XGap.readM))[p]? = some (XGap.cell v)
  | [], b, _, p => ⟨rfl, fun _ => rfl, fun _ h => by cases h⟩
  | m :: ms, b, hn, p => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 (List.map_cons .. ▸ hn)
    obtain ⟨h1, h2, h3⟩ := ops_nodup ms (b.set m.1 (XGap.cell m.2)) n2 p
    rw [List.length_set] at h1 h3
    refine ⟨h1, fun h => (h2 fun v hv => h v (List.mem_cons_of_mem _ hv)).trans (List.getElem?_set_ne fun e => h m.2 (by rw [← e]; exact List.mem_cons_self ..)), fun v hv hp => ?_⟩
    rcases List.mem_cons.1 hv with e | hv
    · subst e
      refine (h2 fun w hw => n1 (List.mem_map.2 ⟨_, hw, rfl⟩)).trans ?_
      rw [List.getElem?_set, if_pos rfl, if_pos hp]
    · exact h3 v hv hp

/-- **`onceS`** has the effect of `ms`, writes every position at most once, and only with a value that `ms` writes there. -/
theorem onceS_spec {d : ℕ} {a : List (Option ℤ)} (ha : a.length ≤ 2 ^ d) {ms : Moves} (hm : ∀ m ∈ ms, m.1 < a.length) :
    opsApply a ((onceS d ms).val.map XGap.readM) = opsApply a (ms.map XGap.readM) ∧ ((onceS d ms).val.map Prod.fst).Nodup ∧ ∀ m ∈ (onceS d ms).val, m ∈ ms := by
  have sub : ∀ m ∈ (onceS d ms).val, m ∈ ms := fun m h => by
    rw [onceS_val] at h
    obtain ⟨h1, h2⟩ := (Tr.mem_lst d _ m.1 m.2).1 h
    exact putsT_get (V := fun k v => (k, v) ∈ ms) ms .nil (fun x hx => ⟨(hm x hx).trans_le ha, hx⟩) (fun k _ v hv => by rw [Tr.get_nil] at hv; cases hv) _ h1 _ h2
  have nd : ((onceS d ms).val.map Prod.fst).Nodup := by rw [onceS_val]; exact Tr.lst_nodup d _
  refine ⟨?_, nd, sub⟩
  obtain ⟨o1, o2⟩ := putsT_over ha ms .nil a hm ⟨rfl, fun p _ => by rw [Tr.get_nil]⟩
  refine List.ext_getElem? fun p => ?_
  obtain ⟨n1, n2, n3⟩ := ops_nodup (onceS d ms).val a nd p
  by_cases hp : p < a.length
  · rw [o2 p hp]
    rcases e : (putsT d ms .nil).val.get d p with _ | v
    · exact n2 fun v hv => by rw [onceS_val] at hv; rw [((Tr.mem_lst d _ _ _).1 hv).2] at e; cases e
    · exact n3 v (by rw [onceS_val]; exact (Tr.mem_lst d _ _ _).2 ⟨hp.trans_le ha, e⟩) hp
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end RangeLIS.PaperText.Sweep

#print axioms RangeLIS.PaperText.Sweep.onceS_spec
#print axioms RangeLIS.PaperText.Sweep.onceS_cost
