module

public import RangeLIS.CubeOuter.EventTable

/-!
# The block before and after, and the reports (`bothS`)

`both_spec`: from a block that is right for the points `X`, `bothS` makes a block that is right for `X` and one that is right for `X'`, both
with a row for the value of the point, and one right report for each window that holds this value. The windows that do not hold it stay as they are.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O6

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps

variable {β π τ : Type} {M R : ℕ} {K : Kit β π τ M R} {tbl : β → List (Room π τ) → Prop} {P₂ P₃ P₄ : Price} {T c n κ : ℕ} {l r : ℤ}
  {Y X X' lo hi : Grid} {long : π → Sit → Prop} {short : τ → Sit → Prop} {ω : Tape (Shared.Scale M) R} {V : Finset ℤ} {D : ℤ → ℤ} {age : ℕ}
  {z : Point} {add : Bool} {s : β} {d : ℤ → Run ℤ}

/-- The hypotheses about the other parts and about the block. -/
structure Parts (K : Kit β π τ M R) (tbl : β → List (Room π τ) → Prop) (long : π → Sit → Prop) (short : τ → Sit → Prop) (P₂ P₃ P₄ : Price)
    (T n : ℕ) (l r : ℤ) : Prop where
  one : 1 ≤ T
  le : T ≤ M
  lr : l ≤ r
  width : (r - l).toNat ≤ M
  table : TableGood K.table tbl P₂ T M l r
  long : LongGood K.long K.half long P₃ T n l r
  short : ShortPartGood K.short short P₄ T n l r
  load : LoadStmt
  piv : PivotStmt

/-- The reports: right, one for each window that holds the value of the point. -/
structure Heard (Y lo hi : Grid) (z : Point) (l r : ℤ) (T c B : ℕ) (ω : Tape (Shared.Scale M) R) (reps : List Report) : Prop where
  told : ∀ ρ ∈ reps, Told T c l r ω Y lo hi B ρ
  win : ∀ ρ ∈ reps, ρ.win ∈ winsOf T M Y l r ∧ ρ.win.Holds z.2
  all : ∀ w ∈ winsOf T M Y l r, w.Holds z.2 → ∃ ρ ∈ reps, ρ.win = w
  nodup : (reps.map Report.win).Nodup
  few : reps.length ≤ 3 * lg M

/-- The rows after admission. -/
theorem rows_step (st : Step add X X' lo hi z l r) (h : HasRows V X l r) :
    HasRows (insert z.2 V) X l r ∧ HasRows (insert z.2 V) X' l r ∧ HasRows (insert z.2 V) hi l r := by
  have g := st.1
  have hhi : HasRows (insert z.2 V) hi l r := by
    intro x hx lx rx
    by_cases e : x = z
    · exact e ▸ Finset.mem_insert_self _ _
    refine Finset.mem_insert_of_mem ?_
    cases add
    · exact h x (by have : hi = X := st.2.2; exact this ▸ hx) lx rx
    · exact h x (by have : lo = X := st.2.1; rw [← this, g.eq]; exact (List.mem_erase_of_ne e).2 hx) lx rx
  have hlo : HasRows (insert z.2 V) lo l r := fun x hx => hhi x (List.mem_of_mem_erase (g.eq ▸ hx))
  cases add
  · exact ⟨by have : hi = X := st.2.2; exact this ▸ hhi, by have : lo = X' := st.2.1; exact this ▸ hlo, hhi⟩
  · exact ⟨by have : lo = X := st.2.1; exact this ▸ hlo, by have : hi = X' := st.2.2; exact this ▸ hhi, hhi⟩

/-- The steps of `bothS`; `G` bounds the number of windows, `N` the pivots of a layer with their weight. -/
def bothCost (P₂ P₃ P₄ : Price) (M R T n κ N : ℕ) : ℕ :=
  1 + P₂.unit M 0 + (3 * lg M + 1) + (((P₃.unit n κ * (T + 1) + 1) * R + P₄.unit n κ * (T + 1) + 2 + 1) * (3 * lg M) + 1) +
    (((P₃.unit n κ * N + 4) * R + P₄.unit n κ * (T + 2) + 5 + 1) * (3 * lg M) + 1) + 3 * (3 * lg M + 1) + 2 * (3 * lg M * (P₂.unit M 0 + 1) + 1)

theorem both_spec (hp : Parts K tbl long short P₂ P₃ P₄ T n l r) (hs : blockInv tbl long short T c l r ω s Y V D X age) (hd : Reads D d κ)
    (hf : Fit n z.2) (ha : age + 2 ≤ T) (st : Step add X X' lo hi z l r) :
    let b := bothS K s d z add
    blockInv tbl long short T c l r ω b.val.1 Y (insert z.2 V) D X (age + 2) ∧
      blockInv tbl long short T c l r ω b.val.2.1 Y (insert z.2 V) D X' (age + 2) ∧
      Heard Y lo hi z l r T c (P₄.unit n 0 * T) ω b.val.2.2 ∧ b.cost ≤ bothCost P₂ P₃ P₄ M R T n κ (4 * (c + 1) * (T + M / T)) := by
  obtain ⟨rs, ht, ⟨sY, sX, prof, rX, rY⟩, nd, ws, good⟩ := hs
  obtain ⟨hT, hM, lr, hw, hB, hL, hS, hLoad, hPiv⟩ := hp
  obtain ⟨hnd, hmem, hlen, nlen, ncost⟩ := hold_spec hB sY hT hM lr hw ht nd ws z.2
  have isWin : ∀ ρ ∈ rs, ρ.win ∈ winsOf T M Y l r := fun ρ h => by rw [← ws, List.mem_toFinset]; exact List.mem_map_of_mem h
  obtain ⟨rX₁, rX₂, _⟩ := rows_step st rX
  have rY₁ : HasRows (insert z.2 V) Y l r := fun x a b e => Finset.mem_insert_of_mem (rY x a b e)
  -- one window
  let a := fun ρ : Room π τ => (admitS K d z.2 ρ).val
  let e := fun ρ : Room π τ => (changeS K d z add (a ρ)).val
  have adm := fun ρ (h : ρ ∈ rs) (hy : ρ.win.Holds z.2) => admit_spec hT hL hS hd hf (by omega : age < T) (good ρ h) hy
  have chg := fun ρ (h : ρ ∈ rs) (hy : ρ.win.Holds z.2) => change_spec (N := 4 * (c + 1) * (T + M / T)) hT hL hS hd hf
    (by omega : age + 1 < T) (adm ρ h hy).2.1 st (by rw [(adm ρ h hy).1]; exact hy) (Finset.mem_insert_self _ _) (fun q ps li => by
      rw [(adm ρ h hy).1] at li ⊢; exact layer_cost sY hT lr hw hLoad hPiv (isWin ρ h) li)
  set hs := (K.table.near s z.2).val.filter fun ρ : Room π τ => holds ρ.win z.2 with hsd
  have far := fun ρ (h : ρ ∈ rs) => em (ρ.win.Holds z.2)
  -- the two tables
  have p₀ := puts_spec (K := K) hB sY hT hM lr hw (Q := Good long short T c l r ω Y (insert z.2 V) D X (age + 2))
    (hs.map fun ρ => (e ρ).1) s rs ht nd ws
    (fun ρ' h' => by
      obtain ⟨ρ, h, rfl⟩ := List.mem_map.1 h'
      obtain ⟨h, hy⟩ := (hmem ρ).1 h
      obtain ⟨w, g, _⟩ := chg ρ h hy
      exact ⟨g.mono (by omega), by rw [show (e ρ).1.win = _ from w.1, (adm ρ h hy).1]; exact List.mem_map_of_mem h⟩)
    fun ρ h => (far ρ h).elim (fun hy => .inr ⟨_, List.mem_map_of_mem ((hmem ρ).2 ⟨h, hy⟩), by
      rw [show (e ρ).1.win = _ from (chg ρ h hy).1.1, (adm ρ h hy).1]⟩) fun hy => .inl ((good_wide (good ρ h) hy).mono (by omega))
  have p₁ := puts_spec (K := K) hB sY hT hM lr hw (Q := Good long short T c l r ω Y (insert z.2 V) D X' (age + 2))
    (hs.map fun ρ => (e ρ).2.1) s rs ht nd ws
    (fun ρ' h' => by
      obtain ⟨ρ, h, rfl⟩ := List.mem_map.1 h'
      obtain ⟨h, hy⟩ := (hmem ρ).1 h
      obtain ⟨w, _, g, _⟩ := chg ρ h hy
      exact ⟨g, by rw [show (e ρ).2.1.win = _ from w.2.1, (adm ρ h hy).1]; exact List.mem_map_of_mem h⟩)
    fun ρ h => (far ρ h).elim (fun hy => .inr ⟨_, List.mem_map_of_mem ((hmem ρ).2 ⟨h, hy⟩), by
      rw [show (e ρ).2.1.win = _ from (chg ρ h hy).1.2.1, (adm ρ h hy).1]⟩) fun hy => .inl ((good_far hT hL hS (good ρ h) st hy).mono (by omega))
  have cA := cost_traverseL_le (admitS K d z.2) hs _ fun ρ h => (adm ρ ((hmem ρ).1 h).1 ((hmem ρ).1 h).2).2.2
  have cC := cost_traverseL_le (changeS K d z add) (hs.map a) _ fun ρ' h' => by
    obtain ⟨ρ, h, rfl⟩ := List.mem_map.1 h'
    exact (chg ρ ((hmem ρ).1 h).1 ((hmem ρ).1 h).2).2.2.2.2
  obtain ⟨c₀, rs₀, t₀, w₀, g₀⟩ := p₀
  obtain ⟨c₁, rs₁, t₁, w₁, g₁⟩ := p₁
  have val : (bothS K s d z add).val = ((putsS K s (hs.map fun ρ => (e ρ).1)).val, (putsS K s (hs.map fun ρ => (e ρ).2.1)).val,
      hs.map fun ρ => (e ρ).2.2) := by
    simp only [bothS, val_bind, val_filterL, val_traverseL, val_mapL, val_pure, List.map_map]; rfl
  have cost : (bothS K s d z add).cost = 1 + (K.table.near s z.2).cost + ((K.table.near s z.2).val.length + 1) +
      (traverseL (admitS K d z.2) hs).cost + (traverseL (changeS K d z add) (hs.map a)).cost + 3 * (hs.length + 1) +
      (putsS K s (hs.map fun ρ => (e ρ).1)).cost + (putsS K s (hs.map fun ρ => (e ρ).2.1)).cost := by
    simp only [bothS, val_bind, cost_bind, cost_tick, val_filterL, cost_filterL, val_traverseL, val_mapL, cost_mapL, cost_pure, List.map_map,
      List.length_map]
    simp only [← hsd]
    change _ + (_ + (_ + (_ + (_ + (_ + (_ + (_ + ((putsS K s (hs.map fun ρ => (e ρ).1)).cost +
      ((putsS K s (hs.map fun ρ => (e ρ).2.1)).cost + 0))))))))) = _
    have : (traverseL (changeS K d z add) (List.map (fun x => (admitS K d z.2 x).val) hs)).cost =
      (traverseL (changeS K d z add) (hs.map a)).cost := rfl
    omega
  intro b
  rw [show b.val = _ from val, show b.cost = _ from cost]
  refine ⟨⟨rs₀, t₀, ⟨sY, sX, prof, rX₁, rY₁⟩, w₀ ▸ nd, w₀ ▸ ws, g₀⟩, ⟨rs₁, t₁, ⟨sY, (step_sorted st).1, prof, rX₂, rY₁⟩, w₁ ▸ nd, w₁ ▸ ws, g₁⟩,
    ⟨?_, ?_, ?_, ?_, by rw [List.length_map]; exact hlen⟩, ?_⟩
  · intro ρ' h'
    obtain ⟨ρ, h, rfl⟩ := List.mem_map.1 h'
    exact (chg ρ ((hmem ρ).1 h).1 ((hmem ρ).1 h).2).2.2.2.1
  · intro ρ' h'
    obtain ⟨ρ, h, rfl⟩ := List.mem_map.1 h'
    obtain ⟨h, hy⟩ := (hmem ρ).1 h
    rw [show (e ρ).2.2.win = _ from (chg ρ h hy).1.2.2, (adm ρ h hy).1]
    exact ⟨isWin ρ h, hy⟩
  · intro w hw hy
    rw [← ws, List.mem_toFinset] at hw
    obtain ⟨ρ, h, rfl⟩ := List.mem_map.1 hw
    exact ⟨_, List.mem_map_of_mem ((hmem ρ).2 ⟨h, hy⟩), by rw [show (e ρ).2.2.win = _ from (chg ρ h hy).1.2.2, (adm ρ h hy).1]⟩
  · rw [List.map_map, List.map_congr_left (g := Room.win) fun ρ h => ?_]
    · exact hnd
    · obtain ⟨h, hy⟩ := (hmem ρ).1 h
      exact (chg ρ h hy).1.2.2.trans (adm ρ h hy).1
  · rw [List.length_map] at c₀ c₁ cC
    have h₁ := Nat.mul_le_mul_left ((P₃.unit n κ * (T + 1) + 1) * R + P₄.unit n κ * (T + 1) + 2 + 1) hlen
    have h₂ := Nat.mul_le_mul_left ((P₃.unit n κ * (4 * (c + 1) * (T + M / T)) + 4) * R + P₄.unit n κ * (T + 2) + 5 + 1) hlen
    have h₃ := Nat.mul_le_mul_right (P₂.unit M 0 + 1) hlen
    unfold bothCost
    omega

end DynLIS.CubeOuter.O6
