module

public import RangeLIS.CubeOuter.EventRoom
public import RangeLIS.CubeOuter.EventCount

/-!
# The table of the rooms, and reading one pivot

* `puts_spec`: putting the changed rooms into the table gives a table whose rooms are all right.
* `hold_spec`: the rooms that hold the value of the point: which ones, how many.
* `nth_spec`, `room_spec`, `report_spec`: searches in short lists.
* `half_spec`: `halfS` reads the second half of the pivot of a tip.
* `gain_spec`: `gainS` gives the columns where it grew. A window without a report does not hold the new value; then its pivots are not below
  it, and no second half changes.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O6

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps

variable {β π τ : Type} {M R : ℕ}

/-! ### Short lists -/

theorem nth_spec {α : Type} : ∀ (l : List α) (k : ℕ), (nthS l k).val = l[k]? ∧ (nthS l k).cost ≤ l.length + 1
  | [], k => by simp [nthS]
  | x :: l, 0 => by simp [nthS]
  | x :: l, k + 1 => by
    have := nth_spec l k
    simp only [nthS, val_bind, cost_bind, cost_tick, List.length_cons, List.getElem?_cons_succ]
    exact ⟨this.1, by omega⟩

theorem room_spec (w : Win) : ∀ l : List (Room π τ), (roomS w l).cost ≤ l.length + 1 ∧
    (∀ ρ, (roomS w l).val = some ρ → ρ ∈ l ∧ ρ.win = w) ∧ ((roomS w l).val = none → ∀ ρ ∈ l, ρ.win ≠ w)
  | [] => by simp [roomS]
  | ρ :: l => by
    obtain ⟨c, s, n⟩ := room_spec w l
    simp only [roomS, val_bind, cost_bind, cost_tick, val_ite, cost_ite, sameWin_iff, List.length_cons]
    split_ifs with h
    · refine ⟨by simp only [cost_pure]; omega, ?_, by simp⟩
      rintro _ ⟨⟩
      exact ⟨by simp, h⟩
    · refine ⟨by omega, fun ρ' h' => ⟨by simp [(s ρ' h').1], (s ρ' h').2⟩, fun hn ρ' h' => ?_⟩
      rcases List.mem_cons.1 h' with rfl | h'
      · exact h
      · exact n hn ρ' h'

theorem report_spec (w : Win) : ∀ l : List Report, (reportS w l).cost ≤ l.length + 1 ∧
    (∀ ρ, (reportS w l).val = some ρ → ρ ∈ l ∧ ρ.win = w) ∧ ((reportS w l).val = none → ∀ ρ ∈ l, ρ.win ≠ w)
  | [] => by simp [reportS]
  | ρ :: l => by
    obtain ⟨c, s, n⟩ := report_spec w l
    simp only [reportS, val_bind, cost_bind, cost_tick, val_ite, cost_ite, sameWin_iff, List.length_cons]
    split_ifs with h
    · refine ⟨by simp only [cost_pure]; omega, ?_, by simp⟩
      rintro _ ⟨⟩
      exact ⟨by simp, h⟩
    · refine ⟨by omega, fun ρ' h' => ⟨by simp [(s ρ' h').1], (s ρ' h').2⟩, fun hn ρ' h' => ?_⟩
      rcases List.mem_cons.1 h' with rfl | h'
      · exact h
      · exact n hn ρ' h'

/-! ### The table -/

variable {K : Kit β π τ M R} {tbl : β → List (Room π τ) → Prop} {P₂ P₃ : Price} {T c n κ : ℕ} {l r : ℤ} {Y : Grid}

theorem puts_spec (hB : TableGood K.table tbl P₂ T M l r) (hY : Sorted Y) (hT : 1 ≤ T) (hM : T ≤ M) (lr : l ≤ r) (hw : (r - l).toNat ≤ M)
    {Q : Room π τ → Prop} : ∀ (L : List (Room π τ)) (s : β) (rs : List (Room π τ)), tbl s rs → (rs.map Room.win).Nodup →
      (rs.map Room.win).toFinset = winsOf T M Y l r → (∀ ρ ∈ L, Q ρ ∧ ρ.win ∈ rs.map Room.win) →
      (∀ ρ ∈ rs, Q ρ ∨ ∃ ρ' ∈ L, ρ'.win = ρ.win) →
      (putsS K s L).cost ≤ L.length * (P₂.unit M 0 + 1) + 1 ∧
        ∃ rs', tbl (putsS K s L).val rs' ∧ rs'.map Room.win = rs.map Room.win ∧ ∀ ρ ∈ rs', Q ρ
  | [], s, rs, ht, _, _, _, hr => by
    refine ⟨by simp [putsS], rs, ht, rfl, fun ρ hρ => ?_⟩
    rcases hr ρ hρ with h | ⟨_, h, _⟩
    · exact h
    · simp at h
  | ρ₀ :: L, s, rs, ht, nd, ws, hL, hr => by
    obtain ⟨q₀, m₀⟩ := hL ρ₀ (by simp)
    obtain ⟨i, ci⟩ := ((hB Y rs hY hT hM lr hw nd ws).2 s ht).2 ρ₀ m₀
    have wins : (rs.map fun ρ => if ρ.win = ρ₀.win then ρ₀ else ρ).map Room.win = rs.map Room.win := by
      rw [List.map_map]
      refine List.map_congr_left fun ρ _ => ?_
      simp only [Function.comp]
      split_ifs with h
      · exact h.symm
      · rfl
    obtain ⟨c', rs', t', w', q'⟩ := puts_spec hB hY hT hM lr hw L (K.table.put s ρ₀).val _ i (wins ▸ nd) (wins ▸ ws)
      (fun ρ hρ => by rw [wins]; exact hL ρ (by simp [hρ])) fun ρ hρ => by
        obtain ⟨ρ₁, h₁, e⟩ := List.mem_map.1 hρ
        split_ifs at e with h
        · exact .inl (e ▸ q₀)
        · subst e
          rcases hr ρ₁ h₁ with k | ⟨ρ', m, e⟩
          · exact .inl k
          · rcases List.mem_cons.1 m with rfl | m
            · exact absurd e.symm h
            · exact .inr ⟨ρ', m, e⟩
    simp only [putsS, val_bind, cost_bind, cost_tick, List.length_cons, add_mul, one_mul]
    exact ⟨by omega, rs', t', w'.trans wins, q'⟩

/-- The rooms that hold the value `y`. -/
theorem hold_spec (hB : TableGood K.table tbl P₂ T M l r) (hY : Sorted Y) (hT : 1 ≤ T) (hM : T ≤ M) (lr : l ≤ r) (hw : (r - l).toNat ≤ M)
    {s : β} {rs : List (Room π τ)} (ht : tbl s rs) (nd : (rs.map Room.win).Nodup) (ws : (rs.map Room.win).toFinset = winsOf T M Y l r) (y : ℤ) :
    let hs := (K.table.near s y).val.filter fun ρ : Room π τ => holds ρ.win y
    (hs.map Room.win).Nodup ∧ (∀ ρ, ρ ∈ hs ↔ ρ ∈ rs ∧ ρ.win.Holds y) ∧ hs.length ≤ 3 * lg M ∧ (K.table.near s y).val.length ≤ 3 * lg M ∧
      (K.table.near s y).cost ≤ P₂.unit M 0 := by
  intro hs
  obtain ⟨nd', mem, len, cs⟩ := ((hB Y rs hY hT hM lr hw nd ws).2 s ht).1 y
  have mem' : ∀ ρ, ρ ∈ hs ↔ ρ ∈ rs ∧ ρ.win.Holds y := by
    intro ρ
    rw [List.mem_filter, mem, holds_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun a ha => (h.2.1 a ha).le, h.2.2⟩, h.2⟩⟩
  refine ⟨?_, mem', (List.length_filter_le _ _).trans len, len, cs⟩
  refine List.Nodup.map_on (fun ρ h ρ' h' e => ?_) (nd'.filter _)
  exact List.inj_on_of_nodup_map nd ((mem' ρ).1 h).1 ((mem' ρ').1 h').1 e

/-! ### One pivot -/

variable {long : π → Sit → Prop} {short : τ → Sit → Prop} {ω : Tape (Shared.Scale M) R} {V : Finset ℤ} {D : ℤ → ℤ} {X lo hi : Grid} {age : ℕ}

theorem half_spec (hB : TableGood K.table tbl P₂ T M l r) (hL : LongGood K.long K.half long P₃ T n l r) (hT : 1 ≤ T) (hM : T ≤ M) (lr : l ≤ r)
    (hw : (r - l).toNat ≤ M) (hY : Sorted Y) {s : β} {rs : List (Room π τ)} (ht : tbl s rs) (nd : (rs.map Room.win).Nodup)
    (ws : (rs.map Room.win).toFinset = winsOf T M Y l r) (hr : ∀ ρ ∈ rs, Good long short T c l r ω Y V D X age ρ) {u : Tip} {q : Fin R}
    {ps : List Point} (uw : u.win ∈ winsOf T M Y l r) (uq : u.q = q) (li : Listed u.win Y l r T c ω q ps) (up : ps[u.t]? = some u.p) {j : ℤ}
    (pj : u.p.2 ≤ j) (cov : u.win.Covers u.p.2 j) : (halfS K s u j).val = score X u.p (r, j) ∧
      (halfS K s u j).cost ≤ P₂.unit M 0 + 3 * lg M + R + P₃.unit n 0 + 3 := by
  obtain ⟨_, mem, len, cs⟩ := ((hB Y rs hY hT hM lr hw nd ws).2 s ht).1 j
  obtain ⟨c₁, s₁, n₁⟩ := room_spec u.win (K.table.near s j).val
  rw [← ws, List.mem_toFinset] at uw
  obtain ⟨ρ₀, h₀, e₀⟩ := List.mem_map.1 uw
  unfold halfS
  simp only [val_bind, cost_bind, cost_tick]
  cases e : (roomS u.win (K.table.near s j).val).val with
  | none => exact absurd e₀ (n₁ e ρ₀ ((mem ρ₀).2 ⟨h₀, by rw [e₀]; exact ⟨fun a ha => (cov.1 a ha).trans pj, cov.2⟩⟩))
  | some ρ =>
    obtain ⟨m, eρ⟩ := s₁ ρ e
    obtain ⟨_, ll, g⟩ := hr ρ ((mem ρ).1 m).1
    obtain ⟨v₂, c₂⟩ := nth_spec ρ.layers u.q
    have lt : q.val < ρ.layers.length := by rw [ll]; exact q.isLt
    have ex : (nthS ρ.layers u.q).val = some ρ.layers[q.val] := by rw [v₂, uq, List.getElem?_eq_getElem lt]
    obtain ⟨ps', li', a, _, i⟩ := g q _ (List.getElem?_eq_getElem lt)
    rw [eρ] at li'
    obtain rfl := listed_unique li li'
    obtain ⟨v₃, c₃⟩ := (hL.2 _ _ i).2 u.t u.p up j pj (by simpa only [eρ] using cov)
    simp only [val_bind, cost_bind, ex]
    exact ⟨v₃, by rw [ll] at c₂; omega⟩

theorem gain_spec {reps : List Report} {z : Point} {B N : ℕ} (g : Grew lo hi z l r) (hr : ∀ ρ ∈ reps, Told T c l r ω Y lo hi B ρ)
    (all : ∀ w ∈ winsOf T M Y l r, w.Holds z.2 → ∃ ρ ∈ reps, ρ.win = w) (hN : reps.length ≤ N) {u : Tip} {q : Fin R} {ps : List Point}
    (uw : u.win ∈ winsOf T M Y l r) (uq : u.q = q) (li : Listed u.win Y l r T c ω q ps) (up : ps[u.t]? = some u.p) {q₀ : ℤ} (zq : z.2 ≤ q₀)
    (cq : u.win.Covers u.p.2 q₀) : (gainS reps u).cost ≤ N + R + 3 ∧ ∀ j, u.p.2 ≤ j → u.win.Covers u.p.2 j →
      score hi u.p (r, j) = score lo u.p (r, j) + bump (gainS reps u).val j := by
  obtain ⟨c₁, s₁, n₁⟩ := report_spec u.win reps
  unfold gainS
  simp only [val_bind, cost_bind, cost_tick]
  cases e : (reportS u.win reps).val with
  | none =>
    refine ⟨by simp only [cost_pure]; omega, fun j _ _ => ?_⟩
    have b0 : bump none j = 0 := ite_eq_right (by simp)
    simp only [val_pure]
    rw [b0, add_zero]
    refine (le_antisymm (S6.lo_le g _ _) (not_lt.1 fun lt => ?_)).symm
    have d := (changed_dom g.sorted (S6.changed_of g lt)).1.2
    have hp := (pts_strip ((li.2.1 _).1 (List.mem_of_getElem? up))).2.2
    obtain ⟨ρ, m, k⟩ := all u.win uw ⟨fun a ha => (hp.1 a ha).trans d, fun b hb => zq.trans (cq.2 b hb)⟩
    exact n₁ e ρ m k
  | some ρ =>
    obtain ⟨m, eρ⟩ := s₁ ρ e
    obtain ⟨gs, ps', eg, li', size, h⟩ := (hr ρ m).2.2 q
    rw [eρ] at li'
    obtain rfl := listed_unique li li'
    obtain ⟨v₂, c₂⟩ := nth_spec ρ.gains u.q
    have len := (hr ρ m).2.1
    rw [uq, eg] at v₂
    simp only [val_bind, cost_bind, uq, v₂, val_pure, cost_pure]
    rw [uq] at c₂
    refine ⟨by omega, fun j pj cov => ?_⟩
    have lt : u.t < gs.size := by rw [size]; exact (List.getElem?_eq_some_iff.1 up).1
    have eo : gs[u.t]? = some (gs.getD u.t none) := by simp [Array.getD, lt]
    exact h u.t u.p _ up eo j pj (by rw [eρ]; exact cov)

end DynLIS.CubeOuter.O6
