import RangeLIS.PaperText.CTimeSearch

/-! # Time, 19: finding the stored layer of a pivot

A probe returns a pivot with its place `(D,W,q,p)`. The walk reads the second leg `b_p` in the lower state and the interval `H_p` that the change returned, so it has to find the
stored layer: the array of the scale, the window by binary search, the layer `q`, the number of `p` among the pivots by binary search. (The text does not mention this
step; it is `Õ(1)`.) `findA` also gives the array of the short windows. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q τ b1 lam : ℕ} {b2 : ℕ → ℕ → ℕ} {C : View Q} {Sc : Scores C.S C.M C.Y τ b1 b2} {K0 : Finset ℕ} {ag ag1 ag2 : ℕ} {D : ℕ}

/-- The array of the windows of scale `D`. -/
def findA {σ1 σ2 : Type} (D : ℕ) : List (Array (Win Q σ1 σ2)) → Steps (Array (Win Q σ1 σ2))
  | [] => do tick; return #[]
  | a :: G => do
    tick
    if a[0]!.D = D then return a else findA D G

theorem findA_spec (hD : 1 ≤ D) {W : ℕ × ℕ} (hW : W ∈ windows C.M C.Y C.P0 D) : ∀ {G : List (Array (Win Q Sc.σ1 Sc.σ2))}, (∀ a ∈ G, ∃ D', IsRow C Sc ag K0 lam D' a) →
    (∃ a ∈ G, IsRow C Sc ag K0 lam D a) → (findA D G).val ∈ G ∧ IsRow C Sc ag K0 lam D (findA D G).val ∧ (findA D G).cost ≤ G.length := by
  intro G; induction G with
  | nil => rintro - ⟨a, ha, -⟩; simp at ha
  | cons a G ih =>
    intro h1 h2
    simp only [findA, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, List.length_cons]
    have h0 : ∀ D', IsRow C Sc ag K0 lam D' a → 0 < a.size → a[0]!.D = D' := fun D' h h3 => (h.body 0 h3).1
    by_cases hc : a[0]!.D = D
    · simp only [ite_eq_left hc]
      refine ⟨by simp, ?_, by omega⟩
      obtain ⟨D', hD'⟩ := h1 a (by simp)
      rcases Nat.eq_zero_or_pos a.size with h3 | h3
      · exfalso
        have : a = #[] := Array.eq_empty_of_size_eq_zero h3
        subst this; change 0 = D at hc; omega
      · have := h0 D' hD' h3; rw [hc] at this; rw [this]; exact hD'
    · simp only [ite_eq_right hc]
      obtain ⟨i1, i2, i3⟩ := ih (fun b hb => h1 b (by simp [hb])) (by
        obtain ⟨b, hb, hr⟩ := h2
        rcases List.mem_cons.1 hb with rfl | hb
        · obtain ⟨i, hi, -⟩ := (hr.set W).1 hW
          exact absurd (h0 D hr (by omega)) hc
        · exact ⟨b, hb, hr⟩)
      exact ⟨by simp [i1], i2, by omega⟩

/-- The binary search with the upper end of a window finds this window. -/
theorem seek_hi {α : Type} [Inhabited α] {W : α → ℕ × ℕ} {a : Array α} (h : WinArr W a) {i : ℕ} (hi : i < a.size) : (seek W a (W a[i]!).2).val = i := by
  obtain ⟨s1, -⟩ := TreeAlg.searchS_spec (fun j => do tick; return decide ((W a[i]!).2 ≤ (W a[j]!).2)) 0 a.size 1 a.size (fun _ _ _ => by simp) (by omega)
  unfold seek; rw [s1]
  refine bsearch_eq_of_iff _ (Nat.zero_le _) hi.le fun x _ hx => ?_
  simp only [val_bind, val_pure, decide_eq_true_iff]
  constructor
  · intro h1; by_contra h2; have := h.hi x i (not_le.1 h2) hi; omega
  · intro h1; rcases h1.eq_or_lt with rfl | h2
    · exact le_rfl
    · exact (h.hi i x h2 hx).le

/-- The entry with the number `q` in a list. -/
def findE {β : Type} (q : Fin Q) : List (Fin Q × β) → Steps (Option (Fin Q × β))
  | [] => do tick; return none
  | e :: l => do
    tick
    if e.1 = q then return some e else findE q l

theorem findE_spec {β : Type} {q : Fin Q} : ∀ {l : List (Fin Q × β)}, q ∈ l.map Prod.fst → (∃ e ∈ l, e.1 = q ∧ (findE q l).val = some e) ∧ (findE q l).cost ≤ l.length := by
  intro l; induction l with
  | nil => intro h; simp at h
  | cons e l ih =>
    intro h
    simp only [findE, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, List.length_cons]
    by_cases hc : e.1 = q
    · simp only [ite_eq_left hc]; exact ⟨⟨e, by simp, hc, rfl⟩, by omega⟩
    · simp only [ite_eq_right hc]
      obtain ⟨⟨e', h1, h2, h3⟩, h4⟩ := ih (by
        rw [List.map_cons] at h; exact (List.mem_cons.1 h).resolve_left (Ne.symm hc))
      exact ⟨⟨e', by simp [h1], h2, h3⟩, by omega⟩

/-- A layer with its structures, and the number of the pivot. -/
def lookL {σ1 σ2 : Type} (G : List (Array (Win Q σ1 σ2))) (v : Piv Q) : Steps (Option ((Fin Q × Lay × σ2 × Array (ℕ × ℕ)) × ℕ)) := do
  let a ← findA v.1 G
  let i ← seek Win.W a v.2.1.2
  match a[i]!.B with
  | .short _ _ _ => return none
  | .long l => do
    let o ← findE v.2.2.1 l
    match o with
    | none => return none
    | some e => do
      let j ← TreeAlg.searchS (fun j => do tick; return decide (v.2.2.2.2 ≤ e.2.1.second.R[j]!.2)) 0 e.2.1.second.R.size
      return some (e, j)

/-- **The place of a pivot is found.** `v` is a pivot of the copy (`IsPiv`). -/
theorem lookL_spec (hC : IsView C) {G : List (Array (Win Q Sc.σ1 Sc.σ2))} (hG : IsCopy C Sc ag K0 lam G) {v : Piv Q} (hv : IsPiv C.S C.M C.Y C.P0 C.χ v)
    (hlam : C.Y + 1 ≤ 2 ^ lam) :
    (∃ e j, (lookL G v).val = some (e, j) ∧ j < e.2.1.second.R.size ∧ e.2.1.second.R[j]! = v.2.2.2 ∧ Sc.is2 C.P v.2.1 v.1 e.2.1.second.R ag e.2.2.1 ∧
      ∃ a ∈ G, ∃ i < a.size, a[i]!.W = v.2.1 ∧ ∃ l, a[i]!.B = .long l ∧ e ∈ l) ∧
    (lookL G v).cost ≤ Nat.log 2 C.M + Q + 4 * lam + 8 := by
  obtain ⟨D, W, q, p⟩ := v
  obtain ⟨v1, v2, v3, v4⟩ := hv
  dsimp only at *
  have hD1 := (v1.pos hC.hS).1
  obtain ⟨a1, a2, a3⟩ := findA_spec (D := D) hD1 v3 (fun a ha => by obtain ⟨D', -, h⟩ := hG.sound a ha; exact ⟨D', h⟩) (hG.full D v1)
  unfold lookL
  simp only [val_bind, cost_bind]
  generalize findA D G = r at *
  obtain ⟨i, hi, hiW⟩ := (a2.set W).1 v3
  have hs : (seek Win.W r.val W.2).val = i := by rw [← hiW]; exact seek_hi a2.arr hi
  have hsc := (seek_spec a2.arr W.2 a2.size).2
  rw [hs]
  have hb := (a2.body i hi).2; rw [hiW] at hb
  rcases hB : r.val[i]!.B with ⟨t, s, bs⟩ | l
  · rw [hB] at hb; have := hb.1; have := hC.hS; omega
  rw [hB] at hb
  obtain ⟨b1, b2, b3⟩ := hb
  have hlen : l.length = Q := by have := congrArg List.length b2; simpa using this
  obtain ⟨⟨e, e1, e2, e3⟩, e4⟩ := findE_spec (q := q) (l := l) (by rw [b2]; exact List.mem_finRange q)
  simp only [val_bind, cost_bind, e3]
  have hbe := b3 e e1; rw [e2] at hbe
  have hL := hbe.1.listed
  have hR := (size_rows (K0 := K0) (D := D) hC (lam := lam) hlam (windows_basic hC.P0 hD1 hC.hY v3).2.1 C.K).2.2 hbe.1
  obtain ⟨j, hj, hjp⟩ := (hL.set p).1 v4
  obtain ⟨s1, s2⟩ := TreeAlg.searchS_spec (fun j => do tick; return decide (p.2 ≤ e.2.1.second.R[j]!.2)) 0 e.2.1.second.R.size 1 (2 ^ lam) (fun _ _ _ => by simp) (by omega)
  rw [Nat.log_pow (by norm_num)] at s2
  have hsj : (TreeAlg.searchS (fun j => do tick; return decide (p.2 ≤ e.2.1.second.R[j]!.2)) 0 e.2.1.second.R.size).val = j := by
    rw [s1]
    refine bsearch_eq_of_iff _ (Nat.zero_le _) hj.le fun x _ hx => ?_
    simp only [val_bind, val_pure, decide_eq_true_iff]
    rw [← hjp]
    constructor
    · intro h1; by_contra h2; have := hL.sorted x j (not_le.1 h2) hj; omega
    · intro h1; exact hL.le h1 hx
  simp only [val_pure, cost_pure, hsj]
  refine ⟨⟨e, j, rfl, hj, hjp, hbe.2, r.val, a1, i, hi, hiW, l, hB, e1⟩, ?_⟩
  have := hG.len
  omega

end RangeLIS.PaperText.Cube
