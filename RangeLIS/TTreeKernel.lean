module

public import RangeLIS.TTreeDefs
public import RangeLIS.KTreeRun

/-!
# Theorem TT, the query: the capped position kernel answers by one window count

A part of a larger file of the development: only what the theorems and tests of this project use, `pos_eq_of_mem_iff`,
`filter_sublist_of_imp`, `tptsAux`, `pk`, `tptsAux_ge`, `tptsAux_pairwise`, `tptsAux_filter_map`, `pk_mono`, `inWin_pk`,
`keySort_filter`, `le_foldr_max_bot`, `lis_keySort_filter` and 3 more.
-/

@[expose] public section

namespace RangeLIS

/-! ### Position-sorted lists -/

theorem pos_eq_of_mem_iff {l₁ l₂ : List Pt} (h₁ : l₁.Pairwise (fun x y => x.1 < y.1))
    (h₂ : l₂.Pairwise (fun x y => x.1 < y.1)) (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ :=
  (sublist_of_subset_sorted h₂ h₁ fun x hx => (h x).1 hx).antisymm
    (sublist_of_subset_sorted h₁ h₂ fun x hx => (h x).2 hx)

/-- `L.filter Q` is a sublist of `L.filter P` when `Q → P`. -/
theorem filter_sublist_of_imp {α : Type*} (L : List α) {P Q : α → Bool}
    (h : ∀ x, Q x = true → P x = true) : (L.filter Q).Sublist (L.filter P) := by
  have e : L.filter Q = (L.filter P).filter Q := by
    rw [List.filter_filter]
    exact List.filter_congr fun x _ => by
      cases hq : Q x
      · simp
      · simp [h x hq]
  rw [e]; exact List.filter_sublist

/-! ### The transposition: positions in key order as a point list -/

/-- `(j, L[0]), (j+1, L[1]), …`. -/
def tptsAux : ℕ → List ℤ → List Pt
  | _, [] => []
  | j, p :: L => (j, p) :: tptsAux (j + 1) L

/-- The key threshold "before position `a`": `(a − 1, 0)`. -/
def pk (a : ℕ) : WithBot Key := ((toLex ((a : ℤ) - 1, (0 : ℤ)) : Key) : WithBot Key)

theorem tptsAux_ge : ∀ (j : ℕ) (L : List ℤ), ∀ x ∈ tptsAux j L, j ≤ x.1
  | _, [] => by simp [tptsAux]
  | j, p :: L => by
    intro x hx
    simp only [tptsAux, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · have := tptsAux_ge (j + 1) L x hx; omega

theorem tptsAux_pairwise : ∀ (j : ℕ) (L : List ℤ), (tptsAux j L).Pairwise (fun x y => x.1 < y.1)
  | _, [] => by simp [tptsAux]
  | j, p :: L => by
    simp only [tptsAux]
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, tptsAux_pairwise (j + 1) L⟩
    have := tptsAux_ge (j + 1) L y hy; simp only; omega

theorem tptsAux_filter_map (Q : ℤ → Bool) : ∀ (j : ℕ) (L : List ℤ),
    ((tptsAux j L).filter (fun x => Q x.2)).map Prod.snd = L.filter Q
  | _, [] => by simp [tptsAux]
  | j, p :: L => by
    simp only [tptsAux, List.filter_cons]
    split_ifs <;> simp [tptsAux_filter_map Q (j + 1) L]

theorem pk_mono {a b : ℕ} (h : a ≤ b) : pk a ≤ pk b := by
  unfold pk
  refine WithBot.coe_le_coe.2 ?_
  rw [Prod.Lex.toLex_le_toLex]
  rcases Nat.lt_or_ge a b with h' | h'
  · exact Or.inl (by simp only; omega)
  · exact Or.inr ⟨by simp only; omega, le_rfl⟩

/-- The key window `(pk a, pk b]` holds the transposed point `(j, p)` iff `a ≤ p < b`. -/
theorem inWin_pk (a b : ℕ) (x : Pt) :
    inWin (pk a) (pk b) x = decide ((a : ℤ) ≤ x.2 ∧ x.2 < b) := by
  unfold inWin pk key
  have h1 : ((toLex ((a : ℤ) - 1, (0 : ℤ)) : Key) : WithBot Key) <
      ((toLex (x.2, -(x.1 : ℤ)) : Key) : WithBot Key) ↔ (a : ℤ) ≤ x.2 := by
    rw [WithBot.coe_lt_coe, Prod.Lex.toLex_lt_toLex]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · simp only at h; omega
      · simp only at h h'; omega
    · intro h; exact Or.inl (by simp only; omega)
  have h2 : ((toLex (x.2, -(x.1 : ℤ)) : Key) : WithBot Key) ≤
      ((toLex ((b : ℤ) - 1, (0 : ℤ)) : Key) : WithBot Key) ↔ x.2 < b := by
    rw [WithBot.coe_le_coe, Prod.Lex.toLex_le_toLex]
    constructor
    · rintro (h | ⟨h, -⟩)
      · simp only at h; omega
      · simp only at h; omega
    · intro h
      rcases lt_or_eq_of_le (show x.2 ≤ (b : ℤ) - 1 by omega) with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', by simp only; omega⟩
  simp only [h1, h2]

/-- Key-sorting commutes with filtering. -/
theorem keySort_filter (D : List Pt) (P : Pt → Bool) :
    (keySort D).filter P = keySort (D.filter P) := by
  have : Std.Antisymm (fun p q : Pt => key p ≤ key q) :=
    ⟨fun _ _ h₁ h₂ => key_inj (le_antisymm h₁ h₂)⟩
  refine List.Perm.eq_of_pairwise' ((keySort_sorted D).filter P) (keySort_sorted _) ?_
  exact ((List.perm_insertionSort _ D).filter P).trans (List.perm_insertionSort _ _).symm

theorem le_foldr_max_bot {α : Type*} [LinearOrder α] [OrderBot α] {L : List α} {x : α}
    (h : x ∈ L) : x ≤ L.foldr max ⊥ := by
  induction L with
  | nil => simp at h
  | cons y L ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- **The transposition core**: on a position-sorted list, the LIS of the values of the points
selected by `P` equals the LIS of their positions taken in key order. -/
theorem lis_keySort_filter {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    (P : Pt → Bool) :
    lis (((keySort D).filter P).map (fun q => (q.1 : ℤ))) = lis ((D.filter P).map Prod.snd) := by
  rw [keySort_filter]
  set E := D.filter P
  have hE : E.Pairwise (fun x y => x.1 < y.1) := hD.filter P
  set top := (E.map (fun q => (key q : WithBot Key))).foldr max ⊥
  have htop : ∀ q ∈ E, (key q : WithBot Key) ≤ top := fun q hq =>
    le_foldr_max_bot (List.mem_map_of_mem hq)
  have h := winD_eq_transpose E hE ⊥ top
  rw [winD_bot_of_le E top htop] at h
  have hall : (keySort E).filter (inWin ⊥ top) = keySort E := by
    refine List.filter_eq_self.2 fun q hq => ?_
    have hq' : q ∈ E := (List.perm_insertionSort _ E).subset hq
    simp [inWin, htop q hq', WithBot.bot_lt_coe]
  rw [h, hall]

/-! ### The query identity -/

theorem filter_inPos_pts (A : Arr) {l r : ℕ} (hr : r < A.length) :
    (pts A 0 (A.length - 1)).filter (inPos l (r + 1)) = pts A l r := by
  refine pos_eq_of_mem_iff ((pts_pairwise _ _ _).filter _) (pts_pairwise _ _ _) fun x => ?_
  rw [List.mem_filter, kt_mem_pts, kt_mem_pts]
  simp only [inPos, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨-, -, h3⟩, h4, h5⟩; exact ⟨h4, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨Nat.zero_le _, by omega, h3⟩, h1, by omega⟩

theorem rangeLis_empty (A : Arr) {l r : ℕ} (h : r < l) : rangeLis A l r = 0 := by
  unfold rangeLis seg
  rw [List.drop_eq_nil_of_le (by simp; omega)]
  rfl

/-- The window `(l, r+1]` of the whole array's position matrix is `min(LIS(A[l..r]), τ)`. -/
theorem posC_root (τ : ℕ) (A : Arr) {l r : ℕ} (_hlr : l ≤ r) (hr : r < A.length) :
    posC τ (pts A 0 (A.length - 1)) l (r + 1) = min (rangeLis A l r) τ := by
  unfold posC
  rw [filter_inPos_pts A hr, rangeLis_eq_pts]

end RangeLIS
