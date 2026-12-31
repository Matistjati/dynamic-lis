import RangeLIS.PaperText.FTimeSide

/-!
# The division for a layer with few pivots and `S` as a free number

Text: a section of an earlier version of the text, "A cheap division".  "The *main cuts* are `0`, `X` and the multiples of `S²` between them. The slabs between neighbouring main cuts are the *main pieces*. A main piece is the root of a *halving tree*: every slab with more than one slot has two children, its left and its right half, which differ by at most one slot."
"We walk down the tree of the main piece that contains the slot `v₁`, to the slab that consists of this slot alone. Whenever we go to a left child, the right one is a *fine piece* of `v`."  "The path of `v` goes through its fine pieces, from west to east, and then through all later main pieces. If `v₁` is a main cut, the path has only main pieces."
The walk here stops one step earlier, when the slot is the left end of the slab, and takes this slab: it is the last right child of the text (or, at a main cut, the main piece itself).

* `treeV f a b s`: the maximal intervals of the halving tree of the slab `(a,b]` behind the slot `s`; `f` is the number of levels.
* `mainsV k P X a`: the main pieces `(a, a+P], (a+P, a+2P], …`, cut at `X`, from the slot `a` on (`k` bounds their number).
* `pathV f k P X s`: **the path of a source in slot `s`**: the intervals of the tree of its main piece, then the later main pieces.
* `pathV_ok`: it is a path of `lem:route`.  `pathV_len`: at most `k + f + 1` pieces.  `slotV_few`: **each slot is in at most `f + 1` pieces** of all paths together.
-/

namespace RangeLIS.PaperText.Below
open Finset

/-- The fine pieces of a source in the slot `s`: "Whenever we go to a left child, the right one is a *fine piece* of `v`."  `f` bounds the number of levels. -/
def treeV : ℕ → ℤ → ℤ → ℤ → List (ℤ × ℤ)
  | 0, a, b, _ => [(a, b)]
  | f + 1, a, b, s => if s ≤ a then [(a, b)] else if (a + b) / 2 ≤ s then treeV f ((a + b) / 2) b s else treeV f a ((a + b) / 2) s ++ [((a + b) / 2, b)]

/-- The intervals of the halving tree of `(a,b]` that contain the slot `c`. -/
def chainV : ℕ → ℤ → ℤ → ℤ → List (ℤ × ℤ)
  | 0, a, b, _ => [(a, b)]
  | f + 1, a, b, c => (a, b) :: if (a + b) / 2 < c then chainV f ((a + b) / 2) b c else chainV f a ((a + b) / 2) c

/-- "all later main pieces": those from the slot `a` on, cut at `X`. -/
def mainsV (P X : ℤ) : ℕ → ℤ → List (ℤ × ℤ)
  | 0, _ => []
  | k + 1, a => if a < X then (a, min X (a + P)) :: mainsV P X k (a + P) else []

/-- The left end of the main piece of a source in the slot `s`. -/
def leftV (P s : ℤ) : ℤ := P * (s / P)

/-- **The path of a source in the slot `s`**: "The path of `v` goes through its fine pieces, from west to east, and then through all later main pieces." -/
def pathV (f k : ℕ) (P X s : ℤ) : List (ℤ × ℤ) :=
  if s < X then treeV f (leftV P s) (min X (leftV P s + P)) s ++ mainsV P X k (leftV P s + P) else []

variable {f k S : ℕ} {a b c s P X : ℤ} {L : ℤ × ℤ}

theorem mid_in (h1 : a < s) (h2 : s < b) : a < (a + b) / 2 ∧ (a + b) / 2 < b := by omega

/-! ### Paths -/

theorem pathOk_append {X' : ℤ} : ∀ {l l' : List (ℤ × ℤ)} {a : ℤ}, PathOk S X' a l → PathOk S X X' l' → PathOk S X a (l ++ l')
  | [], _, _, h, h' => by change _ = _ at h; rw [h]; exact h'
  | _ :: _, _, _, ⟨h1, h2, h3, h4⟩, h' => ⟨h1, h2, h3, pathOk_append h4 h'⟩

theorem treeV_ok : ∀ {f : ℕ} {a b : ℤ}, a ≤ s → s < b → b - a ≤ 2 ^ f → b - a ≤ (S : ℤ) ^ 2 → PathOk S b s (treeV f a b s)
  | 0, a, b, h1, h2, h3, h4 => ⟨by change a = s; rw [pow_zero] at h3; omega, h1.trans_lt h2, h4, rfl⟩
  | f + 1, a, b, h1, h2, h3, h4 => by
    unfold treeV
    rw [pow_succ] at h3
    split_ifs with c1 c2
    · exact ⟨by change a = s; omega, h1.trans_lt h2, h4, rfl⟩
    · exact treeV_ok c2 h2 (by omega) (by omega)
    · have := mid_in (not_le.1 c1) h2
      exact pathOk_append (treeV_ok h1 (by omega) (by omega) (by omega)) ⟨rfl, this.2, by change b - (a + b) / 2 ≤ _; omega, rfl⟩

theorem mainsV_ok (hP : 0 < P) (hS : P ≤ (S : ℤ) ^ 2) : ∀ {k : ℕ} {a : ℤ}, X - a ≤ k * P → PathOk S X (min X a) (mainsV P X k a)
  | 0, a, h => by change min X a = X; rw [Nat.cast_zero, zero_mul] at h; omega
  | k + 1, a, h => by
    unfold mainsV
    split_ifs with c
    · refine ⟨by change a = min X a; omega, by change a < min X (a + P); omega, by change min X (a + P) - a ≤ _; omega, mainsV_ok hP hS ?_⟩
      push_cast at h; linarith
    · change min X a = X; omega

theorem leftV_spec (hP : 0 < P) : leftV P s ≤ s ∧ s < leftV P s + P := by
  unfold leftV
  have h1 := Int.mul_ediv_add_emod s P
  have h2 := Int.emod_nonneg s hP.ne'
  have h3 := Int.emod_lt_of_pos s hP
  omega

/-- **The path is a path**: adjacent pieces of at most `S²` slots from `s` to `X`. -/
theorem pathV_ok (hP : 0 < P) (hS : P ≤ (S : ℤ) ^ 2) (hf : X ≤ 2 ^ f) (hk : X ≤ k * P) (h0 : 0 ≤ s) (h1 : s ≤ X) : PathOk S X s (pathV f k P X s) := by
  obtain ⟨l1, l2⟩ := leftV_spec (s := s) hP
  have l0 : 0 ≤ leftV P s := mul_nonneg hP.le (Int.ediv_nonneg h0 hP.le)
  unfold pathV
  split_ifs with c
  · exact pathOk_append (X' := min X (leftV P s + P)) (treeV_ok l1 (by omega) (by omega) (by omega)) (mainsV_ok hP hS (by omega))
  · change s = X; omega

/-! ### Lengths -/

theorem treeV_len : ∀ {f : ℕ} {a b s : ℤ}, (treeV f a b s).length ≤ f + 1
  | 0, _, _, _ => le_rfl
  | f + 1, a, b, s => by
    unfold treeV
    split_ifs
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact treeV_len.trans (Nat.le_succ _)
    · rw [List.length_append]; exact Nat.succ_le_succ treeV_len

theorem mainsV_len : ∀ {k : ℕ} {a : ℤ}, (mainsV P X k a).length ≤ k
  | 0, _ => le_rfl
  | k + 1, a => by
    unfold mainsV
    split_ifs
    · exact Nat.succ_le_succ mainsV_len
    · exact Nat.zero_le _

theorem pathV_len : (pathV f k P X s).length ≤ k + f + 1 := by
  unfold pathV
  split_ifs
  · rw [List.length_append]
    have := treeV_len (f := f) (a := leftV P s) (b := min X (leftV P s + P)) (s := s)
    have := mainsV_len (P := P) (X := X) (k := k) (a := leftV P s + P)
    omega
  · exact Nat.zero_le _

/-! ### Each slot is in few pieces -/

theorem chainV_len : ∀ {f : ℕ} {a b c : ℤ}, (chainV f a b c).length = f + 1
  | 0, _, _, _ => rfl
  | f + 1, a, b, c => by unfold chainV; split_ifs <;> rw [List.length_cons, chainV_len]

theorem root_chainV : ∀ f a b c, (a, b) ∈ chainV f a b c
  | 0, _, _, _ => List.mem_cons_self
  | _ + 1, _, _, _ => List.mem_cons_self

theorem treeV_sub : ∀ {f : ℕ} {a b s : ℤ}, a ≤ b → L ∈ treeV f a b s → a ≤ L.1 ∧ L.2 ≤ b
  | 0, a, b, s, _, h => by rw [List.mem_singleton.1 h]; exact ⟨le_rfl, le_rfl⟩
  | f + 1, a, b, s, hab, h => by
    unfold treeV at h
    split_ifs at h
    · rw [List.mem_singleton.1 h]; exact ⟨le_rfl, le_rfl⟩
    · have := treeV_sub (by omega) h; omega
    · rcases List.mem_append.1 h with h | h
      · have := treeV_sub (by omega) h; omega
      · rw [List.mem_singleton.1 h]; change a ≤ (a + b) / 2 ∧ b ≤ b; omega

/-- The intervals of the tree with the slot `c` are on one way down in the tree. -/
theorem treeV_chain : ∀ {f : ℕ} {a b s : ℤ}, a ≤ b → L ∈ treeV f a b s → L.1 < c → c ≤ L.2 → L ∈ chainV f a b c
  | 0, a, b, s, _, h, _, _ => h
  | f + 1, a, b, s, hab, h, h1, h2 => by
    unfold treeV at h
    unfold chainV
    split_ifs at h
    · rw [List.mem_singleton.1 h]; exact List.mem_cons_self
    · have := treeV_sub (by omega) h
      rw [ite_eq_left (by omega)]
      exact List.mem_cons_of_mem _ (treeV_chain (by omega) h h1 h2)
    · rcases List.mem_append.1 h with h | h
      · have := treeV_sub (by omega) h
        rw [ite_eq_right (by omega)]
        exact List.mem_cons_of_mem _ (treeV_chain (by omega) h h1 h2)
      · rw [List.mem_singleton.1 h] at h1 h2 ⊢
        change (a + b) / 2 < c at h1
        rw [ite_eq_left h1]
        exact List.mem_cons_of_mem _ (root_chainV _ _ _ _)

/-- The main pieces, as a set. -/
theorem mem_mainsV : ∀ {k : ℕ} {a : ℤ}, X - a ≤ k * P → 0 < P → (L ∈ mainsV P X k a ↔ ∃ j : ℕ, L.1 = a + j * P ∧ L.1 < X ∧ L.2 = min X (L.1 + P))
  | 0, a, h, hP => by
    rw [Nat.cast_zero, zero_mul] at h
    refine ⟨fun h => absurd h List.not_mem_nil, fun ⟨j, h1, h2, _⟩ => ?_⟩
    have : 0 ≤ (j : ℤ) * P := by positivity
    omega
  | k + 1, a, h, hP => by
    push_cast at h
    unfold mainsV
    split_ifs with c
    · rw [List.mem_cons, mem_mainsV (by linarith) hP]
      constructor
      · rintro (rfl | ⟨j, h1, h2, h3⟩)
        · exact ⟨0, by simp, c, rfl⟩
        · exact ⟨j + 1, by push_cast; linarith, h2, h3⟩
      · rintro ⟨j, h1, h2, h3⟩
        rcases j with - | j
        · have e : L.1 = a := by simpa using h1
          exact .inl (Prod.ext e (by rw [h3, e]))
        · exact .inr ⟨j, by push_cast at h1; linarith, h2, h3⟩
    · refine ⟨fun h => absurd h List.not_mem_nil, fun ⟨j, h1, h2, _⟩ => ?_⟩
      have : 0 ≤ (j : ℤ) * P := by positivity
      omega

/-- Two multiples of `P` that are less than `P` apart are equal. -/
theorem mult_eq (hP : 0 < P) {i j : ℤ} (h1 : P * i < P * j + P) (h2 : P * j < P * i + P) : i = j := by
  have a1 : P * i < P * (j + 1) := by linarith
  have a2 : P * j < P * (i + 1) := by linarith
  have b1 := lt_of_mul_lt_mul_left a1 hP.le
  have b2 := lt_of_mul_lt_mul_left a2 hP.le
  omega

theorem leftV_eq (hP : 0 < P) {i : ℤ} (h1 : P * i ≤ s) (h2 : s < P * i + P) : leftV P s = P * i := by
  obtain ⟨l1, l2⟩ := leftV_spec (s := s) hP
  unfold leftV at l1 l2 ⊢
  rw [mult_eq hP (i := s / P) (j := i) (by omega) (by omega)]

/-- **All pieces of all paths that contain the slot `c` are on one way down in the tree of the main piece of `c`.** -/
theorem slotV_few (hP : 0 < P) (hk : X ≤ k * P) (h0 : 0 ≤ s) (h : L ∈ pathV f k P X s) (h1 : L.1 < c) (h2 : c ≤ L.2) : L ∈ chainV f (leftV P (c - 1)) (min X (leftV P (c - 1) + P)) c := by
  obtain ⟨l1, l2⟩ := leftV_spec (s := s) hP
  have l0 : 0 ≤ leftV P s := mul_nonneg hP.le (Int.ediv_nonneg h0 hP.le)
  unfold pathV at h
  split_ifs at h with c1
  swap
  · exact absurd h List.not_mem_nil
  rcases List.mem_append.1 h with h | h
  · have t := treeV_sub (by omega) h
    have e : leftV P (c - 1) = leftV P s := by
      have q : leftV P s = P * (s / P) := rfl
      exact leftV_eq hP (i := s / P) (by rw [← q]; omega) (by rw [← q]; omega)
    rw [e]
    exact treeV_chain (by omega) h h1 h2
  · obtain ⟨j, m1, m2, m3⟩ := (mem_mainsV (by omega) hP).1 h
    have e : leftV P (c - 1) = L.1 := by
      have e1 : L.1 = P * (s / P + 1 + j) := by rw [m1]; unfold leftV; ring
      rw [e1]
      exact leftV_eq hP (by omega) (by omega)
    rw [e, ← m3]
    exact root_chainV _ _ _ _

end RangeLIS.PaperText.Below
