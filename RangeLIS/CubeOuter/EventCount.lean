module

public import RangeLIS.CubeOuter.EventProg
public import RangeLIS.CubeOuter.Contracts

/-!
# How many pivots, layers and short windows

Consequences of `LoadStmt`, `PivotStmt` and `HitStmt` for one block with cells `l < x ≤ r`, `r − l ≤ M`:

* `layer_cost`: for one layer of a window of the scale `T 2^k`, `T + (pivots + 1) (1 + 2^k) ≤ 4 (c + 1) (T + M / T)`.
* `items_card`: all pivots of all windows and repetitions together are at most `R · c · 2 M (log M + 1) / T`; with three more this is `fuelOf`.
* `shorts_card`: at most two short windows hold a value.
* `listed_unique`, `listed_length`: a layer determines its list.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O6

open WaveLIS DirectLIS

variable {T M R c : ℕ} {Y : Grid} {l r : ℤ} {ω : Tape (Shared.Scale M) R} {w : Win} {q : Fin R} {ps ps' : List Point}

theorem listed_unique (h : Listed w Y l r T c ω q ps) (h' : Listed w Y l r T c ω q ps') : ps = ps' := by
  have p : ps.Perm ps' := (List.perm_ext_iff_of_nodup h.1 h'.1).2 fun x => (h.2.1 x).trans (h'.2.1 x).symm
  refine p.eq_of_pairwise (le := fun p p' : Point => p.2 < p'.2 ∨ (p.2 = p'.2 ∧ p'.1 < p.1)) (fun a b _ _ k k' => ?_) h.2.2 h'.2.2
  omega

theorem listed_length (h : Listed w Y l r T c ω q ps) : ps.length = (w.pivots Y l r T c ω q).card := by
  rw [← List.toFinset_card_of_nodup h.1]
  congr 1
  ext x
  rw [List.mem_toFinset, h.2.1]

theorem scale_mem (hw : w ∈ winsOf T M Y l r) : w.k ∈ scales T M := by
  unfold winsOf at hw
  obtain ⟨k, hk, m⟩ := Finset.mem_biUnion.1 hw
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 m
  exact hk

theorem pts_strip {p : Point} (h : p ∈ w.pivots Y l r T c ω q) : l < p.1 ∧ p.1 ≤ r ∧ w.Holds p.2 := by
  unfold Win.pivots Win.layer at h
  dsimp only at h
  split_ifs at h
  · have := List.mem_toFinset.1 (Finset.mem_filter.1 h).1
    unfold Win.pts at this
    simpa [and_assoc] using (List.mem_filter.1 this).2
  · simp at h

section
variable (hY : Sorted Y) (hT : 1 ≤ T) (lr : l ≤ r) (hM : (r - l).toNat ≤ M) (hLoad : LoadStmt) (hPiv : PivotStmt)
include hY hT lr hM hLoad

theorem load_scale (k : ℕ) : (((winsOf T M Y l r).filter fun w => w.k = k).sum fun w => (w.pts Y l r).length) ≤ 2 * M :=
  (hLoad T M k Y l r hY hT lr).trans (by omega)

include hPiv

theorem card_le (hw : w ∈ winsOf T M Y l r) (q : Fin R) : (w.pivots Y l r T c ω q).card * (T * 2 ^ w.k) ≤ c * (w.pts Y l r).length :=
  (hPiv T M c _ Y l r hY hT w hw).2.2.2.1

theorem layer_cost (hw : w ∈ winsOf T M Y l r) (h : Listed w Y l r T c ω q ps) :
    T + (ps.length + 1) * (1 + 2 ^ w.k) ≤ 4 * (c + 1) * (T + M / T) := by
  have h₁ := card_le (ω := ω) (c := c) hY hT lr hM hLoad hPiv hw q
  have h₂ : (w.pts Y l r).length ≤ 2 * M :=
    (Finset.single_le_sum (f := fun w : Win => (w.pts Y l r).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.2 ⟨hw, rfl⟩ : w ∈ (winsOf T M Y l r).filter fun w' => w'.k = w.k)).trans (load_scale hY hT lr hM hLoad w.k)
  have h₃ : 2 ^ w.k ≤ M / T := (Nat.le_div_iff_mul_le hT).2 (by rw [mul_comm]; exact (mem_scales hT).1 (scale_mem hw))
  rw [← listed_length h] at h₁
  have h₄ : M < T * (M / T + 1) := by have := Nat.lt_mul_div_succ M hT; simpa using this
  generalize ps.length = m at *
  generalize (w.pts Y l r).length = P at *
  generalize M / T = Q at *
  have h₅ : 1 ≤ 2 ^ w.k := Nat.one_le_two_pow
  generalize 2 ^ w.k = e at *
  have h₆ : m * e ≤ 2 * c * (Q + 1) := by
    refine le_of_mul_le_mul_left (a := T) ?_ hT
    calc T * (m * e) = m * (T * e) := by ring
      _ ≤ c * (2 * M) := h₁.trans (Nat.mul_le_mul_left _ h₂)
      _ ≤ c * (2 * (T * (Q + 1))) := by gcongr
      _ = _ := by ring
  have h₇ : m ≤ m * e := Nat.le_mul_of_pos_right _ h₅
  have h₈ : 2 * c * (Q + 1) ≤ 2 * c * (T + Q) := Nat.mul_le_mul_left _ (by omega)
  have : (m + 1) * (1 + e) = m + m * e + 1 + e := by ring
  have : 4 * (c + 1) * (T + Q) = 2 * (2 * c * (T + Q)) + 4 * T + 4 * Q := by ring
  omega

/-- All pivots of the block, each with its window and repetition. -/
def items (Y : Grid) (l r : ℤ) (T c : ℕ) (ω : Tape (Shared.Scale M) R) : Finset (Win × ℕ × Point) :=
  (winsOf T M Y l r).biUnion fun w => Finset.univ.biUnion fun q : Fin R => (w.pivots Y l r T c ω q).image fun p => (w, q.val, p)

omit hY hT lr hM hLoad hPiv in
theorem mem_items {x : Win × ℕ × Point} : x ∈ items Y l r T c ω ↔
    x.1 ∈ winsOf T M Y l r ∧ ∃ q : Fin R, x.2.1 = q ∧ x.2.2 ∈ x.1.pivots Y l r T c ω q := by
  obtain ⟨w, q, p⟩ := x
  simp only [items, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨w', hw, q', p', hp, rfl, rfl, rfl⟩
    exact ⟨hw, q', rfl, hp⟩
  · rintro ⟨hw, q', rfl, hp⟩
    exact ⟨w, hw, q', p, hp, rfl, rfl, rfl⟩

theorem items_card : (items Y l r T c ω).card ≤ R * (c * (2 * M * (Nat.log 2 M + 1)) / T) := by
  have all : ((winsOf T M Y l r).sum fun w => (w.pts Y l r).length) ≤ 2 * M * (Nat.log 2 M + 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := scales T M) (g := Win.k) fun w hw => scale_mem hw]
    calc _ ≤ (scales T M).sum fun _ => 2 * M := Finset.sum_le_sum fun k _ => load_scale hY hT lr hM hLoad k
      _ = (scales T M).card * (2 * M) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Nat.log 2 M + 1) * (2 * M) := Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
      _ = _ := Nat.mul_comm _ _
  have one (q : Fin R) : ((winsOf T M Y l r).sum fun w => (w.pivots Y l r T c ω q).card) ≤ c * (2 * M * (Nat.log 2 M + 1)) / T := by
    rw [Nat.le_div_iff_mul_le hT, Finset.sum_mul]
    calc _ ≤ (winsOf T M Y l r).sum fun w => c * (w.pts Y l r).length := Finset.sum_le_sum fun w hw =>
          (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right T Nat.one_le_two_pow)).trans (card_le hY hT lr hM hLoad hPiv hw q)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ all
  calc _ ≤ (winsOf T M Y l r).sum fun w => (Finset.univ : Finset (Fin R)).sum fun q => (w.pivots Y l r T c ω q).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ => Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => Finset.card_image_le))
    _ = (Finset.univ : Finset (Fin R)).sum fun q => (winsOf T M Y l r).sum fun w => (w.pivots Y l r T c ω q).card := Finset.sum_comm
    _ ≤ (Finset.univ : Finset (Fin R)).sum fun _ => c * (2 * M * (Nat.log 2 M + 1)) / T := Finset.sum_le_sum fun q _ => one q
    _ = _ := by simp

omit lr hM hLoad in
/-- The finite end of a window has a row as soon as all points at the build have one. -/
theorem end_row {V : Finset ℤ} (hV : HasRows V Y l r) (hw : w ∈ winsOf T M Y l r) : ∀ a ∈ w.a, a ∈ V := by
  intro a ha
  obtain ⟨x, hx, lx, rx, rfl⟩ := (hPiv T M 0 0 Y l r hY hT w hw).1 a (.inl ha)
  exact hV x hx lx rx

omit lr hM hLoad hPiv in
theorem shorts_card (hHit : HitStmt) {ws : List Win} {y : ℤ} (nd : ws.Nodup) (h : ∀ w ∈ ws, w ∈ winsOf T M Y l r ∧ w.k = 0 ∧ w.Holds y) :
    ws.length ≤ 2 := by
  rw [← List.toFinset_card_of_nodup nd]
  exact (Finset.card_le_card fun w hw => Finset.mem_filter.2 (h w (List.mem_toFinset.1 hw))).trans (hHit T M 0 Y l r y hY hT).1

end

end DynLIS.CubeOuter.O6
