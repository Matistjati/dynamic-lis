import RangeLIS.PaperText.TLeafTerm
import RangeLIS.BelowHalf.CertTicket

/-!
# An event and a query in one term of the inner partition of a leaf

* **`node_edit`**: the legs: "its event cost is `Õ(S+(k+1)(1+2^j)) = Õ(S)`"; the selector: "its event cost is `Õ(S)` amortised".  "The layer inequality becomes `k=O(S)`": here `(k+1)(1+2^j) ≤ 8S`, since the leaf has at most `2S²` points at the build.
* **`node_ask`**: the query is in `TLeafAsk.lean`: "Return the maximum over the `Q` lists and zero. No offer exceeds the answer, and any pivot on an optimal chain gives equality."  The certificate `Cert` is the hypothesis here.
  At most `1 + min (D, k)` units for each layer.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf
open WaveLIS (Point Sorted score)
open RangeLIS.BelowHalf.Piece (Spot Setup Seat Turns Keep Imported winOf winOf_holds winOf_covers grew_of score_band)
open RangeLIS.PaperText.E (OnePer Anti ch len)
open DynLIS.CubeOuter (Price lg)

variable {σs σl τ : Type} {K : BelowHalf.Piece.Inner σs σl} {O : PickOps σl τ} {V : Keep σs σl} {inv : RowInvQ σl τ} {PL PS R : Price} {A : Setup} {e : Entry} {Z Z' : List Point} {z : Point} {up : Bool}

/-! ### An event -/

theorem rows_edit {q : Spot} {b : PickBox} {P P' : List Point → RowQ σl τ → ℕ → Prop} {w c : ℕ} {Ms : List (List Point)} {xs : List (RowQ σl τ)} {φ : ℕ} (H : RowsAt P w Ms xs φ) :
    (∀ M ∈ Ms, ∀ x j, P M x j → ∃ j', P' M (rowEdit K O q b z up x).val j' ∧ (rowEdit K O q b z up x).cost + j' * w ≤ j * w + c) →
    ∃ φ', RowsAt P' w Ms (rowsEdit K O q b z up xs).val φ' ∧ (rowsEdit K O q b z up xs).cost + φ' ≤ φ + (Ms.length * (c + 1) + 1) := by
  induction H with
  | nil => exact fun _ => ⟨0, .nil, by simp [rowsEdit]⟩
  | @cons M x j Ms xs φ a _ ih =>
    intro h
    obtain ⟨φ', i1, i2⟩ := ih fun M' hM' => h M' (List.mem_cons_of_mem _ hM')
    obtain ⟨j', j1, j2⟩ := h M List.mem_cons_self x j a
    refine ⟨j' * w + φ', .cons j1 i1, ?_⟩
    simp only [rowsEdit, cost_bind, cost_tick, cost_pure, List.length_cons]
    have : (Ms.length + 1) * (c + 1) = Ms.length * (c + 1) + (c + 1) := by ring
    omega

/-- The points of the leaf at the last build are at most `2S²`, so a layer has `(k+1)(1+2^j) ≤ 8S`. -/
theorem row_small {T m x : ℕ} (hT : 1 ≤ T) (hm : m ≤ 2 * T ^ 2) (h : x * T ≤ 4 * m) : x ≤ 8 * T := by
  refine Nat.le_of_mul_le_mul_right (h.trans ?_) hT
  calc 4 * m ≤ 4 * (2 * T ^ 2) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

/-- **An event in the span of a term**: `Õ(S)` on average, with the potential `φ`. -/
theorem node_edit (H : Imported K V PL PS) (hO : LayerPick O inv R) (hA : A.Good) (hs : Seat A.q A.Z₀ e) (hx : e.term.kind = .high → e.term.h < e.term.v) (hm : e.pts.length ≤ 2 * A.q.T ^ 2)
    (hZ : A.q.Holds Z) (hZ' : A.q.Holds Z') (ht : Turns up z Z Z') (see : e.term.Sees z.2) {age φ : ℕ} (ha : age < A.q.T) {N : NodeQ σs σl τ}
    (hN : NodeAt K V inv PL R A.q e (A.layers e) (band Z e.term.l e.term.w) age N φ) : let r := nodeEdit K O A.q e.term z up N
    ∃ φ', NodeAt K V inv PL R A.q e (A.layers e) (band Z' e.term.l e.term.w) (age + 1) r.val φ' ∧
      r.cost + φ' ≤ φ + (9 * PL.unit A.q.n 0 + 10 * pickU PL R A.q.n + PS.unit A.q.n 0 + 2) * ((A.q.ws.length + 1) * A.q.T) := by
  have hq := hA.spot
  have hT := hq.scale.1
  have hh := hq.heights
  have grew := grew_of ht hZ hZ' see
  have fitz : DynLIS.CubeBlock.Fit A.q.n z.2 := by
    have := hs.inside; have := see.1; have := see.2
    exact ⟨by omega, by omega⟩
  have dT : A.q.T ≤ (A.q.ws.length + 1) * A.q.T := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  cases N with
  | short s =>
    obtain ⟨rfl, hk, a, a1, a2⟩ := hN
    obtain ⟨-, e2, -, -, e5⟩ := (H.shorts A.q hT).2.2 s _ _ a _ z up a2 (lt_of_le_of_lt a1 ha) ((winOf_holds _ _ _).2 see) fitz grew
    simp only [nodeEdit, val_bind, val_pure, cost_bind, cost_pure]
    refine ⟨0, ⟨rfl, hk, a + 1, by omega, e2⟩, ?_⟩
    have : PS.unit A.q.n 0 * A.q.T ≤ (9 * PL.unit A.q.n 0 + 10 * pickU PL R A.q.n + PS.unit A.q.n 0 + 2) * ((A.q.ws.length + 1) * A.q.T) := Nat.mul_le_mul (by omega) dT
    omega
  | high D Ls =>
    obtain ⟨hk, rfl, ln, k, hk', rows⟩ := hN
    have fit := rows_fit hA hs (hx hk) hk hk'
    have big := hs.high hk
    have L2 : 2 * A.q.T ≤ lenQ e := (Nat.mul_le_mul_right _ hq.bins.1).trans big
    have ln' : len (band Z' e.term.l e.term.w).toFinset ≤ lenQ e + (age + 1) := by have := len_turn ht hZ.sorted hZ'.sorted e.term.l e.term.w; omega
    have per := period_spec hT (show 1 ≤ lenQ e by omega)
    obtain ⟨φ', r1, r2⟩ := rows_edit (K := K) (O := O) (q := A.q) (b := boxQ A.q e.term (periodQ (lenQ e) A.q.T)) (z := z) (up := up)
      (P' := fun M x j => RowAt K V inv (PL.unit A.q.n 0) A.q e.term k (periodQ (lenQ e) A.q.T) (2 * lenQ e) M (band Z' e.term.l e.term.w) (age + 1) x j)
      (c := (9 * PL.unit A.q.n 0 + 10 * pickU PL R A.q.n) * A.q.T) rows fun M hM x j hx => by
        obtain ⟨f1, -, -⟩ := fit M hM
        obtain ⟨j', j1, j2⟩ := row_edit (w := 2 * pickU PL R A.q.n * A.q.T) H hO hT f1 (span_pts hZ _ _) (span_pts hZ' _ _) (span_box hZ' (by omega)) ha see fitz grew hx (by
          calc R.unit A.q.n (PL.unit A.q.n 0) * (2 * lenQ e) ≤ pickU PL R A.q.n * (2 * (periodQ (lenQ e) A.q.T * A.q.T)) := Nat.mul_le_mul_left _ (by omega)
            _ = _ := by ring)
        refine ⟨j', j1, j2.trans (Nat.add_le_add_left ?_ _)⟩
        have sm := row_small hT hm f1.price
        have sm' : M.length + 1 ≤ 8 * A.q.T := (Nat.le_mul_of_pos_right _ (by positivity)).trans sm
        have c1 : PL.unit A.q.n 0 * (A.q.T + (M.length + 1) * (1 + 2 ^ k)) ≤ PL.unit A.q.n 0 * (9 * A.q.T) := Nat.mul_le_mul_left _ (by omega)
        have c2 : R.unit A.q.n (PL.unit A.q.n 0) * (1 + M.length) ≤ pickU PL R A.q.n * (8 * A.q.T) := Nat.mul_le_mul_left _ (by omega)
        calc _ ≤ PL.unit A.q.n 0 * (9 * A.q.T) + pickU PL R A.q.n * (8 * A.q.T) + 2 * pickU PL R A.q.n * A.q.T := by omega
          _ = _ := by ring
    simp only [nodeEdit, val_bind, val_pure, cost_bind, cost_pure, Nat.add_zero]
    refine ⟨φ', ⟨hk, rfl, ln', k, hk', r1⟩, r2.trans (Nat.add_le_add_left ?_ _)⟩
    have few := (full_few hA hs).2
    set u := 9 * PL.unit A.q.n 0 + 10 * pickU PL R A.q.n
    set d := A.q.ws.length
    set T := A.q.T
    calc (fullLayers (A.layers e)).length * (u * T + 1) + 1 ≤ d * (u * T + 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ few) 1
      _ ≤ (d + 1) * (u * T + 1) := by nlinarith
      _ ≤ (d + 1) * ((u + 1) * T) := Nat.mul_le_mul_left _ (by rw [Nat.add_mul u, Nat.one_mul]; exact Nat.add_le_add_left hT _)
      _ = (u + 1) * ((d + 1) * T) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-! ### A query -/

theorem RowsAt.right {P : List Point → RowQ σl τ → ℕ → Prop} {w : ℕ} {Ms : List (List Point)} {xs : List (RowQ σl τ)} {φ : ℕ} (H : RowsAt P w Ms xs φ) :
    (∀ x ∈ xs, ∃ M ∈ Ms, ∃ j, P M x j) ∧ ∀ M ∈ Ms, ∃ x ∈ xs, ∃ j, P M x j := by
  induction H with
  | nil => exact ⟨fun x h => by simp at h, fun M h => by simp at h⟩
  | @cons M x j Ms xs φ a _ ih =>
    refine ⟨fun y hy => ?_, fun N hN => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨M, List.mem_cons_self, j, a⟩
      · obtain ⟨N, h1, h2⟩ := ih.1 y hy; exact ⟨N, List.mem_cons_of_mem _ h1, h2⟩
    · rcases List.mem_cons.1 hN with rfl | hN
      · exact ⟨x, List.mem_cons_self, j, a⟩
      · obtain ⟨y, h1, h2⟩ := ih.2 N hN; exact ⟨y, List.mem_cons_of_mem _ h1, h2⟩

/-- "Return the maximum over the `Q` lists and zero." -/
theorem rows_ask {q : Spot} {b : PickBox} {i i' s : ℤ} {c : ℕ} (hs : 0 ≤ s) : ∀ xs : List (RowQ σl τ), (∀ x ∈ xs, (∀ v, (O.read b (rowLegs K q) x.pick i i').val = some v → v ≤ s) ∧ (O.read b (rowLegs K q) x.pick i i').cost ≤ c) →
    (rowsAsk K O q b i i' xs).val ≤ s ∧ (∀ x ∈ xs, (O.read b (rowLegs K q) x.pick i i').val = some s → (rowsAsk K O q b i i' xs).val = s) ∧ (rowsAsk K O q b i i' xs).cost ≤ xs.length * (c + 1) + 1
  | [], _ => ⟨hs, fun x h => by simp at h, by simp [rowsAsk]⟩
  | x :: xs, h => by
    obtain ⟨a1, a2, a3⟩ := rows_ask hs xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨b1, b2⟩ := h x List.mem_cons_self
    simp only [rowsAsk, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons]
    generalize er : O.read b (rowLegs K q) x.pick i i' = r at b1 b2 ⊢
    have e : (xs.length + 1) * (c + 1) = xs.length * (c + 1) + (c + 1) := by ring
    generalize (rowsAsk K O q b i i' xs).val = v at a1 a2 ⊢
    refine ⟨?_, fun y hy hv => ?_, by omega⟩
    · cases hr : r.val with
      | none => exact a1
      | some u => exact max_le (b1 u hr) a1
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [← er, hv]; exact max_eq_left a1
      · have := a2 y hy hv
        subst this
        cases hr : r.val with
        | none => rfl
        | some u => exact max_eq_right (b1 u hr)

end RangeLIS.PaperText.Below.Trade
