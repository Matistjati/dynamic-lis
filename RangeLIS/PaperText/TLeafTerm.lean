import RangeLIS.PaperText.TLeafFit

/-!
# One term of the inner partition of a leaf

`lem:one-level`: a leaf or low rectangle, and a high rectangle, of the inner partition.  `NodeAt`: the state of a term is right for the points `Y` of its span, with the potential `φ`.  With `w = 2 U S`, where `U` is one unit of the selector, each event in the log of a selector holds `w` steps, and `D` of them pay for
`U · 2Λ`, the new build of the selector (`lem:pick`; `H = 2Λ`, `Λ ≤ D S`).

* **`node_new`**: `Õ(m + S)`.  **`node_edit`**: `Õ(S)` on average, for `m ≤ 2S²`.  Both for all random numbers.
* `node_off`: an event outside of the span needs nothing.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf
open WaveLIS (Point Sorted score)
open RangeLIS.BelowHalf.Piece (Spot Setup Seat Turns Keep Imported winOf winOf_pts winOf_holds lot_of climb climb_spec)
open RangeLIS.PaperText.E (OnePer Anti ch len)
open DynLIS.CubeOuter (Price lg Stairs)
open DynLIS.CubeBlock.K3 (one_le_lg)

variable {σs σl τ : Type}

/-! ### The states of the layers of a term -/

/-- The states `xs` belong to the layers `Ms`, each with its events in the log; `w` steps are kept for each such event. -/
inductive RowsAt (P : List Point → RowQ σl τ → ℕ → Prop) (w : ℕ) : List (List Point) → List (RowQ σl τ) → ℕ → Prop
  | nil : RowsAt P w [] [] 0
  | cons {M : List Point} {x : RowQ σl τ} {j : ℕ} {Ms : List (List Point)} {xs : List (RowQ σl τ)} {φ : ℕ} : P M x j → RowsAt P w Ms xs φ → RowsAt P w (M :: Ms) (x :: xs) (j * w + φ)

theorem RowsAt.imp {P P' : List Point → RowQ σl τ → ℕ → Prop} {w : ℕ} (h : ∀ M x j, P M x j → P' M x j) {Ms : List (List Point)} {xs : List (RowQ σl τ)} {φ : ℕ} (H : RowsAt P w Ms xs φ) : RowsAt P' w Ms xs φ := by
  induction H with
  | nil => exact .nil
  | cons a _ ih => exact .cons (h _ _ _ a) ih

theorem RowsAt.length {P : List Point → RowQ σl τ → ℕ → Prop} {w : ℕ} {Ms : List (List Point)} {xs : List (RowQ σl τ)} {φ : ℕ} (H : RowsAt P w Ms xs φ) : xs.length = Ms.length := by
  induction H with
  | nil => rfl
  | cons _ _ ih => simp [ih]

variable (K : BelowHalf.Piece.Inner σs σl) (O : PickOps σl τ) (V : Keep σs σl) (inv : RowInvQ σl τ) (PL R : Price)

/-- One unit of the selector: a read of a leg costs `PL.unit n 0`. -/
def pickU (n : ℕ) : ℕ := R.unit n (PL.unit n 0)

/-- **The state of one term is right** for the points `Y` of its span; `Ms` are its sampled layers. -/
def NodeAt (q : Spot) (e : Entry) (Ms : List (List Point)) (Y : List Point) (age : ℕ) : NodeQ σs σl τ → ℕ → Prop
  | .short s, φ => φ = 0 ∧ e.term.kind ≠ .high ∧ ∃ a ≤ age, V.shorts q s (winOf e.term 0) Y a
  | .high D Ls, φ => e.term.kind = .high ∧ D = periodQ (lenQ e) q.T ∧ len Y.toFinset ≤ lenQ e + age ∧ ∃ k, (k = 0 ∨ 800 * q.T * 2 ^ (k - 1) < lenQ e) ∧
      RowsAt (fun M x j => RowAt K V inv (PL.unit q.n 0) q e.term k D (2 * lenQ e) M Y age x j) (2 * pickU PL R q.n * q.T) (fullLayers Ms) Ls φ

variable {K O V inv PL R} {PS : Price} {A : Setup} {e : Entry}

/-- An event elsewhere: the points of the span stay. -/
theorem node_off {q : Spot} {Ms : List (List Point)} {Y : List Point} {age age' φ : ℕ} (h : age ≤ age') {N : NodeQ σs σl τ} (hN : NodeAt K V inv PL R q e Ms Y age N φ) : NodeAt K V inv PL R q e Ms Y age' N φ := by
  cases N with
  | short s => obtain ⟨a, b, i, c, d⟩ := hN; exact ⟨a, b, i, c.trans h, d⟩
  | high D Ls => obtain ⟨a, b, c, k, d, f⟩ := hN; exact ⟨a, b, c.trans (by omega), k, d, f.imp fun M x j hx => hx.older h⟩

/-! ### Build -/

theorem rows_new_cost {c d : ℕ} : ∀ Ps : List (List Point), Ps.length = d → ∀ f : List Point → ℕ, (∀ M ∈ fullLayers Ps, f M ≤ c) → ((fullLayers Ps).map f).sum + Ps.length + 1 ≤ (c + 1) * d + 1 := fun Ps hd f h => by
  have a : ((fullLayers Ps).map f).sum ≤ (fullLayers Ps).length * c := by
    refine (List.sum_le_card_nsmul _ c fun x hx => ?_).trans (by simp)
    obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hx
    exact h M hM
  have b : (fullLayers Ps).length ≤ d := (List.length_filter_le _ _).trans hd.le
  have := Nat.mul_le_mul_right c b
  rw [hd, Nat.add_mul, Nat.one_mul, Nat.mul_comm c]; omega

theorem rows_new {q : Spot} {k D w : ℕ} {P : List Point → RowQ σl τ → ℕ → Prop} : ∀ Ps : List (List Point), (∀ M ∈ fullLayers Ps, P M (rowNew K O q e k D M).val 0) →
    RowsAt P w (fullLayers Ps) (rowsNew K O q e k D Ps).val 0 ∧ (rowsNew K O q e k D Ps).cost = ((fullLayers Ps).map fun M => (rowNew K O q e k D M).cost).sum + Ps.length + 1
  | [], _ => ⟨.nil, rfl⟩
  | [] :: Ps, h => by
    obtain ⟨a, b⟩ := rows_new Ps h
    refine ⟨a, ?_⟩
    change 1 + ((rowsNew K O q e k D Ps).cost + 0) = _
    rw [b]
    change _ = ((fullLayers Ps).map fun M => (rowNew K O q e k D M).cost).sum + (Ps.length + 1) + 1
    omega
  | (p :: M) :: Ps, h => by
    have e1 : fullLayers ((p :: M) :: Ps) = (p :: M) :: fullLayers Ps := rfl
    rw [e1] at h
    obtain ⟨a, b⟩ := rows_new Ps fun M' h' => h M' (List.mem_cons_of_mem _ h')
    rw [e1]
    refine ⟨by have := RowsAt.cons (w := w) (h _ List.mem_cons_self) a; rwa [Nat.zero_mul] at this, ?_⟩
    change 1 + ((rowsNew K O q e k D Ps).cost + ((rowNew K O q e k D (p :: M)).cost + 0)) = _
    rw [b, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem mem_kind (hk : e.term.kind = .high) : e.term.kind.isHigh = true := Kind.isHigh_iff.2 hk

/-- **Build**: `Õ(m+S)`.  The text has "Its build costs `Õ(m+1)`"; the summand `S` comes from the contract `Imported` for a short transfer. -/
theorem node_new (H : Imported K V PL PS) (hO : LayerPick O inv R) (hA : A.Good) (hs : Seat A.q A.Z₀ e) (hx : e.term.kind = .high → e.term.h < e.term.v) : let r := nodeNew K O A.q e
    NodeAt K V inv PL R A.q e (A.layers e) e.pts 0 r.val 0 ∧ r.cost ≤ (45 * lg A.q.n + 5 * (PL.unit A.q.n 0 + pickU PL R A.q.n) + PS.unit A.q.n 0 + 30) * ((A.q.ws.length + 1) * (e.pts.length + A.q.T)) := by
  have hq := hA.spot
  have hT := hq.scale.1
  have L := lot_of hq hA.holds e.term.l e.term.w
  have wp := fun k => winOf_pts hA.holds e.term k
  rw [← hs.pts] at L wp
  by_cases hk : e.term.kind = .high
  · have big := hs.high hk
    obtain ⟨s1, s2⟩ := layersS_spec (B := A.q.B) L.sorted A.q.ws
    have s3 := layersS_cost (B := A.q.B) L.size A.q.ws
    have cl := climb_spec (H := lenQ e) (S := 800 * A.q.T) (lenQ e) 0 (by
      rw [Nat.zero_add]; exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by omega)))
    rw [pow_zero, mul_one] at cl
    have Lm : lenQ e ≤ e.pts.length := (DynLIS.lis_le_length _).trans (by rw [List.length_map])
    have L2 : 2 * A.q.T ≤ lenQ e := (Nat.mul_le_mul_right _ hq.bins.1).trans big
    have eD : (layersS A.q.B A.q.ws e.pts).val.1 = lenQ e := s1
    simp only [nodeNew, if_pos (mem_kind hk), val_bind, val_pure, cost_bind, cost_pure, eD]
    generalize hc : climb (lenQ e) (lenQ e) (800 * A.q.T) 0 = cb at *
    obtain ⟨-, k2, k3, k4⟩ := cl
    have fit := rows_fit hA hs (hx hk) hk k3
    have sp : SpanPts e.pts := ⟨L.sorted, L.heights⟩
    have ln : len e.pts.toFinset ≤ lenQ e := span_len_le hA.holds hs.pts
    have box : PickPts (boxQ A.q e.term (periodQ (lenQ e) A.q.T)) A.q.x₀ A.q.x₁ (2 * lenQ e) e.pts.toFinset := by
      have := span_box (q := A.q) (t := e.term) hA.holds (D := periodQ (lenQ e) A.q.T) (H := 2 * lenQ e) (by rw [← hs.pts]; omega)
      rwa [← hs.pts] at this
    have one : ∀ M ∈ fullLayers (A.layers e), RowAt K V inv (PL.unit A.q.n 0) A.q e.term cb.val (periodQ (lenQ e) A.q.T) (2 * lenQ e) M e.pts 0 (rowNew K O A.q e cb.val (periodQ (lenQ e) A.q.T) M).val 0 ∧
        (rowNew K O A.q e cb.val (periodQ (lenQ e) A.q.T) M).cost ≤ 5 * (PL.unit A.q.n 0 + pickU PL R A.q.n) * e.pts.length + 1 := fun M hM => by
      obtain ⟨f1, -, f3⟩ := fit M hM
      obtain ⟨m1, -⟩ := mem_full.1 hM
      obtain ⟨r, hr⟩ := Piece.mem_layers L.sorted m1
      have sub : ∀ p ∈ M, p ∈ e.pts := fun p hp => by rw [hr] at hp; exact (mem_layer.1 hp).2.1
      obtain ⟨b1, b2⟩ := (H.legs A.q hT).2.1 (winOf e.term cb.val) e.pts M L.sorted L.small (by
        unfold DynLIS.CubeBlock.Low; rw [wp]; exact k2.trans (le_of_eq (by simp only [winOf]; ring)))
        (by rw [hr]; exact (layer_anti L.sorted r).imp fun h => ⟨h.2, h.1⟩) (fun p hp => by rw [wp]; exact sub p hp) (by rw [wp]; exact L.size)
      rw [wp] at b1 b2
      obtain ⟨c1, c2⟩ := row_new H hO hT f1 sp box b1
      refine ⟨c1, c2.trans ?_⟩
      have pr : (M.length + 1) * (1 + 2 ^ cb.val) ≤ 4 * e.pts.length := (Nat.le_mul_of_pos_right _ hT).trans f1.price
      have d1 : PL.unit A.q.n 0 * (e.pts.length + (M.length + 1) * (1 + 2 ^ cb.val)) ≤ PL.unit A.q.n 0 * (5 * e.pts.length) := Nat.mul_le_mul_left _ (by omega)
      have d2 : R.unit A.q.n (PL.unit A.q.n 0) * (1 + M.length + 2 * lenQ e) ≤ pickU PL R A.q.n * (5 * e.pts.length) := Nat.mul_le_mul_left _ (by omega)
      have b2 : ((K.legs A.q).build (winOf e.term cb.val) e.pts M).cost ≤ PL.unit A.q.n 0 * (e.pts.length + (M.length + 1) * (1 + 2 ^ cb.val)) := b2
      have e5 : 5 * (PL.unit A.q.n 0 + pickU PL R A.q.n) * e.pts.length = PL.unit A.q.n 0 * (5 * e.pts.length) + pickU PL R A.q.n * (5 * e.pts.length) := by ring
      omega
    obtain ⟨a1, a2⟩ := rows_new (K := K) (O := O) (q := A.q) (e := e) (k := cb.val) (D := periodQ (lenQ e) A.q.T) (w := 2 * pickU PL R A.q.n * A.q.T) (A.layers e) fun M hM => (one M hM).1
    refine ⟨⟨hk, rfl, ln, cb.val, k3, a1⟩, ?_⟩
    have a3 := rows_new_cost (A.layers e) (full_few hA hs).1 (fun M => (rowNew K O A.q e cb.val (periodQ (lenQ e) A.q.T) M).cost) fun M hM => (one M hM).2
    rw [← a2] at a3
    have kl : cb.cost ≤ lg A.q.n + 2 := by
      have : cb.val ≤ lg A.q.n + 1 := by
        rcases k3 with h | h
        · omega
        · have a : 2 ^ (cb.val - 1) < 2 ^ lg A.q.n := by
            have := DynLIS.CubeBlock.K3.lt_two_pow_lg A.q.n
            have := L.size
            have : 2 ^ (cb.val - 1) ≤ 800 * A.q.T * 2 ^ (cb.val - 1) := Nat.le_mul_of_pos_left _ (by omega)
            omega
          have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 a
          omega
      omega
    have sum := Piece.high_sum (v := 0) (c₄ := 0) hT (one_le_lg A.q.n) s3 kl a3 (Nat.zero_le _)
    refine le_trans ?_ (sum.trans (Nat.mul_le_mul_right _ (by omega)))
    change (layersS A.q.B A.q.ws e.pts).cost + (cb.cost + (rowsNew K O A.q e cb.val (periodQ (lenQ e) A.q.T) (A.layers e)).cost) ≤ _
    omega
  · have low : DynLIS.CubeBlock.Low A.q.T (winOf e.term 0) e.pts A.q.x₀ A.q.x₁ := by
      unfold DynLIS.CubeBlock.Low; rw [wp]; have := hs.short hk; simpa [winOf] using this
    obtain ⟨b1, b2⟩ := (H.shorts A.q hT).2.1 (winOf e.term 0) e.pts L.sorted L.small rfl (by rw [wp]; exact L.size) low
    rw [wp] at b1 b2
    simp only [nodeNew, if_neg (mt Kind.isHigh_iff.1 hk), val_bind, val_pure, cost_bind, cost_pure]
    refine ⟨⟨rfl, hk, 0, le_rfl, b1⟩, b2.trans (Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))⟩

end RangeLIS.PaperText.Below.Trade
