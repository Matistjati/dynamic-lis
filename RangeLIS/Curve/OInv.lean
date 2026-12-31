import RangeLIS.Curve.OEnv
import RangeLIS.Curve.OKid
import RangeLIS.Curve.OOpenGood

/-!
# The state of a low crossing, and a private opening

**Paper:** `lem:low-step`.

`Inv`: the state `x` at the present date `D`: its openings `O`, its groups `kl back`, and the right life `rs back k` of each group.
`view_spec`: `viewT` at any date of the life is one opening (20): the searches and direct stores of both rows are right for the families of this date.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below (Ev)

/-- **The state at the date `D`**; `L` is the depth, `H` the period, `c` bounds the number of openings, `κ` is the price of a stored read. -/
structure Inv {A : Maker} (Y : Spec A) (W : Truth) (I : Ind.Place) (C : Box) (g g' : ℕ) (cut cut' : ℕ → ℤ) (u V S κ₀ L H c κ : ℕ) (D : ℕ) (x : Cross A) (O : List Begin) (kl : Bool → List (Kid A)) (rs : Bool → ℕ → Script A) : Prop where
  grid : x.X = W.X ∧ x.n = W.n
  ends : x.a = C.r₁ ∧ x.μ = C.c₁ ∧ x.b = C.c₂
  nums : x.L = L ∧ x.H = H ∧ x.g = g ∧ x.g' = g'
  book : Book x c O
  rows : ∀ back, Rep (x.kids back) (ar g g' back) (kl back) ∧ (kl back).length = ar g g' back
  kids : ∀ back k, k < ar g g' back → ∃ d, (kl back)[k]? = some d ∧ d.I = seat W I C cut cut' u back k ∧ Follows Y W S κ₀ (rs back k) (seat W I C cut cut' u back k) (famOf W I C g g' cut cut' back k) D (x.lent back k) d.st (O.map Begin.date)
  pages : ∀ o ∈ O, Page W I C g g' cut cut' V κ o
  past : ∀ o ∈ O, u ≤ o.date ∧ o.date ≤ D

/-! ### Sums over a row -/

theorem sum_row {α : Type} (f : α → ℕ) : ∀ (L : List α) (q : ℕ → ℕ), (∀ k c, L[k]? = some c → f c ≤ q k) → (L.map f).sum ≤ ∑ k ∈ Finset.range L.length, q k
  | [], q, _ => by simp
  | x :: L, q, h => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', Nat.add_comm]
    exact Nat.add_le_add (sum_row f L (fun k => q (k + 1)) fun k c e => h (k + 1) c (by simpa using e)) (h 0 x rfl)

theorem sum_fin_le {n m : ℕ} (hm : n = m) (f : Fin n → ℕ) (q : ℕ → ℕ) (h : ∀ k : Fin n, f k ≤ q k) : ∑ k, f k ≤ ∑ k ∈ Finset.range m, q k := by
  subst hm; rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_le_sum fun k _ => h k

theorem groupsT_length {σ : Type} (a n₁ d e : ℤ) : ∀ (L : List (Block σ)) (S : Stair), (groupsT a n₁ d e L S).val.1.length = L.length
  | [], S => rfl
  | B :: L, S => by
    show (_ :: (groupsT a n₁ d e L _).val.1).length = _
    rw [List.length_cons, List.length_cons, groupsT_length]

/-- The price of one group in one opening. -/
def kidQ (W : Truth) (I : Ind.Place) (C : Box) (cut cut' : ℕ → ℤ) (u now S sv K : ℕ) (back : Bool) (k : ℕ) : ℕ := 2 * K ^ 4 * (S + sv * (seat W I C cut cut' u back k).cap W now) / S

/-- The same for all groups. -/
def rowQ (W : Truth) (I : Ind.Place) (C : Box) (cut cut' : ℕ → ℤ) (u now S sv K g g' : ℕ) : ℕ := ∑ k ∈ Finset.range g, kidQ W I C cut cut' u now S sv K false k + ∑ k ∈ Finset.range g', kidQ W I C cut cut' u now S sv K true k

variable {A : Maker} {Y : Spec A} {W : Truth} {I : Ind.Place} {C : Box} {g g' : ℕ} {cut cut' : ℕ → ℤ} {M' : Ind.Num} {u now V S κ₀ K L H c κ D : ℕ} {x : Cross A} {O : List Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A}

/-- The claims of the group `k` at the present state. -/
theorem Inv.claims (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hD : D ≤ now) {back : Bool} {k : ℕ} (hk : k < ar g g' back) : Claims M' K A Y W (rs back k) := by
  obtain ⟨d, -, -, f⟩ := h.kids back k hk
  exact E.kids back k hk _ f.place (f.now_.le.trans hD) f.right

/-- **One group in an opening at the date `t`.** -/
theorem Inv.block (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hK : 1 ≤ K) (hM : M'.S = S ∧ 1 ≤ S ∧ 1 ≤ M'.save) (hD : D ≤ now) {t : ℕ} (h1 : u ≤ t) (h2 : t ≤ D) {back : Bool} {k : ℕ} (hk : k < ar g g' back)
    {d : Kid A} (hd : (kl back)[k]? = some d) : let Cp := A.capture d.st t
    Cp.cost ≤ kidQ W I C cut cut' u now S M'.save K back k ∧ ∃ cand w, (A.block Cp.val).Good (Y.means Cp.val) cand ((seat W I C cut cut' u back k).score W t) (seat W I C cut cut' u back k).d (seat W I C cut cut' u back k).e K K w (2 * W.n) ∧
      (A.block Cp.val).N ≤ W.n ^ 4 ∧ (A.block Cp.val).weight w ≤ kidQ W I C cut cut' u now S M'.save K back k := by
  obtain ⟨d', e, -, f⟩ := h.kids back k hk
  obtain rfl : d = d' := by rw [hd] at e; exact Option.some.inj e
  have cl := h.claims E hD hk
  have pl := f.place
  have b0 : (seat W I C cut cut' u back k).D₀ = u := by cases back <;> rfl
  obtain ⟨a, cand, w, b1, b2, b3⟩ := cl.block hK hM.2.2 f.upto (t := t) (by rw [pl, b0]; exact h1) h2 hD
  rw [f.state] at a b1 b2 b3
  rw [pl] at a b1 b3
  rw [hM.1] at a b3
  exact ⟨(Nat.le_div_iff_mul_le hM.2.1).2 a, cand, w, b1, b2, (Nat.le_div_iff_mul_le hM.2.1).2 b3⟩

/-- The private data of a list of groups. -/
def caps (t : ℕ) (R : List (Kid A)) : List A.Cap := R.map fun d => (A.capture d.st t).val

/-- What the versions of the group `k` mean. -/
def meansAt (Y : Spec A) (t : ℕ) (R : List (Kid A)) (k : ℕ) : ℕ → Ver → (ℤ → ℤ) → Prop := match R[k]? with
  | some d => Y.means (A.capture d.st t).val
  | none => fun _ _ _ => False

/-- **What a private opening at the date `t` has found.** -/
structure Seen (Y : Spec A) (W : Truth) (I : Ind.Place) (C : Box) (g g' : ℕ) (cut cut' : ℕ → ℤ) (V κ t : ℕ) (kl : Bool → List (Kid A)) (o : Opening Ver) : Prop where
  len : o.back.length = g' ∧ o.front.length = g
  back : ∀ k < g', ∃ p d, o.back[k]? = some p ∧ (kl true)[k]? = some d ∧ (famReadT p.store).Reads (full 0 0 0 (C.c₁ - C.r₁)) (bwdF W I C g g' cut cut' t k) κ ∧
    p.vers.Is (A.block (A.capture d.st t).val) (Y.means (A.capture d.st t).val) 0 0 ((famOf W I C g g' cut cut' true k).f t) κ
  front : ∀ k < g, ∃ p d, o.front[k]? = some p ∧ (kl false)[k]? = some d ∧ (famReadT p.store).Reads (full C.r₁ C.c₁ C.r₁ C.c₂) (fwdF W I C g cut t k) κ ∧
    p.vers.Is (A.block (A.capture d.st t).val) (Y.means (A.capture d.st t).val) C.r₁ C.c₁ ((famOf W I C g g' cut cut' false k).f t) κ
  exit : (famReadT o.exit).Reads (full C.r₁ C.c₁ C.r₁ C.c₂) (fwdF W I C g cut t g) κ
  turn : (famReadT o.turn).Reads (full 0 0 0 (C.c₁ - C.r₁)) (bwdF W I C g g' cut cut' t g') κ
  boxes : (∀ x ∈ o.rects, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) ∧ o.rects.length ≤ 2 * V + 1
  rects : ∀ i j, (full C.r₁ C.c₁ C.c₁ C.c₂).Feas i j → rectSum o.rects i j = I.score W t i j

/-- The price of `viewT`. -/
theorem view_price {a₀ a₁ c₀ c₁ w₀ w₁ q₀ q₁ o g g' V K P τ : ℕ} (h1 : a₀ ≤ (τ + 1) * (g + 1)) (h2 : a₁ ≤ (τ + 1) * (g' + 1)) (h3 : c₀ ≤ q₀) (h4 : c₁ ≤ q₁) (h5 : w₁ ≤ q₁) (h6 : w₀ ≤ q₀) (h7 : o ≤ P * (K + 1) * (w₁ + w₀ + (1 + g + g') * (V + 1))) :
    a₀ + (a₁ + ((c₀ + g + 1) + ((c₁ + g' + 1) + ((g + 1) + ((g' + 1) + (o + 0)))))) ≤ 8 * (P + τ + 1) * (K + 1) * (q₀ + q₁ + (1 + g + g') * (V + 1)) := by
  set T := q₀ + q₁ + (1 + g + g') * (V + 1) with eT
  have t0 : 1 + g + g' ≤ (1 + g + g') * (V + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos V)
  have o1 : o ≤ P * ((K + 1) * T) := h7.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have t1 : T ≤ (K + 1) * T := Nat.le_mul_of_pos_left _ (Nat.succ_pos K)
  have o2 : a₀ + a₁ ≤ (τ + 1) * (2 * ((K + 1) * T)) := by
    calc _ ≤ (τ + 1) * ((g + 1) + (g' + 1)) := by rw [Nat.mul_add]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  calc _ ≤ (τ + 1) * (2 * ((K + 1) * T)) + P * ((K + 1) * T) + 5 * ((K + 1) * T) := by omega
    _ = (2 * (τ + 1) + P + 5) * ((K + 1) * T) := by ring
    _ ≤ (8 * (P + τ + 1)) * ((K + 1) * T) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

set_option maxHeartbeats 400000 in
/-- **A private opening at any date of the life.** -/
theorem view_spec (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hK : 1 ≤ K) (hM : M'.S = S ∧ 1 ≤ S ∧ 1 ≤ M'.save) (hD : D ≤ now) {nn : ℕ} (hn : W.n ^ 4 ≤ nn ∧ W.n ≤ nn ∧ g ≤ nn ∧ g' ≤ nn)
    (hκ : openGood.1.unit nn 0 ≤ κ) {t : ℕ} (h1 : u ≤ t) (h2 : t ≤ D) : let v := x.viewT t
    (v.val.F = kl false ∧ v.val.B = kl true ∧ v.val.cF = caps t (kl false) ∧ v.val.cB = caps t (kl true)) ∧ Seen Y W I C g g' cut cut' V κ t kl v.val.op ∧
      v.cost ≤ 8 * (openGood.1.unit nn K + tp nn + 1) * (K + 1) * (rowQ W I C cut cut' u now S M'.save K g g' + (1 + g + g') * (V + 1)) := by
  intro v
  obtain ⟨x1, x2, x3⟩ := h.ends
  have ln : ∀ back, (kl back).length = ar g g' back := fun back => (h.rows back).2
  have dl : x.δ = W.n - C.c₁ := by unfold Cross.δ; rw [h.grid.2, x2]
  have la := E.labels
  have od := E.order
  have sm := E.small
  have tn := h2.trans hD
  -- the lists
  obtain ⟨f1, f2⟩ := all_spec (h.rows false).1 (n := nn) (show ar g g' false ≤ nn from hn.2.2.1) (k := x.g) (by rw [h.nums.2.2.1, ln]; rfl)
  obtain ⟨b1, b2⟩ := all_spec (h.rows true).1 (n := nn) (show ar g g' true ≤ nn from hn.2.2.2) (k := x.g') (by rw [h.nums.2.2.2, ln]; rfl)
  set bF := (caps t (kl false)).map A.block with ebF
  set bB := (caps t (kl true)).map fun c => (A.block c).move x.δ with ebB
  have ev : v.val = ⟨kl false, kl true, caps t (kl false), caps t (kl true), (openT x.a x.μ x.b bB bF).val⟩ := by
    show View.mk (allT x.fwd x.g []).val (allT x.bwd x.g' []).val _ _ _ = _
    rw [show (allT x.fwd x.g []).val = kl false from f1, show (allT x.bwd x.g' []).val = kl true from b1]
    simp only [val_traverseL, val_mapL]; rfl
  have ec : v.cost = (allT x.fwd x.g []).cost + ((allT x.bwd x.g' []).cost + ((((kl false).map fun d => (A.capture d.st t).cost).sum + (kl false).length + 1) + ((((kl true).map fun d => (A.capture d.st t).cost).sum + (kl true).length + 1) +
      (((kl false).length + 1) + (((kl true).length + 1) + ((openT x.a x.μ x.b bB bF).cost + 0)))))) := by
    show (allT x.fwd x.g []).cost + ((allT x.bwd x.g' []).cost + ((traverseL _ (allT x.fwd x.g []).val).cost + ((traverseL _ (allT x.bwd x.g' []).val).cost + ((mapL _ (traverseL _ (allT x.fwd x.g []).val).val).cost + ((mapL _ (traverseL _ (allT x.bwd x.g' []).val).val).cost +
      ((openT x.a x.μ x.b (mapL _ (traverseL _ (allT x.bwd x.g' []).val).val).val (mapL _ (traverseL _ (allT x.fwd x.g []).val).val).val).cost + 0)))))) = _
    rw [show (allT x.fwd x.g []).val = kl false from f1, show (allT x.bwd x.g' []).val = kl true from b1]
    simp only [cost_traverseL, val_traverseL, val_mapL, cost_mapL, List.length_map]; rfl
  -- the groups
  have pick : ∀ back k, ∃ cand w, ∀ d, k < ar g g' back → (kl back)[k]? = some d → (A.block (A.capture d.st t).val).Good (Y.means (A.capture d.st t).val) cand ((seat W I C cut cut' u back k).score W t) (seat W I C cut cut' u back k).d (seat W I C cut cut' u back k).e K K w (2 * V) ∧
      (A.block (A.capture d.st t).val).N ≤ W.n ^ 4 ∧ (A.block (A.capture d.st t).val).weight w ≤ kidQ W I C cut cut' u now S M'.save K back k := fun back k => by
    by_cases hk : k < ar g g' back
    · obtain ⟨d, hd, -⟩ := h.kids back k hk
      obtain ⟨-, cand, w, p1, p2, p3⟩ := h.block E hK hM hD h1 h2 hk hd
      refine ⟨cand, w, fun d' _ e => ?_⟩
      obtain rfl : d = d' := by rw [hd] at e; exact Option.some.inj e
      exact ⟨p1.less (by omega), p2, p3⟩
    · exact ⟨fun _ _ _ _ => False, fun _ => 0, fun d a => absurd a hk⟩
  choose cand w hcw using pick
  have lF : bF.length = g := by rw [ebF, List.length_map, caps, List.length_map, ln]; rfl
  have lB : bB.length = g' := by rw [ebB, List.length_map, caps, List.length_map, ln]; rfl
  have gF : ∀ k (hk : k < bF.length), ∃ d, (kl false)[k]? = some d ∧ bF[k] = A.block (A.capture d.st t).val := fun k hk => by
    obtain ⟨d, hd, -⟩ := h.kids false k (by rw [lF] at hk; exact hk)
    refine ⟨d, hd, Option.some.inj ?_⟩
    rw [← List.getElem?_eq_getElem hk, ebF, List.getElem?_map, caps, List.getElem?_map, hd]; rfl
  have gB : ∀ k (hk : k < bB.length), ∃ d, (kl true)[k]? = some d ∧ bB[k] = (A.block (A.capture d.st t).val).move x.δ := fun k hk => by
    obtain ⟨d, hd, -⟩ := h.kids true k (by rw [lB] at hk; exact hk)
    refine ⟨d, hd, Option.some.inj ?_⟩
    rw [← List.getElem?_eq_getElem hk, ebB, List.getElem?_map, caps, List.getElem?_map, hd]; rfl
  clear_value bF bB
  set Z := at_ W I C g cut t t with eZ
  have hZ : Z.Ok := E.ok le_rfl
  have hT : Turned Z g' (local_ W cut') := E.turned t t
  have rF : RowBlocks Z.row bF (fun k => meansAt Y t (kl false) k) (cand false) nn K K (w false) (2 * V) := by
    refine ⟨lF, fun k hk => ?_⟩
    obtain ⟨d, hd, e⟩ := gF k hk
    obtain ⟨p1, p2, -⟩ := hcw false k d (by rw [lF] at hk; exact hk) hd
    rw [e]
    refine ⟨p2.trans hn.1, ?_⟩
    have em : meansAt Y t (kl false) k = Y.means (A.capture d.st t).val := by unfold meansAt; rw [hd]
    have es : Z.row.M k false = (seat W I C cut cut' u false k).score W t := at_raw E.one E.run le_rfl k
    show Block.Good _ (meansAt Y t (kl false) k) _ _ _ _ _ _ _ _
    rw [em, es]; exact p1
  have rB : RowBlocks (Z.back g' (local_ W cut')).row bB (fun k => upIs x.δ (meansAt Y t (kl true) k)) (fun k m x' j a => cand true k m (x' + x.δ) (j + x.δ) a) nn K K (w true) (2 * V) := by
    refine ⟨lB, fun k hk => ?_⟩
    obtain ⟨d, hd, e⟩ := gB k hk
    obtain ⟨p1, p2, -⟩ := hcw true k d (by rw [lB] at hk; exact hk) hd
    rw [e]
    refine ⟨p2.trans hn.1, ?_⟩
    have em : meansAt Y t (kl true) k = Y.means (A.capture d.st t).val := by unfold meansAt; rw [hd]
    show Block.Good _ (upIs x.δ (meansAt Y t (kl true) k)) _ _ _ _ _ _ _ _
    rw [em]
    refine p1.move x.δ (fun i j => ?_) ?_ ?_
    · rw [dl]; exact back_raw E.one E.run le_rfl k i j
    · rw [dl]; show (0 : ℤ) = W.n - C.c₁ - (W.n - C.c₁); ring
    · rw [dl]; show C.c₁ - C.r₁ = W.n - C.r₁ - (W.n - C.c₁); ring
  have og := openGood.2 Ver nn K K V Z g' (local_ W cut') bB bF _ _ _ _ _ _ hZ hT (show C.c₂ - C.r₁ ≤ nn by omega) (by omega) (E.top h1 le_rfl tn false) rB rF
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, o9⟩ := og
  have eO : v.val.op = (openT Z.a Z.μ Z.b bB bF).val := by rw [ev, x1, x2, x3]; rfl
  have eO' : (openT x.a x.μ x.b bB bF).cost = (openT Z.a Z.μ Z.b bB bF).cost := by rw [x1, x2, x3]; rfl
  rw [← eO] at o1 o2 o3 o4 o5 o6 o7
  refine ⟨by rw [ev]; exact ⟨rfl, rfl, rfl, rfl⟩, ⟨?_, fun k hk => ?_, fun k hk => ?_, Entry.Reads.mono o3 hκ, Entry.Reads.mono o4 hκ, ⟨o5, o6⟩, fun i j f => ?_⟩, ?_⟩
  · rw [eO]
    constructor
    · show (groupsT _ _ _ _ bB _).val.1.length = g'
      rw [groupsT_length, lB]
    · show (groupsT _ _ _ _ bF _).val.1.length = g
      rw [groupsT_length, lF]
  · obtain ⟨p, p1, p2⟩ := o1 k (by rw [lB]; exact hk)
    obtain ⟨d, hd, e⟩ := gB k (by rw [lB]; exact hk)
    have em : meansAt Y t (kl true) k = Y.means (A.capture d.st t).val := by unfold meansAt; rw [hd]
    refine ⟨p, d, p1, hd, Entry.Reads.mono p2.store hκ, ?_⟩
    have := p2.vers
    beta_reduce at this
    rw [e, em] at this
    have := (Versions.Is.back this).dear hκ
    rw [dl] at this; exact this
  · obtain ⟨p, p1, p2⟩ := o2 k (by rw [lF]; exact hk)
    obtain ⟨d, hd, e⟩ := gF k (by rw [lF]; exact hk)
    have em : meansAt Y t (kl false) k = Y.means (A.capture d.st t).val := by unfold meansAt; rw [hd]
    refine ⟨p, d, p1, hd, Entry.Reads.mono p2.store hκ, ?_⟩
    have := p2.vers
    beta_reduce at this
    rw [e, em] at this
    exact this.dear hκ
  · rw [(o7 i j f).1]
    have := at_T (d := false) (C := C) (g := g) (cut := cut) E.one E.run (le_refl t) E.cuts
    exact congrFun (congrFun this i) j
  · -- the price
    have s1 : ((kl false).map fun d => (A.capture d.st t).cost).sum ≤ ∑ k ∈ Finset.range g, kidQ W I C cut cut' u now S M'.save K false k := by
      have := sum_row (fun d : Kid A => (A.capture d.st t).cost) (kl false) (kidQ W I C cut cut' u now S M'.save K false) fun k d e =>
        (h.block E hK hM hD h1 h2 (by rw [← ln]; exact (List.getElem?_eq_some_iff.1 e).1) e).1
      rwa [ln] at this
    have s2 : ((kl true).map fun d => (A.capture d.st t).cost).sum ≤ ∑ k ∈ Finset.range g', kidQ W I C cut cut' u now S M'.save K true k := by
      have := sum_row (fun d : Kid A => (A.capture d.st t).cost) (kl true) (kidQ W I C cut cut' u now S M'.save K true) fun k d e =>
        (h.block E hK hM hD h1 h2 (by rw [← ln]; exact (List.getElem?_eq_some_iff.1 e).1) e).1
      rwa [ln] at this
    have s3 : ∑ k : Fin bF.length, (bF[(k : ℕ)]'k.2).weight (w false k) ≤ ∑ k ∈ Finset.range g, kidQ W I C cut cut' u now S M'.save K false k := by
      refine sum_fin_le lF _ _ fun k => ?_
      obtain ⟨d, hd, e⟩ := gF k k.2
      exact (le_of_eq (congrArg (fun B : Block Ver => B.weight _) e)).trans (hcw false k d (lt_of_lt_of_eq k.2 lF) hd).2.2
    have s4 : ∑ k : Fin bB.length, (bB[(k : ℕ)]'k.2).weight (w true k) ≤ ∑ k ∈ Finset.range g', kidQ W I C cut cut' u now S M'.save K true k := by
      refine sum_fin_le lB _ _ fun k => ?_
      obtain ⟨d, hd, e⟩ := gB k k.2
      exact (le_of_eq (congrArg (fun B : Block Ver => B.weight _) e)).trans (hcw true k d (lt_of_lt_of_eq k.2 lB) hd).2.2
    rw [ec, eO']
    rw [ln] at f2 b2
    rw [ln, ln]
    exact view_price f2 b2 s1 s2 s4 s3 o9

end RangeLIS.Curve.Low
