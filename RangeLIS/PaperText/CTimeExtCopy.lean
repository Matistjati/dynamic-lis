import RangeLIS.PaperText.CTimeProbe

/-! # Time, 14: `External` repairs all trees of a copy (§"External events")

"A window with neither `x₁` nor `x₂+1` in `(α,β]` does not change … This leaves at most four windows of each scale." The program finds them (one binary search for `x₁`
and one for `x₂+1`) and repairs their trees. `extCopy_spec`: **afterwards the whole copy is right for the new profile**, in both directions, and the steps are
`O((Q+1) log M · λ² (λ+τ))`. Both versions of the profile are read (the text's "rule of the higher state"). -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q τ b1 lam : ℕ} {b2 : ℕ → ℕ → ℕ}

/-- The profile goes from `fo` to `fn`: up (`up = true`) or down on `[x₁,x₂]`. -/
def Moves (Y : ℕ) (fo fn : ℕ → ℕ) (x1 x2 : ℕ) (up : Bool) : Prop :=
  if up then ∀ x ≤ Y, fn x = fo x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0 else ∀ x ≤ Y, fo x = fn x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0

theorem Moves.bump {Y : ℕ} {f g : ℕ → ℕ} {x1 x2 : ℕ} {up : Bool} (h : Moves Y f g x1 x2 up) : Bump Y f g x1 x2 := by
  cases up
  · exact Or.inr h
  · exact Or.inl h

/-- The trees of one window. -/
def extBody {σ1 σ2 : Type} (rt : σ1 → ℕ → ℕ → Steps ℤ) (ra rb : σ2 → ℕ → ℕ → Steps ℤ) (rfo rfn : ℕ → Steps ℤ) (x1 x2 : ℕ) (up : Bool) (w : Win Q σ1 σ2) : Steps (Win Q σ1 σ2) :=
  match w.B with
  | .short t s bs => do
    let t' ← extShort rfn (rt s) w.W.2 x1 x2 t
    return ⟨w.D, w.W, .short t' s bs⟩
  | .long l => do
    let l' ← traverseL (fun e => do
      let L ← extLay rfo rfn (ra e.2.2.1) (rb e.2.2.1) w.W.2 x1 x2 up e.2.1
      return (e.1, L, e.2.2)) l
    return ⟨w.D, w.W, .long l'⟩

variable {C : View Q} {Sc : Scores C.S C.M C.Y τ b1 b2} {fo fn : ℕ → ℕ} {x1 x2 : ℕ} {up : Bool} {K0 : Finset ℕ} {ag ag1 ag2 : ℕ} {W : ℕ × ℕ} {D : ℕ}

/-- The sizes that the depth `λ` of the trees has to allow: `Y + 1 ≤ 2^λ`. A window has at most `Y` rows and a layer at most `Y` pivots. -/
theorem size_rows (hC : IsView C) (hlam : C.Y + 1 ≤ 2 ^ lam) (hW : W.2 ≤ C.Y) (K : Finset ℕ) : #(winRows K W) ≤ 2 ^ lam ∧ W.2 + 1 ≤ 2 ^ lam ∧
    ∀ {q : ℕ} {L : Lay}, IsLay C K0 W D q lam L → L.second.R.size ≤ 2 ^ lam := by
  refine ⟨((card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)).trans hlam, by omega, fun {q L} h => ?_⟩
  have hL := h.listed
  have hc : L.second.R.size = #(layer C.P0 W D q) := h.second.rows.size_eq
  rw [hc]
  refine (card_le_card_of_injOn (t := Finset.Icc 1 C.Y) Prod.snd (fun p hp => ?_) fun a ha b hb e => ?_).trans ((by rw [Nat.card_Icc]; omega : _ ≤ C.Y + 1).trans hlam)
  · have := hC.P0.key p (layer_pts hp).1; exact mem_coe.2 (mem_Icc.2 this)
  · exact hC.P0.inj_key a (layer_pts ha).1 b (layer_pts hb).1 e

theorem extBody_spec (hC : IsView C) (h1 : IsProf C.Y fo) (h2 : IsProf C.Y fn) (hm : Moves C.Y fo fn x1 x2 up) (hW : W.2 ≤ C.Y) {w : Win Q Sc.σ1 Sc.σ2} (hw : w.W = W)
    (h : IsBody (C.prof fo) Sc ag K0 lam D W w.B) {rfo rfn : ℕ → Steps ℤ} (hrfo : RdF (C.prof fo) rfo τ) (hrfn : RdF (C.prof fn) rfn τ) (hl : 1 ≤ lam)
    (hlam : C.Y + 1 ≤ 2 ^ lam) :
    (extBody Sc.rt Sc.ra Sc.rb rfo rfn x1 x2 up w).val.D = w.D ∧ (extBody Sc.rt Sc.ra Sc.rb rfo rfn x1 x2 up w).val.W = w.W ∧
    IsBody (C.prof fn) Sc ag K0 lam D W (extBody Sc.rt Sc.ra Sc.rb rfo rfn x1 x2 up w).val.B ∧
    (extBody Sc.rt Sc.ra Sc.rb rfo rfn x1 x2 up w).cost ≤ 1251 * ((Q + 1) * (lam ^ 2 * (lam + 2 * τ))) := by
  obtain ⟨D', W', B⟩ := w
  dsimp only at hw h ⊢; subst hw
  have p := (pow_facts (τ := τ) hl).1
  have sz := size_rows (K0 := K0) (D := D) (hC.prof h1) (lam := lam) hlam hW C.K
  rcases B with ⟨t, s, bs⟩ | l
  · obtain ⟨e, h3, h4⟩ := h
    obtain ⟨a1, a2⟩ := extShort_spec (hC.prof h1) h2 hm.bump hW h3 (τ := τ) (rf := rfn) hrfn (fun x z => Sc.rt_ok h4 x z) hl sz.1 sz.2.1
    refine ⟨rfl, rfl, ⟨e, a1, h4⟩, ?_⟩
    simp only [extBody, cost_bind, cost_pure, add_zero]
    refine a2.trans ?_
    calc 204 * (lam ^ 2 * (lam + 2 * τ)) ≤ 1251 * (1 * (lam ^ 2 * (lam + 2 * τ))) := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  · obtain ⟨h3, h4, h5⟩ := h
    have hlen : l.length = Q := by have := congrArg List.length h4; simpa using this
    have lay : ∀ e ∈ l, IsLay (C.prof fn) K0 W' D (C.χ e.1) lam (extLay rfo rfn (Sc.ra e.2.2.1) (Sc.rb e.2.2.1) W'.2 x1 x2 up e.2.1).val ∧
        (extLay rfo rfn (Sc.ra e.2.2.1) (Sc.rb e.2.2.1) W'.2 x1 x2 up e.2.1).val.second.R = e.2.1.second.R ∧
        (extLay rfo rfn (Sc.ra e.2.2.1) (Sc.rb e.2.2.1) W'.2 x1 x2 up e.2.1).cost ≤ 1250 * (lam ^ 2 * (lam + 2 * τ)) := fun e he => by
      have hb := (h5 e he).1
      have hs := (h5 e he).2
      have hra : RdA C W' e.2.1.second.R (Sc.ra e.2.2.1) τ := fun j hj x => Sc.ra_ok hs j hj x
      have hrb : RdB C W' e.2.1.second.R (Sc.rb e.2.2.1) τ := fun i hi z => Sc.rb_ok hs i hi z
      cases up with
      | false => exact extLay_spec (C := C.prof fo) (f := fn) (hC.prof h1) h2 hm hW false (rfo := rfo) (rfn := rfn) hb hrfo hrfn hra hrb hl sz.1 (sz.2.2 hb) sz.2.1
      | true => exact extLay_spec (C := C.prof fn) (f := fo) (hC.prof h2) h1 hm hW true (rfo := rfo) (rfn := rfn) hb hrfo hrfn hra hrb hl sz.1 (sz.2.2 hb) sz.2.1
    simp only [extBody, val_bind, val_pure, cost_bind, cost_pure, add_zero, val_traverseL, true_and]
    refine ⟨⟨h3, ?_, fun e he => ?_⟩, ?_⟩
    · rw [List.map_map]; exact h4
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      refine ⟨(lay e' he').1, ?_⟩
      change Sc.is2 C.P W' D (extLay rfo rfn (Sc.ra e'.2.2.1) (Sc.rb e'.2.2.1) W'.2 x1 x2 up e'.2.1).val.second.R ag e'.2.2.1
      rw [(lay e' he').2.1]; exact (h5 e' he').2
    · refine (cost_traverseL_le _ l (1250 * (lam ^ 2 * (lam + 2 * τ))) fun e he => by
        simp only [cost_bind, cost_pure, add_zero]; exact (lay e he).2.2).trans ?_
      rw [hlen]
      generalize lam ^ 2 * (lam + 2 * τ) = X at *
      have e1 : (1250 * X + 1) * Q = 1250 * (Q * X) + Q * 1 := by ring
      have e2 : 1251 * ((Q + 1) * X) = 1251 * (Q * X) + 1251 * X := by ring
      have e3 := Nat.mul_le_mul_left Q p
      omega

/-- A window with neither end of the interval keeps its trees. -/
theorem body_keep (hC : IsView C) (h1 : IsProf C.Y fo) (h2 : IsProf C.Y fn) (hm : Moves C.Y fo fn x1 x2 up) (hW : W.2 ≤ C.Y) (hn : ¬ Hit x1 x2 W) {B : Body Q Sc.σ1 Sc.σ2}
    (h : IsBody (C.prof fo) Sc ag K0 lam D W B) : IsBody (C.prof fn) Sc ag K0 lam D W B := by
  rcases B with ⟨t, s, bs⟩ | l
  · exact ⟨h.1, h.2.1.keep (hC.prof h1) hm.bump hn hW, h.2.2⟩
  · refine ⟨h.1, h.2.1, fun e he => ⟨?_, (h.2.2 e he).2⟩⟩
    have hb := (h.2.2 e he).1
    cases up with
    | false => exact IsLay.keep (C := C.prof fo) (f := fn) (hC.prof h1) h2 hm hW hn false hb
    | true => exact IsLay.keep (C := C.prof fn) (f := fo) (hC.prof h2) h1 hm hW hn true hb

/-- One scale: the windows with `x₁`, and the other windows with `x₂+1`. -/
def extRow {σ1 σ2 : Type} (rt : σ1 → ℕ → ℕ → Steps ℤ) (ra rb : σ2 → ℕ → ℕ → Steps ℤ) (rfo rfn : ℕ → Steps ℤ) (x1 x2 : ℕ) (up : Bool) (a : Array (Win Q σ1 σ2)) :
    Steps (Array (Win Q σ1 σ2)) := do
  let a' ← change3 Win.W (fun w => decide (w.W.1 < x1 ∧ x1 ≤ w.W.2)) (extBody rt ra rb rfo rfn x1 x2 up) a x1
  change3 Win.W (fun w => decide (¬ (w.W.1 < x1 ∧ x1 ≤ w.W.2) ∧ w.W.1 < x2 + 1 ∧ x2 + 1 ≤ w.W.2)) (extBody rt ra rb rfo rfn x1 x2 up) a' (x2 + 1)

theorem WinArr.congr {α : Type} [Inhabited α] {W : α → ℕ × ℕ} {a b : Array α} (h : WinArr W a) (hs : b.size = a.size) (hW : ∀ i < a.size, W b[i]! = W a[i]!) : WinArr W b :=
  ⟨fun i j hij hj => by rw [hs] at hj; rw [hW i (by omega), hW j hj]; exact h.lo i j hij hj, fun i j hij hj => by rw [hs] at hj; rw [hW i (by omega), hW j hj]; exact h.hi i j hij hj,
    fun z i hi hz => by rw [hs] at hi; rw [hW i (by omega)] at hz; rw [hW _ hi]; exact h.three z i hi hz⟩

theorem extRow_spec (hC : IsView C) (h1 : IsProf C.Y fo) (h2 : IsProf C.Y fn) (hm : Moves C.Y fo fn x1 x2 up) (hD : IsScale C.S C.M D)
    {a : Array (Win Q Sc.σ1 Sc.σ2)} (h : IsRow (C.prof fo) Sc ag K0 lam D a) {rfo rfn : ℕ → Steps ℤ} (hrfo : RdF (C.prof fo) rfo τ) (hrfn : RdF (C.prof fn) rfn τ) (hl : 1 ≤ lam)
    (hlam : C.Y + 1 ≤ 2 ^ lam) :
    IsRow (C.prof fn) Sc ag K0 lam D (extRow Sc.rt Sc.ra Sc.rb rfo rfn x1 x2 up a).val ∧
    (extRow Sc.rt Sc.ra Sc.rb rfo rfn x1 x2 up a).cost ≤ 7540 * ((Q + 1) * (lam ^ 2 * (lam + 2 * τ))) := by
  classical
  have hWY : ∀ i < a.size, a[i]!.W.2 ≤ C.Y := fun i hi => (windows_basic hC.P0 (hD.pos hC.hS).1 hC.hY ((h.set _).2 ⟨i, hi, rfl⟩)).2.1
  set g := extBody Sc.rt Sc.ra Sc.rb rfo rfn x1 x2 up with hg
  have sp := fun i (hi : i < a.size) => extBody_spec (Sc := Sc) hC h1 h2 hm (hWY i hi) (w := a[i]!) rfl (h.body i hi).2 hrfo hrfn hl hlam
  unfold extRow
  simp only [val_bind, cost_bind]
  obtain ⟨c1, c2, c3⟩ := change3_spec (t := fun w => decide (w.W.1 < x1 ∧ x1 ≤ w.W.2)) (g := g) h.arr (z := x1) (fun i _ h => by have := of_decide_eq_true h; omega)
    (fun i hi _ => (sp i hi).2.2.2) h.size
  generalize change3 Win.W (fun w => decide (w.W.1 < x1 ∧ x1 ≤ w.W.2)) g a x1 = r at *
  have W1 : ∀ i < a.size, r.val[i]!.W = a[i]!.W := fun i hi => by rw [c2 i hi]; split_ifs; exacts [(sp i hi).2.1, rfl]
  have keep : ∀ i < a.size, ¬ (a[i]!.W.1 < x1 ∧ x1 ≤ a[i]!.W.2) → r.val[i]! = a[i]! := fun i hi hn => by rw [c2 i hi, ite_eq_right (by simpa using hn)]
  obtain ⟨d1, d2, d3⟩ := change3_spec (t := fun w => decide (¬ (w.W.1 < x1 ∧ x1 ≤ w.W.2) ∧ w.W.1 < x2 + 1 ∧ x2 + 1 ≤ w.W.2)) (g := g) (h.arr.congr c1 W1) (z := x2 + 1)
    (c := 1251 * ((Q + 1) * (lam ^ 2 * (lam + 2 * τ)))) (lam := lam)
    (fun i _ h => by have := of_decide_eq_true h; omega) (fun i hi h => by
      rw [c1] at hi
      have h := of_decide_eq_true h; rw [W1 i hi] at h
      rw [keep i hi h.1]; exact (sp i hi).2.2.2) (by rw [c1]; exact h.size)
  generalize change3 Win.W (fun w => decide (¬ (w.W.1 < x1 ∧ x1 ≤ w.W.2) ∧ w.W.1 < x2 + 1 ∧ x2 + 1 ≤ w.W.2)) g r.val (x2 + 1) = r' at *
  rw [c1] at d1 d2
  have cell : ∀ i < a.size, r'.val[i]! = if Hit x1 x2 a[i]!.W then (g a[i]!).val else a[i]! := fun i hi => by
    rw [d2 i hi, W1 i hi]
    by_cases k1 : a[i]!.W.1 < x1 ∧ x1 ≤ a[i]!.W.2
    · rw [ite_eq_right (by simp [k1]), c2 i hi, ite_eq_left (by simpa using k1), ite_eq_left (show Hit x1 x2 a[i]!.W from Or.inl k1)]
    · rw [keep i hi k1]
      by_cases k2 : a[i]!.W.1 < x2 + 1 ∧ x2 + 1 ≤ a[i]!.W.2
      · rw [ite_eq_left (decide_eq_true ⟨k1, k2⟩), ite_eq_left (show Hit x1 x2 a[i]!.W from Or.inr k2)]
      · rw [ite_eq_right (fun h => k2 (of_decide_eq_true h).2), ite_eq_right (by unfold Hit; tauto)]
  have W2 : ∀ i < a.size, r'.val[i]!.W = a[i]!.W := fun i hi => by rw [cell i hi]; split_ifs; exacts [(sp i hi).2.1, rfl]
  refine ⟨⟨h.arr.congr d1 W2, by rw [d1]; exact h.size, fun W => (h.set W).trans ?_, fun i hi => ?_⟩, ?_⟩
  · rw [d1]; constructor <;> rintro ⟨i, hi, e⟩ <;> exact ⟨i, hi, by rw [← e, W2 i hi]⟩
  · rw [d1] at hi
    rw [W2 i hi, cell i hi]
    split_ifs with hh
    · exact ⟨(sp i hi).1.trans (h.body i hi).1, (sp i hi).2.2.1⟩
    · exact ⟨(h.body i hi).1, body_keep hC h1 h2 hm (hWY i hi) hh (h.body i hi).2⟩
  · have p := pow_facts (τ := τ) hl
    have q0 : lam ≤ lam ^ 2 * (lam + 2 * τ) := (Nat.le_mul_of_pos_right _ (by omega : 0 < lam + 2 * τ)).trans p.2
    have q1 : lam ^ 2 * (lam + 2 * τ) ≤ (Q + 1) * (lam ^ 2 * (lam + 2 * τ)) := Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- **All trees of a copy at an external event.** -/
def extCopy {σ1 σ2 : Type} (rt : σ1 → ℕ → ℕ → Steps ℤ) (ra rb : σ2 → ℕ → ℕ → Steps ℤ) (rfo rfn : ℕ → Steps ℤ) (x1 x2 : ℕ) (up : Bool) (G : List (Array (Win Q σ1 σ2))) :
    Steps (List (Array (Win Q σ1 σ2))) := traverseL (extRow rt ra rb rfo rfn x1 x2 up) G

/-- **The repairs in `External`**: the invariant holds again for the new profile; the time is `Õ(1)`. -/
theorem extCopy_spec (hC : IsView C) (h1 : IsProf C.Y fo) (h2 : IsProf C.Y fn) (hm : Moves C.Y fo fn x1 x2 up) {G : List (Array (Win Q Sc.σ1 Sc.σ2))}
    (h : IsCopy (C.prof fo) Sc ag K0 lam G) {rfo rfn : ℕ → Steps ℤ} (hrfo : RdF (C.prof fo) rfo τ) (hrfn : RdF (C.prof fn) rfn τ) (hl : 1 ≤ lam) (hlam : C.Y + 1 ≤ 2 ^ lam) :
    IsCopy (C.prof fn) Sc ag K0 lam (extCopy Sc.rt Sc.ra Sc.rb rfo rfn x1 x2 up G).val ∧
    (extCopy Sc.rt Sc.ra Sc.rb rfo rfn x1 x2 up G).cost ≤ 7542 * ((Q + 1) * (lam ^ 2 * (lam + 2 * τ)) * (Nat.log 2 C.M + 1)) := by
  have row : ∀ a D, IsScale C.S C.M D → IsRow (C.prof fo) Sc ag K0 lam D a → IsRow (C.prof fn) Sc ag K0 lam D (extRow Sc.rt Sc.ra Sc.rb rfo rfn x1 x2 up a).val ∧
      (extRow Sc.rt Sc.ra Sc.rb rfo rfn x1 x2 up a).cost ≤ 7540 * ((Q + 1) * (lam ^ 2 * (lam + 2 * τ))) := fun a D hD hr =>
    extRow_spec (C := C) (Sc := Sc) hC h1 h2 hm hD hr hrfo hrfn hl hlam
  unfold extCopy; rw [val_traverseL]
  generalize extRow Sc.rt Sc.ra Sc.rb rfo rfn x1 x2 up = F at *
  refine ⟨⟨by rw [List.length_map]; exact h.len, fun a ha => ?_, fun D hD => ?_⟩, ?_⟩
  · obtain ⟨a, haG, rfl⟩ := List.mem_map.1 ha
    obtain ⟨D, hD, hr⟩ := h.sound a haG
    exact ⟨D, hD, (row a D hD hr).1⟩
  · obtain ⟨a, ha, hr⟩ := h.full D hD
    exact ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, (row a D hD hr).1⟩
  · refine (cost_traverseL_le F G (7540 * ((Q + 1) * (lam ^ 2 * (lam + 2 * τ)))) fun a ha => by
      obtain ⟨D, hD, hr⟩ := h.sound a ha; exact (row a D hD hr).2).trans ?_
    have p := (pow_facts (τ := τ) hl).1
    have hG : G.length ≤ Nat.log 2 C.M + 1 := h.len
    have q1 : lam ^ 2 * (lam + 2 * τ) ≤ (Q + 1) * (lam ^ 2 * (lam + 2 * τ)) := Nat.le_mul_of_pos_left _ (by omega)
    generalize (Q + 1) * (lam ^ 2 * (lam + 2 * τ)) = X at *
    calc _ ≤ (7541 * X) * (Nat.log 2 C.M + 1) + 1 * 1 := Nat.add_le_add (Nat.mul_le_mul (by omega) hG) (by omega)
      _ ≤ (7541 * X) * (Nat.log 2 C.M + 1) + X * (Nat.log 2 C.M + 1) := Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
      _ = _ := by ring

end RangeLIS.PaperText.Cube
