import RangeLIS.PaperText.CTimeRow

/-! # Time, 10: the stored trees when a point appears or disappears (§"Changing the copy")

The text uses two facts, (F1) and (F2), of §"legs" and the appendices. Here they are contracts, in the form in which the trees need them:
* `F1 C P' W l`: "The change returns a list of `O(S)` pairs of neighbouring starts `x-1,x` that contains all those for which `T(x,z)-T(x-1,z)` changes at some `z`";
  `l` lists the numbers `x`;
* `F2a C P' W R I`: "The change returns for each `i` the interval on which `a_i` changes"; `I[i] = (a,b)`, and it is empty if `a > b`.
Then "by (F1) the tree has `O(S)` seams, and we repair it" (`locShort`); "the first tree has at most two seams for each pivot, together at most `2r`. The second
tree has only `r` rows, and we build it again" (`locLay`). The companions are built again. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q : ℕ} {C : View Q} {W : ℕ × ℕ} {D q τ lam : ℕ} {P' : Finset (ℕ × ℕ)}

/-- The copy with another set of points. -/
def View.pts (C : View Q) (P' : Finset (ℕ × ℕ)) : View Q := { C with P := P' }

/-- (F1), the list of the pairs of neighbouring starts. -/
def F1 (C : View Q) (P' : Finset (ℕ × ℕ)) (W : ℕ × ℕ) (l : List ℕ) : Prop :=
  ∀ x z, W.1 < x → x ≤ z → z ≤ W.2 → T C.M P' x z - T C.M P' (x-1) z ≠ T C.M C.P x z - T C.M C.P (x-1) z → x ∈ l

/-- (F2), the interval of the starts `x < p₂` for which the first leg of the pivot number `i` changes. -/
def F2a (C : View Q) (P' : Finset (ℕ × ℕ)) (W : ℕ × ℕ) (R : Array (ℕ × ℕ)) (I : List (ℕ × ℕ)) : Prop :=
  I.length = R.size ∧ ∀ i < R.size, ∀ x, W.1 ≤ x → x < R[i]!.2 → (ch P' (0, x) R[i]! ≠ ch C.P (0, x) R[i]! ↔ I[i]!.1 ≤ x ∧ x ≤ I[i]!.2)

/-- A point appears or disappears. -/
def OneStep (P P' : Finset (ℕ × ℕ)) : Prop := ∃ c, P' = insert c P ∨ P = insert c P'

/-- All scores change by at most one, and all in the same direction. -/
theorem OneStep.dir {P : Finset (ℕ × ℕ)} (h : OneStep P P') :
    (∀ u v, ch P' u v = ch P u v ∨ ch P' u v = ch P u v + 1) ∨ ∀ u v, ch P u v = ch P' u v ∨ ch P u v = ch P' u v + 1 := by
  obtain ⟨c, rfl | rfl⟩ := h
  · exact Or.inl fun u v => by have := ch_insert_le (P := P) (c := c) u v; omega
  · exact Or.inr fun u v => by have := ch_insert_le (P := P') (c := c) u v; omega

/-! ## A short window -/

/-- "The difference between two neighbouring rows is the sum of the differences between the adjacent starts from one to the other." -/
theorem F1.seam {l : List ℕ} (h : F1 C P' W l) {x z : ℕ} (hx : W.1 ≤ x) (hz : z ≤ W.2) : ∀ n, x + n ≤ z →
    T C.M P' (x+n) z - T C.M P' x z ≠ T C.M C.P (x+n) z - T C.M C.P x z → ∃ c ∈ l, x < c ∧ c ≤ x + n := by
  intro n; induction n with
  | zero => intro _ hne; exact absurd (by simp) hne
  | succ n ih =>
    intro hn hne
    by_cases hd : T C.M P' (x+(n+1)) z - T C.M P' (x+n) z = T C.M C.P (x+(n+1)) z - T C.M C.P (x+n) z
    · obtain ⟨c, h1, h2, h3⟩ := ih (by omega) (by intro e; apply hne; linarith)
      exact ⟨c, h1, h2, by omega⟩
    · exact ⟨x + (n+1), h _ z (by omega) (by omega) hz hd, by omega, by omega⟩

/-- Short window, step 2: the large tree is repaired at the seams of (F1), the companion is built again; `rt` reads the new scores. -/
def locShort (rf : ℕ → Steps ℤ) (rt : ℕ → ℕ → Steps ℤ) (β : ℕ) (l : List ℕ) (S : Duo ℕ) : Steps (Duo ℕ) := changeD id (β + 1) (fun x => pure x) (evS rf rt) S l

/-- **"Short windows"**: after the change of the scores the stored trees belong to the new set of points. -/
theorem locShort_spec (hC : IsView C) (hC' : IsView (C.pts P')) (hW : W.2 ≤ C.Y) {K0 : Finset ℕ} {S : Duo ℕ} (h : IsShort C K0 W lam S) {rf : ℕ → Steps ℤ}
    {rt : ℕ → ℕ → Steps ℤ} (hrf : RdF C rf τ) (hrt : RdT (C.pts P') W rt τ) {l : List ℕ} (hl' : F1 C P' W l) (hl : 1 ≤ lam)
    (h1 : #(winRows C.K W) ≤ 2 ^ lam) (h2 : W.2 + 1 ≤ 2 ^ lam) :
    IsShort (C.pts P') K0 W lam (locShort rf rt W.2 l S).val ∧ (locShort rf rt W.2 l S).val.extra = S.extra ∧
      (locShort rf rt W.2 l S).cost ≤ 60 * ((l.length + S.extra.length + 1) * (lam ^ 2 * (lam + 2 * τ))) :=
  changeD_spec (A := shortTab C W) (v' := (shortTab (C.pts P') W).v) h (shortTab_ok hC hW) (shortTab_ok hC' hW) (evS_ok (C := C.pts P') hrf hrt hW)
    (fun _ _ => ⟨rfl, Nat.zero_le _⟩) hl h1 h2 fun x hx y hy hxy j hj hf' hne => by
      change x < y at hxy; change y ≤ j at hf'; change j < W.2 + 1 at hj
      change ∃ c ∈ l, x < c ∧ c ≤ y
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hxy.le
      refine hl'.seam (mem_winRows.1 hx).1 (show j ≤ W.2 by omega) n hf' fun e => hne ?_
      change ((C.f (x+n) : ℤ) + T C.M P' (x+n) j) - (C.f x + T C.M P' x j) = ((C.f (x+n) : ℤ) + T C.M C.P (x+n) j) - (C.f x + T C.M C.P x j); linarith

/-! ## A layer -/

/-- The two ends of each interval: the interval `[a,b]` has its seams at `a` and at `b+1`. -/
def endsL : List (ℕ × ℕ) → Steps (List ℕ)
  | [] => do tick; return []
  | I :: l => do
    tick
    let r ← endsL l
    return I.1 :: (I.2 + 1) :: r

theorem endsL_spec : ∀ l : List (ℕ × ℕ), (∀ I ∈ l, I.1 ∈ (endsL l).val ∧ I.2 + 1 ∈ (endsL l).val) ∧ (endsL l).val.length = 2 * l.length ∧
    (endsL l).cost = l.length + 1 := by
  intro l; induction l with
  | nil => simp [endsL]
  | cons I l ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    simp only [endsL, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons, i2, i3, List.mem_cons]
    refine ⟨?_, by omega, by omega⟩
    rintro J (rfl | hJ)
    · simp
    · have := i1 J hJ; tauto

/-- Layer, step 2: the first tree is repaired at the two seams of each pivot, its companion is built again, and then the second tree is built again. `ra`, `rb` read the
new legs. -/
def locLay (rf : ℕ → Steps ℤ) (ra rb : ℕ → ℕ → Steps ℤ) (β : ℕ) (I : List (ℕ × ℕ)) (L : Lay) : Steps Lay := do
  let cuts ← endsL I
  let F ← changeD id L.second.R.size (firstPiv L.second.R) (evF rf ra) L.first cuts
  let T ← buildT (β + 1) (evB rf ra rb F) L.second.R L.second.J
  return ⟨F, T⟩

/-- "Each `a_i` changes on an interval of rows, so the first tree has at most two seams for each pivot." -/
theorem F2a.seam {R : Array (ℕ × ℕ)} {I : List (ℕ × ℕ)} (h : F2a C P' W R I) (hs : OneStep C.P P') {i : ℕ} (hi : i < R.size) {x y : ℕ} (hx : W.1 ≤ x)
    (hxy : x < y) (hy : y < R[i]!.2) (hne : ch P' (0, y) R[i]! - ch P' (0, x) R[i]! ≠ ch C.P (0, y) R[i]! - ch C.P (0, x) R[i]!) :
    ∃ c ∈ (endsL I).val, x < c ∧ c ≤ y := by
  have hiI : i < I.length := by rw [h.1]; exact hi
  have hm := (endsL_spec I).1 I[i]! (by rw [getElem!_pos I i hiI]; exact List.getElem_mem hiI)
  have a := h.2 i hi x hx (by omega); have b := h.2 i hi y (by omega) hy
  have one : (ch P' (0, x) R[i]! ≠ ch C.P (0, x) R[i]! ∧ ch P' (0, y) R[i]! = ch C.P (0, y) R[i]!) ∨
      (ch P' (0, x) R[i]! = ch C.P (0, x) R[i]! ∧ ch P' (0, y) R[i]! ≠ ch C.P (0, y) R[i]!) := by
    rcases hs.dir with d | d
    · have := d (0, x) R[i]!; have := d (0, y) R[i]!; omega
    · have := d (0, x) R[i]!; have := d (0, y) R[i]!; omega
  rcases one with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 := a.1 h1; have h4 : ¬ (I[i]!.1 ≤ y ∧ y ≤ I[i]!.2) := fun h => b.2 h h2
    exact ⟨_, hm.2, by omega, by omega⟩
  · have h3 := b.1 h2; have h4 : ¬ (I[i]!.1 ≤ x ∧ x ≤ I[i]!.2) := fun h => a.2 h h1
    exact ⟨_, hm.1, by omega, by omega⟩

/-- **"Layers"**: after the change of the scores the stored trees belong to the new set of points. -/
theorem locLay_spec (hC : IsView C) (hC' : IsView (C.pts P')) (hs : OneStep C.P P') (hW : W.2 ≤ C.Y) {K0 : Finset ℕ} {L : Lay} (h : IsLay C K0 W D q lam L)
    {rf : ℕ → Steps ℤ} {ra rb : ℕ → ℕ → Steps ℤ} (hrf : RdF C rf τ) (hra : RdA (C.pts P') W L.second.R ra τ) (hrb : RdB (C.pts P') W L.second.R rb τ)
    {I : List (ℕ × ℕ)} (hI : F2a C P' W L.second.R I) (hl : 1 ≤ lam) (h1 : #(winRows C.K W) ≤ 2 ^ lam) (h2 : L.second.R.size ≤ 2 ^ lam)
    (h3 : W.2 + 1 ≤ 2 ^ lam) :
    IsLay (C.pts P') K0 W D q lam (locLay rf ra rb W.2 I L).val ∧ (locLay rf ra rb W.2 I L).val.second.R = L.second.R ∧
      (locLay rf ra rb W.2 I L).val.first.extra = L.first.extra ∧
      (locLay rf ra rb W.2 I L).cost ≤ 1200 * ((L.second.R.size + L.first.extra.length + 1) * (lam ^ 2 * (lam + 2 * τ))) := by
  have hL := h.listed
  obtain ⟨e1, e2, e3⟩ := endsL_spec I
  obtain ⟨a1, a2, a3⟩ := changeD_spec (A := firstTab C W L.second.R) (v' := (firstTab (C.pts P') W L.second.R).v) (cuts := (endsL I).val) (τ := 2 * lam + 3 + 2 * τ)
    (jos := firstPiv L.second.R) h.first (firstTab_ok hC hW hL) (firstTab_ok hC' hW hL)
    (fun x hx j hj hf => ((evF_ok (C := C.pts P') hrf hra hL hW) x hx j hj hf).imp id fun h => h.trans (by omega))
    (fun x _ => ⟨rfl, ((firstPiv_spec hL x h2).2).trans (by omega)⟩) hl h1 h2 fun x hx y hy hxy j hj hf' hne => by
      change x < y at hxy; change j < L.second.R.size at hj
      change ∃ c ∈ (endsL I).val, x < c ∧ c ≤ y
      have hy' := ((firstPiv_spec hL y (lam := L.second.R.size) (Nat.lt_two_pow_self).le).1 j hj).1 hf'
      refine hI.seam hs hj (mem_winRows.1 hx).1 hxy hy' fun e => hne ?_
      change fstVal P' C.f L.second.R[j]! y - fstVal P' C.f L.second.R[j]! x = fstVal C.P C.f L.second.R[j]! y - fstVal C.P C.f L.second.R[j]! x
      unfold fstVal; linarith
  have r : Rows (secondTab (C.pts P') W D q) L.second.R L.second.J := ⟨h.second.rows.sorted, h.second.rows.set, h.second.rows.J⟩
  obtain ⟨b1, b2, b3⟩ := buildT_spec r (secondTab_ok hC' hW) (evB_ok hC' hW hL a1 hrf hra hrb hl) hl h2 h3
  refine ⟨⟨?_, b2⟩, b1, a2, ?_⟩
  · change IsDuo (firstTab (C.pts P') W L.second.R) _ _ _; exact a1
  · change (changeD id L.second.R.size (firstPiv L.second.R) (evF rf ra) L.first (endsL I).val).cost ≤ _ at a3
    change (buildT (W.2 + 1) (evB rf ra rb (changeD id L.second.R.size (firstPiv L.second.R) (evF rf ra) L.first (endsL I).val).val) L.second.R L.second.J).cost ≤ _ at b3
    simp only [locLay, cost_bind, cost_pure, add_zero, e3]
    rw [e2, hI.1] at a3; rw [hI.1]
    have p := pow_facts (τ := τ) hl
    have q1 : lam ^ 2 * (lam + (2 * lam + 3 + 2 * τ)) ≤ 6 * (lam ^ 2 * (lam + 2 * τ)) := by
      calc _ ≤ lam ^ 2 * (6 * (lam + 2 * τ)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have q2 : lam * (lam + (9 * lam + 19 * τ)) ≤ 10 * (lam ^ 2 * (lam + 2 * τ)) := by
      calc _ ≤ lam * (10 * (lam + 2 * τ)) := Nat.mul_le_mul_left _ (by omega)
        _ = 10 * (lam * (lam + 2 * τ)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ p.2
    generalize L.second.R.size = r at *
    generalize L.first.extra.length = s at *
    have a3' := a3.trans (Nat.mul_le_mul_left 60 (Nat.mul_le_mul_left (2 * r + s + 1) q1))
    have b3' := b3.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 41 (Nat.mul_le_mul_left r q2)) 2)
    generalize lam ^ 2 * (lam + 2 * τ) = X at *
    have f1 : 60 * ((2 * r + s + 1) * (6 * X)) = 720 * (r * X) + 360 * (s * X) + 360 * X := by ring
    have f2 : 41 * (r * (10 * X)) = 410 * (r * X) := by ring
    have f3 : 1200 * ((r + s + 1) * X) = 1200 * (r * X) + 1200 * (s * X) + 1200 * X := by ring
    have f4 : r * 1 ≤ r * X := Nat.mul_le_mul_left _ p.1
    omega

end RangeLIS.PaperText.Cube
