import RangeLIS.Curve.DoorSizeFrame

/-!
# The size of the stored numbers, part 2: the run

**Paper:** `sec:formal`, "The size of the numbers".

**`curve_frame_sized`**: after any `t` operations of any policy, **on every tape**, for every program `A` of a group: all numbers of the file and of the frame are small.  **`curve_frame_events`**: also after every single event of the next assignment.  **`curve_frame_poly`**: with one bound `(n+t+2)^c`, if the limits that the program is given are at most `(n+2)^k`; `c = k + 9`.

| field | bound |
|---|---|
| file: slots of a leaf, height, leaves, tree, slots | `128 (n+2)` |
| `X`, `n`, random integers, slots of the mirror | `128 (n+2)` |
| `E`, `U`, `V`, `Q`, `age`, `used` | the largest limit `C` |
| `date` | `4 n` for each operation |
| `credit` | `V`, and `U` more for each operation |

**Not covered** (see `DoorSizeFrame.lean`): the group `live`, the values of the array, lengths of arrays, numbers inside of one operation.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open Steps
open RangeLIS.BelowHalf (Phase Policy Reply File FileInv buildS buildS_spec arrayRun)
open RangeLIS.BelowHalf.Frame (file_size)
open RangeLIS.PaperText.Below.TextFile (FileT thin assignT)
open RangeLIS.PaperText.Below (All.cnt_ofN)
open RangeLIS.Curve.Ind

variable {A : Maker} {B : ℕ} {cap : Caps} {sd : Seed} {n d c : ℕ}

/-- **All numbers of the state but those of the group.** -/
def stateN (Z : ℤ) (C D P : ℕ) (σ : FileT × Frame A) : Prop := PaperText.Below.All.Num.file Z σ.1 ∧ frameN Z C D P σ.2

/-! ### An assignment -/

/-- The state after the events `zs`, a prefix of those of the assignment `L[p] := v`. -/
theorem assign_part {L : List ℤ} {σ : FileT × Frame A} (h : Whole cap sd L d c σ) {p : ℕ} (hp : p < L.length) (v : ℤ) {zs : List Phase} (hz : zs <+: (assignT σ.1 p v).val.2) :
    Whole cap sd (L.set p v) (d + 4 * L.length) (c + cap.U) ((assignT σ.1 p v).val.1, (pushesT σ.2.pay zs).val) := by
  obtain ⟨⟨D, i, e⟩, w⟩ := h
  obtain ⟨D', i', e', q1, q2⟩ := events_in i hp v
  rw [e] at hz ⊢
  refine ⟨⟨D', i', e'⟩, ?_⟩
  rw [List.length_set]
  exact (pushes_in zs (pay_in w) fun z m => q1 z (hz.subset m)).mono (Nat.add_le_add_left (hz.length_le.trans q2) _) le_rfl

theorem assign_in {L : List ℤ} {σ : FileT × Frame A} (h : Whole cap sd L d c σ) {p : ℕ} (hp : p < L.length) (v : ℤ) :
    Whole cap sd (L.set p v) (d + 4 * L.length) (c + cap.U) ((curveService A B cap).assign σ p v).val := by
  have := assign_part h hp v (List.prefix_refl _)
  simpa only [curveService, val_bind, val_pure] using this

/-! ### The run -/

theorem start_whole (A : Maker) (B : ℕ) (cap : Caps) (w : List Bool) (L : List ℤ) (hL : 0 < L.length) :
    ∃ sd : Seed, seedN (128 * ((L.length : ℤ) + 2)) sd ∧ Whole cap sd L 0 cap.V ((curveService A B cap).start w L).val := by
  have b := (buildS_spec L).1
  have e := (PaperText.Below.TextFile.buildT_eq L).1
  have s := file_size hL b
  have k : (thin (buildS L).val).keys.size = L.length := by
    show (buildS L).val.keys.size = _
    rw [s.keys, List.size_toArray]
  have o : ∀ p, some p ∈ (thin (buildS L).val).own → p < L.length := fun p hp => by
    obtain ⟨i, h⟩ := BelowHalf.Words.getD_of hp
    exact s.own i p h
  refine ⟨⟨(thin (buildS L).val).own.size, L.length, (drawT B L.length w).val.toArray⟩, ⟨?_, by omega, fun x hx => ?_⟩, ?_⟩
  · have : (thin (buildS L).val).own.size ≤ 12 * L.length := s.size
    omega
  · have := draw_lt B L.length w x (by simpa using hx)
    omega
  · simp only [curveService, val_bind, val_pure, e, k]
    exact ⟨⟨_, b, rfl⟩, start_in A B cap w L.length o⟩

/-- **Any number of operations.** -/
theorem reach_whole {π : Policy} (hπ : π.Valid n) : ∀ (t : ℕ) {L : List ℤ} {σ : (curveService A B cap).State} {d c : ℕ} (seen : List Reply), L.length = n → Whole cap sd L d c σ →
    let r := (curveService A B cap).reach π t σ seen; Whole cap sd (arrayRun L r.2) (d + t * (4 * n)) (c + t * cap.U) r.1
  | 0, L, σ, d, c, seen, hL, h => by simpa [BelowHalf.Service.reach, arrayRun] using h
  | t + 1, L, σ, d, c, seen, hL, h => by
    have e1 : (t + 1) * (4 * n) = 4 * n + t * (4 * n) := by rw [Nat.succ_mul, Nat.add_comm]
    have e2 : (t + 1) * cap.U = cap.U + t * cap.U := by rw [Nat.succ_mul, Nat.add_comm]
    cases hq : π seen with
    | none =>
      simp only [BelowHalf.Service.reach, hq]
      exact ⟨h.1, h.2.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩
    | some q =>
      have hv := hπ seen q hq
      cases q with
      | assign p v =>
        have hp : p < L.length := by rw [hL]; exact hv
        have a := assign_in (B := B) h hp v
        have := reach_whole hπ t (.ack :: seen) ((List.length_set ..).trans hL) a
        simp only [BelowHalf.Service.reach, hq, BelowHalf.Service.serve, val_bind, val_pure, e1, e2, ← Nat.add_assoc]
        rw [hL] at this
        exact this
      | ask l r =>
        have := reach_whole hπ t (.len ((curveService A B cap).ask σ l r).val :: seen) hL h
        simp only [BelowHalf.Service.reach, hq, BelowHalf.Service.serve, val_bind, val_pure]
        exact ⟨this.1, this.2.mono (by rw [e1]; omega) (by rw [e2]; omega)⟩

/-- From the condition to the list. -/
theorem list_of {L : List ℤ} (hL : 0 < L.length) {C : ℕ} (hC : capsN C cap) (hs : seedN (128 * ((L.length : ℤ) + 2)) sd) {σ : FileT × Frame A} (h : Whole cap sd L d c σ) :
    stateN (128 * ((L.length : ℤ) + 2)) C d c σ := by
  obtain ⟨σ₁, sd', cap', mirror, date, age, used, credit, live⟩ := σ
  obtain ⟨⟨D, i, rfl⟩, h1, h2, h3, h4, h5, h6, h7⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  subst h1 h2
  have F := file_size hL i
  obtain ⟨t1, t2, t3, t4⟩ := F.params
  refine ⟨⟨by omega, by omega, by omega, All.cnt_ofN (BelowHalf.Frame.lay_of (by omega) _ F.tree), fun p hp => ?_⟩, hs, hC, fun p hp => ?_, h4, h5.trans hC.1, h6.trans hC.2.2.1, h7⟩
  · obtain ⟨j, h⟩ := BelowHalf.Words.getD_of hp
    have := F.own j p h; omega
  · have := h3 p hp; omega

/-! ### The theorems -/

/-- **After `t` operations of any policy, on every tape**, for every program `A` of a group: the numbers of the file and of the frame.  Nothing is said about the group itself (the field `live`). -/
theorem curve_frame_sized (A : Maker) (B : ℕ) (cap : Caps) {C : ℕ} (hC : capsN C cap) (L : List ℤ) (hL : 0 < L.length) (w : List Bool) {π : Policy} (hπ : π.Valid L.length) (t : ℕ) :
    let V := curveService A B cap; let r := V.reach π t (V.start w L).val []
    stateN (128 * ((L.length : ℤ) + 2)) C (t * (4 * L.length)) (cap.V + t * cap.U) r.1 ∧ r.1.1.keys = (arrayRun L r.2).toArray := by
  intro V r
  obtain ⟨sd, hs, h⟩ := start_whole A B cap w L hL
  have := reach_whole hπ t [] rfl h
  rw [Nat.zero_add] at this
  have k := BelowHalf.length_arrayRun L r.2
  refine ⟨?_, ?_⟩
  · have := list_of (by rw [k]; exact hL) hC (by rw [k]; exact hs) this
    rw [k] at this; exact this
  · obtain ⟨⟨D, i, e⟩, -⟩ := this
    have := (file_size (by rw [k]; exact hL) i).keys
    exact (congrArg FileT.keys e).trans this

/-- **After every single event** of the next assignment `L[p] := v`: the file has made all its changes, and the frame has got the events `zs`. -/
theorem curve_frame_events (A : Maker) (B : ℕ) (cap : Caps) {C : ℕ} (hC : capsN C cap) (L : List ℤ) (hL : 0 < L.length) (w : List Bool) {π : Policy} (hπ : π.Valid L.length) (t : ℕ) {p : ℕ} (hp : p < L.length) (v : ℤ) :
    let V := curveService A B cap; let r := V.reach π t (V.start w L).val []; let R := (assignT r.1.1 p v).val
    (V.assign r.1 p v).val = (R.1, (pushesT r.1.2.pay R.2).val) ∧
      ∀ zs, zs <+: R.2 → stateN (128 * ((L.length : ℤ) + 2)) C ((t + 1) * (4 * L.length)) (cap.V + (t + 1) * cap.U) (R.1, (pushesT r.1.2.pay zs).val) := by
  intro V r R
  refine ⟨by simp only [V, curveService, val_bind, val_pure]; rfl, fun zs hz => ?_⟩
  obtain ⟨sd, hs, h⟩ := start_whole A B cap w L hL
  have := reach_whole hπ t [] rfl h
  have k := BelowHalf.length_arrayRun L r.2
  have := assign_part this (by rw [k]; exact hp) v hz
  have k' : ((arrayRun L r.2).set p v).length = L.length := (List.length_set ..).trans k
  have := list_of (by rw [k']; exact hL) hC (by rw [k']; exact hs) this
  rw [k', k, Nat.zero_add, ← Nat.succ_mul, Nat.add_assoc, ← Nat.succ_mul] at this
  exact this

theorem file_mono {Z Z' : ℤ} (h : Z ≤ Z') {F : FileT} (f : PaperText.Below.All.Num.file Z F) : PaperText.Below.All.Num.file Z' F := by
  have cnt : ∀ t, PaperText.Below.All.Num.cnt Z t → PaperText.Below.All.Num.cnt Z' t := by
    intro t
    induction t with
    | leaf m => exact fun q => le_trans (b := Z) q h
    | node m l r il ir => exact fun q => ⟨q.1.trans h, il q.2.1, ir q.2.2⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := f
  exact ⟨f1.trans h, f2.trans h, f3.trans h, cnt _ f4, fun p hp => (f5 p hp).trans h⟩

/-- **One bound for all**: if the limits are at most `(n+2)^k`, every number of the file and of the frame is at most `(n+t+2)^(k+9)` after `t` operations. -/
theorem curve_frame_poly (A : Maker) (B : ℕ) (cap : Caps) {k : ℕ} (L : List ℤ) (hL : 0 < L.length) (hC : capsN ((L.length + 2) ^ k) cap) (w : List Bool) {π : Policy} (hπ : π.Valid L.length) (t : ℕ) :
    let V := curveService A B cap; let r := V.reach π t (V.start w L).val []
    let M := (L.length + t + 2) ^ (k + 9); stateN (M : ℤ) M M M r.1 := by
  intro V r M
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, -⟩ := curve_frame_sized A B cap hC L hL w hπ t
  have m2 : (L.length + 2) ^ k ≤ (L.length + t + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  have p1 : 1 ≤ (L.length + t + 2) ^ k := Nat.one_le_pow _ _ (by omega)
  have p8 : 2 ^ 8 ≤ (L.length + t + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have e : M = (L.length + t + 2) ^ k * ((L.length + t + 2) ^ 8 * (L.length + t + 2)) := by show _ ^ (k + 9) = _; ring
  have big : ∀ x, x ≤ (L.length + t + 2) ^ k * (2 ^ 8 * (L.length + t + 2)) → x ≤ M := fun x hx => by
    rw [e]; exact hx.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p8))
  have bZ : 128 * (L.length + 2) ≤ M := big _ (by nlinarith)
  have bC : (L.length + 2) ^ k ≤ M := big _ (by nlinarith)
  have bD : t * (4 * L.length) ≤ M := by
    have q : t * (4 * L.length) ≤ (L.length + t + 2) ^ 2 := by
      zify; nlinarith [sq_nonneg ((L.length : ℤ) - t)]
    exact q.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have bP : cap.V + t * cap.U ≤ M := by
    have u := hC.2.1; have v := hC.2.2.1
    refine big _ ?_
    calc cap.V + t * cap.U ≤ (L.length + t + 2) ^ k + t * (L.length + t + 2) ^ k := Nat.add_le_add (v.trans m2) (Nat.mul_le_mul_left _ (u.trans m2))
      _ = (L.length + t + 2) ^ k * (1 + t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have bZ' : 128 * ((L.length : ℤ) + 2) ≤ (M : ℤ) := by exact_mod_cast bZ
  generalize r.1 = σ at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  exact ⟨file_mono bZ' h1, ⟨h2.1.trans bZ', h2.2.1.trans bZ', fun x hx => (h2.2.2 x hx).trans bZ'⟩, ⟨h3.1.trans bC, h3.2.1.trans bC, h3.2.2.1.trans bC, h3.2.2.2.trans bC⟩,
    fun p hp => (h4 p hp).trans bZ', h5.trans bD, h6.trans bC, h7.trans bC, h8.trans bP⟩

end RangeLIS.Curve.Top
