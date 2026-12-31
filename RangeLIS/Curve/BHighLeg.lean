import RangeLIS.Curve.BHighGo

/-!
# B4, a high cell: one leg of a layer, every event an adoption

**Paper:** `lem:small`, `lem:small-lists`.

"Here the leg adoption is immediate. T2 with `H = P_C = 1` uses the direct entries on either side of one event and its signed indices. Ages of zero are free."

**`leg_good`**: what `High.leg` answers is right in the sense of T2 (`Adopted.Good`), with at most two flags for one event, and with `H = P_C = 1`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open RangeLIS.BelowHalf (Term band)
open RangeLIS.BelowHalf.Piece (Turns Keep)
open RangeLIS.BelowHalf.Meet (Mat)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ} {c : High σl} {l : Lay} {k κ : ℕ} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)}

/-- The dates of the numbers that do not exist yet can be put after `now`. -/
theorem HighIs.far (h : HighIs K V q c Z act s₀ now k κ date ver) : ∃ date', HighIs K V q c Z act s₀ now k κ date' ver ∧ ∀ i, c.log.size < i → now < date' i := by
  have old : ∀ i ≤ c.log.size, nextDate c.log date (now + 1) i = date i := fun i hi => if_pos hi
  refine ⟨nextDate c.log date (now + 1), ⟨⟨h.track.is.congr (next_mono h.track) old fun _ _ => rfl, by rw [old 0 (Nat.zero_le _)]; exact h.track.zero, fun i hi s a b => by rw [old i hi]; exact h.track.when i hi s a b,
    fun i hi => by rw [old i hi]; exact h.track.past i hi, h.track.size⟩, h.lays, h.count, h.draws, fun i hi => by rw [old i hi]; exact h.state i hi, fun i hi => by rw [old i hi.le, old (i + 1) hi]; exact h.move i hi⟩, fun i hi => ?_⟩
  unfold nextDate; rw [if_neg (by omega)]; omega

theorem nth_spec {α : Type} : ∀ (L : List α) (γ : ℕ), (nthT L γ).val = L[γ]? ∧ (nthT L γ).cost ≤ L.length + 1
  | [], γ => by simp [nthT]
  | x :: L, 0 => by simp [nthT]
  | x :: L, γ + 1 => by
    obtain ⟨a, b⟩ := nth_spec L γ
    simp only [nthT, val_bind, cost_bind, cost_tick, List.getElem?_cons_succ, List.length_cons]
    exact ⟨a, by omega⟩

/-- The two lists of a cell fit. -/
theorem layer_at {α β : Type} {R : α → β → Prop} : ∀ {L : List α} {W : List β}, List.Forall₂ R L W → ∀ {γ : ℕ} {l : α}, L[γ]? = some l → ∃ v, W[γ]? = some v ∧ R l v
  | _, _, .nil, γ, l, h => by simp at h
  | _, _, .cons a _, 0, l, h => by rw [List.getElem?_cons_zero, Option.some_inj] at h; subst h; exact ⟨_, rfl, a⟩
  | _, _, .cons _ b, γ + 1, l, h => by rw [List.getElem?_cons_succ] at h; exact layer_at b h

theorem unit_grow (P : Price) (n : ℕ) {κ x w : ℕ} (hw : 1 ≤ w) (h : x + 1 ≤ (κ + 1) * w) : P.unit n x ≤ P.unit n κ * w := by
  unfold Price.unit
  calc P.c * lg n ^ P.e * (x + 1) ≤ P.c * lg n ^ P.e * ((κ + 1) * w) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- What `leg_good` pays, for one layer and one bin; `κ₀` for a direct read, `κ` for a stored index. -/
def legPrice (A B : Price) : {P : Price // ∀ n, 4 * (Log.price₂.1).unit n 0 + A.unit n 0 + B.unit n 0 + 8 + 2 * sumGood.1.unit n ((Log.price₂.1).unit n 0 + B.unit n 0 + 1) ≤ P.unit n 0} := by
  obtain ⟨Q, hQ⟩ : Cheap fun n _ => 4 * (Log.price₂.1).unit n 0 + A.unit n 0 + B.unit n 0 + 8 + 2 * sumGood.1.unit n ((Log.price₂.1).unit n 0 + B.unit n 0 + 1) := by cheap
  exact ⟨Q, fun n => hQ n 0⟩

set_option maxHeartbeats 1000000 in
/-- **One leg of a layer** (`two`: the second one) with the matrices `M s`. -/
theorem leg_good (hq : q.Good) (h : HighIs K V q c Z act s₀ now k κ date ver) (far : ∀ i, c.log.size < i → now < date i) {γ : ℕ} (two : Bool) {A B : Price} {r₀ r₁ c₀ c₁ : ℤ} (hr : r₀ ≤ r₁ ∧ r₁ - r₀ ≤ q.n) (hc : c₀ ≤ c₁ ∧ c₁ - c₀ ≤ q.n) {M : ℕ → Mat}
    (quiet : ∀ s, s₀ ≤ s → s ≤ now → M s = M (date (evs (evT c.t act) s₀ s)))
    (hv : ∀ i ≤ c.log.size, ∃ v, (ver i)[γ]? = some v ∧ (if two then readC K q l v.st else readA K q l v.st).Reads (full r₀ r₁ c₀ c₁) (M (date i)) (A.unit q.n 0))
    (hi : ∀ i < c.log.size, ∃ v I, (ver (i + 1))[γ]? = some v ∧ (if two then v.C else v.A) = some I ∧ Exact I.testT (full r₀ r₁ c₀ c₁) (fun x p => M (date (i + 1)) x p - M (date i) x p) (B.unit q.n 0))
    (path : ∀ u t, s₀ ≤ u → u ≤ t → t ≤ now → Path (full r₀ r₁ c₀ c₁) (evs (evT c.t act) u t) (M u) (M t)) :
    (c.leg K q γ l two).Good (full r₀ r₁ c₀ c₁) M (evT c.t act) date now (q.unit (legPrice A B).1 1) 2 1 1 := by
  have pr := (legPrice A B).2 q.n
  have T := h.track
  obtain ⟨-, L⟩ := (Log.price₂.2 (List (LayVer σl)) q.n)
  obtain ⟨-, get, -, fnd, -⟩ := L c.log date ver T.is
  have z0 := T.zero
  have M1 := hq.bins.1
  have W1 : q.ws.length + 1 ≤ q.M * (q.ws.length + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have cu : q.unit (legPrice A B).1 1 = (legPrice A B).1.unit q.n 0 * (q.M * (q.ws.length + 1)) := by unfold Site.unit; rw [pow_one]
  rw [cu]
  generalize hW : q.M * (q.ws.length + 1) = W at *
  have Wp : 0 < W := by omega
  generalize hU : (legPrice A B).1.unit q.n 0 = U at *
  set g := (Log.price₂.1).unit q.n 0 with hg
  have up : ∀ x, x ≤ U → x ≤ U * W := fun x hx => hx.trans (Nat.le_mul_of_pos_right _ (by omega))
  -- the number of the version
  have num : ∀ s, s₀ ≤ s → s ≤ now → (c.log.find s).val = evs (evT c.t act) s₀ s ∧ evs (evT c.t act) s₀ s ≤ c.log.size ∧ (c.log.find s).cost ≤ g := fun s a b => by
    obtain ⟨⟨f1, f2⟩, f3, -⟩ := fnd s (by omega)
    rw [T.find a b] at f2
    exact ⟨f2, f2 ▸ f1, f3⟩
  have wid : ∀ i ≤ c.log.size, (ver i).length = q.ws.length := fun i hi => by rw [← (h.state i hi).length_eq, h.count]
  have vt : ∀ i ≤ c.log.size, (c.verT i γ).val = (ver i)[γ]? ∧ (c.verT i γ).cost ≤ g + q.ws.length + 1 := fun i hi => by
    obtain ⟨g1, g2⟩ := get i hi
    obtain ⟨n1, n2⟩ := nth_spec (ver i) γ
    rw [wid i hi] at n2
    simp only [High.verT, val_bind, cost_bind, g1]
    exact ⟨n1, by omega⟩
  have small : ∀ i, date i ≤ now → i ≤ c.log.size := fun i hi => by by_contra hn; exact absurd (far i (not_le.1 hn)) (by omega)
  have ix : ∀ i < c.log.size, Exact ((c.leg K q γ l two).index i) (full r₀ r₁ c₀ c₁) (fun x p => M (date (i + 1)) x p - M (date i) x p) (g + q.ws.length + 1 + B.unit q.n 0) := fun i hl b hb => by
    obtain ⟨v, I, v1, v2, v3⟩ := hi i hl
    obtain ⟨a1, a2⟩ := vt (i + 1) hl
    have e : (c.leg K q γ l two).index i b = (do
        let v ← c.verT (i + 1) γ
        match v.bind fun v => if two then v.C else v.A with
        | none => return none
        | some I => I.testT b) := rfl
    rw [e]
    simp only [val_bind, cost_bind, a1, v1, Option.bind_some, v2]
    exact ⟨(v3 b hb).1, Nat.add_le_add a2 (v3 b hb).2⟩
  have dq : ∀ i ≤ c.log.size, s₀ ≤ date i := fun i _ => z0 ▸ T.is.mono.monotone (Nat.zero_le i)
  -- the events of an interval
  have num_le : ∀ i u, date i ≤ u → u ≤ now → i ≤ evs (evT c.t act) s₀ u := fun i u a b => (T.when i (small i (a.trans b)) u ((dq i (small i (a.trans b))).trans a) b).1 a
  have le_num : ∀ i t, s₀ ≤ t → t ≤ date (i + 1) → t ≤ now → evs (evT c.t act) s₀ t ≤ i + 1 := fun i t a b d => by
    by_contra hn
    have k1 : i + 2 ≤ evs (evT c.t act) s₀ t := by omega
    have k2 := (num t a d).2.1
    have k3 := (T.when (i + 2) (by omega) t a d).2 k1
    exact absurd (T.is.mono (show i + 1 < i + 2 by omega)) (by omega)
  refine ⟨T.is.mono, fun s a b => ?_, fun i hi' => ?_, fun i hi' => ?_, fun s a b L' hf ho => ?_, fun i u t a b d e L' hb ho => ?_, fun i t a b d => ?_, ⟨le_rfl, le_rfl⟩, fun u t a b d => path u t (z0 ▸ a) b d⟩
  · rw [z0] at a
    obtain ⟨n1, n2, n3⟩ := num s a b
    have n4 := (vt _ n2).2
    change date (c.log.find s).val ≤ s ∧ s < date ((c.log.find s).val + 1) ∧ (c.log.find s).cost + ((c.verT (c.log.find s).val γ).cost + 0) ≤ _
    rw [n1]
    refine ⟨(T.when _ n2 s a b).2 le_rfl, ?_, (Nat.add_le_add n3 (Nat.add_le_add_right n4 0)).trans ?_⟩
    rotate_left
    · calc _ ≤ (2 * g + 1) * W := by nlinarith [Nat.zero_le g]
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    by_contra hn
    have := num_le _ s (not_lt.1 hn) b
    omega
  · obtain ⟨g1, g2⟩ := get i (small i hi')
    change (((do let v ← c.log.get i; return (v.map Prod.fst).getD 0) : Steps ℕ).val = _) ∧ ((do let v ← c.log.get i; return (v.map Prod.fst).getD 0) : Steps ℕ).cost ≤ _
    simp only [val_bind, val_pure, cost_bind, cost_pure, g1]
    exact ⟨rfl, up _ (by omega)⟩
  · have l1 := small (i + 1) hi'
    refine ⟨?_, fun b hb => ⟨(ix i l1 b hb).1, (ix i l1 b hb).2.trans ?_⟩⟩
    · have := evs_add (evT c.t act) (dq i (by omega)) (show date i ≤ date (i + 1) from (T.is.mono (Nat.lt_succ_self i)).le)
      rw [T.date_eq (by omega : i ≤ c.log.size), T.date_eq l1] at this
      omega
    · calc _ ≤ (g + B.unit q.n 0 + 1) * W := by nlinarith [Nat.zero_le (B.unit q.n 0), Nat.zero_le g]
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · rw [z0] at a
    obtain ⟨n1, n2, n3⟩ := num s a b
    obtain ⟨v, v1, v2⟩ := hv _ n2
    obtain ⟨a1, a2⟩ := vt _ n2
    obtain ⟨e1, e2⟩ := each_spec (fun x : ℤ × ℤ => (if two then readC K q l v.st else readA K q l v.st) x.1 x.2) L' fun x hx => (v2 x.1 x.2 (hf x hx)).2
    have e : (c.leg K q γ l two).now s L' = (do
        let i ← c.log.find s
        let v ← c.verT i γ
        match v with
        | none => return []
        | some v => traverseL (fun x : ℤ × ℤ => (if two then readC K q l v.st else readA K q l v.st) x.1 x.2) L') := rfl
    rw [e]
    simp only [val_bind, cost_bind, n1, a1, v1]
    refine ⟨?_, ?_⟩
    · rw [e1, quiet s a b]
      exact List.map_congr_left fun x hx => (v2 x.1 x.2 (hf x hx)).1
    · have k1 : 2 * g + 1 + (A.unit q.n 0 + 1) ≤ U := by omega
      have k2 := Nat.mul_le_mul_right (W * (L'.length + 1 + 1)) k1
      have k3 : (q.ws.length + 1) ≤ W * (L'.length + 1 + 1) := W1.trans (Nat.le_mul_of_pos_right _ (by omega))
      have k4 : (A.unit q.n 0 + 1) * (L'.length + 1) ≤ (A.unit q.n 0 + 1) * (W * (L'.length + 1 + 1)) := Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega)))
      have k5 : g ≤ g * (W * (L'.length + 1 + 1)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos Wp (Nat.succ_pos _))
      have k6 : (2 * g + 1 + (A.unit q.n 0 + 1)) * (W * (L'.length + 1 + 1)) = 2 * (g * (W * (L'.length + 1 + 1))) + W * (L'.length + 1 + 1) + (A.unit q.n 0 + 1) * (W * (L'.length + 1 + 1)) := by ring
      rw [Nat.mul_assoc]
      omega
  · have su : s₀ ≤ u := (dq i (small i (by omega))).trans a
    obtain ⟨n1, n2, n3⟩ := num u su (by omega)
    obtain ⟨m1, m2, m3⟩ := num t (su.trans b) e
    have ad := evs_add (evT c.t act) su b
    have d1 := num_le i u a (by omega)
    have d2 := le_num i t (su.trans b) d e
    have ed : (c.leg K q γ l two).near u t L' = (do
        let i ← c.log.find u
        let j ← c.log.find t
        if j ≤ i then mapL (fun _ => some 0) L' else (sumScreen [(c.leg K q γ l two).index i]).test L') := rfl
    rw [ed]
    simp only [val_bind, cost_bind, n1, m1]
    by_cases hc' : evs (evT c.t act) s₀ t ≤ evs (evT c.t act) s₀ u
    · rw [if_pos hc']
      have e0 : evs (evT c.t act) s₀ t = evs (evT c.t act) s₀ u := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [val_mapL, List.forall₂_map_right_iff]
        refine List.forall₂_same.2 fun b' _ c' hc'' p j _ => ?_
        rw [quiet t (su.trans b) e, quiet u su (by omega), e0, sub_self]
        exact (Option.mem_some_iff.1 hc'')
      · rw [val_mapL, List.countP_map, List.countP_eq_zero.2 fun x _ => by simp]
        exact Nat.zero_le _
      · rw [cost_mapL]
        have k3 : L'.length + 1 + 1 ≤ W * (L'.length + 1 + 1) := Nat.le_mul_of_pos_left _ (by omega)
        have k5 : g ≤ g * (W * (L'.length + 1 + 1)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos Wp (Nat.succ_pos _))
        have k2 := Nat.mul_le_mul_right (W * (L'.length + 1 + 1)) (show 2 * g + 1 ≤ U by omega)
        have k6 : (2 * g + 1) * (W * (L'.length + 1 + 1)) = 2 * (g * (W * (L'.length + 1 + 1))) + W * (L'.length + 1 + 1) := by ring
        rw [Nat.mul_assoc]
        omega
    · rw [if_neg hc']
      have e1 : evs (evT c.t act) s₀ u = i := by omega
      have e2 : evs (evT c.t act) s₀ t = i + 1 := by omega
      have e3 : evs (evT c.t act) u t = 1 := by omega
      have hl : i < c.log.size := by omega
      have ds := path (date i) (date (i + 1)) (dq i hl.le) (show date i ≤ date (i + 1) from (T.is.mono (Nat.lt_succ_self i)).le) (T.past (i + 1) hl)
      have ev1 : evs (evT c.t act) (date i) (date (i + 1)) = 1 := by
        have := evs_add (evT c.t act) (dq i (by omega)) (show date i ≤ date (i + 1) from (T.is.mono (Nat.lt_succ_self i)).le)
        rw [T.date_eq hl.le, T.date_eq (show i + 1 ≤ c.log.size from hl)] at this
        omega
      rw [ev1] at ds
      obtain ⟨-, sg⟩ := sumGood.2 q.n (g + q.ws.length + 1 + B.unit q.n 0) r₀ r₁ c₀ c₁ [(c.leg K q γ l two).index i] [(fun x p => M (date (i + 1)) x p - M (date i) x p, 1)] hr.1 hr.2 hc.1 hc.2 (.cons ⟨ix i hl, ds.masks, le_rfl⟩ .nil)
      obtain ⟨s1, s2, s3⟩ := sg L' hb ho
      rw [e1, e3]
      refine ⟨s1.imp fun b' o hbo c' hc'' p j hp => ?_, by simpa [countSum] using s2, ?_⟩
      · rw [quiet t (su.trans b) e, quiet u su (by omega), e1, e2, ← hbo c' hc'' p j hp]
        simp [matSum]
      · simp only [countSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_one] at s3
        have k0 := unit_grow sumGood.1 q.n (κ := g + B.unit q.n 0 + 1) (x := g + q.ws.length + 1 + B.unit q.n 0) (w := W) (by omega) (by nlinarith [Nat.zero_le (B.unit q.n 0), Nat.zero_le g])
        generalize sumGood.1.unit q.n (g + q.ws.length + 1 + B.unit q.n 0) = a₀ at *
        generalize sumGood.1.unit q.n (g + B.unit q.n 0 + 1) = b₀ at *
        have k5 : g ≤ g * (W * (L'.length + 1 + 1)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos Wp (Nat.succ_pos _))
        have k2 := Nat.mul_le_mul_right (W * (L'.length + 1 + 1)) (show 2 * g + b₀ ≤ U by omega)
        have k6 : (2 * g + b₀) * (W * (L'.length + 1 + 1)) = 2 * (g * (W * (L'.length + 1 + 1))) + b₀ * W * (L'.length + 1 + 1) := by ring
        have k7 : a₀ * (L'.length + 1) + a₀ ≤ b₀ * W * (L'.length + 1 + 1) := by
          calc _ = a₀ * (L'.length + 1 + 1) := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ k0
        rw [Nat.mul_assoc]
        omega
  · have si := small i (a.trans d)
    have := evs_add (evT c.t act) (dq i si) a
    rw [T.date_eq si] at this
    have := le_num i t ((dq i si).trans a) b d
    omega

end RangeLIS.Curve.Little
