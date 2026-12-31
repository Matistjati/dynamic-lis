import RangeLIS.Curve.QNetGather

/-!
# P6, physical sources: one raw test for each touched role

**Paper:** `lem:row-screen`, `cor:row-long`.

`roles_spec`: "Apply T5 once per such list, so that it receives its **own** event count."  The bucket of every touched role is tested once; the flags and the allowances add up over the touched roles.  `buckets`: the buckets of the program are lists of right, ordered places.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Net

open Steps
open RangeLIS.PaperText.Below (OneEach)

variable {ν : Type}

theorem lost_spec {A : ℕ × Case ν → Prop} : ∀ {X : List (ℕ × Case ν)} {O : List Bool}, List.Forall₂ (fun y t => t = true → A y) X O →
    (lostOf X O).val.length = O.countP (fun t => !t) ∧ (∀ y ∈ X, y.1 ∉ (lostOf X O).val → A y) ∧ (lostOf X O).cost = X.length + 1
  | [], _, .nil => by simp [lostOf]
  | x :: X, _, .cons (b := t) (l₂ := O) h r => by
    obtain ⟨i1, i2, i3⟩ := lost_spec r
    cases t with
    | true =>
      simp only [lostOf, val_bind, cost_bind, cost_tick, if_true, val_pure, cost_pure, List.length_cons]
      refine ⟨by rw [i1]; simp, fun y hy hn => ?_, by omega⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h rfl
      · exact i2 y hy hn
    | false =>
      simp only [lostOf, val_bind, cost_bind, cost_tick, Bool.false_eq_true, if_false, val_pure, cost_pure, List.length_cons]
      refine ⟨by rw [i1]; simp, fun y hy hn => ?_, by omega⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd List.mem_cons_self hn
      · exact i2 y hy fun hh => hn (List.mem_cons_of_mem _ hh)

theorem roles_spec {W : Tools ν} {f : Role → Factor} {Note : Bool → Role → ℤ → ℤ → ν → Prop} {NR τ : Role → ℕ} {κt : ℕ} {B : Array (List (ℕ × Case ν))} : ∀ (T : List Role) (k : ℕ),
    (∀ r ∈ T, TestGood (fun _ => f r) (fun _ s => Note s r) 0 (W.raw r) (NR r) κt (τ r)) →
    (∀ (i : ℕ) (h : i < T.length), (∀ y ∈ B.getD (k + i) [], y.2.Ok (fun _ => f T[i]) (fun _ s => Note s T[i]) 0) ∧ (B.getD (k + i) []).Pairwise fun y y' => y.2.Before y'.2) →
    (rolesT W k T B).val.length ≤ (T.map NR).sum ∧ (∀ (i : ℕ) (h : i < T.length), ∀ y ∈ B.getD (k + i) [], y.1 ∉ (rolesT W k T B).val → Test (f T[i]) y.2.box) ∧
      (rolesT W k T B).cost ≤ (κt + 3) * (((List.range' k T.length).map fun i => (B.getD i []).length).sum + T.length) + (T.map τ).sum + 2 * T.length + 1
  | [], k, _, _ => by simp [rolesT]
  | r :: T, k, hr, hB => by
    obtain ⟨i1, i2, i3⟩ := roles_spec T (k + 1) (fun r' h' => hr r' (List.mem_cons_of_mem _ h')) fun i h => by
      have := hB (i + 1) (Nat.succ_lt_succ h)
      rw [show k + (i + 1) = k + 1 + i by omega] at this; exact this
    obtain ⟨h1, h2⟩ := hB 0 (Nat.succ_pos _)
    rw [Nat.add_zero, List.getElem_cons_zero] at h1
    rw [Nat.add_zero] at h2
    obtain ⟨X, hX⟩ : ∃ X, X = B.getD k [] := ⟨_, rfl⟩
    rw [← hX] at h1 h2
    obtain ⟨t1, t2, t3⟩ := hr r List.mem_cons_self (X.map Prod.snd) (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h1 y hy) (List.pairwise_map.2 h2)
    rw [List.length_map] at t3
    obtain ⟨l1, l2, l3⟩ := lost_spec (A := fun y => Test (f r) y.2.box) (List.forall₂_map_left_iff.1 t1)
    have lf : (lostOf X (W.raw r (X.map Prod.snd)).val).val.length ≤ X.length := by
      rw [l1]; refine List.countP_le_length.trans ?_
      rw [← t1.length_eq, List.length_map]
    have ev : (rolesT W k (r :: T) B).val = (lostOf X (W.raw r (X.map Prod.snd)).val).val ++ (rolesT W (k + 1) T B).val := by simp [rolesT, ← hX]
    have ec : (rolesT W k (r :: T) B).cost = 1 + (X.length + 1 + ((W.raw r (X.map Prod.snd)).cost + ((lostOf X (W.raw r (X.map Prod.snd)).val).cost + ((rolesT W (k + 1) T B).cost + ((lostOf X (W.raw r (X.map Prod.snd)).val).val.length + 1))))) := by simp [rolesT, ← hX]
    rw [ev, ec, l3]
    refine ⟨?_, fun i hi y hy hn => ?_, ?_⟩
    · rw [List.length_append, List.map_cons, List.sum_cons]; omega
    · rw [List.mem_append, not_or] at hn
      cases i with
      | zero => rw [Nat.add_zero, ← hX] at hy; exact l2 y hy hn.1
      | succ i =>
        rw [show k + (i + 1) = k + 1 + i by omega] at hy
        exact i2 i (Nat.lt_of_succ_lt_succ hi) y hy hn.2
    · rw [List.length_cons, List.range'_succ, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← hX]
      have : (κt + 3) * (X.length + ((List.range' (k + 1) T.length).map fun i => (B.getD i []).length).sum + (T.length + 1)) = κt * (X.length + 1) + 3 * (X.length + 1) + (κt + 3) * (((List.range' (k + 1) T.length).map fun i => (B.getD i []).length).sum + T.length) := by ring
      omega

/-! ### The buckets are right -/

variable {N : Net} {h m : ℕ} {P : Bool → Finset Dot} {Note : Bool → Role → ℤ → ℤ → ν → Prop} {T : List Role}

/-- A pair of a role and its height. -/
theorem box_ends (hN : N.Good h m) (one : ∀ s, OneEach (P s)) {lo hi : ℤ × ℤ} (f1 : N.shape.Feas lo.1 lo.2) (f2 : N.shape.Feas hi.1 hi.2) (le : lo.1 ≤ hi.1 ∧ lo.2 ≤ hi.2) {r : Role} (h1 : r ∈ N.route lo.1) (h2 : r ∈ N.route hi.1) (s : Bool) :
    Ends (N.slabOf P r).F (N.roleBox P lo hi r s) := by
  have n1 : lo.1 ≤ N.n₁ := Int.lt_add_one_iff.1 f1.1.2
  have n2 : hi.1 ≤ N.n₁ := Int.lt_add_one_iff.1 f2.1.2
  have b1 := (linked_bounds (hN.route _ f1.1.1 n1)).2 r h1
  have b2 := (linked_bounds (hN.route _ f2.1.1 n2)).2 r h2
  have so := hN.solid r ((hN.whole _ f1.1.1 n1 r).1 h1).1
  have ord := hN.order _ _ f1.1.1 le.1 n2
  have inj := (one s).slotInj
  have L1 := hN.labels _ f1.1.1 n1
  have L2 := hN.labels _ f2.1.1 n2
  have e1 : lo.2 ≤ N.e := Int.lt_add_one_iff.1 f1.2.2
  have e2 : hi.2 ≤ N.e := Int.lt_add_one_iff.1 f2.2.2
  have g1 := (hgt_step inj f1.2.1 b1.1 so.le b1.2 (by omega : r.x ≠ N.z)).range
  have g2 := (hgt_step inj f2.2.1 b2.1 so.le b2.2 (by omega : r.x ≠ N.z)).range
  have t1 := hgt_range (P := P s) (z := N.z) (c := r.y) f1.2.1
  have t2 := hgt_range (P := P s) (z := N.z) (c := r.y) f2.2.1
  refine ⟨⟨hgt_mono inj ord le.2 f1.2.1 f2.2.1 b1.1 (by omega), hgt_mono inj ord le.2 f1.2.1 f2.2.1 (by omega) b1.2⟩, ⟨?_, g1.2, ?_⟩, ?_, g2.2, ?_⟩
  · exact L1.1.trans g1.1
  · exact t1.2.trans e1
  · exact L2.1.trans g2.1
  · exact t2.2.trans e2

/-- "It is still ordered since optimal paths for boxes with nondecreasing corners are ordered." -/
theorem box_next (hN : N.Good h m) (one : ∀ s, OneEach (P s)) {lo hi lo' hi' : ℤ × ℤ} (f1 : N.shape.Feas hi.1 hi.2) (f2 : N.shape.Feas lo'.1 lo'.2) (le : hi.1 ≤ lo'.1 ∧ hi.2 ≤ lo'.2) {r : Role} (h1 : r ∈ N.route hi.1) (s : Bool) :
    (N.roleBox P lo hi r s).r₂ ≤ (N.roleBox P lo' hi' r s).r₁ ∧ (N.roleBox P lo hi r s).c₂ ≤ (N.roleBox P lo' hi' r s).c₁ := by
  have n1 : hi.1 ≤ N.n₁ := Int.lt_add_one_iff.1 f1.1.2
  have n2 : lo'.1 ≤ N.n₁ := Int.lt_add_one_iff.1 f2.1.2
  have b1 := (linked_bounds (hN.route _ f1.1.1 n1)).2 r h1
  have so := hN.solid r ((hN.whole _ f1.1.1 n1 r).1 h1).1
  have ord := hN.order _ _ f1.1.1 le.1 n2
  have inj := (one s).slotInj
  exact ⟨hgt_mono inj ord le.2 f1.2.1 f2.2.1 b1.1 (by omega), hgt_mono inj ord le.2 f1.2.1 f2.2.1 (by omega) b1.2⟩

/-- What is known of the places `x` of the box with the corners `u.1`, `u.2`. -/
def Placed (N : Net) (P : Bool → Finset Dot) (Note : Bool → Role → ℤ → ℤ → ν → Prop) (T : List Role) (u : (ℤ × ℤ) × ℤ × ℤ) (x : List (ℕ × Case ν)) : Prop :=
  x = [] ∨ ((∀ r ∈ T, (r.p ≤ u.2.1 ∧ u.2.1 ≤ r.q) ↔ (r.p ≤ u.1.1 ∧ u.1.1 ≤ r.q)) ∧ List.Forall₂ (Item N P Note T u.1 u.2) ((N.route u.1.1).filter fun r => decide (r ∈ T)) x)

theorem pair_of {α β : Type} {R : α → β → Prop} {S : α → α → Prop} {S' : β → β → Prop} {A : List α} {X : List β} (h : List.Forall₂ R A X) (hs : ∀ a a' x x', R a x → R a' x' → S a a' → S' x x') (hA : A.Pairwise S) : X.Pairwise S' := by
  induction h with
  | nil => exact .nil
  | @cons a x A X h1 h2 ih =>
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 hA
    refine List.pairwise_cons.2 ⟨fun x' hx' => ?_, ih p2⟩
    clear ih p2 hA
    induction h2 with
    | nil => exact absurd hx' List.not_mem_nil
    | @cons a' y A X g1 g2 ih =>
      rcases List.mem_cons.1 hx' with rfl | hx'
      · exact hs _ _ _ _ h1 g1 (p1 _ List.mem_cons_self)
      · exact ih (fun b hb => p1 b (List.mem_cons_of_mem _ hb)) hx'

theorem forall_mem {α β : Type} {R : α → β → Prop} {A : List α} {X : List β} (h : List.Forall₂ R A X) : (∀ x ∈ X, ∃ a ∈ A, R a x) ∧ ∀ a ∈ A, ∃ x ∈ X, R a x := by
  induction h with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | cons h _ ih =>
    refine ⟨fun x hx => ?_, fun a ha => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨a, ha, h'⟩ := ih.1 x hx; exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨x, hx, h'⟩ := ih.2 a ha; exact ⟨x, List.mem_cons_of_mem _ hx, h'⟩

variable {u : (ℤ × ℤ) × ℤ × ℤ} {x : List (ℕ × Case ν)}

theorem Placed.num (hx : Placed N P Note T u x) : ∀ y ∈ x, y.1 < T.length := fun y hy => by
  rcases hx with rfl | ⟨-, hx⟩
  · exact absurd hy List.not_mem_nil
  · obtain ⟨r, -, i⟩ := (forall_mem hx).1 y hy
    exact (List.getElem?_eq_some_iff.1 i.num).1

theorem Placed.length (hx : Placed N P Note T u x) (hN : N.Good h m) (hu : N.shape.Feas u.1.1 u.1.2) : x.length ≤ m := by
  rcases hx with rfl | ⟨-, hx⟩
  · exact Nat.zero_le _
  · rw [← hx.length_eq]; exact (List.length_filter_le _ _).trans (hN.visits _ hu.1.1 (Int.lt_add_one_iff.1 hu.1.2))

theorem Placed.apart (hx : Placed N P Note T u x) (hN : N.Good h m) (hu : N.shape.Feas u.1.1 u.1.2) : x.Pairwise fun y y' => y.1 ≠ y'.1 := by
  rcases hx with rfl | ⟨-, hx⟩
  · exact .nil
  · refine pair_of hx (fun r r' y y' i i' hr e => ?_) ((route_sorted hN hu.1.1 (Int.lt_add_one_iff.1 hu.1.2)).filter _)
    have := i.num; rw [e, i'.num] at this
    obtain rfl : r' = r := by simpa using this
    exact lt_irrefl _ hr

/-- The role of a place. -/
theorem Placed.role (hx : Placed N P Note T u x) (hN : N.Good h m) (hr : ∀ r ∈ T, r ∈ N.roles) (hu : N.shape.Feas u.1.1 u.1.2 ∧ N.shape.Feas u.2.1 u.2.2) {k : ℕ} (hk : k < T.length) {c : Case ν} (hc : (k, c) ∈ x) :
    Item N P Note T u.1 u.2 T[k] (k, c) ∧ T[k] ∈ N.route u.1.1 ∧ T[k] ∈ N.route u.2.1 := by
  rcases hx with rfl | ⟨e, hx⟩
  · exact absurd hc List.not_mem_nil
  · obtain ⟨r, h1, i⟩ := (forall_mem hx).1 _ hc
    have := i.num; rw [List.getElem?_eq_getElem hk] at this
    obtain rfl : T[k] = r := by simpa using this
    have h1' := h1
    rw [← route_same hN hr hu.2.1.1 (Int.lt_add_one_iff.1 hu.2.1.2) hu.1.1.1 (Int.lt_add_one_iff.1 hu.1.1.2) e] at h1'
    exact ⟨i, (List.mem_filter.1 h1).1, (List.mem_filter.1 h1').1⟩

/-- **The buckets**: `U` are the corners of the boxes, `I` their places. -/
theorem buckets (hN : N.Good h m) (one : ∀ s, OneEach (P s)) (hr : ∀ r ∈ T, r ∈ N.roles) {U : List ((ℤ × ℤ) × ℤ × ℤ)} {I : List (List (ℕ × Case ν))} (hI : List.Forall₂ (Placed N P Note T) U I)
    (hU : ∀ u ∈ U, (N.shape.Feas u.1.1 u.1.2 ∧ N.shape.Feas u.2.1 u.2.2) ∧ u.1.1 ≤ u.2.1 ∧ u.1.2 ≤ u.2.2) (o : U.Pairwise fun u u' => u.2.1 ≤ u'.1.1 ∧ u.2.2 ≤ u'.1.2) (k : ℕ) (hk : k < T.length) :
    (∀ y ∈ gath 0 I k, y.2.Ok (fun _ => N.slabOf P T[k]) (fun _ s => Note s T[k]) 0) ∧ (gath 0 I k).Pairwise fun y y' => y.2.Before y'.2 := by
  have get : ∀ (t : ℕ) (h : t < I.length), ∃ h' : t < U.length, Placed N P Note T U[t] I[t] := fun t h => ⟨hI.length_eq ▸ h, (List.forall₂_iff_get.1 hI).2 t (hI.length_eq ▸ h) h⟩
  constructor
  · intro y hy
    obtain ⟨t, ht, -, hc⟩ := mem_gath.1 hy
    obtain ⟨h', pl⟩ := get t ht
    obtain ⟨f, le⟩ := hU _ (List.getElem_mem h')
    obtain ⟨i, r1, r2⟩ := pl.role hN hr f hk hc
    refine ⟨fun s => ?_, i.low, i.high⟩
    have := box_ends (P := P) hN one f.1 f.2 le r1 r2 s
    rw [← i.box] at this; exact this
  · refine gath_pair (R := Case.Before) (fun x hx => ?_) fun t t' h h' lt c c' hc hc' s => ?_
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨h', pl⟩ := get t ht
      exact pl.apart hN (hU _ (List.getElem_mem h')).1.1
    · obtain ⟨g, pl⟩ := get t h
      obtain ⟨g', pl'⟩ := get t' h'
      have f := hU _ (List.getElem_mem g)
      have f' := hU _ (List.getElem_mem g')
      obtain ⟨i, -, r2⟩ := pl.role hN hr f.1 hk hc
      obtain ⟨i', -, -⟩ := pl'.role hN hr f'.1 hk hc'
      have := box_next (P := P) (lo := U[t].1) (hi' := U[t'].2) hN one f.1.2 f'.1.1 (List.pairwise_iff_getElem.1 o t t' g g' lt) r2 s
      rw [← i.box, ← i'.box] at this; exact this

end RangeLIS.Curve.Net
