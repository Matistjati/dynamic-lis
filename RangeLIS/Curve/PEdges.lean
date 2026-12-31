import RangeLIS.Curve.PSolve
import RangeLIS.Curve.PNet
import RangeLIS.Curve.SProgLists

/-!
# P5, "the full endpoint paths": the edges of a row, and the lists of the starting children

**Paper:** `lem:sources`.

`Trail`: a least path of a source through a list of roles, by its edges, with notes.  `tail_spec`: the part of a path of P4 from the cut on where the source begins.  `split_spec`: "Ask once more on just those group's sources": every starting child gets one ordered list.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role Visit Joint)
open RangeLIS.Curve.High (First)
open Steps

/-! ### Lists -/

theorem forall₂_zipWith {α β γ δ : Type} {P : α → β → Prop} {Q : α → γ → Prop} {S : α → δ → Prop} {f : β → γ → δ} (hf : ∀ x b c, P x b → Q x c → S x (f b c)) :
    ∀ {L : List α} {B : List β} {C : List γ}, List.Forall₂ P L B → List.Forall₂ Q L C → List.Forall₂ S L (List.zipWith f B C)
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 h2, .cons h3 h4 => .cons (hf _ _ _ h1 h3) (forall₂_zipWith hf h2 h4)

theorem forall₂_pairwise {α β : Type} {P : α → β → Prop} {R : α → α → Prop} {S : β → β → Prop} (hf : ∀ x x' b b', P x b → P x' b' → R x x' → S b b') {L : List α} {B : List β} (h : List.Forall₂ P L B) (hL : L.Pairwise R) : B.Pairwise S := by
  induction h with
  | nil => exact .nil
  | @cons x b L B h1 h2 ih =>
    rw [List.pairwise_cons] at hL ⊢
    refine ⟨fun b' hb' => ?_, ih hL.2⟩
    obtain ⟨x', hx', h3⟩ := forall₂_right (p := fun b => ∃ x ∈ L, P x b) (fun x b h => ⟨x, h.1, h.2⟩) (forall₂_mem h2) b' hb'
    exact hf _ _ _ _ h1 h3 (hL.1 x' hx')

/-! ### A path by its edges -/

variable {ν : Type} {W : Field} {Note : Role → ℤ → ℤ → ν → Prop}

/-- The least path of the source `i` to the exit `j` through the roles `L`, at the date. -/
structure Trail (W : Field) (Note : Role → ℤ → ℤ → ν → Prop) (i j : ℤ) (L : List Role) (a : List (Visit ν)) : Prop where
  roles : a.map Visit.role = L
  joint : Joint a j
  edge : ∀ w ∈ a, First (W.p i).2 w.j (fun x => (ch W.now (W.p i) (w.role.x, x) : ℤ) + tr W.now w.role.x w.role.y x w.j) w.x
  note : ∀ w ∈ a, Note w.role w.x w.j w.note

/-- The path begins at the height `x`. -/
def From (x j : ℤ) : List (Visit ν) → Prop
  | [] => x = j
  | v :: _ => v.x = x

theorem Trail.nil {i j : ℤ} : Trail W Note i j [] [] := ⟨rfl, trivial, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

theorem joint_append : ∀ {A B : List (Visit ν)} {x j : ℤ}, Joint A x → Joint B j → From x j B → Joint (A ++ B) j
  | [], _, _, _, _, h, _ => h
  | [v], [], _, _, h1, _, h3 => by cases h3; exact h1
  | [v], w :: B, _, _, h1, h2, h3 => ⟨Eq.trans h1 h3.symm, h2⟩
  | v :: w :: A, B, _, _, h1, h2, h3 => ⟨h1.1, joint_append (A := w :: A) h1.2 h2 h3⟩

theorem Trail.append {i x j : ℤ} {L L' : List Role} {A B : List (Visit ν)} (h : Trail W Note i x L A) (h' : Trail W Note i j L' B) (hx : From x j B) : Trail W Note i j (L ++ L') (A ++ B) :=
  ⟨by rw [List.map_append, h.roles, h'.roles], joint_append h.joint h'.joint hx, fun w hw => (List.mem_append.1 hw).elim (h.edge w) (h'.edge w), fun w hw => (List.mem_append.1 hw).elim (h.note w) (h'.note w)⟩

/-! ### The edges of a path of P4 -/

theorem Row.Tail.tail {R : Row} {k m : ℕ} {i j x : ℤ} {p : List ℤ} (h : R.Tail k (m + 1) i j (x :: p)) : R.Tail (k + 1) m i j p :=
  ⟨by have := h.length; rw [List.length_cons] at this; omega, h.last, fun t ht c => by
    have := h.back (t + 1) (by omega) (by rwa [show k + (t + 1) = k + 1 + t by omega]); rwa [show k + (t + 1) = k + 1 + t by omega] at this, fun t ht c => by
    have := h.rest (t + 1) (by omega) (by rwa [show k + (t + 1) = k + 1 + t by omega]); exact this⟩

section Edges

variable [Inhabited ν] {g : ℕ} {cut a : ℕ → ℤ} {n₁ : ℤ} {id : ℕ → ℕ} {i j : ℤ}

theorem Row.NTail.tail {R : Row} {N' : ℕ → ℤ → ℤ → ν → Prop} {k m : ℕ} {x : ℤ} {p : List ℤ} {n : ν} {N : List ν} (h : R.NTail N' k (m + 1) i (x :: p) (n :: N)) : R.NTail N' (k + 1) m i p N :=
  ⟨by have := h.length; rw [List.length_cons] at this; omega, fun t ht c => by
    have := h.right (t + 1) (by omega) (by rwa [show k + (t + 1) = k + 1 + t by omega]); rwa [show k + (t + 1) = k + 1 + t by omega] at this⟩

theorem edges_spec (hn : ∀ k < g, a (k + 1) ≤ a k) : ∀ (m k : ℕ) (p : List ℤ) (N : List ν), k + m = g → a k ≤ i → (W.src g cut a n₁).row.Tail k m i j p → (W.src g cut a n₁).row.NTail (fun k => Note (roleOf cut a n₁ id k)) k m i p N →
    Trail W Note i j ((List.range' k m).map (roleOf cut a n₁ id)) (edgesT (roleOf cut a n₁ id) k p N).val ∧ From (p.getD 0 0) j (edgesT (roleOf cut a n₁ id) k p N).val ∧ (edgesT (roleOf cut a n₁ id) k p N).cost ≤ m + 1
  | 0, k, p, N, hg, hk, hp, hN => by
    match p, hp.length with
    | [x], _ =>
      have e : edgesT (roleOf cut a n₁ id) k [x] N = (do tick; return []) := by cases N <;> rfl
      rw [e]; exact ⟨Trail.nil, hp.last, le_rfl⟩
  | m + 1, k, p, N, hg, hk, hp, hN => by
    match p, N, hp.length, hN.length with
    | x :: y :: p, n :: N, _, _ =>
      obtain ⟨h1, h2, h3⟩ := edges_spec hn m (k + 1) (y :: p) N (by omega) ((hn k (by omega)).trans hk) hp.tail hN.tail
      have ev : (edgesT (roleOf cut a n₁ id) k (x :: y :: p) (n :: N)).val = ⟨roleOf cut a n₁ id k, x, y, n⟩ :: (edgesT (roleOf cut a n₁ id) (k + 1) (y :: p) N).val := rfl
      have ec : (edgesT (roleOf cut a n₁ id) k (x :: y :: p) (n :: N)).cost = 1 + (edgesT (roleOf cut a n₁ id) (k + 1) (y :: p) N).cost := by simp only [edgesT, cost_bind, cost_tick, cost_pure]; omega
      rw [ev, ec]
      refine ⟨⟨?_, ?_, fun w hw => ?_, fun w hw => ?_⟩, rfl, by omega⟩
      · rw [List.map_cons, h1.roles, List.range'_succ, List.map_cons]
      · have := h1.joint
        revert this h2
        cases (edgesT (roleOf cut a n₁ id) (k + 1) (y :: p) N).val with
        | nil => intro h2 _; exact h2
        | cons v L => intro h2 h; exact ⟨h2.symm, h⟩
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact hp.back 0 (Nat.succ_pos m) hk
        · exact h1.edge w hw
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact hN.right 0 (Nat.succ_pos m) hk
        · exact h1.note w hw

/-- **The part of a path of P4 behind the cut `s` where the source begins.** -/
theorem tail_spec (hn : ∀ k < g, a (k + 1) ≤ a k) {s : ℕ} (hs : a s ≤ i) (hs' : ∀ k' < s, i < a k') : ∀ (m k : ℕ) (p : List ℤ) (N : List ν), k + m = g → k ≤ s → s ≤ g → (W.src g cut a n₁).row.Tail k m i j p → (W.src g cut a n₁).row.NTail (fun k => Note (roleOf cut a n₁ id k)) k m i p N →
    let r := tailT (roleOf cut a n₁ id) a i k p N
    (r.val.1 = s ∧ r.val.2.1 = p.getD (s - k) 0) ∧ (Trail W Note i j ((List.range' s (g - s)).map (roleOf cut a n₁ id)) r.val.2.2 ∧ From r.val.2.1 j r.val.2.2) ∧ r.cost ≤ m + 2 := by
  intro m
  induction m with
  | zero =>
    intro k p N hg hk hsg hp hN
    obtain rfl : k = s := by omega
    match p, hp.length with
    | [x], _ =>
      obtain ⟨h1, h2, h3⟩ := edges_spec (Note := Note) (id := id) hn 0 k [x] N hg hs hp hN
      have e : tailT (roleOf cut a n₁ id) a i k [x] N = (do tick; let r ← edgesT (roleOf cut a n₁ id) k [x] N; return (k, x, r)) := by rw [tailT]; simp only [ite_eq_left hs]
      simp only [e, val_bind, cost_bind, cost_tick, val_pure, cost_pure, Nat.sub_self]
      exact ⟨⟨trivial, rfl⟩, ⟨by rw [show g - k = 0 by omega]; exact h1, h2⟩, by omega⟩
  | succ m ih =>
    intro k p N hg hk hsg hp hN
    match p, N, hp.length, hN.length with
    | x :: p, n :: N, _, _ =>
      by_cases c : a k ≤ i
      · obtain rfl : k = s := by by_contra q; exact absurd c (not_le.2 (hs' k (by omega)))
        obtain ⟨h1, h2, h3⟩ := edges_spec (Note := Note) (id := id) hn (m + 1) k (x :: p) (n :: N) hg hs hp hN
        have e : tailT (roleOf cut a n₁ id) a i k (x :: p) (n :: N) = (do tick; let r ← edgesT (roleOf cut a n₁ id) k (x :: p) (n :: N); return (k, x, r)) := by rw [tailT]; simp only [ite_eq_left c]
        simp only [e, val_bind, cost_bind, cost_tick, val_pure, cost_pure, Nat.sub_self]
        exact ⟨⟨trivial, rfl⟩, ⟨by rw [show g - k = m + 1 by omega]; exact h1, h2⟩, by omega⟩
      · have ks : k + 1 ≤ s := by by_contra q; obtain rfl : k = s := by omega
                                  exact c hs
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih (k + 1) p N (by omega) ks hsg hp.tail hN.tail
        have e : tailT (roleOf cut a n₁ id) a i k (x :: p) (n :: N) = (do tick; tailT (roleOf cut a n₁ id) a i (k + 1) p N) := by rw [tailT]; simp only [ite_eq_right c, List.tail_cons]
        simp only [e, val_bind, cost_bind, cost_tick]
        refine ⟨⟨h1, h2.trans ?_⟩, h3, by omega⟩
        rw [show s - k = (s - (k + 1)) + 1 by omega]; rfl

end Edges

/-! ### One ordered list for every starting child -/

theorem spanT_spec {α : Type} (q : α → Bool) : ∀ L : List α, (spanT q L).val.1 ++ (spanT q L).val.2 = L ∧ (∀ x ∈ (spanT q L).val.1, q x = true) ∧ (∀ x M, (spanT q L).val.2 = x :: M → q x = false) ∧ (spanT q L).cost ≤ (spanT q L).val.1.length + 1
  | [] => ⟨rfl, fun x h => absurd h List.not_mem_nil, fun x M h => absurd h (by simp [spanT]), le_rfl⟩
  | x :: L => by
    obtain ⟨h1, h2, h3, h4⟩ := spanT_spec q L
    cases c : q x with
    | false =>
      have e : spanT q (x :: L) = (do tick; return ([], x :: L)) := by simp [spanT, c]
      rw [e]
      exact ⟨rfl, fun x h => absurd h List.not_mem_nil, fun y M h => by obtain ⟨rfl, -⟩ := List.cons.inj h; exact c, le_rfl⟩
    | true =>
      have e : spanT q (x :: L) = (do tick; let r ← spanT q L; return (x :: r.1, r.2)) := by simp [spanT, c]
      rw [e]
      simp only [val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons]
      exact ⟨by rw [List.cons_append, h1], fun y hy => (List.mem_cons.1 hy).elim (fun h => by rw [h]; exact c) (h2 y), h3, by omega⟩

abbrev Bit (ν : Type) := ℤ × ℕ × ℤ × List (Visit ν)

def Bit.pair (b : Bit ν) : ℤ × ℤ := (b.1, b.2.2.1)

theorem frontT_spec {Q : ℤ × ℤ → List (Visit ν) × ℤ → Prop} {ℓ : ℕ} (hQ : ∀ x r, Q x r → r.1.length ≤ ℓ) : ∀ {B : List (Bit ν)} {E : List (List (Visit ν) × ℤ)}, List.Forall₂ Q (B.map Bit.pair) E →
    List.Forall₂ (fun b e => ∃ r, Q (Bit.pair b) r ∧ e = r.1 ++ b.2.2.2) B (frontT B E).val ∧ (frontT B E).cost ≤ (ℓ + 2) * B.length + 1
  | [], [], _ => ⟨.nil, by simp [frontT]⟩
  | b :: B, e :: E, h => by
    rw [List.map_cons, List.forall₂_cons] at h
    obtain ⟨h1, h2⟩ := frontT_spec hQ h.2
    have := hQ _ _ h.1
    simp only [frontT, val_bind, val_appendL, val_pure, cost_bind, cost_tick, cost_appendL, cost_pure, List.length_cons]
    exact ⟨.cons ⟨e, h.1, rfl⟩ h1, by rw [mul_add, mul_one]; omega⟩

/-- **The lists of the starting children.**  `Q k` is what the child `k` answers for its source and its true terminal. -/
theorem split_spec {f : ℕ → List (ℤ × ℤ) → Steps (List (List (Visit ν) × ℤ))} {Q : ℕ → ℤ × ℤ → List (Visit ν) × ℤ → Prop} {ℓ κ₁ : ℕ} {V : ℕ → ℕ} (hQ : ∀ k x r, Q k x r → r.1.length ≤ ℓ) {B₀ : List (Bit ν)} {g : ℕ}
    (hf : ∀ k ≤ g, ∀ B : List (Bit ν), B.Sublist B₀ → (∀ b ∈ B, b.2.1 = k) → List.Forall₂ (Q k) (B.map Bit.pair) (f k (B.map Bit.pair)).val ∧ (f k (B.map Bit.pair)).cost ≤ κ₁ * B.length + V k) :
    ∀ (k : ℕ) (B : List (Bit ν)), k ≤ g → B.Sublist B₀ → (∀ b ∈ B, b.2.1 ≤ k) → B.Pairwise (fun b b' => b'.2.1 ≤ b.2.1) →
    List.Forall₂ (fun b e => ∃ r, Q b.2.1 (Bit.pair b) r ∧ e = r.1 ++ b.2.2.2) B (splitT f k B).val ∧ (splitT f k B).cost ≤ (κ₁ + ℓ + 5) * B.length + ∑ k' ∈ Finset.range (k + 1), V k' + 6 * (k + 1)
  | 0, B, hk, hs, hb, ho => by
    have h0 : ∀ b ∈ B, b.2.1 = 0 := fun b hb' => Nat.le_zero.1 (hb b hb')
    obtain ⟨h1, h2⟩ := hf 0 hk B hs h0
    obtain ⟨h3, h4⟩ := frontT_spec (hQ 0) h1
    have ev : (splitT f 0 B).val = (frontT B (f 0 (B.map Bit.pair)).val).val := rfl
    have ec : (splitT f 0 B).cost = 1 + ((B.length + 1) + ((f 0 (B.map Bit.pair)).cost + (frontT B (f 0 (B.map Bit.pair)).val).cost)) := rfl
    rw [ev, ec, Finset.sum_range_one]
    refine ⟨(forall₂_mem h3).imp fun b e h => by rw [h0 b h.1]; exact h.2, ?_⟩
    have : (κ₁ + ℓ + 5) * B.length = κ₁ * B.length + (ℓ + 2) * B.length + 3 * B.length := by ring
    omega
  | k + 1, B, hk, hs, hb, ho => by
    obtain ⟨s1, s2, s3, s4⟩ := spanT_spec (fun b : Bit ν => decide (b.2.1 = k + 1)) B
    set A := (spanT (fun b : Bit ν => decide (b.2.1 = k + 1)) B).val with hA
    have sub1 : A.1.Sublist B := by have := List.sublist_append_left A.1 A.2; rwa [s1] at this
    have sub2 : A.2.Sublist B := by have := List.sublist_append_right A.1 A.2; rwa [s1] at this
    have a1 : ∀ b ∈ A.1, b.2.1 = k + 1 := fun b hb => of_decide_eq_true (s2 b hb)
    have a2 : ∀ b ∈ A.2, b.2.1 ≤ k := fun b hb' => by
      have o2 := ho.sublist sub2
      revert hb' o2 s3 sub2
      cases e : A.2 with
      | nil => intro _ _ h _; exact absurd h List.not_mem_nil
      | cons x M =>
        intro s3 sub2 hb' o2
        have hx : x.2.1 ≠ k + 1 := of_decide_eq_false (s3 x M rfl)
        have hx' := hb x (sub2.subset List.mem_cons_self)
        rcases List.mem_cons.1 hb' with rfl | h
        · omega
        · have := (List.pairwise_cons.1 o2).1 b h; omega
    obtain ⟨h1, h2⟩ := hf (k + 1) hk A.1 (sub1.trans hs) a1
    obtain ⟨h3, h4⟩ := frontT_spec (hQ (k + 1)) h1
    obtain ⟨h5, h6⟩ := split_spec hQ hf k A.2 (by omega) (sub2.trans hs) a2 (ho.sublist sub2)
    set H := frontT A.1 (f (k + 1) (A.1.map Bit.pair)).val with hH
    have ev : (splitT f (k + 1) B).val = H.val ++ (splitT f k A.2).val := rfl
    have ec : (splitT f (k + 1) B).cost = 1 + ((spanT (fun b : Bit ν => decide (b.2.1 = k + 1)) B).cost + ((A.1.length + 1) + ((f (k + 1) (A.1.map Bit.pair)).cost + (H.cost + ((splitT f k A.2).cost + (H.val.length + 1)))))) := rfl
    have hl : H.val.length = A.1.length := h3.length_eq.symm
    have bl : B.length = A.1.length + A.2.length := by have := congrArg List.length s1; rw [List.length_append] at this; exact this.symm
    rw [ev, ec]
    constructor
    · nth_rewrite 1 [← s1]
      exact List.rel_append ((forall₂_mem h3).imp fun b e h => by rw [a1 b h.1]; exact h.2) h5
    · rw [Finset.sum_range_succ, bl, hl]
      have : (κ₁ + ℓ + 5) * (A.1.length + A.2.length) = κ₁ * A.1.length + (ℓ + 2) * A.1.length + 3 * A.1.length + (κ₁ + ℓ + 5) * A.2.length := by ring
      omega

end RangeLIS.Curve.Pass
