import RangeLIS.Curve.OFam
import RangeLIS.Curve.RJLine

/-!
# O3: a row of groups (`GroupsGood`)

**Paper:** `lem:opening`.

"Sweep the first-name rises and then the drop names": at every cut a family has at most `V` rises and `V` drops, whatever its names are; so a group costs its listings and `V`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.Curve.High (mx)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σ : Type}

/-- A larger price for one access. -/
theorem Block.Good.dearer {B : Block σ} {I : ℕ → σ → (ℤ → ℤ) → Prop} {cand : ℕ → ℤ → ℤ → ℤ → Prop} {M : Mat} {d e W : ℤ} {κ κ' t : ℕ} {r : ℕ → ℕ} (h : B.Good I cand M d e κ t r W) (hκ : κ ≤ κ') : B.Good I cand M d e κ' t r W where
  term k hk :=
    { box := (h.term k hk).box
      congr := (h.term k hk).congr
      start := ⟨(h.term k hk).start.1, (h.term k hk).start.2.trans (Nat.mul_le_mul_right _ hκ)⟩
      bump := fun s w x a b c => ⟨((h.term k hk).bump s w x a b c).1, ((h.term k hk).bump s w x a b c).2.trans hκ⟩
      offer := fun s w j a b c d => ⟨((h.term k hk).offer s w j a b c d).1.trans hκ, ((h.term k hk).offer s w j a b c d).2⟩ }
  inside := h.inside
  ends j h1 h2 := ⟨(h.ends j h1 h2).1, (h.ends j h1 h2).2.1, (h.ends j h1 h2).2.2.trans hκ⟩
  across x h1 h2 := ⟨(h.across x h1 h2).1, (h.across x h1 h2).2.1, (h.across x h1 h2).2.2.1, (h.across x h1 h2).2.2.2.trans hκ⟩
  offers := h.offers
  covered := h.covered

/-- **A family has at most `2 V` numbers.** -/
theorem Stair.Is.size_two {S : Stair} {a n₁ d e : ℤ} {dr : ℤ → Prop} {F : Mat} (h : S.Is a n₁ d e dr F) (ha : a ≤ n₁) (hd : d ≤ e) {V : ℕ} (hV : F a e - F a d ≤ V) (hD : ∃ D : Finset ℤ, D.card ≤ V ∧ ∀ i, a < i → i ≤ n₁ → dr i → i ∈ D) : S.size ≤ 2 * V := by
  have z : ∀ x, S.drops.countP (fun p => decide (p.1 ≤ a ∧ x ≤ p.2)) = 0 := fun x => List.countP_eq_zero.2 fun p hp => by
    have := ((h.names p.1).2 ⟨p.2, hp⟩).1.1; simp; omega
  have h1 := h.val a e le_rfl ha hd le_rfl
  have h2 := h.val a d le_rfl ha le_rfl hd
  have c1 : S.rises.countP (fun y => decide (y ≤ e)) = S.rises.length := List.countP_eq_length.2 fun y hy => by simpa using (h.rises.2 y hy).2
  have c2 : S.rises.countP (fun y => decide (y ≤ d)) = 0 := List.countP_eq_zero.2 fun y hy => by simpa using (h.rises.2 y hy).1
  unfold Stair.val at h1 h2
  rw [z, c1] at h1
  rw [z, c2] at h2
  obtain ⟨D, D1, D2⟩ := hD
  have nd : (S.drops.map Prod.fst).Nodup := (List.pairwise_map.2 h.drops.1).imp fun h => ne_of_lt h
  have c3 : (S.drops.map Prod.fst).toFinset ⊆ D := fun i hi => by
    obtain ⟨p, p1, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
    have := (h.names p.1).2 ⟨p.2, p1⟩
    exact D2 p.1 this.1.1 this.1.2 this.2
  have c4 := (Finset.card_le_card c3).trans D1
  rw [List.toFinset_card_of_nodup nd, List.length_map] at c4
  unfold Stair.size; push_cast at h1 h2; omega

/-- The price of one more group. -/
theorem groups_price {p q c t w s s' V A r R ws l K : ℕ} (hA : A ≤ p * (s + 1)) (hr : r ≤ q * (t + 1) * (w + s + s' + 1)) (hs : s ≤ 2 * V) (hs' : s' ≤ 2 * V) (hR : R ≤ K * (t + 1) * (ws + (l + 1) * (V + 1))) (hK : 1 + 2 * p + 4 * q ≤ K) (_ : c = 0) :
    1 + (A + (r + (R + c))) ≤ K * (t + 1) * (w + ws + (l + 1 + 1) * (V + 1)) := by
  have a1 : A ≤ 2 * p * (V + 1) := hA.trans (by nlinarith [Nat.mul_le_mul_left p hs])
  have a2 : r ≤ 4 * q * (t + 1) * (w + (V + 1)) := hr.trans (by
    calc _ ≤ q * (t + 1) * (4 * (w + (V + 1))) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring)
  have g : ∀ z, z ≤ (t + 1) * z := fun z => Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
  have a3 : 1 + A ≤ (1 + 2 * p) * (t + 1) * (w + (V + 1)) := by
    have e : (1 + 2 * p) * (t + 1) * (w + (V + 1)) = (t + 1) * ((1 + 2 * p) * (w + (V + 1))) := by ring
    rw [e]
    refine le_trans ?_ (g _)
    nlinarith [Nat.zero_le (p * w)]
  have a4 : (1 + 2 * p + 4 * q) * (t + 1) * (w + (V + 1)) ≤ K * (t + 1) * (w + (V + 1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
  have e1 : (1 + 2 * p + 4 * q) * (t + 1) * (w + (V + 1)) = (1 + 2 * p) * (t + 1) * (w + (V + 1)) + 4 * q * (t + 1) * (w + (V + 1)) := by ring
  have e2 : K * (t + 1) * (w + ws + (l + 1 + 1) * (V + 1)) = K * (t + 1) * (w + (V + 1)) + K * (t + 1) * (ws + (l + 1) * (V + 1)) := by ring
  omega

/-- **A row of groups.** -/
noncomputable def groupsGood : {P // GroupsGood P} := by
  apply Classical.indefiniteDescription
  obtain ⟨P, hP⟩ : Cheap fun n κ => 1 + 2 * famGood.1.unit n 0 + 4 * groupGood.1.unit n (κ + famGood.1.unit n 0) + groupGood.1.unit n 0 := by cheap
  refine ⟨P, fun σ n κ t V a n₁ d e W dr L => ?_⟩
  have h0 := hP n 0
  have h1 := hP n κ
  beta_reduce at h0 h1
  induction L with
  | nil =>
    intro I cand M F r S ha hn hd hn' _ hS hV hD _ _
    refine ⟨hS, hS.size_two ha hd (hV 0 (Nat.zero_le _)).2 hD, fun k hk => absurd hk (Nat.not_lt_zero _), ?_⟩
    show 1 + 0 ≤ P.unit n κ * (t + 1) * (0 + (0 + 1) * (V + 1))
    have : 1 ≤ P.unit n κ * (t + 1) * (0 + (0 + 1) * (V + 1)) := Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) (by omega))
    omega
  | cons B L ih =>
    intro I cand M F r S ha hn hd hn' hB hS hV hD hF hW
    obtain ⟨b1, b2⟩ := hB 0 (Nat.succ_pos _)
    obtain ⟨f1, f2⟩ := famGood.2 n a n₁ d e dr (F 0) S ha hn hd hn' hS
    set A := famT a n₁ d e S with eA
    obtain ⟨g1, g2, g3⟩ := groupGood.2 σ n (κ + famGood.1.unit n 0) t a n₁ d e W dr B (I 0) (cand 0) (M 0) (F 0) (F 1) (r 0) (famReadT A.val) S ha hn hd hn' b1 (b2.dearer (Nat.le_add_right _ _)) hS (hV 1 (by simp)).1
      (hF 0 (Nat.succ_pos _)) (hW 0 (Nat.succ_pos _)) (Entry.Reads.mono f1 (Nat.le_add_left _ _))
    set G := groupT B a n₁ d e (famReadT A.val) S with eG
    obtain ⟨r1, r2, r3, r4⟩ := ih (fun k => I (k + 1)) (fun k => cand (k + 1)) (fun k => M (k + 1)) (fun k => F (k + 1)) (fun k => r (k + 1)) G.val.1 ha hn hd hn' (fun k hk => by simpa using hB (k + 1) (Nat.succ_lt_succ hk)) g1
      (fun k hk => hV (k + 1) (Nat.succ_le_succ hk)) hD (fun k hk => hF (k + 1) (Nat.succ_lt_succ hk)) (fun k hk => hW (k + 1) (Nat.succ_lt_succ hk))
    set R := groupsT a n₁ d e L G.val.1 with eR
    have ev : (groupsT a n₁ d e (B :: L) S).val = (⟨A.val, G.val.2⟩ :: R.val.1, R.val.2) := rfl
    have ec : (groupsT a n₁ d e (B :: L) S).cost = 1 + (A.cost + (G.cost + (R.cost + 0))) := rfl
    intro Q
    rw [show Q.val = _ from ev, show Q.cost = _ from ec]
    refine ⟨r1, r2, fun k hk => ?_, ?_⟩
    · cases k with
      | zero => exact ⟨_, rfl, ⟨Entry.Reads.mono f1 (by omega), fun i i1 i2 k hk => ⟨(g2 i i1 i2 k hk).1.trans (by omega), (g2 i i1 i2 k hk).2⟩⟩⟩
      | succ k => simpa using r3 k (Nat.lt_of_succ_lt_succ hk)
    · have s0 := hS.size_two ha hd (hV 0 (Nat.zero_le _)).2 hD
      have s1 := g1.size_two ha hd (hV 1 (by simp)).2 hD
      have := groups_price f2 g3 s0 s1 r4 (by omega) rfl
      have e : (∑ k : Fin (B :: L).length, (B :: L)[k].weight (r k)) = B.weight (r 0) + ∑ k : Fin L.length, L[k].weight (r (k + 1)) := by
        exact Fin.sum_univ_succ (n := L.length) fun k => (B :: L)[k].weight (r k)
      rw [e]
      exact this

end RangeLIS.Curve.Low
