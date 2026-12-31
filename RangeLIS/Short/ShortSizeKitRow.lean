import RangeLIS.Curve.KSizeLowOpen

/-!
# Short proof, sizes of the numbers in the desks, 5: a row of groups, with the number of items apart

**Paper:** `sec:formal`, "The size of the numbers"; `sec:sweep`.

`Curve.Size.groups_in` bounds all numbers of a row by `n · V · (terms of a group)`.  In a low calculation the number of items of a group is known only with the exponent of the views, so here it occurs in one place only: the frame of the table of the items (`N + 3`).  The numbers in the versions do not depend on it, since a boundary visits each item once: after `m` boundaries all sums of weights are at most `m`.

| here | says |
|---|---|
| `Tab N H C m T` | a table of the items `0 … N`; the versions have had at most `m` shifts |
| `bumps_one`, `shift_one` | one boundary: `m + 1`, whatever the number of items is |
| `KeptOut` | what is kept of one group |
| **`row_in`** | the whole row |
-/

set_option autoImplicit false

namespace RangeLIS.Short.KitRow

open RangeLIS.Steps
open RangeLIS.BelowHalf.Store (Vec Table tableGood)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve (Entry)
open RangeLIS.Curve.High (mx)
open RangeLIS.Curve.Low
open RangeLIS.Curve.Size

variable {H C D : ℤ} {B : Block Ver} {N m G : ℕ}

/-- A table of versions for the items `0 … N`. -/
def Tab (N : ℕ) (H C : ℤ) (m : ℕ) (T : Table Ver) : Prop := TabIn C (VerIn H m) T ∧ ∃ F, Table.Is 0 (N : ℤ) T F

theorem Tab.mono {m' : ℕ} {T : Table Ver} (h : Tab N H C m T) (l : m ≤ m') : Tab N H C m' T := ⟨tab_ver h.1 l, h.2⟩

theorem tab_get {T : Table Ver} {F : ℤ → Option Ver} (h : Table.Is 0 (N : ℤ) T F) {k : ℕ} (hk : k ≤ N) : (T.get (k : ℤ)).val = F k :=
  ((tableGood.2 Ver N 0 N (by omega) (by omega)).2 T F h k (by omega) (by omega)).1.1

theorem tab_put {T : Table Ver} {F : ℤ → Option Ver} (h : Table.Is 0 (N : ℤ) T F) {k : ℕ} (hk : k ≤ N) (x : Ver) : Table.Is 0 (N : ℤ) (T.put (k : ℤ) x).val fun j => if j = (k : ℤ) then some x else F j :=
  (((tableGood.2 Ver N 0 N (by omega) (by omega)).2 T F h k (by omega) (by omega)).2 x).1

/-- **One boundary, each item once.** -/
theorem bumps_one (hB : BlockIn H B) (x : ℤ) : ∀ (L : List ℕ) (T : Table Ver) (F : ℤ → Option Ver), L.Nodup → (∀ k ∈ L, k ≤ N) → TabIn C (VerIn H (m + 1)) T → Table.Is 0 (N : ℤ) T F → (∀ k ∈ L, ∀ s, F (k : ℤ) = some s → VerIn H m s) →
    Tab N H C (m + 1) (bumpsT B x L T).val
  | [], _, F, _, _, h, i, _ => ⟨h, F, i⟩
  | k :: L, T, F, nd, hL, h, i, old => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    have k1 := hL k List.mem_cons_self
    have g := tab_get i k1
    simp only [bumpsT, val_bind]
    rcases hs : (T.get k).val with _ | s
    · exact bumps_one hB x L T F n2 (fun j hj => hL j (List.mem_cons_of_mem _ hj)) h i fun j hj => old j (List.mem_cons_of_mem _ hj)
    · simp only [val_bind]
      have new := (hB k).2 m s x (old k List.mem_cons_self s (by rw [← g]; exact hs))
      refine bumps_one hB x L _ _ n2 (fun j hj => hL j (List.mem_cons_of_mem _ hj)) (h.put _ new) (tab_put i k1 _) fun j hj s' e => ?_
      have ne : ¬ (j : ℤ) = (k : ℤ) := fun e => n1 ((show j = k by exact_mod_cast e) ▸ hj)
      rw [if_neg ne] at e
      exact old j (List.mem_cons_of_mem _ hj) s' e

/-- The list of a boundary names items, each once. -/
def Once' (B : Block Ver) (d e : ℤ) : Prop := ∀ x, d < x → x ≤ e → (B.across x).val.Nodup ∧ ∀ k ∈ (B.across x).val, k ≤ B.N

theorem once_good {I : ℕ → Ver → (ℤ → ℤ) → Prop} {cand : ℕ → ℤ → ℤ → ℤ → Prop} {M : Mat} {d e W : ℤ} {κ τ : ℕ} {r : ℕ → ℕ} (h : B.Good I cand M d e κ τ r W) : Once' B d e := fun x h1 h2 => by
  obtain ⟨a, b, -⟩ := h.across x h1 h2
  exact ⟨a, fun k hk => ((b k).1 hk).1.le⟩

section
variable {d e : ℤ}

theorem shift_one (hB : BlockIn H B) (ho : Once' B d e) {x : ℤ} (h1 : d < x) (h2 : x ≤ e) {T : Table Ver} (h : Tab B.N H C m T) : Tab B.N H C (m + 1) (shiftT B x T).val := by
  obtain ⟨h, F, i⟩ := h
  simp only [shiftT, val_bind]
  refine bumps_one hB x _ T F (ho x h1 h2).1 (ho x h1 h2).2 (tab_ver h (Nat.le_succ m)) i fun k hk s e => h.get (i := (k : ℤ)) ?_
  rw [tab_get i ((ho x h1 h2).2 k hk)]; exact e

theorem install_one (hB : BlockIn H B) : ∀ (n k : ℕ) (T : Table Ver), k + n ≤ B.N → Tab B.N H C 0 T → Tab B.N H C 0 (installT B n k T).val
  | 0, _, _, _, h => h
  | n + 1, k, T, hk, ⟨h, F, i⟩ => by
    simp only [installT, val_bind]
    exact install_one hB n (k + 1) _ (by omega) ⟨h.put _ (hB k).1, _, tab_put i (by omega) _⟩

theorem rises_one (hB : BlockIn H B) (ho : Once' B d e) : ∀ (L : List ℤ) (m : ℕ) (T : Table Ver), (∀ x ∈ L, d < x ∧ x ≤ e) → Tab B.N H C m T → Tab B.N H C (m + L.length) (risesT B L T).val
  | [], m, _, _, h => by simpa [risesT] using h
  | x :: L, m, T, hL, h => by
    simp only [risesT, val_bind]
    have := rises_one hB ho L (m + 1) _ (fun y hy => hL y (List.mem_cons_of_mem _ hy)) (shift_one hB ho (hL x List.mem_cons_self).1 (hL x List.mem_cons_self).2 h)
    rwa [List.length_cons, show m + (L.length + 1) = m + 1 + L.length by omega]

/-- **The versions of a group**: `C` bounds the frame of the table of the drops, `C'` that of the items. -/
def StoreOut (H C C' D : ℤ) (G : ℕ) : Versions Ver → Prop
  | ⟨num, tab⟩ => (num.In H ∧ num.Fits 0 D) ∧ TabIn C (TabIn C' (VerIn H G)) tab

theorem drops_one {C' : ℤ} (hB : BlockIn H B) {f : Entry} {n₁ : ℤ} (ho : Once' B d e) : ∀ (L : List (ℤ × ℤ)) (m : ℤ) (g : ℕ) (T : Table Ver) (V : Versions Ver), (∀ p ∈ L, d ≤ p.2 ∧ p.2 ≤ e) → 0 ≤ m → m + L.length ≤ D → g + L.length ≤ G →
    Tab B.N H C' g T → StoreOut H C C' D G V → StoreOut H C C' D G (dropsT B f n₁ d e L m T V).val.2
  | [], _, _, _, _, _, _, _, _, _, h => h
  | p :: L, m, g, T, ⟨num, tab⟩, hL, hm, hD, hG, hT, hV => by
    rw [List.length_cons] at hD hG
    push_cast at hD
    obtain ⟨p1, p2⟩ := hL p List.mem_cons_self
    have hT' : Tab B.N H C' (g + 1) (if p.2 < e then shiftT B (p.2 + 1) T else pure T : Steps (Table Ver)).val := by
      split_ifs with c
      · exact shift_one hB ho (by omega) (by omega) hT
      · exact hT.mono (Nat.le_add_right _ _)
    simp only [dropsT, val_bind, val_pure]
    refine drops_one hB ho L (m + 1) (g + 1) _ _ (fun q hq => hL q (List.mem_cons_of_mem _ hq)) (by omega) (by omega) (by omega) hT' ⟨⟨hV.1.1, ?_⟩, ?_⟩
    · exact Vec.set_size zero_small (by omega) hV.1.2 _ _ (by rw [abs_of_nonneg (by omega)]; omega)
    · exact hV.2.put _ (tab_ver hT'.1 (by omega))

/-- **One group.** -/
theorem group_one (hB : BlockIn H B) {a n₁ : ℤ} {f : Entry} {S : Stair} {dr : ℤ → Prop} {F : Mat} (hS : S.Is a n₁ d e dr F) (ho : Once' B d e) (ha : |a| ≤ H) (hn : |n₁| ≤ H) (hC : (S.size : ℤ) + 3 ≤ C)
    (hD : (S.size : ℤ) ≤ D) (hG : S.size ≤ G) : StoreOut H C (B.N + 3) D G (groupT B a n₁ d e f S).val.2 := by
  have s : S.rises.length + S.drops.length = S.size := rfl
  have T0 : Tab B.N H (B.N + 3) 0 (Table.start (α := Ver) 0 (B.N : ℤ)).val :=
    ⟨tab_start (by simp; omega) (by rw [abs_of_nonneg (by positivity)]; omega) (by omega) (by omega), _, ((tableGood.2 Ver B.N 0 B.N (by omega) (by omega)).1).1⟩
  have T1 := rises_one hB ho S.rises 0 _ hS.rises.2 (install_one hB B.N 0 _ (by omega) T0)
  rw [Nat.zero_add] at T1
  simp only [groupT, val_bind, val_pure, val_lenL]
  refine drops_one hB ho S.drops 0 _ _ _ hS.drops.2 le_rfl (by omega) (by omega) T1 ⟨⟨RangeLIS.BelowHalf.Piece.vec_in ha hn, Vec.start_size _ _ le_rfl⟩, ?_⟩
  refine TabIn.put (tab_start (by simp; omega) (by rw [abs_of_nonneg (by positivity)]; omega) (by omega) (by omega)) _ (tab_ver T1.1 (by omega))
end

/-- What is kept of the group `B`. -/
def KeptOut (H R C D : ℤ) (G : ℕ) (B : Block Ver) : Kept Ver → Prop
  | ⟨store, vers⟩ => SweepIn H R store ∧ StoreOut H C (B.N + 3) D G vers

/-- **A row of groups**, with the hypotheses of `GroupsGood`; `X` bounds the first value of every family. -/
theorem row_in {n κ V t : ℕ} {a n₁ d e W X R : ℤ} {dr : ℤ → Prop} (ha : a ≤ n₁) (hn : n₁ - a ≤ n) (hd : d ≤ e) (hn' : e - d ≤ n) (hb : (|a| ≤ H ∧ |n₁| ≤ H) ∧ |d| ≤ H ∧ |e| ≤ H)
    (hD : ∃ Ds : Finset ℤ, Ds.card ≤ V ∧ ∀ i, a < i → i ≤ n₁ → dr i → i ∈ Ds) (hR : X + 2 * V + 2 ≤ R) (hC : 2 * (V : ℤ) + 3 ≤ C) (hV2 : 2 * (V : ℤ) ≤ D) (hG : 2 * V ≤ G) :
    ∀ (L : List (Block Ver)) (I : ℕ → ℕ → Ver → (ℤ → ℤ) → Prop) (cand : ℕ → ℕ → ℤ → ℤ → ℤ → Prop) (M F : ℕ → Mat) (r : ℕ → ℕ → ℕ) (S : Stair),
      (∀ k (hk : k < L.length), L[k].N ≤ n ∧ L[k].Good (I k) (cand k) (M k) d e κ t (r k) W) → (∀ B ∈ L, BlockIn H B) → S.Is a n₁ d e dr (F 0) → (∀ k ≤ L.length, Shaped a n₁ d e dr (F k) ∧ F k a e - F k a d ≤ V) →
      (∀ k ≤ L.length, |F k a d| ≤ X) → (∀ k < L.length, ∀ i j, a ≤ i → i ≤ n₁ → d ≤ j → j ≤ e → F (k + 1) i j = mx d j fun x => F k i x + M k x j) →
      (∀ k < L.length, ∀ i x y, a ≤ i → i ≤ n₁ → d ≤ x → x ≤ e → d ≤ y → y ≤ e → F k i x - F k i y ≤ W) →
        List.Forall₂ (KeptOut H R C D G) L (groupsT a n₁ d e L S).val.1
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => .nil
  | B :: L, I, cand, M, F, r, S, hL, hB, hS, hV, hX, hF, hW => by
    obtain ⟨b1, b2⟩ := hL 0 (Nat.succ_pos _)
    have s2 := hS.size_two ha hd (hV 0 (Nat.zero_le _)).2 hD
    have base := base_of hS ha hd
    have x0 := hX 0 (Nat.zero_le _)
    obtain ⟨f1, -⟩ := famGood.2 n a n₁ d e dr (F 0) S ha hn hd hn' hS
    obtain ⟨g1, -, -⟩ := groupGood.2 Ver n (κ + famGood.1.unit n 0) t a n₁ d e W dr B (I 0) (cand 0) (M 0) (F 0) (F 1) (r 0) (famReadT (famT a n₁ d e S).val) S ha hn hd hn' b1 (b2.dearer (Nat.le_add_right _ _)) hS (hV 1 (by simp)).1
      (hF 0 (Nat.succ_pos _)) (hW 0 (Nat.succ_pos _)) (Entry.Reads.mono f1 (Nat.le_add_left _ _))
    simp only [groupsT, val_bind, val_pure]
    refine .cons ⟨fam_in S hb (by rw [base]; omega), group_one (hB B List.mem_cons_self) hS (once_good b2) hb.1.1 hb.1.2 (by omega) (by omega) (by omega)⟩ ?_
    exact row_in ha hn hd hn' hb hD hR hC hV2 hG L (fun k => I (k + 1)) (fun k => cand (k + 1)) (fun k => M (k + 1)) (fun k => F (k + 1)) (fun k => r (k + 1)) _ (fun k hk => by simpa using hL (k + 1) (Nat.succ_lt_succ hk))
      (fun B hB' => hB B (List.mem_cons_of_mem _ hB')) g1 (fun k hk => hV (k + 1) (Nat.succ_le_succ hk)) (fun k hk => hX (k + 1) (Nat.succ_le_succ hk)) (fun k hk => hF (k + 1) (Nat.succ_lt_succ hk)) (fun k hk => hW (k + 1) (Nat.succ_lt_succ hk))

end RangeLIS.Short.KitRow
