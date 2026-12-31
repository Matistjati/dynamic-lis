import RangeLIS.Curve.KSizeLowVer

/-!
# The size of the stored numbers, openings 2: a row of groups

**Paper:** `sec:formal`, "The size of the numbers".

| here | says |
|---|---|
| `StoreIn H C D G` | the versions of a group: `D` bounds the numbers of the drop names, `G` the shifts of a term, `C` the tables |
| `keep_group_in` | one group: `G` = (numbers of the family) × (terms) |
| `fam_in` | the direct store of a family: its numbers are sums of the first value, the rises and the drops |
| **`groups_in`** | a whole row, for the hypotheses of `GroupsGood` and small versions (`BlockIn`) |

Used of the correctness: the list data of each family are those of the right profile (`Stair.Is`), so there are at most `2 V` of them, and the first value is a value of the profile; and the lists `across` name each term once.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.BelowHalf.Store (Vec Table)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.High (mx)
open RangeLIS.Curve.Low

variable {H C D : ℤ} {B : Block Ver} {m t G : ℕ}

theorem tab_ver {m m' : ℕ} {T : Table Ver} (h : TabIn C (VerIn H m) T) (hm : m ≤ m') : TabIn C (VerIn H m') T := h.imp fun _ k => k.mono hm

/-! ### Shifts -/

theorem bumps_in (hB : BlockIn H B) (x : ℤ) : ∀ (L : List ℕ) (m : ℕ) (T : Table Ver), TabIn C (VerIn H m) T → TabIn C (VerIn H (m + L.length)) (bumpsT B x L T).val
  | [], _, _, h => h
  | k :: L, m, T, h => by
    have go : ∀ {T' : Table Ver}, TabIn C (VerIn H (m + 1)) T' → TabIn C (VerIn H (m + (k :: L).length)) (bumpsT B x L T').val := fun h => by
      have := bumps_in hB x L (m + 1) _ h
      rwa [List.length_cons, show m + (L.length + 1) = m + 1 + L.length by omega]
    have old := tab_ver h (Nat.le_succ m)
    simp only [bumpsT, val_bind]
    rcases hs : (T.get k).val with _ | s
    · exact go old
    · simp only [val_bind]
      exact go (old.put _ ((hB k).2 m s x (h.get hs)))

/-- Each term is visited once at a boundary. -/
def Once (B : Block Ver) (t : ℕ) (d e : ℤ) : Prop := ∀ x, d < x → x ≤ e → (B.across x).val.length ≤ t

theorem once_of {I : ℕ → Ver → (ℤ → ℤ) → Prop} {cand : ℕ → ℤ → ℤ → ℤ → Prop} {M : Mat} {d e W : ℤ} {κ τ : ℕ} {r : ℕ → ℕ} (h : B.Good I cand M d e κ τ r W) : Once B B.N d e := fun x h1 h2 => by
  obtain ⟨a, b, -⟩ := h.across x h1 h2
  have s : (B.across x).val ⊆ List.range B.N := fun k hk => List.mem_range.2 ((b k).1 hk).1
  simpa using (List.subperm_of_subset a s).length_le

theorem shift_in (hB : BlockIn H B) {d e x : ℤ} (ho : Once B t d e) (h1 : d < x) (h2 : x ≤ e) {T : Table Ver} (h : TabIn C (VerIn H m) T) : TabIn C (VerIn H (m + t)) (shiftT B x T).val := by
  simp only [shiftT, val_bind]
  exact tab_ver (bumps_in hB x _ m T h) (Nat.add_le_add_left (ho x h1 h2) m)

theorem install_in (hB : BlockIn H B) : ∀ (n k : ℕ) (T : Table Ver), TabIn C (VerIn H 0) T → TabIn C (VerIn H 0) (installT B n k T).val
  | 0, _, _, h => h
  | n + 1, k, T, h => by
    simp only [installT, val_bind]
    exact install_in hB n (k + 1) _ (h.put _ (hB k).1)

theorem rises_in (hB : BlockIn H B) {d e : ℤ} (ho : Once B t d e) : ∀ (L : List ℤ) (m : ℕ) (T : Table Ver), (∀ x ∈ L, d < x ∧ x ≤ e) → TabIn C (VerIn H m) T → TabIn C (VerIn H (m + L.length * t)) (risesT B L T).val
  | [], m, _, _, h => by simpa [risesT] using h
  | x :: L, m, T, hL, h => by
    simp only [risesT, val_bind]
    have := rises_in hB ho L (m + t) _ (fun y hy => hL y (List.mem_cons_of_mem _ hy)) (shift_in hB ho (hL x List.mem_cons_self).1 (hL x List.mem_cons_self).2 h)
    rwa [List.length_cons, show m + (L.length + 1) * t = m + t + L.length * t by ring]

/-! ### The versions of a group -/

/-- `num`: the numbers of the drop names; `tab`: a table of versions for each. -/
def StoreIn (H C D : ℤ) (G : ℕ) : Versions Ver → Prop
  | ⟨num, tab⟩ => (num.In H ∧ num.Fits 0 D) ∧ TabIn C (TabIn C (VerIn H G)) tab

theorem StoreIn.vers {V : Versions Ver} (h : StoreIn H C D G V) (hH : 0 ≤ H) (hD : 0 ≤ D) {M : ℤ} (h1 : 2 * H + D + 3 ≤ M) (h2 : C ≤ M) (h3 : 3 * H + 2 * G + 3 ≤ M) : VersIn M V := by
  obtain ⟨⟨a, b⟩, c⟩ := h
  exact ⟨(vec_sized a b hD hH).mono (by omega), (c.grow h2).imp fun _ k => (k.grow h2).imp fun _ k => (k.sized hH).mono h3⟩

theorem drops_in (hB : BlockIn H B) {f : Entry} {n₁ d e : ℤ} (ho : Once B t d e) : ∀ (L : List (ℤ × ℤ)) (m : ℤ) (g : ℕ) (T : Table Ver) (V : Versions Ver), (∀ p ∈ L, d ≤ p.2 ∧ p.2 ≤ e) → 0 ≤ m → m + L.length ≤ D → g + L.length * t ≤ G →
    TabIn C (VerIn H g) T → StoreIn H C D G V → StoreIn H C D G (Low.dropsT B f n₁ d e L m T V).val.2
  | [], _, _, _, _, _, _, _, _, _, h => h
  | p :: L, m, g, T, ⟨num, tab⟩, hL, hm, hD, hG, hT, hV => by
    rw [List.length_cons] at hD hG
    push_cast at hD
    obtain ⟨p1, p2⟩ := hL p List.mem_cons_self
    have hT' : TabIn C (VerIn H (g + t)) (if p.2 < e then shiftT B (p.2 + 1) T else pure T : Steps (Table Ver)).val := by
      split_ifs with c
      · exact shift_in hB ho (by omega) (by omega) hT
      · exact tab_ver hT (Nat.le_add_right _ _)
    have hg : g + t + L.length * t ≤ G := by have : (L.length + 1) * t = t + L.length * t := by ring
                                             omega
    simp only [Low.dropsT, val_bind, val_pure]
    refine drops_in hB ho L (m + 1) (g + t) _ _ (fun q hq => hL q (List.mem_cons_of_mem _ hq)) (by omega) (by omega) hg hT' ⟨⟨hV.1.1, ?_⟩, ?_⟩
    · exact Vec.set_size zero_small (by omega) hV.1.2 _ _ (by rw [abs_of_nonneg (by omega)]; omega)
    · exact hV.2.put _ (tab_ver hT' (by omega))

/-- **One group.** -/
theorem keep_group_in (hB : BlockIn H B) {a n₁ d e : ℤ} {f : Entry} {S : Stair} {dr : ℤ → Prop} {F : Mat} (hS : S.Is a n₁ d e dr F) (ho : Once B t d e) (ha : |a| ≤ H) (hn : |n₁| ≤ H) (hC : (B.N : ℤ) + 3 ≤ C ∧ (S.size : ℤ) + 3 ≤ C)
    (hD : (S.size : ℤ) ≤ D) (hG : S.size * t ≤ G) : StoreIn H C D G (Low.groupT B a n₁ d e f S).val.2 := by
  have s : S.rises.length + S.drops.length = S.size := rfl
  have e1 : S.size * t = S.rises.length * t + S.drops.length * t := by rw [← s]; ring
  have T0 : TabIn C (VerIn H 0) (Table.start (α := Ver) 0 (B.N : ℤ)).val := tab_start (by simp; omega) (by rw [abs_of_nonneg (by positivity)]; omega) (by omega) (by omega)
  have T1 := rises_in hB ho S.rises 0 _ hS.rises.2 (install_in hB B.N 0 _ T0)
  rw [Nat.zero_add] at T1
  simp only [Low.groupT, val_bind, val_pure, val_lenL]
  refine drops_in hB ho S.drops 0 _ _ _ hS.drops.2 le_rfl (by omega) (by omega) T1 ⟨⟨RangeLIS.BelowHalf.Piece.vec_in ha hn, Vec.start_size _ _ le_rfl⟩, ?_⟩
  refine TabIn.put (tab_start (by simp; omega) (by rw [abs_of_nonneg (by positivity)]; omega) (by omega) (by omega)) _ (tab_ver T1 (by omega))

/-! ### The direct store of a family -/

theorem base_of {a n₁ d e : ℤ} {S : Stair} {dr : ℤ → Prop} {F : Mat} (h : S.Is a n₁ d e dr F) (ha : a ≤ n₁) (hd : d ≤ e) : S.base = F a d := by
  have z : S.drops.countP (fun p => decide (p.1 ≤ a ∧ d ≤ p.2)) = 0 := List.countP_eq_zero.2 fun p hp => by
    have := ((h.names p.1).2 ⟨p.2, hp⟩).1.1; simp; omega
  have c : S.rises.countP (fun y => decide (y ≤ d)) = 0 := List.countP_eq_zero.2 fun y hy => by simpa using (h.rises.2 y hy).1
  have v := h.val a d le_rfl ha le_rfl hd
  unfold Stair.val at v
  rw [z, c] at v
  simpa using v.symm

theorem fam_in {a n₁ d e : ℤ} (S : Stair) (hb : (|a| ≤ H ∧ |n₁| ≤ H) ∧ |d| ≤ H ∧ |e| ≤ H) {R : ℤ} (hR : |S.base| + S.size + 2 ≤ R) : SweepIn H R (famT a n₁ d e S).val := by
  have b0 := abs_nonneg S.base
  have ev : (stairT a d e S).val = (a, d, e, S.base) :: (S.rises.map (fun y => ((a, y, e, 1) : ℤ × Piece)) ++ S.drops.map fun p : ℤ × ℤ => ((p.1, d, p.2, -1) : ℤ × Piece)) := by
    simp only [stairT, val_bind, val_pure, val_mapL, val_appendL]
  have m : mass (stairT a d e S).val = |S.base| + S.size := by
    rw [ev]
    simp [mass, Stair.size, Function.comp_def]
  have l : (stairT a d e S).val.length = 1 + S.size := by
    rw [ev]; simp [Stair.size]; omega
  simp only [famT, val_bind]
  exact rSweep_in hb (by omega) (by rw [l]; push_cast; omega)

/-! ### A row -/

/-- What is kept of one group. -/
def KeptIn (H R C D : ℤ) (G : ℕ) : Kept Ver → Prop
  | ⟨store, vers⟩ => SweepIn H R store ∧ StoreIn H C D G vers

/-- **A row of groups**, with the hypotheses of `GroupsGood`; `X` bounds the first value of every family. -/
theorem groups_in {n κ τ V : ℕ} {a n₁ d e W X R : ℤ} {dr : ℤ → Prop} (ha : a ≤ n₁) (hn : n₁ - a ≤ n) (hd : d ≤ e) (hn' : e - d ≤ n) (hb : (|a| ≤ H ∧ |n₁| ≤ H) ∧ |d| ≤ H ∧ |e| ≤ H)
    (hD : ∃ Ds : Finset ℤ, Ds.card ≤ V ∧ ∀ i, a < i → i ≤ n₁ → dr i → i ∈ Ds) (hR : X + 2 * V + 2 ≤ R) (hC : (t : ℤ) + 3 ≤ C ∧ 2 * (V : ℤ) + 3 ≤ C) (hV2 : 2 * (V : ℤ) ≤ D) (hG : 2 * V * t ≤ G) :
    ∀ (L : List (Block Ver)) (I : ℕ → ℕ → Ver → (ℤ → ℤ) → Prop) (cand : ℕ → ℕ → ℤ → ℤ → ℤ → Prop) (M F : ℕ → Mat) (r : ℕ → ℕ → ℕ) (S : Stair),
      (∀ k (hk : k < L.length), (L[k].N ≤ n ∧ L[k].N ≤ t) ∧ L[k].Good (I k) (cand k) (M k) d e κ τ (r k) W) → (∀ B ∈ L, BlockIn H B) → S.Is a n₁ d e dr (F 0) → (∀ k ≤ L.length, Shaped a n₁ d e dr (F k) ∧ F k a e - F k a d ≤ V) →
      (∀ k ≤ L.length, |F k a d| ≤ X) → (∀ k < L.length, ∀ i j, a ≤ i → i ≤ n₁ → d ≤ j → j ≤ e → F (k + 1) i j = mx d j fun x => F k i x + M k x j) →
      (∀ k < L.length, ∀ i x y, a ≤ i → i ≤ n₁ → d ≤ x → x ≤ e → d ≤ y → y ≤ e → F k i x - F k i y ≤ W) → ∀ K ∈ (groupsT a n₁ d e L S).val.1, KeptIn H R C D G K
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, K, hK => absurd hK List.not_mem_nil
  | B :: L, I, cand, M, F, r, S, hL, hB, hS, hV, hX, hF, hW, K, hK => by
    obtain ⟨⟨b1, b3⟩, b2⟩ := hL 0 (Nat.succ_pos _)
    have s2 := hS.size_two ha hd (hV 0 (Nat.zero_le _)).2 hD
    have base := base_of hS ha hd
    have x0 := hX 0 (Nat.zero_le _)
    obtain ⟨f1, -⟩ := famGood.2 n a n₁ d e dr (F 0) S ha hn hd hn' hS
    obtain ⟨g1, -, -⟩ := groupGood.2 Ver n (κ + famGood.1.unit n 0) τ a n₁ d e W dr B (I 0) (cand 0) (M 0) (F 0) (F 1) (r 0) (famReadT (famT a n₁ d e S).val) S ha hn hd hn' b1 (b2.dearer (Nat.le_add_right _ _)) hS (hV 1 (by simp)).1
      (hF 0 (Nat.succ_pos _)) (hW 0 (Nat.succ_pos _)) (Entry.Reads.mono f1 (Nat.le_add_left _ _))
    simp only [groupsT, val_bind, val_pure] at hK
    rcases List.mem_cons.1 hK with rfl | hK
    · refine ⟨fam_in S hb (by rw [base]; omega), keep_group_in (t := t) (hB B List.mem_cons_self) hS (fun x h1 h2 => (once_of b2 x h1 h2).trans b3) hb.1.1 hb.1.2 ⟨?_, ?_⟩ ?_ ((Nat.mul_le_mul_right t s2).trans hG)⟩
      all_goals have b3 : B.N ≤ t := b3
      all_goals omega
    · exact groups_in ha hn hd hn' hb hD hR hC hV2 hG L (fun k => I (k + 1)) (fun k => cand (k + 1)) (fun k => M (k + 1)) (fun k => F (k + 1)) (fun k => r (k + 1)) _ (fun k hk => by simpa using hL (k + 1) (Nat.succ_lt_succ hk))
        (fun B hB' => hB B (List.mem_cons_of_mem _ hB')) g1 (fun k hk => hV (k + 1) (Nat.succ_le_succ hk)) (fun k hk => hX (k + 1) (Nat.succ_le_succ hk)) (fun k hk => hF (k + 1) (Nat.succ_lt_succ hk)) (fun k hk => hW (k + 1) (Nat.succ_lt_succ hk)) K hK

end RangeLIS.Curve.Size
