module

public import RangeLIS.Corridor.ValTreeBuild
public import RangeLIS.BlockCapTree
public import RangeLIS.SqrtAlgWin
public import RangeLIS.Corridor.Transfer

/-!
# The snapshot

`buildK_spec`: the root of the snapshot satisfies `Shell` and `BodyOK`, and the words of its leaves are `gaps` of the points in key order: an
empty leaf before, between and behind the points. The other fields of the snapshot are the array and the keys.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V7

open Steps

variable {C : Type}

/-- Leaf `2 r + 1` holds point `r`, leaf `2 r` is the gap before it. -/
def gaps : List Pt → List Word
  | [] => [[]]
  | p :: ps => [] :: [p.1 + 1] :: gaps ps

theorem flatten_gaps : ∀ ps : List Pt, (gaps ps).flatten = ps.map fun p => p.1 + 1
  | [] => rfl
  | p :: ps => by simp [gaps, flatten_gaps ps]

theorem length_gaps : ∀ ps : List Pt, (gaps ps).length = 2 * ps.length + 1
  | [] => rfl
  | p :: ps => by simp only [gaps, List.length_cons, length_gaps ps]; omega

/-- One leaf, and all leaves. -/
def leafP (n : ℕ) (w : Word) : Pre (Body 0) := (leafPre n w).val
def leavesP (n : ℕ) (ps : List Pt) : List (Pre (Body 0)) := (leaves n ps).val

theorem leafPre_spec (n : ℕ) {w : Word} (hw : w.length ≤ 1) :
    PreOK n (leafB 0) (BodyOK n 0) (leafP n w) ∧ leafB 0 (leafP n w).body = [w] := by
  have e : leafP n w = ⟨w, 1, (kerBuild w).val, (kerBuild (flip n w)).val, ⟨w, w, (kerBuild w).val, (kerBuild (flip n w)).val⟩⟩ := by
    simp only [leafP, leafPre, val_bind, val_pure, val_flipS, List.append_nil]
    rfl
  rw [e]
  exact ⟨⟨by simp [leafB], rfl, rfl, rfl, hw, rfl, rfl⟩, rfl⟩

theorem leaves_spec (n : ℕ) : ∀ ps : List Pt,
    (∀ b ∈ leavesP n ps, PreOK n (leafB 0) (BodyOK n 0) b) ∧ pw (leafB 0) (leavesP n ps) = gaps ps ∧ leavesP n ps ≠ []
  | [] => by
    have h := leafPre_spec n (w := []) (by simp)
    have e : leavesP n [] = [leafP n []] := rfl
    rw [e]
    refine ⟨fun b hb => ?_, ?_, List.cons_ne_nil _ _⟩
    · rw [List.mem_singleton.1 hb]; exact h.1
    · simp only [pw, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact h.2
  | p :: ps => by
    have h := leafPre_spec n (w := []) (by simp)
    have h' := leafPre_spec n (w := [p.1 + 1]) (by simp)
    obtain ⟨h1, h2, h3⟩ := leaves_spec n ps
    have e : leavesP n (p :: ps) = leafP n [] :: leafP n [p.1 + 1] :: leavesP n ps := by
      simp only [leavesP, leaves, val_bind, val_pure]
      rfl
    rw [e]
    refine ⟨fun b hb => ?_, ?_, List.cons_ne_nil _ _⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact h.1
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact h'.1
        · exact h1 b hb
    · rw [pw, List.flatMap_cons, List.flatMap_cons]
      exact congrArg₂ (· ++ ·) h.2 (congrArg₂ (· ++ ·) h'.2 h2)

theorem mkRoot_spec {n : ℕ} {ls : C → List Word} {ok : C → Prop} {b : Pre C} (h : PreOK n ls ok b) (hg : OnGrid n b.word) :
    Shell n ls (mkRoot n b).val [] [] ∧ ok (mkRoot n b).val.body ∧ ls (mkRoot n b).val.body = ls b.body := by
  have e : (mkRoot n b).val = ⟨b.cnt, 0, b.ker, b.kerR, (splitBuild b.word []).val, (splitBuild (flip n b.word) (flip n [])).val, b.body⟩ := by
    simp only [mkRoot, val_bind, val_pure, val_flipS, List.append_nil]
    rfl
  rw [e]
  exact ⟨h.shell (by simpa using hg) rfl rfl, h.body, rfl⟩

/-! ### The points of an array in key order -/

/-- The present points in key order. -/
def srt (a : Arr) : List Pt := keySort (pts a 0 (a.length - 1))

theorem cellList_all (a : Arr) : cellList a 0 a.length = pts a 0 (a.length - 1) := by
  rcases Nat.eq_zero_or_pos a.length with h | h
  · have : a = [] := List.eq_nil_of_length_eq_zero h
    subst this
    rfl
  · rw [cellList, pts, show a.length - 1 + 1 - 0 = a.length by omega]

theorem mem_srt {a : Arr} {p : Pt} : p ∈ srt a ↔ get a p.1 = some p.2 := by
  rw [srt, (show (keySort _).Perm _ from List.perm_insertionSort _ _).mem_iff, ← cellList_all, mem_cellList]
  refine ⟨fun h => h.2, fun h => ⟨⟨Nat.zero_le _, ?_⟩, h⟩⟩
  by_contra hn
  rw [get, List.getElem?_eq_none (by omega)] at h
  exact absurd h (by simp)

theorem wordOf_srt (a : Arr) : wordOf a = (srt a).map fun p => p.1 + 1 := rfl

theorem grid_wordOf (a : Arr) : OnGrid a.length (wordOf a) := ⟨nodup_wordOf a, fun _ h => mem_wordOf h⟩

/-- The keys in order. -/
def ks (a : Arr) : List Key := (srt a).map key

/-- They increase strictly. -/
theorem ks_lt (a : Arr) : (ks a).Pairwise (· < ·) := by
  have h1 : (ks a).Pairwise (· ≤ ·) := List.pairwise_map.2 (keySort_sorted _)
  have h2 : (srt a).Nodup := List.Nodup.of_map (fun p : Pt => p.1 + 1) (nodup_wordOf a)
  have h3 : (ks a).Nodup := h2.map fun _ _ h => key_inj h
  exact h1.sortedLE.sortedLT_of_nodup h3 |>.pairwise

theorem mem_ks {a : Arr} {k : Key} : k ∈ ks a ↔ ∃ p : Pt, get a p.1 = some p.2 ∧ key p = k := by
  simp only [ks, List.mem_map, mem_srt]

/-! ### Preprocessing -/

/-- **The snapshot.** -/
theorem buildK_spec {K : ℕ} (hK : 1 ≤ K) (a : Arr) :
    let S := (buildK K a).val
    S.n = a.length ∧ S.arr = a.toArray ∧ S.keys = (ks a).toArray ∧ Shell a.length (leafB (S.j + 1)) S.root [] [] ∧
      BodyOK a.length (S.j + 1) S.root.body ∧ leafB (S.j + 1) S.root.body = gaps (srt a) := by
  have hs : (msort keyLe (cellPts a.toArray 0 a.length).val.length (cellPts a.toArray 0 a.length).val).1 = srt a := by
    rw [SqrtAlg.msort_eq_keySort, cellPts_val, cellList_all]; rfl
  obtain ⟨L, hL⟩ : ∃ L, L = leavesP a.length (srt a) := ⟨_, rfl⟩
  obtain ⟨l1, l2, l3⟩ := leaves_spec a.length (srt a)
  rw [← hL] at l1 l2 l3
  have hw : L.flatMap Pre.word = wordOf a := by rw [← flatten_pw _ l1, l2, flatten_gaps, wordOf_srt]
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (cellPts a.toArray 0 a.length).val.length + 1 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = (heightS K m m).val := ⟨_, rfl⟩
  obtain ⟨k1, k2, k3⟩ := level_spec hK (n := a.length) l1 (by rw [hw]; exact grid_wordOf a) l3 j
  have k4 : (level a.length K j L).val.flatMap Pre.word = wordOf a := by rw [← flatten_pw _ k1, k2, flatten_pw _ l1, hw]
  obtain ⟨h1, h2⟩ := above_spec k1 k3 (by rw [k4]; exact grid_wordOf a)
  obtain ⟨r1, r2, r3⟩ := mkRoot_spec h1 (by rw [h1.word, h2, flatten_pw _ k1, k4]; exact grid_wordOf a)
  have e : (buildK K a).val =
      ⟨a.length, a.toArray, (ks a).toArray, j, (mkRoot a.length (above a.length j (level a.length K j L).val)).val⟩ := by
    subst hL hj hm
    rw [ks, ← hs]
    simp only [buildK, val_bind, val_pure, val_toArrayL, val_lenL, val_ofPair, val_mapL, List.size_toArray]
    rfl
  rw [e]
  exact ⟨rfl, rfl, rfl, r1, r2, r3.trans (h2.trans (k2.trans l2))⟩

end RangeLIS.Corridor.Alg.V7
