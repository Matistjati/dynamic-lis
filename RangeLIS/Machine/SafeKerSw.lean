import RangeLIS.Machine.SafeKerBuild

/-!
# Word-size conditions (3): switch trees and selectors

`splitBuild_safe`: the selector of two words with `m` letters together can be made if `2 m + 4` fits; nothing is asked of the heights. The numbers are candidate numbers
(at most `m + 1`), their sums in the middle of an interval (at most `2 m + 1`) and scores (sums of two answers of kernels, at most `2 m`). `SplitOK m S`: what a selector
must satisfy to be asked; `splitBuild_ok`: the selector of two words does. Nothing is asked of the switch trees: every lemma holds for all trees.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg

variable {σ : Setting} {m M : ℕ} {cs : Array ℕ} {A B : Ker}

theorem swArg_safe {t : SwTree} {a b i : ℕ} (hM : 2 * M + 2 ≤ 2 ^ (σ.L - 1)) (ha : a ≤ M + 1) (hb : b ≤ M) : swArg.Safe σ t a b i := by
  refine ⟨fun _ a b _ => a ≤ M + 1 ∧ b ≤ M, ⟨ha, hb⟩, fun _ a b _ ⟨ha, hb⟩ => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> first | exact Setting.nat (by omega) | exact ⟨by omega, by omega⟩

theorem swScore_safe (hA : KerOK m A) (hB : KerOK m B) (hm : 2 * m + 2 ≤ 2 ^ (σ.L - 1)) (i k j : ℕ) : swScore.Safe σ cs A B i k j := by
  refine ⟨kerAt_safe hA hm _ _, kerAt_safe hB hm _ _, ?_⟩
  rintro _ rfl _ rfl
  have h1 := kerAt_range hA (cs.getD i 0) (cs.getD k 0)
  have h2 := kerAt_range hB (cs.getD k 0) (cs.getD j 0)
  exact Setting.int (b := 2 * m) (abs_le.2 ⟨by push_cast; omega, by push_cast; omega⟩) (by omega)

theorem swBeats_safe (hA : KerOK m A) (hB : KerOK m B) (hm : 2 * m + 2 ≤ 2 ^ (σ.L - 1)) (hM : 2 * M + 2 ≤ 2 ^ (σ.L - 1)) {l r : SwTree} {a c b j i : ℕ}
    (ha : a ≤ M + 1) (hc : c ≤ M) (hb : b ≤ M) : swBeats.Safe σ cs A B l r a c b j i := by
  refine ⟨swArg_safe hM ha hc, Setting.nat (by omega), swArg_safe hM (by omega) hb, ?_, ?_⟩ <;> intros <;> exact swScore_safe hA hB hm _ _ _

theorem swLink_safe (hA : KerOK m A) (hB : KerOK m B) (hm : 2 * m + 2 ≤ 2 ^ (σ.L - 1)) (hM : 2 * M + 4 ≤ 2 ^ (σ.L - 1)) {l r : SwTree} {a b j : ℕ}
    (ha : a ≤ M + 1) (hb : b ≤ M) : swLink.Safe σ cs A B l r a b j :=
  ⟨Setting.nat (by omega), searchS_safe (by omega) fun _ _ _ => ⟨Setting.nat (by omega), swBeats_safe hA hB hm (by omega) ha (by omega) hb⟩⟩

theorem swBuild_safe (hA : KerOK m A) (hB : KerOK m B) (hm : 2 * m + 2 ≤ 2 ^ (σ.L - 1)) (hM : 2 * M + 4 ≤ 2 ^ (σ.L - 1)) {a b j : ℕ}
    (ha : a ≤ M + 1) (hb : b ≤ M) : swBuild.Safe σ cs A B j a b := by
  refine ⟨fun _ A B _ a b => KerOK m A ∧ KerOK m B ∧ a ≤ M + 1 ∧ b ≤ M, ⟨hA, hB, ha, hb⟩, fun _ A B _ a b ⟨hA, hB, ha, hb⟩ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro _; exact ⟨hA, hB, ha, by omega⟩
  · intro _; exact Setting.nat (by omega)
  · intro _; exact ⟨hA, hB, by omega, hb⟩
  · intro _; exact Setting.nat (by omega)
  · intro _; exact Setting.nat (by omega)
  · intros; exact swLink_safe hA hB hm hM ha hb

theorem swRise_safe (hB : KerOK m B) (hm : 2 * m + 2 ≤ 2 ^ (σ.L - 1)) {j k : ℕ} (hj : j + 1 ≤ 2 ^ (σ.L - 1)) : swRise.Safe σ cs B j k :=
  ⟨kerAt_safe hB hm _ _, Setting.nat hj, kerAt_safe hB hm _ _⟩

theorem swRepair_safe (hA : KerOK m A) (hB : KerOK m B) (hm : 2 * m + 2 ≤ 2 ^ (σ.L - 1)) (hM : 2 * M + 4 ≤ 2 ^ (σ.L - 1)) {t : SwTree} {a b j s e : ℕ}
    (ha : a ≤ M + 1) (hb : b ≤ M) : swRepair.Safe σ cs A B j s e t a b := by
  refine ⟨fun _ A B _ _ _ _ a b => KerOK m A ∧ KerOK m B ∧ a ≤ M + 1 ∧ b ≤ M, ⟨hA, hB, ha, hb⟩,
    fun _ A B _ _ _ _ a b ⟨hA, hB, ha, hb⟩ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> intros
  · exact ⟨hA, hB, ha, by omega⟩
  · exact Setting.nat (by omega)
  · exact ⟨hA, hB, by omega, hb⟩
  · exact Setting.nat (by omega)
  · exact Setting.nat (by omega)
  · exact swLink_safe hA hB hm hM ha hb

theorem swVersions_safe (hA : KerOK m A) (hB : KerOK m B) (hm : 2 * m + 2 ≤ 2 ^ (σ.L - 1)) (hM : 2 * M + 4 ≤ 2 ^ (σ.L - 1)) {cnt j : ℕ} {t : SwTree}
    (hj : j + cnt ≤ M) : swVersions.Safe σ cs A B M cnt j t := by
  refine ⟨fun _ A B M' cnt j _ => KerOK m A ∧ KerOK m B ∧ M' = M ∧ j + cnt ≤ M, ⟨hA, hB, rfl, hj⟩, fun _ A B M' cnt j _ h => ?_⟩
  obtain ⟨hA, hB, rfl, hj⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c rfl; exact Setting.nat (by omega)
  · rintro c rfl; exact searchS_safe (by omega) fun _ _ _ => swRise_safe hB hm (by omega)
  · rintro c rfl; exact Setting.nat (by omega)
  · rintro c rfl; exact Setting.nat (by omega)
  · rintro c rfl _ _; exact swRepair_safe hA hB hm hM (by omega) le_rfl
  · rintro c rfl _ _ _ _; exact ⟨hA, hB, rfl, by omega⟩
  · rintro c rfl; exact Setting.nat (by omega)

/-! ### Selectors -/

/-- What a selector must satisfy to be asked. `m`: a bound for the number of letters of its two words together. -/
def SplitOK (m : ℕ) (S : Split) : Prop := S.cs.size ≤ m + 1 ∧ KerOK m S.left ∧ KerOK m S.right

theorem SplitOK.mono {m m' : ℕ} {S : Split} (h : SplitOK m S) (hm : m ≤ m') : SplitOK m' S := ⟨h.1.trans (by omega), h.2.1.mono hm, h.2.2.mono hm⟩

theorem splitBuild_ok (u v : Word) : SplitOK (u.length + v.length) (splitBuild u v).val := by
  refine ⟨?_, (kerBuild_ok u).mono (by omega), (kerBuild_ok v).mono (by omega)⟩
  simp only [splitBuild, val_bind, val_pure, val_appendL, val_lenL, val_ofPair, val_toArrayL, List.size_toArray, List.length_cons]
  rw [(msort_perm _ _ _).length_eq, List.length_append]

/-- **The selector of two words can be made.** -/
theorem splitBuild_safe {u v : Word} (h : 2 * (u.length + v.length) + 4 ≤ 2 ^ (σ.L - 1)) : splitBuild.Safe σ u v := by
  have hA := (kerBuild_ok u).mono (Nat.le_add_right _ v.length)
  have hB := (kerBuild_ok v).mono (Nat.le_add_left _ u.length)
  have e : (u ++ v).length = u.length + v.length := List.length_append
  refine ⟨kerBuild_safe (by omega), kerBuild_safe (by omega), ?_, ?_, ?_⟩
  · rintro _ rfl; exact lenL_safe σ (by rw [val_appendL]; omega)
  · rintro _ rfl _ rfl _ rfl _ rfl _ _ _ _
    rw [val_lenL, val_appendL, e]
    exact swBuild_safe hA hB (by omega) (by omega) (Nat.zero_le _) le_rfl
  · rintro _ rfl _ rfl _ rfl _ rfl _ _ _ _ _ _
    rw [val_lenL, val_appendL, e]
    exact swVersions_safe hA hB (by omega) (by omega) (by omega)

end RangeLIS.Machine
