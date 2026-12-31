module

public import RangeLIS.Corridor.SizeKer
public import RangeLIS.Corridor.CostBuild
public import RangeLIS.Corridor.ValTreeAsk

/-!
# The size of the numbers in a snapshot, and in every structure that is made on the way

`build_small`: a snapshot of `n` cells has only numbers at most `2 n + 2` (values of the array excepted, see `SizeWords.lean`). Every procedure of `AlgDefsBuild.lean` has its own lemma: `leafPre_small`,
`leaves_small`, `sealKids_small`, `nodePre_small`, `level_small` (all blocks of every height), `mkRoot_small`, `buildK_small`. They need only that the words together have at most `B − 1` heights, all at most
`B`, and that there are at most `B` leaves; not that the blocks are right.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Corridor.Alg

open Steps W8

variable {B n : ℕ} {C : Type} {f : C → Prop}

/-! ### Small steps -/

theorem flipS_small (hn : n + 1 ≤ B) {w acc : Word} (ha : Words.word B acc) : Words.word B (flipS n w acc).val := by
  rw [V7.val_flipS]
  intro h hh
  rcases List.mem_append.1 hh with hh | hh
  · rw [flip, List.mem_reverse] at hh
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hh; omega
  · exact ha h hh

theorem nil_small : Words.word B [] := fun _ h => absurd h List.not_mem_nil

theorem append_small {u v : Word} (hu : Words.word B u) (hv : Words.word B v) : Words.word B (u ++ v) := fun h hh => (List.mem_append.1 hh).elim (hu h) (hv h)

theorem leafPre_small (hn : n + 1 ≤ B) {w : Word} (hw : Words.word B w) (hl : w.length + 1 ≤ B) : Words.pre B (Words.leafBody B) (leafPre n w).val := by
  have h1 := kerBuild_small hw hl
  have h2 := kerBuild_small (B := B) (flipS_small hn (w := w) nil_small) (by rw [length_flipS]; exact hl)
  simp only [leafPre, val_bind, val_pure]
  exact ⟨hw, by omega, h1, h2, hw, hw, h1, h2⟩

theorem leaves_small (hn : n + 1 ≤ B) (h2 : 2 ≤ B) : ∀ ps : List Pt, (∀ p ∈ ps, p.1 + 1 ≤ B) → ∀ b ∈ (leaves n ps).val, Words.pre B (Words.leafBody B) b
  | [], _, b, hb => by
    rw [List.mem_singleton.1 hb]; exact leafPre_small hn nil_small (by simp; omega)
  | p :: ps, h, b, hb => by
    simp only [leaves, val_bind, val_pure, List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · exact leafPre_small hn nil_small (by simp; omega)
    · exact leafPre_small hn (fun x hx => by rw [List.mem_singleton.1 hx]; exact h p List.mem_cons_self) (by simpa using h2)
    · exact leaves_small hn h2 ps (fun p hp => h p (List.mem_cons_of_mem _ hp)) b hb

/-! ### One height up -/

/-- The number of leaves below some blocks. -/
def leavesOf (bs : List (Pre C)) : ℕ := (bs.map Pre.cnt).sum

theorem cnt_sealKids (n : ℕ) : ∀ (bs : List (Pre C)) (p : Word), (sealKids n bs p).val.cnt = leavesOf bs
  | [], _ => rfl
  | b :: bs, p => by
    simp only [sealKids, val_bind, val_pure, cnt_sealKids n bs, leavesOf, List.map_cons, List.sum_cons]

theorem sealKids_small (hn : n + 1 ≤ B) : ∀ (bs : List (Pre C)) (p : Word), (∀ b ∈ bs, Words.pre B f b) → Words.word B p → p.length + keysOf bs + 1 ≤ B → leavesOf bs ≤ B →
    Words.kids B f (sealKids n bs p).val
  | [], _, _, _, _, _ => ⟨fun _ h => absurd h List.not_mem_nil, nil_small, Nat.zero_le _⟩
  | b :: bs, p, h, hp, hl, hc => by
    obtain ⟨b1, b2, b3, b4, b5⟩ := h b List.mem_cons_self
    rw [keysOf_cons] at hl
    have hc' : b.cnt + leavesOf bs ≤ B := by simpa [leavesOf] using hc
    have hw := word_sealKids n bs (p ++ b.word)
    have hk := cnt_sealKids n bs (p ++ b.word)
    obtain ⟨k1, k2, -⟩ := sealKids_small hn bs (p ++ b.word) (fun b hb => h b (List.mem_cons_of_mem _ hb)) (append_small hp b1) (by rw [List.length_append]; omega) (by omega)
    have hlen : (sealKids n bs (p ++ b.word)).val.word.length = keysOf bs := by rw [hw]; rfl
    simp only [sealKids, val_bind, val_pure, val_appendL]
    refine ⟨fun x hx => ?_, append_small b1 k2, by change b.cnt + _ ≤ B; rw [hk]; exact hc'⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b2, Nat.zero_le _, b3, b4, splitBuild_small b1 k2 (by rw [hlen]; omega),
        splitBuild_small (flipS_small hn nil_small) (flipS_small hn nil_small) (by rw [length_flipS, length_flipS]; omega), b5⟩
    · exact k1 x hx

theorem nodePre_small (hn : n + 1 ≤ B) (bs : List (Pre C)) (h : ∀ b ∈ bs, Words.pre B f b) (hl : keysOf bs + 1 ≤ B) (hc : leavesOf bs ≤ B) :
    Words.pre B (fun l : List (Block C) => ∀ b ∈ l, Words.block B f b) (nodePre n bs).val := by
  obtain ⟨k1, k2, k3⟩ := sealKids_small hn bs [] h nil_small (by simpa using hl) hc
  have hlen : (sealKids n bs []).val.word.length = keysOf bs := by rw [word_sealKids]; rfl
  simp only [nodePre, val_bind, val_pure]
  exact ⟨k2, k3, kerBuild_small k2 (by omega), kerBuild_small (flipS_small hn nil_small) (by rw [length_flipS]; omega), k1⟩

theorem cnt_nodePre (bs : List (Pre C)) : (nodePre n bs).val.cnt = leavesOf bs := cnt_sealKids n bs []

theorem keysOf_append (l l' : List (Pre C)) : keysOf (l ++ l') = keysOf l + keysOf l' := by simp [keysOf]

theorem leavesOf_append (l l' : List (Pre C)) : leavesOf (l ++ l') = leavesOf l + leavesOf l' := by simp [leavesOf]

theorem piece_le {cs : List (List (Pre C))} {c : List (Pre C)} (hc : c ∈ cs) : keysOf c ≤ keysOf cs.flatten ∧ leavesOf c ≤ leavesOf cs.flatten := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hc
  rw [List.flatten_append, List.flatten_cons, keysOf_append, keysOf_append, leavesOf_append, leavesOf_append]
  exact ⟨by omega, by omega⟩

theorem leavesOf_parents (cs : List (List (Pre C))) : leavesOf (cs.map fun c => (nodePre n c).val) = leavesOf cs.flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatten_cons, leavesOf_append, ← ih, ← cnt_nodePre (n := n) c]; simp [leavesOf]

theorem leavesOf_level {K : ℕ} (hK : 1 ≤ K) (l : List (Pre LeafBody)) : ∀ j, leavesOf (level n K j l).val = leavesOf l
  | 0 => rfl
  | j + 1 => by
    refine (congrArg leavesOf (W8.val_level_succ n K j l)).trans ((leavesOf_parents _).trans ?_)
    rw [flatten_cutL hK]; exact leavesOf_level hK l j

/-- **All blocks of every height.** `l`: the leaves. -/
theorem level_small {K : ℕ} (hK : 1 ≤ K) (hn : n + 1 ≤ B) {l : List (Pre LeafBody)} (h : ∀ b ∈ l, Words.pre B (Words.leafBody B) b) (hl : keysOf l + 1 ≤ B) (hc : leavesOf l ≤ B) :
    ∀ j, ∀ b ∈ (level n K j l).val, Words.pre B (Words.body B j) b
  | 0 => h
  | j + 1 => fun b hb => by
    have ih := level_small hK hn h hl hc j
    have e : b ∈ (W8.cutL n K j l).map fun c => (nodePre n c).val := by rw [← W8.val_level_succ]; exact hb
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 e
    obtain ⟨p1, p2⟩ := piece_le hcm
    have ef := flatten_cutL hK n j l
    have ew : keysOf (level n K j l).val = keysOf l := congrArg List.length (words_level hK n l j)
    rw [ef] at p1 p2
    rw [ew] at p1
    rw [leavesOf_level hK] at p2
    exact nodePre_small hn c (fun b hb => ih b (by rw [← ef]; exact List.mem_flatten.2 ⟨c, hcm, hb⟩)) (by omega) (by omega)

/-! ### The snapshot -/

theorem mkRoot_small (hn : n + 1 ≤ B) {b : Pre C} (h : Words.pre B f b) (hl : b.word.length + 1 ≤ B) : Words.block B f (mkRoot n b).val := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := h
  simp only [mkRoot, val_bind, val_pure]
  exact ⟨b2, Nat.zero_le _, b3, b4, splitBuild_small b1 nil_small (by simpa using hl), splitBuild_small (flipS_small hn nil_small) nil_small (by rw [length_flipS]; simpa using hl), b5⟩

theorem heightS_le (K : ℕ) : ∀ fuel m : ℕ, (heightS K fuel m).val ≤ fuel
  | 0, _ => le_rfl
  | fuel + 1, m => by
    simp only [heightS, val_bind, val_ite, val_pure]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (heightS_le K fuel _)

theorem leavesOf_leaves (n : ℕ) : ∀ ps : List Pt, leavesOf (leaves n ps).val = 2 * ps.length + 1
  | [] => rfl
  | p :: ps => by
    have : leavesOf (leaves n (p :: ps)).val = 1 + (1 + leavesOf (leaves n ps).val) := by simp [leaves, leavesOf, leafPre]
    rw [this, leavesOf_leaves n ps, List.length_cons]; omega

/-- **A snapshot with the fan-out `K`.** -/
theorem buildK_small {K : ℕ} (hK : 1 ≤ K) (a : Arr) (hB : 2 * a.length + 2 ≤ B) : Words.snap B (buildK K a).val := by
  have hp := msort_perm keyLe (cellPts a.toArray 0 a.length).val.length (cellPts a.toArray 0 a.length).val
  simp only [buildK, val_bind, val_pure, val_toArrayL, val_lenL, val_ofPair, val_mapL, List.size_toArray]
  rw [cellPts_val] at hp ⊢
  have hlen : (cellList a 0 a.length).length ≤ a.length := (List.length_filterMap_le _ _).trans (by rw [List.length_range'])
  generalize (msort keyLe (cellList a 0 a.length).length (cellList a 0 a.length)).1 = S at hp ⊢
  generalize (cellList a 0 a.length).length = m at hlen ⊢
  have hS : S.length ≤ a.length := by rw [hp.length_eq]; exact (List.length_filterMap_le _ _).trans (by rw [List.length_range'])
  have hpos : ∀ p ∈ S, p.1 < a.length := fun p h => by have := (mem_cellList.1 (hp.mem_iff.1 h)).1; omega
  have hn : a.length + 1 ≤ B := by omega
  have hl : keysOf (leaves a.length S).val = S.length := keysOf_leaves _ _
  have hc := leavesOf_leaves a.length S
  have hj := heightS_le K (2 * m + 1) (2 * m + 1)
  generalize (heightS K (2 * m + 1) (2 * m + 1)).val = j at hj ⊢
  have L := level_small hK hn (leaves_small hn (by omega) S fun p h => by have := hpos p h; omega) (by omega) (by omega) j
  have w := words_level hK a.length (leaves a.length S).val j
  have ew : keysOf (level a.length K j (leaves a.length S).val).val = S.length := (congrArg List.length w).trans hl
  have N := nodePre_small hn _ L (by omega) (by rw [leavesOf_level hK]; omega)
  refine ⟨by omega, fun k hk => ?_, by omega, mkRoot_small hn N ?_⟩
  · obtain ⟨p, h, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hk)
    change |-(p.1 : ℤ)| ≤ B
    rw [abs_neg, Nat.abs_cast]
    exact_mod_cast (by have := hpos p h; omega : p.1 ≤ B)
  · rw [word_nodePre]
    change keysOf _ + 1 ≤ B
    omega

/-- **A snapshot.** -/
theorem build_small (a : Arr) (hB : 2 * a.length + 2 ≤ B) : Words.snap B (build a).val := by
  have e : (build a).val = (buildK (fanout a.length).val a).val := rfl
  rw [e]
  exact buildK_small (by have := V7.two_le_fanout a.length; omega) a hB

end RangeLIS.Corridor.Alg
