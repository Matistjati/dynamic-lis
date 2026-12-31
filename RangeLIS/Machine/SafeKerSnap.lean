import RangeLIS.Machine.SafeKerSw

/-!
# Word-size conditions (5): every kernel and every selector in a snapshot can be asked

`BlkOK m j b`: every kernel in the block `b` of height `j`, and in everything below it, satisfies `KerOK m`, and every selector `SplitOK m` (`SafeKer.lean`,
`SafeKerSw.lean`). Then every question that a query asks them is safe if `2 m + 4` fits. `build_ok`: the snapshot of an array of `n` cells has it with
`m = n`. Together with `build_small` (`Corridor/SizeBuild.lean`, all stored numbers) this is what the conditions of a query need of a snapshot.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg RangeLIS.Corridor.Alg.W8

variable {n m : ℕ} {C : Type} {f : C → Prop}

/-- What is stored for a leaf. -/
def LeafOK (m : ℕ) (b : LeafBody) : Prop := KerOK m b.live ∧ KerOK m b.liveR

/-- A block, with the condition `f` for what is below it. -/
def BlockOK (m : ℕ) (f : C → Prop) (b : Block C) : Prop := KerOK m b.ker ∧ KerOK m b.kerR ∧ SplitOK m b.sel ∧ SplitOK m b.selR ∧ f b.body

/-- What is below a block of height `j`. -/
def BodyOK (m : ℕ) : (j : ℕ) → Body j → Prop
  | 0, b => LeafOK m b
  | j + 1, l => ∀ b ∈ (show List (Blk j) from l), BlockOK m (BodyOK m j) b

/-- A block of height `j`, with everything below it. -/
def BlkOK (m j : ℕ) (b : Blk j) : Prop := BlockOK m (BodyOK m j) b

/-- A block before its selectors are made. -/
def PreOK (m : ℕ) (f : C → Prop) (b : Alg.Pre C) : Prop := KerOK m b.ker ∧ KerOK m b.kerR ∧ f b.body

theorem flipS_length (n : ℕ) (w : Word) : (flipS n w []).val.length = w.length := length_flipS n w

/-! ### What is made on the way -/

attribute [local irreducible] splitBuild kerBuild flipS

theorem leafPre_ok (w : Word) (h : w.length ≤ m) : PreOK m (LeafOK m) (leafPre n w).val := by
  have h1 := (kerBuild_ok w).mono h
  have h2 := (kerBuild_ok (flipS n w []).val).mono ((flipS_length n w).trans_le h)
  exact ⟨h1, h2, h1, h2⟩

theorem leaves_ok : ∀ ps : List Pt, ps.length ≤ m → ∀ b ∈ (leaves n ps).val, PreOK m (LeafOK m) b
  | [], _, b, hb => by
    rw [List.mem_singleton.1 hb]; exact leafPre_ok _ (Nat.zero_le _)
  | p :: ps, hm, b, hb => by
    rw [List.length_cons] at hm
    simp only [leaves, val_bind, val_pure, List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · exact leafPre_ok _ (Nat.zero_le _)
    · exact leafPre_ok _ (by rw [List.length_singleton]; omega)
    · exact leaves_ok ps (by omega) b hb

theorem sealKids_length (bs : List (Alg.Pre C)) (p : Word) : (sealKids n bs p).val.word.length = keysOf bs := congrArg List.length (word_sealKids n bs p)

theorem sealKids_ok : ∀ (bs : List (Alg.Pre C)) (p : Word), (∀ b ∈ bs, PreOK m f b) → p.length + keysOf bs ≤ m → ∀ b ∈ (sealKids n bs p).val.list, BlockOK m f b
  | [], _, _, _ => fun _ h => absurd h List.not_mem_nil
  | b :: bs, p, h, hl => fun x hx => by
    rw [keysOf_cons] at hl
    have hs := sealKids_length (n := n) bs (p ++ b.word)
    simp only [sealKids, val_bind, val_pure, val_appendL, List.mem_cons] at hx
    rcases hx with rfl | hx
    · obtain ⟨h1, h2, h3⟩ := h b List.mem_cons_self
      have s1 := (splitBuild_ok b.word (sealKids n bs (p ++ b.word)).val.word).mono (m' := m) (by omega)
      have s2 := (splitBuild_ok (flipS n b.word []).val (flipS n p []).val).mono (m' := m) (by rw [flipS_length, flipS_length]; omega)
      exact ⟨h1, h2, s1, s2, h3⟩
    · exact sealKids_ok bs (p ++ b.word) (fun b hb => h b (List.mem_cons_of_mem _ hb)) (by rw [List.length_append]; omega) x hx

theorem nodePre_ok (bs : List (Alg.Pre C)) (h : ∀ b ∈ bs, PreOK m f b) (hl : keysOf bs ≤ m) :
    PreOK m (fun l : List (Block C) => ∀ b ∈ l, BlockOK m f b) (nodePre n bs).val := by
  have hs := sealKids_length (n := n) bs []
  have h1 := (kerBuild_ok (sealKids n bs []).val.word).mono (m' := m) (by omega)
  have h2 := (kerBuild_ok (flipS n (sealKids n bs []).val.word []).val).mono (m' := m) (by rw [flipS_length]; omega)
  have h3 := sealKids_ok (n := n) (m := m) bs [] h (by simpa using hl)
  simp only [nodePre, val_bind, val_pure]
  exact ⟨h1, h2, h3⟩

theorem levels_ok {K : ℕ} (hK : 1 ≤ K) {l : List (Alg.Pre LeafBody)} (h : ∀ b ∈ l, PreOK m (LeafOK m) b) (hl : keysOf l ≤ m) :
    ∀ j, ∀ b ∈ (level n K j l).val, PreOK m (BodyOK m j) b
  | 0 => h
  | j + 1 => fun b hb => by
    have ih := levels_ok hK h hl j
    have e : b ∈ (cutL n K j l).map fun c => (nodePre n c).val := by rw [← val_level_succ]; exact hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 e
    have p := (piece_le hc).1
    rw [flatten_cutL hK, show keysOf (level n K j l).val = keysOf l from congrArg List.length (words_level hK n l j)] at p
    exact nodePre_ok c (fun b hb => ih b (by rw [← flatten_cutL hK]; exact List.mem_flatten.2 ⟨c, hc, hb⟩)) (p.trans hl)

theorem mkRoot_ok {b : Alg.Pre C} (h : PreOK m f b) (hl : b.word.length ≤ m) : BlockOK m f (mkRoot n b).val := by
  have s1 := (splitBuild_ok b.word []).mono (m' := m) (by simpa using hl)
  have s2 := (splitBuild_ok (flipS n b.word []).val []).mono (m' := m) (by rw [flipS_length]; simpa using hl)
  simp only [mkRoot, val_bind, val_pure]
  exact ⟨h.1, h.2.1, s1, s2, h.2.2⟩

/-! ### The snapshot -/

/-- The points of an array are at most as many as its cells. -/
theorem points_length (a : _root_.RangeLIS.Arr) : (cellPts (toArrayL a).val 0 (toArrayL a).val.size).val.length ≤ a.length :=
  (cellPts_length _ _ _).trans (size_toArrayL a).le

/-- All kernels and selectors in a snapshot. -/
def SnapOK (m : ℕ) (S : Snap) : Prop := BlkOK m (S.j + 1) S.root

theorem buildK_ok {K : ℕ} (hK : 1 ≤ K) (a : _root_.RangeLIS.Arr) : SnapOK a.length (buildK K a).val := by
  have hp := msort_perm keyLe (cellPts (toArrayL a).val 0 (toArrayL a).val.size).val.length (cellPts (toArrayL a).val 0 (toArrayL a).val.size).val
  have hs := hp.length_eq.trans_le (points_length a)
  simp only [buildK, val_bind, val_pure, val_lenL, val_ofPair]
  generalize (msort keyLe _ _).1 = S at hs ⊢
  generalize (cellPts (toArrayL a).val 0 (toArrayL a).val.size).val.length = k
  generalize (heightS K (2 * k + 1) (2 * k + 1)).val = j
  generalize (toArrayL a).val.size = n
  have hl : keysOf (leaves n S).val ≤ a.length := (keysOf_leaves _ _).trans_le hs
  have hw : keysOf (level n K j (leaves n S).val).val ≤ a.length := (congrArg List.length (words_level hK n _ j)).trans_le hl
  have h := nodePre_ok (n := n) _ (levels_ok (n := n) hK (leaves_ok S hs) hl j) hw
  exact mkRoot_ok (n := n) h (by rw [word_nodePre]; exact hw)

/-- **The snapshot of an array of `n` cells**: all its kernels and selectors can be asked. -/
theorem build_ok (a : _root_.RangeLIS.Arr) : SnapOK a.length (build a).val := by
  have e : (build a).val = (buildK (fanout a.length).val a).val := rfl
  rw [e]
  exact buildK_ok (by have := V7.two_le_fanout a.length; omega) a

end RangeLIS.Machine
