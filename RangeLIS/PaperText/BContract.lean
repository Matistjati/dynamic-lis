import RangeLIS.PaperText.BPhi

set_option linter.style.longLine false

/-!
# thm:contract (Section 15 of paper 1)

The procedures of the text are those of the library: Screen, Ends, Gains are `(ops n j).screen`, `.points`, `.profiles`, and Paths is
`paths` with the steps of the level (`pathsAt`). `Is n j b v` (library) says that the block `b` of level `j` stands for the node `v`: it
has the stored structures of the words of `v`, and its children stand for the children of `v`. That such blocks exist for every array with
every list of changes is `exists_block`.
-/

namespace RangeLIS.PaperText.B

open RangeLIS.Corridor RangeLIS.Corridor.Alg

/-- The three steps in which leaves and nodes differ (one round of Paths, a path in the snapshot, the certificates), for level `j`. -/
def lvlAt (n : ℕ) : (j : ℕ) → Lvl (Body j)
  | 0 => lvlLeaf n
  | j + 1 => lvlNode (ops n j) n
/-- Paths at a node of level `j`. -/
def pathsAt (n j : ℕ) : Blk j → Bool → List Ask → Steps (List Path) := paths (lvlAt n j)

/-- An ask with the request selector of its request (lem:reqsel), built from the selector stored at the node. -/
def withSel {C : Type} (b : Block C) (rev : Bool) (a : Req × ℕ) : Ask := ⟨(mkJob (b.selD rev) a.1).val, a.2⟩

theorem is_frame {n j : ℕ} {b : Blk j} {v : Alg.View} (h : Is n j b v) : Frame n b v := by cases j <;> exact h.1

theorem is_good {n j : ℕ} {b : Blk j} {v : Alg.View} (h : Is n j b v) (rev : Bool) : Good n v rev := good_of_frame (is_frame h) rev

/-- A node that a block stands for (`Is`) has the properties `NodeOK` of the text. So lem:order and lem:neighbour hold for the nodes of thm:contract, lem:step
and lem:back. -/
theorem nodeOK_of_is {n j : ℕ} {b : Blk (j + 1)} {v : Alg.View} (h : Is n (j + 1) b v) : NodeOK n v := by
  have hf := is_frame h
  obtain ⟨-, us, h1, h2, h3, -⟩ := h
  have key : ∀ us : List Alg.View, (∀ u ∈ us, ∃ c : Blk j, Is n j c u) → ∃ ds : List ℕ, ds.sum ≤ (us.map Alg.View.d).sum ∧
      List.Forall₂ (fun p e => Edits e p.1 p.2) (us.map fun u => (u.old, u.new)) ds := by
    intro us
    induction us with
    | nil => intro _; exact ⟨[], by simp, .nil⟩
    | cons u us ih =>
      intro hu
      obtain ⟨ds, d1, d2⟩ := ih fun w hw => hu w (List.mem_cons_of_mem _ hw)
      obtain ⟨c, hc⟩ := hu u (by simp)
      obtain ⟨-, -, -, -, -, -, -, e, he, E⟩ := factsStmt _ n _ u (is_frame hc) false
      exact ⟨e :: ds, by simp only [List.map_cons, List.sum_cons]; omega, .cons (by simpa [dirW] using E) d2⟩
  have hm : ∀ (cs : List (Blk j)) (us : List Alg.View), List.Forall₂ (Is n j) cs us → ∀ u ∈ us, ∃ c : Blk j, Is n j c u := by
    intro cs us h
    induction h with
    | nil => simp
    | cons h _ ih => intro u hu; rcases List.mem_cons.1 hu with rfl | hu; exacts [⟨_, h⟩, ih u hu]
  obtain ⟨ds, d1, d2⟩ := key us (hm _ us h1)
  exact ⟨hf.grid, hf.gridNew, hf.kids, ds, h3 ▸ d1, h2 ▸ d2⟩

theorem withSel_ok {C : Type} {n : ℕ} {b : Block C} {v : Alg.View} (h : Frame n b v) (rev : Bool) {a : Req × ℕ} (ha : AskIn n a) :
    AskOK n b rev (withSel b rev a) ∧ (withSel b rev a).job.toReq = a.1 := by
  obtain ⟨-, -, -, -, -, hn, -, -⟩ := factsStmt _ n b v h rev
  have e : (withSel b rev a).job.toReq = a.1 := by
    unfold withSel; rw [h.sel rev]; exact (jobStmt n _ _ a.1 hn.1 hn.2 ha.1).1
  refine ⟨⟨by rw [e]; exact ha.1, by rw [e]; exact ha.2.1, by rw [e]; exact ha.2.2, by rw [e]; rfl⟩, e⟩

/-- The canonical paths are right, at every level. -/
theorem pathsGood (n : ℕ) : ∀ j, ∀ b v, Is n j b v → ∀ rev (asks : List Ask), (∀ a ∈ asks, AskOK n b rev a) → asks.Pairwise Ask.Le →
    List.Forall₂ (IsNow n v rev) asks (pathsAt n j b rev asks).val
  | 0 => bisectStmt factsStmt _ n _ _ (leafStmt factsStmt runsAlgStmt jobStmt n).1
  | j + 1 =>
    have O := opsStmt n j
    have hs := sweepStmt factsStmt kidsStmt jobStmt _ n _ _ O
    bisectStmt factsStmt _ n _ _ ⟨fun _ _ h => h.1, hs.1, hs.2, nodeCertsStmt factsStmt kidsStmt _ n _ _ O.screen⟩

/-- For a given block there are bounds for the numbers of children and of edits of all its nodes. -/
theorem exists_isF (n : ℕ) : ∀ j b v, Is n j b v → ∃ K M, ∀ K' M', K ≤ K' → M ≤ M' → IsF n K' M' j b v
  | 0, b, v, h => ⟨1, v.d, fun _ _ _ hM => ⟨h, hM⟩⟩
  | j + 1, b, v, ⟨hf, us, h1, h2, h3, h4⟩ => by
    have h5 : ∃ K M, ∀ K' M', K ≤ K' → M ≤ M' → List.Forall₂ (IsF n K' M' j) b.body us := by
      clear h2 h3 h4
      generalize b.body = bs at h1 ⊢
      induction h1 with
      | nil => exact ⟨1, 0, fun _ _ _ _ => .nil⟩
      | cons h _ ih =>
        obtain ⟨K1, M1, k1⟩ := exists_isF n j _ _ h
        obtain ⟨K2, M2, k2⟩ := ih
        exact ⟨max K1 K2, max M1 M2, fun K' M' a b => .cons (k1 _ _ (by omega) (by omega)) (k2 _ _ (by omega) (by omega))⟩
    obtain ⟨K, M, h5⟩ := h5
    exact ⟨max K v.k, max M v.d, fun K' M' a b => ⟨⟨hf, us, h5 _ _ (by omega) (by omega), h2, h3, h4⟩, by omega, by omega⟩⟩

/-- For every array and every list of changes there is a block, the root of the tree, that stands for the node with the words of the array before
and after the changes. So the hypothesis `Is n j b v` can hold. -/
theorem exists_block (a : RangeLIS.Arr) (ch : List (ℕ × Option ℤ)) (h1 : (ch.map Prod.fst).Nodup) (h2 : ∀ c ∈ ch, c.1 < a.length) :
    ∃ (j : ℕ) (b : Blk (j + 1)) (v : Alg.View), Is a.length (j + 1) b v ∧ v.new = wordOf (opsApply a ch) ∧ v.d ≤ 2 * ch.length := by
  obtain ⟨v, h, -, -, h3, h4, -⟩ := editedStmt 2 a ch le_rfl h1 h2
  exact ⟨_, _, v, h, h3, h4⟩

end RangeLIS.PaperText.B

namespace RangeLIS.PaperText

open RangeLIS.Corridor RangeLIS.Corridor.Alg B

variable {n j : ℕ} {b : Blk j} {v : Alg.View}

/-- thm:contract (a). "Screen gets a list of boxes. For every box it returns either a number `c` such that `Δ = c` on the box, or the answer
*undecided*. At most `u_j d` boxes of the list are undecided." (`none` = undecided.) Difference: none. -/
theorem thm_contract_a (h : Is n j b v) (rev : Bool) (bs : List Box) (ho : OrderedBoxes bs) (hb : ∀ q ∈ bs, q.Good ∧ q.z1 ≤ n) :
    List.Forall₂ (fun q o => ∀ c, o = some c → Const (dl n v rev) q c) bs ((ops n j).screen b rev bs).val ∧
    ((ops n j).screen b rev bs).val.countP Option.isNone ≤ u j * v.d := by
  have hp := ho.pairwise fun q hq => (hb q hq).1
  refine ⟨(opsStmt n j).screen b v h rev bs hb hp, ?_⟩
  obtain ⟨K, M, hF⟩ := exists_isF n j b v h
  -- the count does not depend on the numbers of the running time, so they may be large
  set M' := max M 1
  set D := 12 + 6 * lg n + n + bs.length + 2 * (4 * aC j + 8) * M' with hD
  have big : ∀ m, m ≤ D - 2 → m ≤ 2 ^ (D - 2) := fun m hm => hm.trans (Nat.lt_two_pow_self).le
  have hp1 : ParOK n (max K 1) M' D := ⟨le_max_right _ _, by omega, by omega, big _ (by omega)⟩
  have hc := opsCostStmt n (max K 1) M' D hp1 j (big _ (by omega))
  rw [u_eq]
  exact (hc.screen b v (hF _ _ (le_max_left _ _) (le_max_left _ _)) rev bs ⟨hb, hp, big _ (by omega)⟩).2

/-- thm:contract (b). "Ends gets a list of requests, with one start `x ∈ X` for each. It returns `g(x)` and the least end `z` for which the
maximum in `g(x)` is attained." Difference: none. -/
theorem thm_contract_b (h : Is n j b v) (rev : Bool) (qs : List (Req × ℕ)) (ho : OrderedBoxes (qs.map fun a => a.1.box))
    (hq : ∀ a ∈ qs, AskIn n a) :
    List.Forall₂ (fun a r => r.1 = gP n v rev a.1 a.2 ∧
      LeastBest {z | (a.1.box.z0 ≤ z ∧ z ≤ a.1.box.z1) ∧ a.2 ≤ z} (fun z => v.C n rev a.2 z + wt (v.next n rev) a.1 z) r.2)
      qs ((ops n j).points b rev qs).val := by
  have hp := ho.pairwise fun q hq' => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq'; exact (hq a ha).1.1
  refine ((opsStmt n j).points b v h rev qs hq hp).imp fun a r hr => ⟨?_, ?_⟩
  · exact hr.2.trans hr.1.opt_eq.symm
  · have e : {z | (a.1.box.z0 ≤ z ∧ z ≤ a.1.box.z1) ∧ a.2 ≤ z} = Set.Icc (max a.2 a.1.box.z0) a.1.box.z1 := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff]; tauto
    rw [e]; exact leastBest_iff.2 hr.1

/-- thm:contract (c). "Gains gets a list of requests. For every request it returns the function `g-free` on `X`, as the list of its maximal runs."
The runs cover `X` without gaps (`Covers`), have the right values, and neighbours have different values. Difference: none. -/
theorem thm_contract_c (h : Is n j b v) (rev : Bool) (qs : List Req) (ho : OrderedBoxes (qs.map Req.box)) (hq : ∀ q ∈ qs, ReqOK n q) :
    List.Forall₂ (fun q rs => Covers rs q.box.x0 q.box.x1 ∧
      (∀ x, q.box.x0 ≤ x → x ≤ q.box.x1 → runAt rs x = gP n v rev q x - freeV n v rev q x) ∧ rs.IsChain fun r s => r.val ≠ s.val)
      qs ((ops n j).profiles b rev qs).val := by
  have hp := ho.pairwise fun q hq' => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq'; exact (hq a ha).1
  exact ((opsStmt n j).profiles b v h rev qs hq hp).imp fun q rs hr => ⟨hr.1.1, hr.1.2, hr.2⟩

/-- What `PathsGood` of the library says in the words of the text. -/
theorem paths_contract {C : Type} {S : Block C → Alg.View → Prop} {V : Lvl C} (hP : PathsGood n S V) {b : Block C} {v : Alg.View} (hf : Frame n b v)
    (h : S b v) (rev : Bool) (as : List (Req × ℕ)) (ho : OrderedAsks as) (ha : ∀ a ∈ as, AskIn n a) :
    List.Forall₂ (fun a p => (p.bd.length = v.k + 1 ∧ CanP n v rev a (bdF p.bd)) ∧ p.score = gP n v rev a.1 a.2)
      as (paths V b rev (as.map (withSel b rev))).val := by
  have hw := fun a ha' => withSel_ok hf rev (ha a ha')
  have h1 := hP b v h rev (as.map (withSel b rev))
    (fun a ha' => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha'; exact (hw c hc).1) ?_
  · rw [List.forall₂_map_left_iff] at h1
    refine (List.forall₂_iff_get.2 ⟨h1.length_eq, fun i h2 h3 => ?_⟩)
    have h4 := (List.forall₂_iff_get.1 h1).2 i h2 h3
    have e := (hw _ (List.get_mem as ⟨i, h2⟩)).2
    unfold IsNow at h4
    rw [e] at h4
    exact ⟨⟨h4.1, h4.2.1⟩, h4.2.2⟩
  · rw [List.pairwise_map]
    refine (List.Pairwise.and_mem.1 (ho.pairwise ha)).imp ?_
    rintro a a' ⟨m, m', h2, h3⟩
    unfold Ask.Le
    rw [(hw a m).2, (hw a' m').2]
    exact h3.imp (fun e => ⟨e, h2⟩) id

/-- thm:contract (d). "Paths gets a list of asks, each with the request selector of its request (lem:reqsel). For every ask it returns its canonical
path in the present and the value `g(x)`." (`bdF p.bd t` is the height at cut `t`; the list has `k+1` heights.) Difference: none. -/
theorem thm_contract_d (h : Is n j b v) (rev : Bool) (as : List (Req × ℕ)) (ho : OrderedAsks as) (ha : ∀ a ∈ as, AskIn n a) :
    List.Forall₂ (fun a p => (p.bd.length = v.k + 1 ∧ CanP n v rev a (bdF p.bd)) ∧ p.score = gP n v rev a.1 a.2)
      as (pathsAt n j b rev (as.map (withSel b rev))).val :=
  paths_contract (pathsGood n j) (is_frame h) h rev as ho ha

/-- "If `d = 0`, then `C = C⁰`, Screen returns `0` for every box". -/
theorem contract_no_edits (h : Is n j b v) (h0 : v.d = 0) (rev : Bool) : v.C n rev = v.C₀ n rev ∧
    ∀ bs, OrderedBoxes bs → (∀ q ∈ bs, q.Good ∧ q.z1 ≤ n) → ((ops n j).screen b rev bs).val = bs.map fun _ => some 0 := by
  obtain ⟨-, -, -, -, -, -, h2, -⟩ := factsStmt _ n b v (is_frame h) rev
  refine ⟨h2 h0, fun bs ho hb => ?_⟩
  obtain ⟨h3, h4⟩ := thm_contract_a h rev bs ho hb
  rw [h0, Nat.mul_zero, Nat.le_zero, List.countP_eq_zero] at h4
  refine List.ext_getElem (by simp [h3.length_eq]) fun i i1 i2 => ?_
  have hi : i < bs.length := by simpa using i2
  have h5 := (List.forall₂_iff_get.1 h3).2 i hi i1
  rw [List.getElem_map]
  cases hc : ((ops n j).screen b rev bs).val[i] with
  | none => exact absurd (by rw [hc]; rfl) (h4 _ (List.getElem_mem i1))
  | some c =>
    have hg := (hb _ (List.getElem_mem hi)).1
    have h6 := h5 c hc _ _ le_rfl hg.1 le_rfl hg.2.1 hg.2.2.1
    rw [← h6]
    simp only [dl, h2 h0, sub_self]

end RangeLIS.PaperText
