module

public import RangeLIS.Corridor.ValTreeWord

/-!
# A snapshot block with edits

`Shell` and `BodyOK` describe a block of the snapshot tree (no edits): its structures are those of its word, and the snapshot words before and
behind it under its parent are `pre` and `post`. `put_is`: with the edits `cs` it stands for the view with the present word `newW`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V7

open Steps

variable {C B : Type}

/-- The snapshot words of the leaves. -/
def leafB : (j : ℕ) → Body j → List Word
  | 0, b => [LeafBody.old b]
  | j + 1, l => (show List (Blk j) from l).flatMap fun b => leafB j b.body

/-- A block of the snapshot whose leaves have the words `ls b.body`, between the words `pre` and `post`. -/
structure Shell (n : ℕ) (ls : C → List Word) (b : Block C) (pre post : Word) : Prop where
  cnt : b.cnt = (ls b.body).length
  d : b.d = 0
  ker : ∀ rev, b.kerD rev = (kerBuild (dirW n rev (ls b.body).flatten)).val
  sel : ∀ rev, b.selD rev = (splitBuild (dirW n rev (ls b.body).flatten) (if rev then flip n pre else post)).val
  grid : OnGrid n (pre ++ (ls b.body).flatten ++ post)

/-- The word of a block. -/
abbrev wd (ls : C → List Word) (b : Block C) : Word := (ls b.body).flatten

/-- Blocks under one parent; `p`: the word before them. -/
def Sib (n : ℕ) (ls : C → List Word) (ok : C → Prop) : List (Block C) → Word → Prop
  | [], _ => True
  | b :: bs, p => (Shell n ls b p (bs.flatMap (wd ls)) ∧ ok b.body) ∧ Sib n ls ok bs (p ++ wd ls b)

/-- What is below a block of the snapshot. -/
def BodyOK (n : ℕ) : (j : ℕ) → Body j → Prop
  | 0, b => (LeafBody.old b).length ≤ 1 ∧ LeafBody.live b = (kerBuild (LeafBody.old b)).val ∧
      LeafBody.liveR b = (kerBuild (flip n (LeafBody.old b))).val
  | j + 1, l => (show List (Blk j) from l) ≠ [] ∧ Sib n (leafB j) (BodyOK n j) (show List (Blk j) from l) []

/-- The views of blocks under one parent see each other. -/
def Row : List View → Word → Prop
  | [], _ => True
  | u :: us, p => (u.pre = p ∧ u.post = us.flatMap View.old) ∧ Row us (p ++ u.old)

theorem Row.get : ∀ {us : List View} {p : Word}, Row us p → ∀ i (h : i < us.length),
    us[i].pre = p ++ (us.take i).flatMap View.old ∧ us[i].post = (us.drop (i + 1)).flatMap View.old
  | u :: us, p, h, 0, _ => by simpa using h.1
  | u :: us, p, h, i + 1, hi => by
    have := h.2.get i (by simpa using hi)
    simpa [List.append_assoc] using this

/-- `b` stands for the leaves `ls` with the edits `cs`. -/
def Stands (S : B → View → Prop) (b : B) (v : View) (ls : List Word) (pre post : Word) (o : ℕ) (cs : List Chg) : Prop :=
  S b v ∧ (v.pre = pre ∧ v.post = post) ∧ v.old = ls.flatten ∧ v.new = newW o ls cs ∧ v.d = cs.length

/-- The same structures, other contents. -/
theorem Shell.frame {n : ℕ} {ls : C → List Word} {b b' : Block C} {v : View} (h : Shell n ls b v.pre v.post)
    (e : ∀ rev, b'.kerD rev = b.kerD rev ∧ b'.selD rev = b.selD rev) (ho : v.old = wd ls b) (hd : b'.d = v.d)
    (hg : OnGrid n v.new) (hD : Diff v.d v.old v.new) (hk : v.kids ≠ []) : Frame n b' v where
  ker rev := by rw [(e rev).1, h.ker, ho]
  sel rev := by rw [(e rev).2, h.sel, ho]; rfl
  d := hd
  grid := by rw [ho]; exact h.grid
  gridNew := hg
  diff := hD
  kids := hk

/-! ### Leaves -/

theorem leaf_static {n : ℕ} {b : Leaf} {pre post : Word} (h : Shell n (leafB 0) b pre post) (hb : BodyOK n 0 b.body) (o : ℕ) :
    ∃ v, Stands (LeafIs n) b v (leafB 0 b.body) pre post o [] := by
  obtain ⟨-, h2, h3⟩ := hb
  refine ⟨⟨[(b.body.old, b.body.old)], pre, post, 0⟩, ⟨?_, ⟨b.body.old, b.body.old, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, ?_⟩,
    ⟨rfl, rfl⟩, ?_, ?_, rfl⟩
  · refine Shell.frame (b := b) (ls := leafB 0) h (fun _ => ⟨rfl, rfl⟩) ?_ h.d ?_ (diff_refl _) (List.cons_ne_nil _ _)
    · simp [View.old, wd, leafB]
    · have := grid_sublist h.grid ((List.sublist_append_right pre _).trans (List.sublist_append_left _ post))
      simpa [View.new, leafB] using this
  · intro rev
    cases rev
    · simpa [liveD, View.new, dirW] using h2
    · simpa [liveD, View.new, dirW] using h3
  · simp [View.old, leafB]
  · rw [newW_nil]; simp [View.new, leafB]

theorem leaf_put {n : ℕ} {b : Leaf} {pre post : Word} (h : Shell n (leafB 0) b pre post) (hb : BodyOK n 0 b.body) {o : ℕ} {cs : List Chg}
    (hr : ∀ c ∈ cs, o ≤ c.leaf ∧ c.leaf < o + b.cnt) (hf : Fit o (leafB 0 b.body) cs) (hg : OnGrid n (newW o (leafB 0 b.body) cs))
    (hc : cs ≠ []) : ∃ v, Stands (LeafIs n) (putLeaf n b cs).val v (leafB 0 b.body) pre post o cs := by
  have h1 : b.cnt = 1 := h.cnt
  have h2 : ∀ c ∈ cs, c.leaf = o := fun c hc => by have := hr c hc; omega
  have h3 : atLeaf cs o = cs := List.filter_eq_self.2 fun c hc => by simpa using h2 c hc
  have h4 : newW o (leafB 0 b.body) cs = come cs := by
    change leafNow _ (atLeaf cs o) ++ [] = _
    rw [h3, leafNow, List.append_nil]
    simp [hc]
  rw [h4] at hg
  have h5 : b.body.old = [] ∨ come cs = [] := hf.1.imp id fun h => come_eq_nil fun c hc => h c hc (h2 c hc)
  refine ⟨⟨[(b.body.old, come cs)], pre, post, cs.length⟩, ⟨?_, ⟨b.body.old, come cs, rfl, ?_⟩, ?_⟩, ⟨rfl, rfl⟩, ?_, ?_, rfl⟩
  · refine Shell.frame (b := b) (ls := leafB 0) h (fun _ => ⟨rfl, rfl⟩) ?_ ?_ ?_ ?_ (List.cons_ne_nil _ _)
    · simp [View.old, wd, leafB]
    · rfl
    · simpa [View.new] using hg
    · have h6 := come_length_le cs
      have h7 : b.body.old.length ≤ 1 := hb.1
      have h8 : 0 < cs.length := List.length_pos_iff.2 hc
      refine ⟨[], List.nil_sublist _, List.nil_sublist _, ?_⟩
      rcases h5 with h5 | h5
      · simpa [View.old, View.new, h5] using h6
      · simp [View.old, View.new, h5]; omega
  · exact h5.imp id Or.inl
  · intro rev
    cases rev <;> simp [putLeaf, liveD, View.new, dirW, val_comeS, val_flipS]
  · simp [View.old, leafB]
  · rw [h4]; simp [View.new]

/-! ### Nodes -/

/-- Any contents of the right words make a node. -/
theorem node_mk {n j : ℕ} {S : Blk j → View → Prop} (hS : ∀ b v, S b v → Diff v.d v.old v.new) {b b' : Node (Blk j)}
    {us : List View} {pre post : Word} {o : ℕ} {cs : List Chg} (h : Shell n (leafB (j + 1)) b pre post)
    (e : ∀ rev, b'.kerD rev = b.kerD rev ∧ b'.selD rev = b.selD rev) (hd : b'.d = cs.length) (hF : List.Forall₂ S b'.body us)
    (hne : us ≠ []) (hR : Row us []) (ho : us.flatMap View.old = (leafB (j + 1) b.body).flatten)
    (hn : us.flatMap View.new = newW o (leafB (j + 1) b.body) cs) (hD : (us.map View.d).sum = cs.length)
    (hg : OnGrid n (newW o (leafB (j + 1) b.body) cs)) :
    ∃ v, Stands (NodeIs n S) b' v (leafB (j + 1) b.body) pre post o cs := by
  have ho' : (us.map fun u => (u.old, u.new)).flatMap Prod.fst = (leafB (j + 1) b.body).flatten := by rw [← ho, List.flatMap_map]
  have hn' : (us.map fun u => (u.old, u.new)).flatMap Prod.snd = newW o (leafB (j + 1) b.body) cs := by rw [← hn, List.flatMap_map]
  have hdiff : ∀ (ks : List (Blk j)) (us : List View), List.Forall₂ S ks us →
      Diff (us.map View.d).sum (us.flatMap View.old) (us.flatMap View.new) := fun ks us h => by
    induction h with
    | nil => exact diff_refl _
    | cons h1 _ ih => simpa using diff_append (hS _ _ h1) ih
  let v : View := ⟨us.map fun u => (u.old, u.new), pre, post, cs.length⟩
  refine ⟨v, ⟨?_, us, hF, rfl, hD, fun i hi => by simpa using hR.get i hi⟩, ⟨rfl, rfl⟩, ho', hn', rfl⟩
  refine Shell.frame (b := b) (ls := leafB (j + 1)) h e ho' hd ?_ ?_ (by simpa [v] using hne)
  · rw [View.new, hn']; exact hg
  · have := hdiff _ _ hF
    rw [hD, ho, hn] at this
    rw [View.old, View.new, ho', hn']
    exact this

/-- What the induction over the height gives for a block with edits. -/
def PutOK (n : ℕ) (S : Block C → View → Prop) (ls : C → List Word) (ok : C → Prop) (f : Block C → ℕ → List Chg → Steps (Block C)) :
    Prop := ∀ b pre post o cs, Shell n ls b pre post → ok b.body → cs.Pairwise LeafLe → (∀ c ∈ cs, o ≤ c.leaf ∧ c.leaf < o + b.cnt) →
  Fit o (ls b.body) cs → OnGrid n (newW o (ls b.body) cs) → cs ≠ [] → ∃ v, Stands S (f b o cs).val v (ls b.body) pre post o cs

/-- And for a block without. -/
def SameOK (n : ℕ) (S : Block C → View → Prop) (ls : C → List Word) (ok : C → Prop) : Prop :=
  ∀ b pre post o, Shell n ls b pre post → ok b.body → ∃ v, Stands S b v (ls b.body) pre post o []

theorem flatten_flatMap (ls : C → List Word) (bs : List (Block C)) :
    (bs.flatMap fun b => ls b.body).flatten = bs.flatMap (wd ls) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih, wd]

theorem val_putKids (f : Block C → ℕ → List Chg → Steps (Block C)) (b : Block C) (bs : List (Block C)) (o : ℕ) {cs : List Chg}
    (hs : cs.Pairwise LeafLe) : (putKids f (b :: bs) o cs).val =
      (if (before (o + b.cnt) cs).isEmpty then (pure b : Steps (Block C)) else f b o (before (o + b.cnt) cs)).val ::
        (putKids f bs (o + b.cnt) (behind (o + b.cnt) cs)).val := by
  simp only [putKids, val_bind, val_cutChgs _ _ hs]
  split_ifs <;> rfl

theorem putKids_is {n : ℕ} {S : Block C → View → Prop} {ls : C → List Word} {ok : C → Prop}
    {f : Block C → ℕ → List Chg → Steps (Block C)} (h0 : SameOK n S ls ok) (hf : PutOK n S ls ok f) :
    ∀ (bs : List (Block C)) (p : Word) (o : ℕ) (cs : List Chg), Sib n ls ok bs p → cs.Pairwise LeafLe →
      (∀ c ∈ cs, o ≤ c.leaf ∧ c.leaf < o + (bs.flatMap fun b => ls b.body).length) → Fit o (bs.flatMap fun b => ls b.body) cs →
      OnGrid n (newW o (bs.flatMap fun b => ls b.body) cs) →
      ∃ us, List.Forall₂ S (putKids f bs o cs).val us ∧ Row us p ∧ us.flatMap View.old = bs.flatMap (wd ls) ∧
        us.flatMap View.new = newW o (bs.flatMap fun b => ls b.body) cs ∧ (us.map View.d).sum = cs.length
  | [], p, o, cs, _, _, hr, _, _ => by
    have : cs = [] := List.eq_nil_iff_forall_not_mem.2 fun c hc => by have := hr c hc; simp at this; omega
    subst this
    exact ⟨[], .nil, trivial, rfl, rfl, rfl⟩
  | b :: bs, p, o, cs, hS, hs, hr, hF, hg => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hS
    have hc := h1.cnt
    rw [List.flatMap_cons] at hr hF hg
    have hw : newW o ((b :: bs).flatMap fun b => ls b.body) cs = _ := (by rw [List.flatMap_cons] : _ = newW o (ls b.body ++ _) cs).trans
      (newW_cut ..)
    rw [hw]
    rw [newW_cut] at hg
    rw [fit_append] at hF
    rw [List.length_append] at hr
    have hb : ∃ v, Stands S (if (before (o + b.cnt) cs).isEmpty then (pure b : Steps (Block C)) else f b o (before (o + b.cnt) cs)).val v
        (ls b.body) p (bs.flatMap (wd ls)) o (before (o + b.cnt) cs) := by
      by_cases he : before (o + b.cnt) cs = []
      · rw [he]; exact h0 b _ _ o h1 h2
      · rw [ite_eq_right (by simpa using he)]
        refine hf b _ _ o _ h1 h2 (hs.filter _) (fun c hc => ?_) (hF.1.sub fun c hc => (List.mem_filter.1 hc).1) ?_ he
        · obtain ⟨m1, m2⟩ := List.mem_filter.1 hc
          exact ⟨(hr c m1).1, by simpa using m2⟩
        · rw [hc]; exact grid_sublist hg (List.sublist_append_left _ _)
    obtain ⟨u, u1, ⟨u2, u3⟩, u4, u5, u6⟩ := hb
    obtain ⟨us, k1, k2, k3, k4, k5⟩ := putKids_is h0 hf bs (p ++ wd ls b) (o + b.cnt) (behind (o + b.cnt) cs) h3 (hs.filter _)
      (fun c hc' => by
        obtain ⟨m1, m2⟩ := List.mem_filter.1 hc'
        have := hr c m1
        exact ⟨by simpa using m2, by omega⟩)
      (by rw [hc]; exact hF.2.sub fun c hc => (List.mem_filter.1 hc).1)
      (by rw [hc]; exact grid_sublist hg (List.sublist_append_right _ _))
    refine ⟨u :: us, ?_, ⟨⟨u2, by rw [u3, k3]⟩, by rw [u4]; exact k2⟩, ?_, ?_, ?_⟩
    · rw [val_putKids f b bs o hs]
      exact .cons u1 k1
    · rw [List.flatMap_cons, List.flatMap_cons, u4, k3]
    · rw [List.flatMap_cons, u5, k4, hc]
    · rw [List.map_cons, List.sum_cons, u6, k5, length_before_behind]

theorem putKids_nil (f : Block C → ℕ → List Chg → Steps (Block C)) : ∀ (bs : List (Block C)) (o : ℕ), (putKids f bs o []).val = bs
  | [], _ => rfl
  | b :: bs, o => by rw [val_putKids f b bs o .nil]; exact congrArg (b :: ·) (putKids_nil f bs _)

/-! ### The induction over the height -/

theorem is_diff {n : ℕ} : ∀ (j : ℕ) (b : Blk j) (v : View), Is n j b v → Diff v.d v.old v.new
  | 0, _, _, h => h.1.diff
  | _ + 1, _, _, h => h.1.diff

theorem views_ne {S : Block C → View → Prop} {bs : List (Block C)} {us : List View} (h : List.Forall₂ S bs us) (hb : bs ≠ []) :
    us ≠ [] := by
  rintro rfl
  cases h
  exact hb rfl

theorem length_putKids (f : Block C → ℕ → List Chg → Steps (Block C)) : ∀ (bs : List (Block C)) (o : ℕ) (cs : List Chg),
    cs.Pairwise LeafLe → (putKids f bs o cs).val.length = bs.length
  | [], _, _, _ => rfl
  | b :: bs, o, cs, hs => by rw [val_putKids f b bs o hs, List.length_cons, length_putKids f bs _ _ (hs.filter _), List.length_cons]

/-- One height up: here `cs` may be empty. -/
theorem node_put {n j : ℕ} (h0 : SameOK n (Is n j) (leafB j) (BodyOK n j)) (hf : PutOK n (Is n j) (leafB j) (BodyOK n j) (put n j))
    {b : Blk (j + 1)} {pre post : Word} {o : ℕ} {cs : List Chg} (h : Shell n (leafB (j + 1)) b pre post) (hb : BodyOK n (j + 1) b.body)
    (hs : cs.Pairwise LeafLe) (hr : ∀ c ∈ cs, o ≤ c.leaf ∧ c.leaf < o + b.cnt) (hF : Fit o (leafB (j + 1) b.body) cs)
    (hg : OnGrid n (newW o (leafB (j + 1) b.body) cs)) :
    ∃ v, Stands (Is n (j + 1)) (put n (j + 1) b o cs).val v (leafB (j + 1) b.body) pre post o cs := by
  obtain ⟨us, k1, k2, k3, k4, k5⟩ := putKids_is h0 hf (show List (Blk j) from b.body) [] o cs hb.2 hs
    (fun c hc => by have := hr c hc; rw [h.cnt] at this; exact this) hF hg
  have hl := length_putKids (put n j) (show List (Blk j) from b.body) o cs hs
  have hne : (putKids (put n j) (show List (Blk j) from b.body) o cs).val ≠ [] := fun e => by
    rw [e] at hl
    exact hb.1 (List.eq_nil_of_length_eq_zero hl.symm)
  exact node_mk (S := Is n j) (is_diff j) (b := b) (b' := (put n (j + 1) b o cs).val) h (fun rev => ⟨by cases rev <;> rfl, by cases rev <;> rfl⟩)
    rfl k1 (views_ne k1 hne) k2 (k3.trans (flatten_flatMap _ _).symm) k4 k5 hg

theorem same_succ {n j : ℕ} (h0 : SameOK n (Is n j) (leafB j) (BodyOK n j))
    (hf : PutOK n (Is n j) (leafB j) (BodyOK n j) (put n j)) : SameOK n (Is n (j + 1)) (leafB (j + 1)) (BodyOK n (j + 1)) := by
  intro b pre post o h hb
  have := node_put h0 hf (o := o) (cs := []) h hb .nil (by simp) (fit_nil _ _) (by
    rw [newW_nil]
    exact grid_sublist h.grid ((List.sublist_append_right pre _).trans (List.sublist_append_left _ post)))
  have e : (put n (j + 1) b o []).val = b := by
    have h1 := h.d
    have h2 := putKids_nil (put n j) (show List (Blk j) from b.body) o
    change (⟨b.cnt, 0, b.ker, b.kerR, b.sel, b.selR, (putKids (put n j) (show List (Blk j) from b.body) o []).val⟩ : Blk (j + 1)) = b
    rw [h2, ← h1]
  rwa [e] at this

theorem val_put_zero (n : ℕ) (b : Blk 0) (o : ℕ) (cs : List Chg) : (put n 0 b o cs).val = (putLeaf n b cs).val := by
  simp only [put, val_bind]
  rfl

theorem put_zero (n : ℕ) : PutOK n (Is n 0) (leafB 0) (BodyOK n 0) (put n 0) := by
  intro b pre post o cs h hb _ hr hF hg hc
  rw [val_put_zero]
  exact leaf_put h hb hr hF hg hc

theorem put_all (n j : ℕ) : SameOK n (Is n j) (leafB j) (BodyOK n j) ∧ PutOK n (Is n j) (leafB j) (BodyOK n j) (put n j) := by
  induction j with
  | zero => exact ⟨fun _ _ _ o h hb => leaf_static h hb o, put_zero n⟩
  | succ j ih => exact ⟨same_succ ih.1 ih.2, fun _ _ _ _ _ h hb hs hr hF hg _ => node_put ih.1 ih.2 h hb hs hr hF hg⟩

/-- **A snapshot block of height `j + 1` with the edits `cs`.** -/
theorem put_is {n j : ℕ} {b : Blk (j + 1)} {pre post : Word} {o : ℕ} {cs : List Chg} (h : Shell n (leafB (j + 1)) b pre post)
    (hb : BodyOK n (j + 1) b.body) (hs : cs.Pairwise LeafLe) (hr : ∀ c ∈ cs, o ≤ c.leaf ∧ c.leaf < o + b.cnt)
    (hF : Fit o (leafB (j + 1) b.body) cs) (hg : OnGrid n (newW o (leafB (j + 1) b.body) cs)) :
    ∃ v, Stands (Is n (j + 1)) (put n (j + 1) b o cs).val v (leafB (j + 1) b.body) pre post o cs :=
  node_put (put_all n j).1 (put_all n j).2 h hb hs hr hF hg

end RangeLIS.Corridor.Alg.V7
