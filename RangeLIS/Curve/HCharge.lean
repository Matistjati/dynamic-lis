import RangeLIS.Curve.HStep

/-!
# Letter H, proofs 16: the oscillations that are charged at one depth (H6)

**Paper:** `thm:ordered-maxima`, `lem:potential`.

In one layer the blocks of a depth are ordered.  The intervals `P` of the disjoint blocks are ordered strips.  The hulls of `P ∪ Q'` of the meeting blocks can overlap for neighbours, but not if a third meeting block is between: two ordered lists.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.BelowHalf.Meet (Rising Mat)

variable {ι σ : Type} [DecidableEq ι] {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {A v : ι → ℕ} {pr t L d : ℕ} {c : ι}

/-- A block with one of its layers. -/
abbrev Blk (ι σ : Type) := Node ι σ × Lay ι σ

/-- The block is right and the layer is one of its layers, with the name `c`. -/
def BlkOk (G : Group ι) (I : ι → σ → (ℤ → ℤ) → Prop) (c : ι) (b : Blk ι σ) : Prop := (∃ d, NodeOk G I d b.1) ∧ b.2 ∈ b.1.lay ∧ b.2.c = c

/-- Blocks in order: a separator of the layer is between. -/
def Apart (b b' : Blk ι σ) : Prop := b.1.hi ≤ b'.1.lo ∧ ∃ r l', b.2.r = some r ∧ b'.2.l = some l' ∧ r.i ≤ l'.i

/-- The charge of a block. -/
def Blk.ch (G : Group ι) (c : ι) (b : Blk ι σ) : ℕ := chOf G c b.1.mid b.2.l b.2.r b.2.keep

theorem budget_use (hB : G.Budget A v) (hc : c ∈ G.vis) {bs : List (Blk ι σ)} (f : Blk ι σ → Group.Strip) (h : G.Strips c (bs.map f)) : sumL bs (fun b => oscN (f b).lo (f b).hi (G.g c (f b).i)) ≤ A c := by
  have a := hB.osc c hc _ h
  rw [List.map_map] at a
  have e : ∀ l : List (Blk ι σ), (∀ s ∈ l.map f, s.lo ≤ s.hi) → ((sumL l fun b => oscN (f b).lo (f b).hi (G.g c (f b).i) : ℕ) : ℤ) = (l.map ((fun s : Group.Strip => osc s.lo s.hi (G.g c s.i)) ∘ f)).sum := fun l => by
    induction l with
    | nil => intro _; rfl
    | cons b l ih =>
      intro H
      rw [sumL_cons, List.map_cons, List.sum_cons, ← ih fun s hs => H s (List.mem_cons_of_mem _ hs)]
      push_cast
      rw [oscN_eq (H (f b) List.mem_cons_self)]; rfl
  have := e bs fun s hs => (h.2 s hs).2.2.2.2.2.1
  omega

section

variable (h : G.Ok t) (hc : c ∈ G.vis)
include h hc

theorem BlkOk.facts {b : Blk ι σ} (hb : BlkOk G I c b) : LayOk G I b.1.lo b.1.hi b.2 ∧ (0 ≤ b.1.lo ∧ b.1.lo ≤ b.1.mid ∧ b.1.mid < b.1.hi ∧ b.1.hi ≤ G.b) ∧ (∀ m, b.2.l = some m → SepOk G c m ∧ m.i < b.1.lo) ∧ (∀ m, b.2.r = some m → SepOk G c m ∧ b.1.hi ≤ m.i) := by
  obtain ⟨⟨d, hN⟩, y, rfl⟩ := hb
  have m := Node.mid_rng hN
  have g := hN.rng
  exact ⟨hN.lay _ y, ⟨g.1, m.1, m.2, g.2.2⟩, (hN.lay _ y).l, (hN.lay _ y).r⟩

/-- The ends of `P` and `Q'` in the pivot order. -/
theorem BlkOk.pq {b : Blk ι σ} (hb : BlkOk G I c b) : ((G.box c).p0 ≤ loP (G.box c) b.2.l ∧ loP (G.box c) b.2.l ≤ hiP (G.box c) b.2.r ∧ hiP (G.box c) b.2.r ≤ (G.box c).p1) ∧
    ((G.box c).p0 ≤ loQ (G.box c) b.2.l ∧ hiQ (G.box c) b.2.r ≤ (G.box c).p1) ∧ (b.2.keep = none → loP (G.box c) b.2.l ≤ hiQ (G.box c) b.2.r ∧ loQ (G.box c) b.2.l ≤ hiP (G.box c) b.2.r) := by
  obtain ⟨y, g, l, r⟩ := hb.facts h hc
  have ec := hb.2.2
  have pv := y.pivots h g.1 g.2.2.2 g.2.1 g.2.2.1
  rw [loP_eq, hiP_eq, ec] at pv
  have pi := y.piv
  have kp := y.keep
  rw [ec] at pi kp
  refine ⟨pv, ?_, fun k => ?_⟩
  · unfold loQ hiQ
    rcases el : b.2.l with - | m <;> rcases er : b.2.r with - | m' <;> simp only [Option.elim_none, Option.elim_some]
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨le_rfl, (r _ er).1.win.1.1.2⟩
    · exact ⟨(l _ el).1.win.1.1.1, le_rfl⟩
    · exact ⟨(l _ el).1.win.1.1.1, (r _ er).1.win.1.1.2⟩
  · rw [k] at kp
    unfold loP hiP loQ hiQ
    rcases el : b.2.l with - | m <;> rcases er : b.2.r with - | m' <;> simp only [Option.elim_none, Option.elim_some]
    · exact ⟨pi, pi⟩
    · exact ⟨(r _ er).1.win.1.1.1, (r _ er).1.p.1⟩
    · exact ⟨(l _ el).1.p.2, (l _ el).1.win.1.1.2⟩
    · rw [el, er] at kp; exact kp

/-- Ordered blocks have ordered `P` and ordered `Q'`. -/
theorem Apart.pq {b b' : Blk ι σ} (hb : BlkOk G I c b) (hb' : BlkOk G I c b') (ab : Apart b b') : hiP (G.box c) b.2.r ≤ loP (G.box c) b'.2.l ∧ hiQ (G.box c) b.2.r ≤ loQ (G.box c) b'.2.l := by
  obtain ⟨-, r, l', e1, e2, le⟩ := ab
  obtain ⟨-, -, -, r1⟩ := hb.facts h hc
  obtain ⟨-, -, l1, -⟩ := hb'.facts h hc
  have := h.sep_mono hc (r1 r e1).1 (l1 l' e2).1 le
  rw [e1, e2]
  exact this

/-- **The charge of a depth**, for one layer. -/
theorem charge_le (hB : G.Budget A v) (bs : List (Blk ι σ)) (ok : ∀ b ∈ bs, BlkOk G I c b) (ord : bs.Pairwise Apart) : sumL bs (Blk.ch G c) ≤ 9 * A c := by
  -- only the blocks with the middle request in the cell count
  set R : Blk ι σ → Prop := fun b => (G.box c).a ≤ b.1.mid ∧ b.1.mid < (G.box c).e with hR
  haveI : DecidablePred R := fun b => by rw [hR]; infer_instance
  set ds := bs.filter fun b => R b ∧ b.2.keep ≠ none with hds
  set ms := bs.filter fun b => R b ∧ b.2.keep = none with hms
  -- what a meeting block pays
  set pay : Blk ι σ → ℕ := fun b => 2 * oscN (loH (G.box c) b.2.l) (hiH (G.box c) b.2.r) (G.g c b.1.mid) + oscN (loH (G.box c) b.2.l) (hiH (G.box c) b.2.r) (G.g c (b.2.l.elim b.1.mid Sep.i)) +
    oscN (loH (G.box c) b.2.l) (hiH (G.box c) b.2.r) (G.g c (b.2.r.elim b.1.mid Sep.i)) with hpay
  have cut : sumL bs (Blk.ch G c) ≤ sumL ds (fun b => oscN (loP (G.box c) b.2.l) (hiP (G.box c) b.2.r) (G.g c b.1.mid)) + sumL ms pay := by
    rw [hds, hms, sumL_filter, sumL_filter, ← sumL_add]
    refine sumL_le fun b hb => ?_
    unfold Blk.ch chOf
    by_cases k : (G.box c).a ≤ b.1.mid ∧ b.1.mid < (G.box c).e
    · have k' : R b := k
      rw [if_pos k]
      rcases e : b.2.keep with - | q
      · rw [if_neg (by simp), if_pos ⟨k', rfl⟩]
        rw [hpay]
        dsimp only
        rcases b.2.l with - | l <;> rcases b.2.r with - | r <;> simp only [Option.elim_none, Option.elim_some] <;> omega
      · rw [if_pos ⟨k', by simp⟩]
        dsimp only; omega
    · rw [if_neg k]; exact Nat.zero_le _
  -- the disjoint blocks
  have dm : ∀ b ∈ ds, BlkOk G I c b ∧ R b := fun b hb => by
    obtain ⟨b1, b2⟩ := List.mem_filter.1 hb
    exact ⟨ok b b1, (of_decide_eq_true b2).1⟩
  have rz : ∀ i, (G.box c).a ≤ i → i < (G.box c).e → 0 ≤ i ∧ i < G.b ∧ (G.box c).z0 ≤ G.j i ∧ G.j i ≤ (G.box c).z1 := fun i a b => h.req hc (i := i) ⟨a, b⟩
  have s1 : sumL ds (fun b => oscN (loP (G.box c) b.2.l) (hiP (G.box c) b.2.r) (G.g c b.1.mid)) ≤ A c := by
    refine budget_use hB hc (fun b => ⟨b.1.mid, loP (G.box c) b.2.l, hiP (G.box c) b.2.r⟩) ⟨?_, fun s hs => ?_⟩
    · rw [List.pairwise_map]
      refine (List.Pairwise.and_mem.1 (ord.sublist List.filter_sublist)).imp ?_
      rintro b b' ⟨m1, m2, ab⟩
      have o1 := (dm b m1).1
      have o2 := (dm b' m2).1
      obtain ⟨-, g, -⟩ := o1.facts h hc
      obtain ⟨-, g', -⟩ := o2.facts h hc
      exact ⟨by have := ab.1; show b.1.mid ≤ b'.1.mid; omega, (ab.pq h hc o1 o2).1⟩
    · obtain ⟨b, b1, rfl⟩ := List.mem_map.1 hs
      obtain ⟨o1, k⟩ := dm b b1
      obtain ⟨q1, q2, q3, q4⟩ := rz _ k.1 k.2
      obtain ⟨⟨p1, p2, p3⟩, -⟩ := o1.pq h hc
      exact ⟨q1, q2, q3, q4, p1, p2, p3⟩
  -- the meeting blocks
  have mm : ∀ b ∈ ms, BlkOk G I c b ∧ R b ∧ b.2.keep = none := fun b hb => by
    obtain ⟨b1, b2⟩ := List.mem_filter.1 hb
    exact ⟨ok b b1, of_decide_eq_true b2⟩
  have mo : ms.Pairwise Apart := ord.sublist List.filter_sublist
  have far : ∀ x y z, [x, y, z].Sublist ms → Apart x z ∧ hiH (G.box c) x.2.r ≤ loH (G.box c) z.2.l := fun x y z s => by
    have p := mo.sublist s
    have m1 := mm x (s.subset (by simp))
    have m2 := mm y (s.subset (by simp))
    have m3 := mm z (s.subset (by simp))
    rw [List.pairwise_cons] at p
    obtain ⟨p1, p2⟩ := p
    have xy := (p1 y (by simp)).pq h hc m1.1 m2.1
    have xz := (p1 z (by simp)).pq h hc m1.1 m3.1
    have yz := (List.rel_of_pairwise_cons p2 (by simp : z ∈ [z])).pq h hc m2.1 m3.1
    obtain ⟨-, -, k⟩ := m2.1.pq h hc
    have k := k m2.2.2
    exact ⟨p1 z (by simp), by unfold hiH loH; omega⟩
  have half : ∀ l : List (Blk ι σ), l.Sublist ms → l.Pairwise (fun x z => Apart x z ∧ hiH (G.box c) x.2.r ≤ loH (G.box c) z.2.l) → sumL l pay ≤ 4 * A c := fun l sub pw => by
    have one : ∀ f : Blk ι σ → ℤ, (∀ b ∈ ms, G.Req c (f b)) → (∀ b ∈ ms, ∀ b' ∈ ms, Apart b b' → f b ≤ f b') → sumL l (fun b => oscN (loH (G.box c) b.2.l) (hiH (G.box c) b.2.r) (G.g c (f b))) ≤ A c := fun f f1 f2 => by
      refine budget_use hB hc (fun b => ⟨f b, loH (G.box c) b.2.l, hiH (G.box c) b.2.r⟩) ⟨?_, fun s hs => ?_⟩
      · rw [List.pairwise_map]
        refine (List.Pairwise.and_mem.1 pw).imp ?_
        rintro b b' ⟨m1, m2, ab, le⟩
        exact ⟨f2 b (sub.subset m1) b' (sub.subset m2) ab, le⟩
      · obtain ⟨b, b1, rfl⟩ := List.mem_map.1 hs
        have b1 := sub.subset b1
        obtain ⟨o1, k, k'⟩ := mm b b1
        obtain ⟨q1, q2, q3, q4⟩ := h.req hc (f1 b b1)
        obtain ⟨⟨p1, p2, p3⟩, ⟨p4, p5⟩, -⟩ := o1.pq h hc
        exact ⟨q1, q2, q3, q4, le_min p1 p4, (min_le_left _ _).trans (p2.trans (le_max_left _ _)), max_le p3 p5⟩
    have a1 := one (fun b => b.1.mid) (fun b hb => (mm b hb).2.1) fun b hb b' hb' ab => by
      obtain ⟨-, g, -⟩ := (mm b hb).1.facts h hc
      obtain ⟨-, g', -⟩ := (mm b' hb').1.facts h hc
      have := ab.1; omega
    have a2 := one (fun b => b.2.l.elim b.1.mid Sep.i) (fun b hb => by
        obtain ⟨-, g, l1, -⟩ := (mm b hb).1.facts h hc
        rcases e : b.2.l with - | m
        · exact (mm b hb).2.1
        · exact (l1 m e).1.req) fun b hb b' hb' ab => by
      obtain ⟨-, g, l1, r1⟩ := (mm b hb).1.facts h hc
      obtain ⟨le, r, l', e1, e2, le'⟩ := ab
      have u := (r1 r e1).2
      rw [e2, Option.elim_some]
      rcases e : b.2.l with - | m
      · rw [Option.elim_none]; omega
      · have := (l1 m e).2; rw [Option.elim_some]; omega
    have a3 := one (fun b => b.2.r.elim b.1.mid Sep.i) (fun b hb => by
        obtain ⟨-, g, -, r1⟩ := (mm b hb).1.facts h hc
        rcases e : b.2.r with - | m
        · exact (mm b hb).2.1
        · exact (r1 m e).1.req) fun b hb b' hb' ab => by
      obtain ⟨-, g, l1, r1⟩ := (mm b' hb').1.facts h hc
      obtain ⟨le, r, l', e1, e2, le'⟩ := ab
      have u := (l1 l' e2).2
      rw [e1, Option.elim_some]
      rcases e : b'.2.r with - | m
      · rw [Option.elim_none]; omega
      · have := (r1 m e).2; rw [Option.elim_some]; omega
    have e : sumL l pay = sumL l (fun b => oscN (loH (G.box c) b.2.l) (hiH (G.box c) b.2.r) (G.g c b.1.mid)) * 2 + sumL l (fun b => oscN (loH (G.box c) b.2.l) (hiH (G.box c) b.2.r) (G.g c (b.2.l.elim b.1.mid Sep.i))) +
        sumL l (fun b => oscN (loH (G.box c) b.2.l) (hiH (G.box c) b.2.r) (G.g c (b.2.r.elim b.1.mid Sep.i))) := by
      rw [← sumL_mul, ← sumL_add, ← sumL_add]; exact sumL_congr fun b _ => by rw [hpay]; dsimp only; omega
    omega
  obtain ⟨h1, h2⟩ := halves_pairwise ms far
  obtain ⟨u1, u2⟩ := halves_sub ms
  have := half _ u1 h1
  have := half _ u2 h2
  have := halves_sum (f := pay) ms
  omega

end

/-! ### All blocks of a depth -/

/-- The blocks of the layer `c`, in order. -/
def blks (c : ι) (Ns : List (Node ι σ)) : List (Blk ι σ) := (Ns.map fun N => (N.lay.filter fun Y => Y.c = c).map fun Y => (N, Y)).flatten

theorem blks_ok {Ns : List (Node ι σ)} (hN : ∀ N ∈ Ns, NodeOk G I d N) (ord : Ns.Pairwise Before) : (∀ b ∈ blks c Ns, BlkOk G I c b) ∧ (blks c Ns).Pairwise Apart := by
  have mem : ∀ N : Node ι σ, ∀ b ∈ (N.lay.filter fun Y => Y.c = c).map fun Y => (N, Y), b.1 = N ∧ b.2 ∈ N.lay ∧ b.2.c = c := fun N b hb => by
    obtain ⟨Y, y1, rfl⟩ := List.mem_map.1 hb
    obtain ⟨y2, y3⟩ := List.mem_filter.1 y1
    exact ⟨rfl, y2, of_decide_eq_true y3⟩
  constructor
  · intro b hb
    obtain ⟨l, l1, l2⟩ := List.mem_flatten.1 hb
    obtain ⟨N, n1, rfl⟩ := List.mem_map.1 l1
    obtain ⟨e1, e2, e3⟩ := mem N b l2
    exact ⟨⟨d, by rw [e1]; exact hN N n1⟩, by rw [e1]; exact e2, e3⟩
  · refine List.pairwise_flatten.2 ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨N, n1, rfl⟩ := List.mem_map.1 hl
      rw [List.pairwise_map]
      have nd := (hN N n1).nodup
      have : (N.lay.filter fun Y => Y.c = c).Pairwise fun Y Y' => Y.c ≠ Y'.c := List.Pairwise.sublist List.filter_sublist (List.pairwise_map.1 nd)
      refine (List.Pairwise.and_mem.1 this).imp ?_
      rintro Y Y' ⟨m1, m2, ne⟩
      exact absurd ((of_decide_eq_true (List.mem_filter.1 m1).2).trans (of_decide_eq_true (List.mem_filter.1 m2).2).symm) ne
    · rw [List.pairwise_map]
      refine ord.imp fun {N N'} b x hx y hy => ?_
      obtain ⟨e1, e2, e3⟩ := mem N x hx
      obtain ⟨f1, f2, f3⟩ := mem N' y hy
      exact ⟨by rw [e1, f1]; exact b.1, b.2.2 _ e2 _ f2 (e3.trans f3.symm)⟩

theorem blks_sum (f : Node ι σ → Lay ι σ → ℕ) (Ns : List (Node ι σ)) : sumL (blks c Ns) (fun b => f b.1 b.2) = sumL Ns fun N => sumC c (f N) N.lay := by
  unfold blks
  rw [sumL_flatten, sumL_map]
  exact sumL_congr fun N _ => by rw [sumL_map, sumL_filter]

/-- **From potential to load**: the loads of a depth are at most the potentials and `9 A_c`. -/
theorem load_le (h : G.Ok t) (hB : G.Budget A v) (hc : c ∈ G.vis) {Ns : List (Node ι σ)} (hN : ∀ N ∈ Ns, NodeOk G I d N) (ord : Ns.Pairwise Before) :
    sumL Ns (fun N => sumC c (Lay.load G N.mid) N.lay) ≤ sumL Ns (fun N => sumC c (Lay.pot G) N.lay) + 9 * A c := by
  obtain ⟨b1, b2⟩ := blks_ok (c := c) hN ord
  have a := charge_le h hc hB (blks c Ns) b1 b2
  have e : sumL (blks c Ns) (Blk.ch G c) = sumL Ns fun N => sumC c (fun Y => chOf G Y.c N.mid Y.l Y.r Y.keep) N.lay := by
    rw [← blks_sum]
    exact sumL_congr fun b hb => by unfold Blk.ch; rw [(b1 b hb).2.2]
  rw [e] at a
  have s : sumL Ns (fun N => sumC c (Lay.load G N.mid) N.lay) = sumL Ns (fun N => sumC c (Lay.pot G) N.lay) + sumL Ns fun N => sumC c (fun Y => chOf G Y.c N.mid Y.l Y.r Y.keep) N.lay := by
    rw [← sumL_add]
    refine sumL_congr fun N _ => ?_
    rw [show sumC c (Lay.pot G) N.lay + sumC c (fun Y => chOf G Y.c N.mid Y.l Y.r Y.keep) N.lay = _ from (sumL_add).symm]
    exact sumL_congr fun Y _ => by split_ifs <;> rfl
  omega

end RangeLIS.Curve.High
