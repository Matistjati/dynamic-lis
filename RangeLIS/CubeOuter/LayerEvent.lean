module

public import RangeLIS.CubeOuter.LayerTrees
public import RangeLIS.ProductIndex

/-!
# One layer of pivots: `build` and `event`

* `build_ok`: legs, the two trees over the row values, and the tree over the pivots, for `cB` steps a point, a pivot scale and a unit of `T`.
* `event_ok`: a point of the window appears or disappears. The legs give both states and, for each pivot, the thresholds and the columns at which
  its halves differ. The ends of the intervals of thresholds are the marks of `t1` (`growthFirst`), sorted by `msort`; the small tree and the tree
  over the pivots are built again. The old state only gets the legs that the event returns for it.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O3

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

variable {σ τ : Type} {n κ T : ℕ} {l r : ℤ} {w : Win} {V : Finset ℤ} {D : ℤ → ℤ} {X Y Z : Grid} {ps : List Point} {base news : List ℤ}
  {d : ℤ → Steps ℤ} {z : Point} {O : LegOps σ} {E : TreeOps τ} {einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop} {PL PT : Price}
  {linv : σ → Win → Grid → List Point → ℕ → Prop} {s : Layer σ τ} {S : Sit}

/-! ### Build -/

theorem upto_ok : ∀ (k : ℕ) (i : ℤ), (upto k i).val = (List.range k).map (fun t : ℕ => i + (t : ℤ)) ∧ (upto k i).cost = k + 1 := by
  intro k
  induction k with
  | zero => intro i; simp [upto]
  | succ k ih =>
    intro i
    obtain ⟨a, b⟩ := ih (i + 1)
    simp only [upto, val_bind, cost_bind, cost_tick, val_pure, cost_pure, a, b]
    refine ⟨?_, by omega⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · apply List.map_congr_left; intro t _; simp only [Function.comp, Nat.cast_succ]; ring

theorem upto_nums (k : ℕ) : (upto k 0).val = nums k := by
  rw [(upto_ok k 0).1]; simp [nums]

/-- Price of a build. -/
def cB (PL PT : Price) (n κ : ℕ) : ℕ := PL.unit n 0 + 2 * c1 PL PT n κ + c2 PL PT n κ + 5

theorem stairs_nodup (h : Stairs ps) : ps.Nodup := h.imp fun h e => by rw [e] at h; exact lt_irrefl _ h.2

theorem build_ok (hT : TreeGood E einv PT) (hR : RowsStmt) (hE : EndsStmt) (hL : LegsGoodS O linv PL T n l r) (h1 : 1 ≤ T) (hY : Sorted Y)
    (hs : Small n l r Y) (hlow : Low T w Y l r) (hD : IsProfile D) (hd : Reads D d κ) (st : Stairs ps) (hp : ∀ p ∈ ps, p ∈ w.pts Y l r)
    (hn : (w.pts Y l r).length ≤ n) {vals : List ℤ} (hv : vals.Pairwise (· < ·)) (hm : ∀ v, v ∈ vals ↔ v ∈ (w.pts Y l r).map Prod.snd) :
    LayerInv O linv einv PL n l r (build O E d w (w.pts Y l r) vals ps).val ⟨w, vals.toFinset, D, Y, ps, 0⟩ ∧
      (build O E d w (w.pts Y l r) vals ps).cost ≤ cB PL PT n κ * ((w.pts Y l r).length + T + (ps.length + 1) * (1 + 2 ^ w.k)) := by
  obtain ⟨g1, g2, -⟩ := hL h1
  have legs := g2 w (w.pts Y l r) ps (sorted_pts hY) ⟨hs.1, hs.2.1, fun z hz => hs.2.2 z (mem_pts.1 hz).1⟩
    (by unfold Low; rw [pts_pts]; exact hlow) st (by rw [pts_pts]; exact hp) (by rw [pts_pts]; exact hn)
  rw [pts_pts] at legs
  simp only at legs
  have sizeP : ps.length ≤ (w.pts Y l r).length := ((stairs_nodup st).subperm hp).length_le
  have sizeV : vals.length ≤ (w.pts Y l r).length := by
    have := (List.Nodup.subperm (hv.imp fun h => ne_of_lt h : vals.Nodup) fun v hv => (hm v).1 hv).length_le
    simpa using this
  have inV : ∀ z ∈ w.pts Y l r, z.2 ∈ vals := fun z hz => (hm _).2 (List.mem_map_of_mem hz)
  have sc : Scene n l r w vals.toFinset D (w.pts Y l r) ps vals [] :=
    { sorted := sorted_pts hY
      prof := hD
      rows := fun z hz _ _ => List.mem_toFinset.2 (inV z hz)
      stairs := st
      piv := fun p h => ⟨List.mem_toFinset.2 (inV p (hp p h)), (mem_pts.1 (hp p h)).2.2.2, (mem_pts.1 (hp p h)).2.1.le, (mem_pts.1 (hp p h)).2.2.1⟩
      size := sizeP.trans hn
      held := fun v h => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ((hm v).1 (List.mem_toFinset.1 h))
        obtain ⟨a, b, c, e⟩ := mem_pts.1 hz
        exact ⟨e, hs.2.2 z a b c⟩
      mem := by simp
      incB := hv
      incN := List.Pairwise.nil }
  have lr := g1 _ _ _ _ _ legs.1
  have a := (first_tree hT sc lr rfl hd hv (fun v h => List.mem_toFinset.2 h) (numA := (nums ps.length).toArray) rfl).1
  have a' := (first_tree hT sc lr rfl hd List.Pairwise.nil (rows := []) (by simp) (numA := (nums ps.length).toArray) rfl).1
  have sees : Sees O einv PL n l r w D (w.pts Y l r) ps vals []
      ⟨(O.build w (w.pts Y l r) ps).val, ps.toArray,
        (E.build (firstE O d (O.build w (w.pts Y l r) ps).val ps.toArray) [(nums ps.length).toArray] vals).val,
        (E.build (firstE O d (O.build w (w.pts Y l r) ps).val ps.toArray) [(nums ps.length).toArray] []).val⟩ := ⟨lr, rfl, a.1, a'.1⟩
  obtain ⟨W, hW⟩ := weigh_ex hE sc
  have b := (second_tree hT hR sc sees hd hW (bA := vals.toArray) (nA := ([] : List ℤ).toArray) rfl rfl).1
  have num : (upto ps.toArray.size 0).val = nums ps.length := by rw [upto_nums]; simp
  have numc : (upto ps.toArray.size 0).cost = ps.length + 1 := by rw [(upto_ok _ _).2]; simp
  simp only [build, val_bind, cost_bind, val_pure, cost_pure, val_toArrayL, cost_toArrayL, num, numc, nums_length, List.length_nil]
  refine ⟨⟨hY, sc, rfl, rfl, rfl, le_rfl, ⟨0, le_rfl, legs.1⟩, sees, W, hW, b.1⟩, ?_⟩
  have pw : 1 ≤ 2 ^ w.k := Nat.one_le_two_pow
  have q0 : ps.length + 1 ≤ (ps.length + 1) * (1 + 2 ^ w.k) := Nat.le_mul_of_pos_right _ (by omega)
  have e1 := legs.2.trans (Nat.mul_le_mul_left (PL.unit n 0)
    (show (w.pts Y l r).length + (ps.length + 1) * (1 + 2 ^ w.k) ≤ (w.pts Y l r).length + T + (ps.length + 1) * (1 + 2 ^ w.k) by omega))
  generalize hQ : (w.pts Y l r).length + T + (ps.length + 1) * (1 + 2 ^ w.k) = Q at *
  have e2 := a.2.trans (Nat.mul_le_mul_left _ (show vals.length + 1 ≤ Q by omega))
  have e3 := a'.2.trans (Nat.mul_le_mul_left _ (show ([] : List ℤ).length + 1 ≤ Q by simp; omega))
  have e4 := b.2.trans (Nat.mul_le_mul_left _ (show (nums ps.length).length + 1 ≤ Q by rw [nums_length]; omega))
  have e5 : cB PL PT n κ * Q = PL.unit n 0 * Q + 2 * (c1 PL PT n κ * Q) + c2 PL PT n κ * Q + 5 * Q := by unfold cB; ring
  rw [e5]
  omega

/-! ### A point appears or disappears -/

theorem bandMarks_ok : ∀ m : List (Option Band × Option Jump), (bandMarks m).val = (m.map Prod.fst).flatMap (fun o => o.toList.flatMap Band.marks) ∧
    (bandMarks m).cost = m.length + 1 ∧ (bandMarks m).val.length ≤ 2 * m.length := by
  intro m
  induction m with
  | nil => simp [bandMarks]
  | cons o m ih =>
    obtain ⟨a, b, c⟩ := ih
    obtain ⟨o1, o2⟩ := o
    cases o1 with
    | none => simp only [bandMarks, val_bind, cost_bind, cost_tick, val_pure, cost_pure, b, List.length_cons]; exact ⟨by simp [a], by omega, by omega⟩
    | some g =>
      cases h : g.r0 with
      | none =>
        simp only [bandMarks, h, val_bind, cost_bind, cost_tick, val_pure, cost_pure, b, List.length_cons]
        exact ⟨by simp [a, Band.marks, h], by omega, by omega⟩
      | some c0 =>
        simp only [bandMarks, h, val_bind, cost_bind, cost_tick, val_pure, cost_pure, b, List.length_cons]
        exact ⟨by simp [a, Band.marks, h], by omega, by omega⟩

theorem grew_pts {lo hi : Grid} (h : Grew lo hi z l r) (hz : w.Holds z.2) : Grew (w.pts lo l r) (w.pts hi l r) z l r := by
  refine ⟨sorted_pts h.sorted, mem_pts.2 ⟨h.mem, h.left, h.right, hz⟩, ?_, h.left, h.right⟩
  unfold Win.pts
  rw [h.eq, List.erase_filter]

/-- Price of an event. -/
def cV (PL PT : Price) (n κ : ℕ) : ℕ := PL.unit n 0 + 3 * c1 PL PT n κ + c2 PL PT n κ + 8 * lg (2 * n) + 6

theorem event_ok (hT : TreeGood E einv PT) (hR : RowsStmt) (hE : EndsStmt) (hL : LegsGoodS O linv PL T n l r) (h1 : 1 ≤ T)
    (h : LayerInv O linv einv PL n l r s S) (hd : Reads S.D d κ) (hA : S.age < T) (hz : S.w.Holds z.2) (hf : Fit n z.2) (hv : z.2 ∈ S.V)
    {X' lo hi : Grid} {add : Bool} (hS : Step add S.X X' lo hi z l r) :
    let out := event O E d z add s
    LayerInv O linv einv PL n l r out.val.1 S ∧ LayerInv O linv einv PL n l r out.val.2.1 { S with X := X', age := S.age + 1 } ∧
    (out.val.2.2.size = S.ps.length ∧ ∀ (t : ℕ) p o, S.ps[t]? = some p → out.val.2.2[t]? = some o →
      ∀ j ≥ p.2, S.w.Covers p.2 j → score hi p (r, j) = score lo p (r, j) + bump o j) ∧
    out.cost ≤ cV PL PT n κ * (T + (S.ps.length + 1) * (1 + 2 ^ S.w.k)) := by
  intro out
  have sc := h.scene
  obtain ⟨u, hu, hl⟩ := h.legs
  obtain ⟨g1, -, g3⟩ := hL h1
  obtain ⟨hg, el, eh⟩ := hS
  have gp := grew_pts hg hz
  have ev := g3 s.front.legs S.w (S.w.pts S.X l r) S.ps u (S.w.pts X' l r) z add hl (by omega) hz hf
    (by cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] at el eh ⊢ <;> subst el eh <;> exact gp)
  have elo : (if add then S.w.pts S.X l r else S.w.pts X' l r) = S.w.pts lo l r := by cases add <;> simp [el]
  have ehi : (if add then S.w.pts X' l r else S.w.pts S.X l r) = S.w.pts hi l r := by cases add <;> simp [eh]
  simp only [elo, ehi] at ev
  obtain ⟨l0, l1, len, rep, cost⟩ := ev
  have hX' : Sorted X' := by cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] at el eh
                             · rw [← el, hg.eq]; exact sorted_erase hg.sorted z
                             · rw [← eh]; exact hg.sorted
  -- the scene after the event: no new row value
  have sc' : Scene n l r S.w S.V S.D (S.w.pts X' l r) S.ps s.base.toList s.news :=
    { sc with
      sorted := sorted_pts hX'
      rows := fun y hy a b => by
        by_cases e : y = z
        · exact e ▸ hv
        · apply sc.rows y _ a b
          obtain ⟨m1, m2⟩ := mem_pts.1 hy
          refine mem_pts.2 ⟨?_, m2⟩
          cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] at el eh
          · rw [← el, hg.eq] at m1; rw [← eh]; exact List.mem_of_mem_erase m1
          · rw [← eh] at m1; rw [← el, hg.eq]; exact (List.mem_erase_of_ne e).2 m1 }
  generalize hr : (O.event s.front.legs z add).val = R at *
  obtain ⟨R0, R1, R2⟩ := R
  simp only at l0 l1 len rep
  have lr := g1 _ _ _ _ _ l1
  obtain ⟨b1, b2, b3⟩ := bandMarks_ok R2
  have kn := sc.size
  -- the marks
  have sorted : (msort (fun a b : ℤ => decide (a ≤ b)) (bandMarks R2).val.length (bandMarks R2).val).1.Pairwise (· ≤ ·) :=
    (KP.msort_pairwise (fun a b : ℤ => decide (a ≤ b)) (fun a b c => by simp; omega) (fun a b => by simp; omega) _ _ le_rfl).imp fun h => by
      simpa using h
  have perm := msort_perm (fun a b : ℤ => decide (a ≤ b)) (bandMarks R2).val.length (bandMarks R2).val
  have mcost := msort_cost (fun a b : ℤ => decide (a ≤ b)) (bandMarks R2).val.length (lg (2 * n)) (bandMarks R2).val
    (by have := K3.lt_two_pow_lg (2 * n); omega)
  have mk : Marked (firstM S.D (S.w.pts S.X l r) l S.ps) (firstM S.D (S.w.pts X' l r) l S.ps) s.base.toList
      (msort (fun a b : ℤ => decide (a ≤ b)) (bandMarks R2).val.length (bandMarks R2).val).1 := by
    have := growthFirst S.D _ _ z l r S.ps S.w (R2.map Prod.fst) s.base.toList gp
      (fun v m => (sc.held v ((sc.mem v).2 (Or.inl m))).1) (fun p hp => (sc.piv p hp).2.1) (by simpa using len) fun t p o e e' => by
        rw [List.getElem?_map, Option.map_eq_some_iff] at e'
        obtain ⟨x, e', rfl⟩ := e'
        exact (rep t p x e e').1
    rw [← b1] at this
    have this := marked_perm this fun x hx => perm.mem_iff.2 hx
    cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] at el eh <;> subst el eh
    · exact marked_symm this
    · exact this
  have a := (first_tree hT sc' lr h.sees.arr hd sc.incB (fun v m => (sc.mem v).2 (Or.inl m)) h.numA).2 _ _ _ h.sees.old mk sorted
  have a' := (first_tree hT sc' lr h.sees.arr hd sc.incN (fun v m => (sc.mem v).2 (Or.inr m)) h.numA).1
  have sees : Sees O einv PL n l r S.w S.D (S.w.pts X' l r) S.ps s.base.toList s.news
      ⟨R1, s.front.ps, (E.repair (firstE O d R1 s.front.ps) [s.numA] (msort (fun a b : ℤ => decide (a ≤ b)) (bandMarks R2).val.length
        (bandMarks R2).val).1 s.front.t1).val, (E.build (firstE O d R1 s.front.ps) [s.numA] s.news).val⟩ := ⟨lr, h.sees.arr, a.1, a'.1⟩
  obtain ⟨W, hW⟩ := weigh_ex hE sc'
  have b := (second_tree hT hR sc' sees hd hW rfl h.newA).1
  rw [perm.length_eq] at a
  have ha := h.age
  simp only [out, event, val_bind, cost_bind, val_pure, cost_pure, val_toArrayL, cost_toArrayL, val_mapL, cost_mapL, val_lenL, cost_lenL,
    val_ofPair, cost_ofPair, hr, h.nums, List.length_map]
  refine ⟨⟨h.sorted, sc, h.newA, rfl, h.numA, h.age, ⟨u, hu, l0⟩, ⟨g1 _ _ _ _ _ l0, h.sees.arr, h.sees.old, h.sees.new⟩, h.second⟩,
    ⟨hX', sc', h.newA, rfl, h.numA, by simp only; omega, ⟨u + 1, by simp only; omega, l1⟩, sees, W, hW, b.1⟩, ⟨by simp [len], ?_⟩, ?_⟩
  · intro t p o e e' j pj hc
    rw [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at e'
    obtain ⟨x, e', rfl⟩ := e'
    have hp := sc.piv p (List.mem_of_getElem? e)
    have := (rep t p x e e').2 j pj hc
    rwa [score_pts (q := (r, j)) hp.2.2.1 hc.1 le_rfl hc.2, score_pts (q := (r, j)) hp.2.2.1 hc.1 le_rfl hc.2] at this
  · have pw : 1 ≤ 2 ^ S.w.k := Nat.one_le_two_pow
    have q0 : S.ps.length + 1 ≤ (S.ps.length + 1) * (1 + 2 ^ S.w.k) := Nat.le_mul_of_pos_right _ (by omega)
    generalize hQ : T + (S.ps.length + 1) * (1 + 2 ^ S.w.k) = Q at *
    have e2 := a.2.trans (Nat.mul_le_mul_left _ (show (bandMarks R2).val.length + 1 ≤ 2 * Q by omega))
    have e3 := a'.2.trans (Nat.mul_le_mul_left _ (show s.news.length + 1 ≤ Q by omega))
    have e4 := b.2.trans (Nat.mul_le_mul_left _ (show (nums S.ps.length).length + 1 ≤ Q by rw [nums_length]; omega))
    have e6 : 4 * (bandMarks R2).val.length * lg (2 * n) ≤ 8 * (lg (2 * n) * Q) := by
      calc _ ≤ 4 * (2 * Q) * lg (2 * n) := by gcongr; omega
        _ = _ := by ring
    have e5 : cV PL PT n κ * Q = PL.unit n 0 * Q + 3 * (c1 PL PT n κ * Q) + c2 PL PT n κ * Q + 8 * (lg (2 * n) * Q) + 6 * Q := by unfold cV; ring
    have e7 : c1 PL PT n κ * (2 * Q) = 2 * (c1 PL PT n κ * Q) := by ring
    rw [e5]
    omega

end DynLIS.CubeOuter.O3
