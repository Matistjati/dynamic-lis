module

public import RangeLIS.Corridor.AlgSpec
public import RangeLIS.Corridor.ValBisectSpans

/-!
# `paths` returns the canonical present paths (`BisectStmt`)

`Inv`: the state between two depths. The open spans have gaps (`GapSpans`), an ask is solved or in an open span, the neighbours of
the open spans are solved, and the array has a canonical path at every solved place. `Inv.legal`: then `sweep` may be called with the
midpoints of the open spans (the hypotheses of `SweepGood`); the cost parts need this too. `Inv.next`: the state after a depth.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V3

open Steps

variable {C : Type}

/-- Ask `i` of the array. -/
def askAt (asks : List Ask) (i : ℕ) : Ask := asks.toArray.getD i default

theorem askAt_eq {asks : List Ask} {i : ℕ} (h : i < asks.length) : askAt asks i = asks[i] := by
  simp [askAt, Array.getD_eq_getD_getElem?, h]

/-- What `Paths*.lean` needs of the block. -/
structure Facts (n : ℕ) (v : View) (rev : Bool) : Prop where
  pos : 1 ≤ v.k
  child : ∀ t < v.k, IsTransfer (v.A n rev t)
  pre : ∀ t, 1 ≤ t → t ≤ v.k → IsTransfer (v.P n rev t) ∧ Joins (v.A n rev) t (v.P n rev t)

theorem facts_of (h0 : FactsStmt) {n : ℕ} {b : Block C} {v : View} (h : Frame n b v) (rev : Bool) : Facts n v rev := by
  obtain ⟨h1, h2, h3, -⟩ := h0 C n b v h rev
  exact ⟨h1, fun t _ => (h2 t).1, fun t ht ht' => ⟨(h2 t).2.2.1, (h3 t ht ht').1⟩⟩

/-- The asks are ordered requests in the sense of `Paths*.lean`. -/
theorem orderedReqs {n : ℕ} {b : Block C} {v : View} {rev : Bool} {asks : List Ask} (h1 : ∀ a ∈ asks, AskOK n b rev a)
    (h2 : asks.Pairwise Ask.Le) :
    OrderedReqs asks.length n (fun i => (askAt asks i).job.box) (fun i => wt (v.next n rev) (askAt asks i).job.toReq)
      (fun i => (askAt asks i).x) := by
  have ok : ∀ i < asks.length, AskOK n b rev (askAt asks i) := fun i hi => by
    rw [askAt_eq hi]; exact h1 _ (List.getElem_mem hi)
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · obtain ⟨⟨h3, h4, h5, -⟩, h6, h7, -⟩ := ok i hi
    exact ⟨h3, h6, h7, h4.trans h5⟩
  · have h3 : (askAt asks i).Le (askAt asks j) := by
      rw [askAt_eq (hij.trans hj), askAt_eq hj]; exact List.pairwise_iff_getElem.mp h2 i j (hij.trans hj) hj hij
    have h4 := (ok i (hij.trans hj)).2.2.1
    have h5 := (ok j hj).2.1
    rcases h3 with ⟨h3, h6⟩ | h3
    · exact ⟨Or.inl ⟨by rw [h3], by simp only [h3]⟩, h6⟩
    · exact ⟨Or.inr h3, h4.trans (h3.1.trans h5)⟩

/-- The state between two depths: `L` the open spans, `res` the array of paths. -/
structure Inv (n : ℕ) (v : View) (rev : Bool) (asks : List Ask) (solved : ℕ → Prop) (L : List (ℕ × ℕ)) (res : Array Path) :
    Prop where
  size : res.size = asks.length
  gap : GapSpans asks.length L
  nb : NbSolved asks.length solved L
  lt : ∀ i, solved i → i < asks.length
  cover : ∀ i < asks.length, solved i ∨ ∃ s ∈ L, s.1 ≤ i ∧ i ≤ s.2
  now : ∀ i, solved i → IsNow n v rev (askAt asks i) (res.getD i default)

/-- What `SweepGood` asks of the midpoints. -/
def Legal (n : ℕ) (b : Block C) (v : View) (rev : Bool) (ms : List Mid) : Prop :=
  (∀ m ∈ ms, AskOK n b rev m.ask ∧ LbOK n b v rev m ∧ RbOK n b v rev m) ∧
    ms.Pairwise fun m m' => ∀ t ≤ v.k, m.hi n t ≤ m'.lo v t

section
variable {n : ℕ} {b : Block C} {v : View} {rev : Bool} {asks : List Ask} {solved : ℕ → Prop} {L : List (ℕ × ℕ)} {res : Array Path}

theorem midOf_ask (s : ℕ × ℕ) : (midOf asks.toArray res s).ask = askAt asks (Corridor.spanMid s) := rfl

/-- The left boundary of a midpoint is the left neighbour of `Paths*.lean`. -/
theorem lo_midOf (s : ℕ × ℕ) (t : ℕ) : (midOf asks.toArray res s).lo v t =
    rowLo v.k (nbBefore (fun i => bdF (res.getD i default).bd) s.1) (askAt asks (Corridor.spanMid s)).job.box
      (askAt asks (Corridor.spanMid s)).x t := by
  have e : (fun t => ((midOf asks.toArray res s).lb.map fun l => bdF l t).getD 0) =
      nbBefore (fun i => bdF (res.getD i default).bd) s.1 := by
    funext t
    by_cases h : s.1 = 0 <;> simp [midOf, nbBefore, h]
  unfold Mid.lo
  rw [e]
  rfl

theorem hi_midOf (s : ℕ × ℕ) (t : ℕ) : (midOf asks.toArray res s).hi n t =
    rowHi (nbAfter asks.length n (fun i => bdF (res.getD i default).bd) s.2) (askAt asks (Corridor.spanMid s)).job.box
      (askAt asks (Corridor.spanMid s)).x t := by
  have e : (fun t => ((midOf asks.toArray res s).rb.map fun l => bdF l t).getD n) =
      nbAfter asks.length n (fun i => bdF (res.getD i default).bd) s.2 := by
    funext t
    by_cases h : s.2 + 1 < asks.length <;> simp [midOf, nbAfter, h]
  unfold Mid.hi
  rw [e]
  rfl

/-- **`sweep` may be called** with the midpoints of the open spans. -/
theorem Inv.legal (F : Facts n v rev) (h1 : ∀ a ∈ asks, AskOK n b rev a) (h2 : asks.Pairwise Ask.Le)
    (I : Inv n v rev asks solved L res) : Legal n b v rev (L.map (midOf asks.toArray res)) := by
  have ok : ∀ i < asks.length, AskOK n b rev (askAt asks i) := fun i hi => by
    rw [askAt_eq hi]; exact h1 _ (List.getElem_mem hi)
  have le : ∀ i j, i < j → j < asks.length → (askAt asks i).Le (askAt asks j) := fun i j hij hj => by
    rw [askAt_eq (hij.trans hj), askAt_eq hj]; exact List.pairwise_iff_getElem.mp h2 i j (hij.trans hj) hj hij
  constructor
  · intro m hm
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
    have h3 := I.gap.1 s hs
    have h4 := spanMid_mem h3.1
    have h5 := I.nb s hs
    refine ⟨ok (Corridor.spanMid s) (by omega), fun l hl => ?_, fun l hl => ?_⟩
    · by_cases h : s.1 = 0
      · simp [midOf, h] at hl
      · have hl' : (res.getD (s.1 - 1) default).bd = l := by simpa [midOf, h] using hl
        exact ⟨askAt asks (s.1 - 1), res.getD (s.1 - 1) default, ok _ (by omega), le _ (Corridor.spanMid s) (by omega) (by omega),
          I.now _ (h5.1 (by omega)), hl'⟩
    · by_cases h : s.2 + 1 < asks.length
      · have hl' : (res.getD (s.2 + 1) default).bd = l := by simpa [midOf, h] using hl
        exact ⟨askAt asks (s.2 + 1), res.getD (s.2 + 1) default, ok _ h, le (Corridor.spanMid s) _ (by omega) h,
          I.now _ (h5.2 h), hl'⟩
      · simp [midOf, h] at hl
  · refine List.pairwise_map.mpr ((depth_ordered (orderedReqs (v := v) h1 h2) F.pos F.child F.pre I.gap I.nb
      (res := fun i => bdF (res.getD i default).bd) fun i hi => (I.now i hi).2.1).imp fun {s s'} h t ht => ?_)
    rw [hi_midOf, lo_midOf]
    exact h t ht

/-- **One depth.** -/
theorem Inv.next (I : Inv n v rev asks solved L res) {ps : List Path}
    (h : List.Forall₂ (fun m p => IsNow n v rev m.ask p) (L.map (midOf asks.toArray res)) ps) :
    Inv n v rev asks (fun i => solved i ∨ ∃ s ∈ L, i = Corridor.spanMid s) (L.flatMap spanNext) (writeMids L ps res).val := by
  have hm : ∀ s ∈ L, Corridor.spanMid s < asks.length := fun s hs => by
    have h3 := I.gap.1 s hs
    have h4 := spanMid_mem h3.1
    omega
  have h' : List.Forall₂ (fun s p => IsNow n v rev (askAt asks (Corridor.spanMid s)) p) L ps := by
    simpa only [List.forall₂_map_left_iff, midOf_ask] using h
  have key := writeMids_val (R := fun i p => IsNow n v rev (askAt asks i) p) L ps res solved h' (fun s hs => by rw [I.size]; exact hm s hs)
    I.now
  refine ⟨key.1.trans I.size, I.gap.next, I.nb.next, ?_, fun i hi => ?_, key.2⟩
  · rintro i (hi | ⟨s, hs, rfl⟩)
    · exact I.lt i hi
    · exact hm s hs
  · rcases I.cover i hi with h1 | ⟨s, hs, h1, h2⟩
    · exact Or.inl (Or.inl h1)
    · rcases spanNext_cover h1 h2 with h3 | ⟨s', hs', h3⟩
      · exact Or.inl (Or.inr ⟨s, hs, h3⟩)
      · exact Or.inr ⟨s', List.mem_flatMap.mpr ⟨s, hs, hs'⟩, h3⟩

/-- Before the first depth. -/
theorem Inv.start (hN : 1 ≤ asks.length) (h : res.size = asks.length) :
    Inv n v rev asks (fun _ => False) [(0, asks.length - 1)] res := by
  refine ⟨h, gapSpans_start hN, fun s hs => ?_, fun _ => False.elim, fun i hi => Or.inr ⟨_, List.mem_singleton_self _, ?_⟩,
    fun _ => False.elim⟩
  · rw [List.mem_singleton.mp hs]
    exact ⟨fun h => by simp at h, fun h => by simp only at h; omega⟩
  · simp only
    omega

/-- Nothing open: all is solved. -/
theorem Inv.all (I : Inv n v rev asks solved [] res) : ∀ i < asks.length, IsNow n v rev (askAt asks i) (res.getD i default) :=
  fun i hi => I.now i ((I.cover i hi).resolve_right (by simp))

/-- `fuel` depths are enough for spans of fewer than `2 ^ fuel` asks. -/
theorem pathGo_val {S : Block C → View → Prop} {V : Lvl C} (F : Facts n v rev) (hV : SweepGood n S V.sweep) (hb : S b v)
    (h1 : ∀ a ∈ asks, AskOK n b rev a) (h2 : asks.Pairwise Ask.Le) :
    ∀ (fuel : ℕ) (L : List (ℕ × ℕ)) (res : Array Path) (solved : ℕ → Prop), Inv n v rev asks solved L res →
      (∀ s ∈ L, s.2 + 1 - s.1 < 2 ^ fuel) →
      ∀ i < asks.length, IsNow n v rev (askAt asks i) ((pathGo V b rev asks.toArray fuel L res).val.getD i default)
  | 0, L, res, solved, I, hf => by
    have hL : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun s hs => by
      have h3 := hf s hs
      have h4 := (I.gap.1 s hs).1
      simp only [pow_zero] at h3
      omega
    subst hL
    exact I.all
  | fuel + 1, L, res, solved, I, hf => by
    by_cases hL : L = []
    · subst hL
      exact I.all
    · have h3 := I.legal F h1 h2
      have h4 := I.next (hV b v hb rev _ h3.1 h3.2)
      have e : (pathGo V b rev asks.toArray (fuel + 1) L res).val = (pathGo V b rev asks.toArray fuel (L.flatMap spanNext)
          (writeMids L (V.sweep b rev (L.map (midOf asks.toArray res))).val res).val).val := by
        simp [pathGo, hL, nextSpans_val]
      rw [e]
      refine pathGo_val F hV hb h1 h2 fuel _ _ _ h4 fun s' hs' => ?_
      obtain ⟨s, hs, h5⟩ := List.mem_flatMap.mp hs'
      have h6 := (spanNext_sub (I.gap.1 s hs).1 h5).2.2.2
      have h7 := hf s hs
      rw [pow_succ] at h7
      omega

end

end V3

/-- : for a level whose steps are right, `paths` returns the canonical present paths of ordered asks. -/
theorem bisectStmt (h0 : FactsStmt) : BisectStmt := by
  intro C n S V hV b v hb rev asks h1 h2
  have F := V3.facts_of h0 (hV.frame b v hb) rev
  rcases Nat.eq_zero_or_pos asks.length with h | hN
  · rw [List.length_eq_zero_iff.mp h]
    simp [paths]
  have hne : asks ≠ [] := List.ne_nil_of_length_pos hN
  have e : (paths V b rev asks).val = (List.range asks.length).map fun i =>
      (pathGo V b rev asks.toArray (Nat.log 2 asks.length + 1) [(0, asks.length - 1)]
        (List.replicate asks.length (default : Path)).toArray).val.getD i default := by
    simp [paths, hne, V3.cellsA_val, (SqrtAlg.log2S_spec _).1]
  have key := V3.pathGo_val F hV.sweep hb h1 h2 (Nat.log 2 asks.length + 1) _ _ _
    (V3.Inv.start (n := n) (v := v) (rev := rev) (res := (List.replicate asks.length (default : Path)).toArray) hN (by simp))
    (fun s hs => by
      rw [List.mem_singleton.mp hs]
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) asks.length
      simp only
      omega)
  rw [e]
  refine List.forall₂_iff_get.mpr ⟨by simp, fun i hi hi' => ?_⟩
  have := key i hi
  rw [V3.askAt_eq hi] at this
  simpa using this

end RangeLIS.Corridor.Alg
