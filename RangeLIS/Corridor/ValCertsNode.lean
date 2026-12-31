module

public import RangeLIS.Corridor.ValCertsList

/-!
# Certificates at a node (`NodeCertsStmt`)

`certGo` goes through the children. Before child `t` the pairs of paths have lost their first `t` boundaries, and a flag says whether the
boxes in the children before `t` were certified. The boxes of ordered pairs are good and ordered, so `screen` may be asked.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V5

open Steps

variable {B : Type} {n : ℕ}

/-- `PairOK` for `k` children. -/
def PairK (n k : ℕ) (p : List ℕ × List ℕ) : Prop :=
  p.1.length = k + 1 ∧ p.2.length = k + 1 ∧ (∀ t < k, bdF p.1 t ≤ bdF p.1 (t + 1) ∧ bdF p.2 t ≤ bdF p.2 (t + 1)) ∧
    ∀ t ≤ k, bdF p.1 t ≤ bdF p.2 t ∧ bdF p.2 t ≤ n

/-- A list of pairs that `certs` may be given, for `k` children. -/
def PairsK (n k : ℕ) (ps : List (List ℕ × List ℕ)) : Prop :=
  (∀ p ∈ ps, PairK n k p) ∧ ps.Pairwise fun p p' => ∀ t ≤ k, bdF p.2 t ≤ bdF p'.1 t

/-- A list of boxes that `screen` may be given. -/
def BoxesOK (n : ℕ) (qs : List Box) : Prop := (∀ q ∈ qs, q.Good ∧ q.z1 ≤ n) ∧ qs.Pairwise Box.Before

/-- The box between two paths in child `t`. -/
def boxAt (p : List ℕ × List ℕ) (t : ℕ) : Box := ⟨bdF p.1 t, bdF p.2 t, bdF p.1 (t + 1), bdF p.2 (t + 1)⟩

theorem bdF_tail2 (p : List ℕ × List ℕ) (t : ℕ) :
    bdF (tail2 p).1 t = bdF p.1 (t + 1) ∧ bdF (tail2 p).2 t = bdF p.2 (t + 1) := by
  obtain ⟨p, q⟩ := p
  cases p <;> cases q <;> simp [tail2, bdF]

theorem boxAt_tail2 (p : List ℕ × List ℕ) (t : ℕ) : boxAt (tail2 p) t = boxAt p (t + 1) := by
  simp only [boxAt, (bdF_tail2 p _).1, (bdF_tail2 p _).2]

theorem boxOf_eq {k : ℕ} {p : List ℕ × List ℕ} (h : PairK n (k + 1) p) : boxOf p = boxAt p 0 := by
  obtain ⟨p, q⟩ := p
  obtain ⟨h1, h2, -⟩ := h
  match p, q, h1, h2 with
  | _ :: _ :: _, _ :: _ :: _, _, _ => rfl

theorem PairK.tail {k : ℕ} {p : List ℕ × List ℕ} (h : PairK n (k + 1) p) : PairK n k (tail2 p) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨p, q⟩ := p; cases p <;> simp_all [tail2]
  · obtain ⟨p, q⟩ := p; cases q <;> simp_all [tail2]
  · simp only [(bdF_tail2 p _).1, (bdF_tail2 p _).2]; exact h3 (t + 1) (by omega)
  · simp only [(bdF_tail2 p _).1, (bdF_tail2 p _).2]; exact h4 (t + 1) (by omega)

theorem PairsK.sublist {k : ℕ} {ps qs : List (List ℕ × List ℕ)} (h : PairsK n k ps) (hs : qs.Sublist ps) : PairsK n k qs :=
  ⟨fun p hp => h.1 p (hs.subset hp), h.2.sublist hs⟩

theorem PairsK.tail {k : ℕ} {ps : List (List ℕ × List ℕ)} (h : PairsK n (k + 1) ps) : PairsK n k (ps.map tail2) := by
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact (h.1 p hp).tail
  · rw [List.pairwise_map]
    refine h.2.imp fun {p p'} hr t ht => ?_
    rw [(bdF_tail2 p t).2, (bdF_tail2 p' t).1]
    exact hr (t + 1) (by omega)

/-- The boxes of ordered pairs in the first child. -/
theorem PairsK.boxes {k : ℕ} {ps : List (List ℕ × List ℕ)} (h : PairsK n (k + 1) ps) : BoxesOK n (ps.map boxOf) := by
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hp := h.1 p hp
    rw [boxOf_eq hp]
    obtain ⟨-, -, h3, h4⟩ := hp
    exact ⟨⟨(h4 0 (by omega)).1, (h4 1 (by omega)).1, (h3 0 (by omega)).1, (h3 0 (by omega)).2⟩, (h4 1 (by omega)).2⟩
  · rw [List.pairwise_map]
    refine h.2.imp_of_mem fun {p p'} hp hp' hr => ?_
    rw [boxOf_eq (h.1 p hp), boxOf_eq (h.1 p' hp')]
    exact ⟨hr 0 (by omega), hr 1 (by omega)⟩

/-! ### One child -/

/-- What `certGo` hands to the next child: `vs` are the answers of this one. -/
def certNext (ts : List ((List ℕ × List ℕ) × Bool)) (vs : List (Option ℤ)) : List ((List ℕ × List ℕ) × Bool) :=
  (ts.zip vs).map fun t => (tail2 t.1.1, t.1.2 && t.2.isSome)

theorem certGo_nil (O : Ops B) (rev : Bool) (ts : List ((List ℕ × List ℕ) × Bool)) : (certGo O rev [] ts).val = ts.map Prod.snd := by
  simp [certGo]

theorem certGo_cons (O : Ops B) (rev : Bool) (c : B) (cs : List B) (ts : List ((List ℕ × List ℕ) × Bool)) :
    (certGo O rev (c :: cs) ts).val =
      (certGo O rev cs (certNext ts (O.screen c rev ((ts.map Prod.fst).map boxOf)).val)).val := by
  simp only [certGo, val_bind, val_mapL, zipL_val, List.map_map]; rfl

theorem certNext_fst (ts : List ((List ℕ × List ℕ) × Bool)) (vs : List (Option ℤ)) :
    ((certNext ts vs).map Prod.fst).Sublist ((ts.map Prod.fst).map tail2) := by
  induction ts generalizing vs with
  | nil => simp [certNext]
  | cons t ts ih =>
    cases vs with
    | nil => simp [certNext]
    | cons v vs => simpa [certNext] using ih vs

theorem PairsK.next {k : ℕ} {ts : List ((List ℕ × List ℕ) × Bool)} (h : PairsK n (k + 1) (ts.map Prod.fst)) (vs : List (Option ℤ)) :
    PairsK n k ((certNext ts vs).map Prod.fst) := h.tail.sublist (certNext_fst ts vs)

/-! ### All children -/

/-- `screen` at a block is right about the function `E` on good ordered boxes. -/
def ScrOK (n : ℕ) (O : Ops B) (rev : Bool) (c : B) (E : ℕ → ℕ → ℤ) : Prop :=
  ∀ qs, BoxesOK n qs → List.Forall₂ (fun q o => ∀ e, o = some e → Const E q e) qs (O.screen c rev qs).val

theorem certGo_spec (O : Ops B) (rev : Bool) : ∀ (cs : List B) (E : ℕ → ℕ → ℕ → ℤ) (ts : List ((List ℕ × List ℕ) × Bool)),
    (∀ t (h : t < cs.length), ScrOK n O rev cs[t] (E t)) → PairsK n cs.length (ts.map Prod.fst) →
    List.Forall₂ (fun t c => c = true → t.2 = true ∧ ∀ i < cs.length, ∃ e, Const (E i) (boxAt t.1 i) e) ts (certGo O rev cs ts).val
  | [], E, ts, _, _ => by
    rw [certGo_nil, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun t _ h => ⟨h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | c :: cs, E, ts, hE, hts => by
    have h1 := hE 0 (Nat.succ_pos _) _ hts.boxes
    rw [List.getElem_cons_zero, List.map_map, List.forall₂_map_left_iff] at h1
    have h2 := certGo_spec O rev cs (fun t => E (t + 1)) (certNext ts (O.screen c rev ((ts.map Prod.fst).map boxOf)).val)
      (fun t ht => hE (t + 1) (Nat.succ_lt_succ ht)) (hts.next _)
    rw [certGo_cons]
    rw [List.map_map] at h2 ⊢
    -- keep the membership, which says that the first box is `boxAt … 0`
    have h3 : List.Forall₂ (fun t o => PairK n (cs.length + 1) t.1 ∧ ∀ e, o = some e → Const (E 0) (boxOf t.1) e) ts
        (O.screen c rev (ts.map (boxOf ∘ Prod.fst))).val := by
      refine List.forall₂_iff_get.mpr ⟨h1.length_eq, fun i hi hi' => ⟨?_, h1.get hi hi'⟩⟩
      exact hts.1 _ (List.mem_map_of_mem (List.get_mem ts ⟨i, hi⟩))
    refine forall₂_zip _ (fun t o r hR hQ hr => ?_) h3 h2
    obtain ⟨hp, hR⟩ := hR
    obtain ⟨h4, h5⟩ := hQ hr
    rw [Bool.and_eq_true] at h4
    refine ⟨h4.1, fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h4.2
      exact ⟨e, boxOf_eq hp ▸ hR e he⟩
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨e, he⟩ := h5 i (by simpa using hi)
      exact ⟨e, by rwa [boxAt_tail2] at he⟩

theorem nodeCerts_val (O : Ops B) (b : Node B) (rev : Bool) (ps : List (List ℕ × List ℕ)) :
    (nodeCerts O b rev ps).val = (certGo O rev (kidsD b rev).val (ps.map fun p => (p, true))).val := by
  simp [nodeCerts]

theorem map_fst_flag (ps : List (List ℕ × List ℕ)) : (ps.map fun p => (p, true)).map Prod.fst = ps := by
  rw [List.map_map]; exact List.map_id ps

end RangeLIS.Corridor.Alg.V5

namespace RangeLIS.Corridor.Alg

open V5 in
theorem nodeCertsStmt (_h0 : FactsStmt) (h1 : KidsStmt) : NodeCertsStmt := by
  intro B n S O hO b v hb rev ps hps hord
  obtain ⟨hl, hk⟩ := h1 B n S b v hb rev
  have h := certGo_spec (n := n) O rev (kidsD b rev).val (fun t x z => v.A n rev t x z - v.A₀ n rev t x z) (ps.map fun p => (p, true))
    (fun t ht qs hqs => by
      obtain ⟨u, hu, -, ⟨e1, e2⟩, -⟩ := hk t ht
      rw [e1, e2]
      exact hO _ u hu rev qs hqs.1 hqs.2)
    (by rw [map_fst_flag, hl]; exact ⟨hps, hord⟩)
  rw [hl, ← nodeCerts_val, List.forall₂_map_left_iff] at h
  exact h.imp fun p c hc hc' => (hc hc').2

end RangeLIS.Corridor.Alg
