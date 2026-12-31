import RangeLIS.Short.GroupIntBit
import RangeLIS.Short.GroupIntList

/-!
# Short proof: lem:group-intervals, one depth

**Paper:** "At each depth … at most `≲ ν + k + Σ C_c` intervals are halved."

`BitInv`: the list at a depth; `bit_step`: one depth keeps it, its turns are right, and its time.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Ordered Screen Piece Box Turn Fits kids own cutLow cutHigh kids_length kids_pairwise mem_kids own_le_length splits_append)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Short.Pass

theorem groupN_mono {κ cφ cρ l l' k kf : ℕ} (h : l ≤ l') : groupN κ cφ cρ l k kf ≤ groupN κ cφ cρ l' k kf := by
  unfold groupN; gcongr

/-- The refused boxes of one depth, at most. -/
def refN (ω cφ k kf : ℕ) : ℕ := 120 * ω ^ 3 * (k + cφ * kf)

/-- The time of one depth for `N` intervals with `ν` breaks. -/
def bitN (n ω κ cφ cρ k kf N ν : ℕ) : ℕ :=
  (300 + 4 * L n) * ω ^ 5 * groupN κ cφ cρ N k kf + bigG (2 * (L n + L k)) ω * groupN κ cφ cρ (2 * N + ν) k kf + (16 * ω ^ 4 + 18) * N + 4 * ν + 12

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

/-- **The list** when `d` depths are left. -/
structure BitInv (C : Calc) (W : Truth) (G : GView) (u D f n N ν : ℕ) (d : ℕ) (Bs : List Bit) : Prop where
  ok : ∀ S ∈ Bs, BitOk C W G D f u n (L n + 2 - d) S
  dep : d ≤ L n
  short : ∀ S ∈ Bs, 2 * (S.b.z - S.a.z) ≤ 2 ^ d ∧ 1 ≤ d
  ord : Bs.Pairwise Bit.Before
  breaks : bitBreaks Bs ≤ ν
  len : Bs.length ≤ N

/-- The questions of the program and what comes back. -/
theorem bitT_parts (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) {N ν d : ℕ} {Bs : List Bit} (I : BitInv C W (X.group f) u D f n N ν d Bs) :
    let r := bitT (stationOf n C W K X u D f) Bs
    List.Forall₂ (fun S T => S ∈ Bs ∧ TurnOk C W (X.group f) u D f S T) Bs r.val ∧ r.val.countP RangeLIS.Curve.Turn.isSplit ≤ bitBreaks Bs + refN ω cφ (C.I.own W u D).length (C.evts W u D f) ∧
      r.cost ≤ bitN n ω κ cφ cρ (C.I.own W u D).length (C.evts W u D f) N ν := by
  classical
  set Y := stationOf n C W K X u D f with hY
  have e2 : L n + 2 - d ≤ L n + 2 := Nat.sub_le _ _
  have rg := range_ok A
  have inn : ∀ S ∈ Bs, 0 ≤ S.a.z ∧ S.b.z ≤ n := fun S hS => ⟨rg.1.trans (I.ok S hS).fst.1.fin.1, (I.ok S hS).lst.1.fin.2.trans rg.2.2⟩
  have sq : n ≤ (n + 1) ^ 2 := by nlinarith
  have rn : bitRuns Bs ≤ ν + N := by
    rw [bitRuns_eq fun S hS => splits_pos (I.ok S hS).runs ((I.ok S hS).hull A hf)]
    exact Nat.add_le_add I.breaks I.len
  have ln := I.len
  -- the boxes
  have blk : List.Forall₂ (fun S (x : Option Block) => ∀ q, x = some q → S.a.z + 1 < S.b.z) Bs (Bs.map Bit.block) := List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun S hS q hq => ((I.ok S hS).block A hf e2 hq).1)
  have U1 : ∀ q ∈ there (Bs.map Bit.block), Block.Half C W (X.group f) D f u q := fun q hq => by
    obtain ⟨S, hS, e⟩ := List.mem_map.1 (mem_there.1 hq)
    exact ((I.ok S hS).block A hf e2 e).2.2
  have U2 : Ordered ((there (Bs.map Bit.block)).map Block.B) := by
    refine List.pairwise_map.2 (List.pairwise_filterMap.2 (List.pairwise_map.2 (I.ord.imp_of_mem fun {S S'} hS hS' o q hq q' hq' => ?_)))
    rw [((I.ok S hS).block A hf e2 hq).2.1, ((I.ok S' hS').block A hf e2 hq').2.1]
    exact o
  have few1 : (there (Bs.map Bit.block)).length ≤ N := (there_length _).trans (by rw [List.length_map]; exact ln)
  obtain ⟨g1, g2, g3⟩ := groupB_spec A hf hω U1 U2 ((long_few inn I.ord blk).trans sq)
  obtain ⟨o1, o2⟩ := optT_spec (f := groupB Y) (U := Bs.map Bit.block) fun _ => ⟨g1, g3.trans (Nat.mul_le_mul_left _ (groupN_mono few1))⟩
  have o3 := optT_refused (f := groupB Y) (U := Bs.map Bit.block) fun _ => g2
  set O := (optT (groupB Y) (Bs.map Bit.block)).val with hO
  have lO : Bs.length = O.length := by rw [← o1.length_eq, List.length_map]
  -- the middle ends
  set V := List.zipWith Bit.quest Bs O with hV
  have qst : List.Forall₂ (fun S (x : Option Quest) => S ∈ Bs ∧ ∀ q, x = some q → S.a.z + 1 < S.b.z ∧ q = ⟨S.i, (S.a.z + S.b.z) / 2, (S.a.z + S.b.z) / 2, some S.a, some S.b, S.runs⟩) Bs V := by
    refine List.forall₂_iff_get.2 ⟨by simp [hV, ← lO], fun i h1 h2 => ⟨List.get_mem _ _, fun q hq => ?_⟩⟩
    simp only [hV, List.get_eq_getElem, List.getElem_zipWith] at hq ⊢
    unfold Bit.quest at hq
    split_ifs at hq with c
    exact ⟨c.1, (Option.some.inj hq).symm⟩
  have lV : V.length = Bs.length := qst.length_eq.symm
  have getV : ∀ i (h1 : i < Bs.length) (h2 : i < V.length), Bs[i] ∈ Bs ∧ ∀ q, V[i] = some q → Bs[i].a.z + 1 < Bs[i].b.z ∧ q = ⟨Bs[i].i, (Bs[i].a.z + Bs[i].b.z) / 2, (Bs[i].a.z + Bs[i].b.z) / 2, some Bs[i].a, some Bs[i].b, Bs[i].runs⟩ := fun i h1 h2 => qst.get h1 h2
  have V1 : ∀ q ∈ there V, Quest.Half C W (X.group f) D f u q ∧ q.z₁ = q.z₂ := fun q hq => by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 (mem_there.1 hq)
    obtain ⟨m, h⟩ := getV i (by omega) hi
    obtain ⟨lt, rfl⟩ := h q e
    exact ⟨(I.ok _ m).quest e2 (by omega), rfl⟩
  have V2 : (there V).Pairwise Quest.Before := by
    refine List.pairwise_filterMap.2 (List.pairwise_iff_getElem.2 fun i j hi hj ij q hq q' hq' => ?_)
    obtain ⟨m, h⟩ := getV i (by omega) hi
    obtain ⟨lt, rfl⟩ := h q hq
    obtain ⟨m', h'⟩ := getV j (by omega) hj
    obtain ⟨lt', rfl⟩ := h' q' hq'
    have o := List.pairwise_iff_getElem.1 I.ord i j (by omega) (by omega) ij
    have k1 := I.ok _ m
    have k2 := I.ok _ m'
    have oi : Bs[i].b.i ≤ Bs[j].a.i := by rw [k1.lst.2, k2.fst.2]; exact o.1
    have oz : Bs[i].b.z ≤ Bs[j].a.z := o.2
    exact ⟨o.1, by simp only; omega, _, rfl, _, rfl, oi, oz, x_mono A hf k1.lst.1 k2.fst.1 oi oz⟩
  have few2 : (there V).length ≤ N := (there_length _).trans (lV.trans_le ln)
  have few3 := quest_runs (qst.imp fun {S x} h q hq => by rw [(h.2 q hq).2])
  obtain ⟨p1, p2⟩ := pointsG_spec A hf hω V1 V2 ((long_few inn I.ord (qst.imp fun {S x} h q hq => (h.2 q hq).1)).trans sq)
  obtain ⟨m1, m2⟩ := optT_spec (f := pointsG Y) (U := V) fun _ => ⟨p1, p2.trans (Nat.mul_le_mul_left _ (groupN_mono (by omega : _ ≤ 2 * N + ν)))⟩
  set M := (optT (pointsG Y) V).val with hM
  have lM : V.length = M.length := m1.length_eq
  -- the turns
  obtain ⟨z1, z1'⟩ := zipT_spec Bit.quest Bs O
  obtain ⟨z2, z2'⟩ := zipT_spec Prod.mk O M
  obtain ⟨z3, z3'⟩ := zipT_spec Prod.mk Bs (List.zipWith Prod.mk O M)
  set Z := List.zipWith Prod.mk Bs (List.zipWith Prod.mk O M) with hZ
  have lZ : Z.length = Bs.length := by simp only [hZ, List.length_zipWith]; omega
  have val : (bitT Y Bs).val = Z.map fun x => (turnT Y x).val := by
    simp only [bitT, val_bind, val_mapL, val_traverseL, ← hO, z1, ← hV, ← hM, z2, z3, ← hZ]
  have trn : ∀ i (h : i < Bs.length), Z[i]'(by omega) = (Bs[i], O[i]'(by omega), M[i]'(by omega)) := fun i h => by simp [hZ]
  have spec : ∀ i (h : i < Bs.length), TurnOk C W (X.group f) u D f Bs[i] (turnT Y (Z[i]'(by omega))).val ∧ (turnT Y (Z[i]'(by omega))).cost ≤ 4 * Bs[i].runs.length + (16 * ω ^ 4 + 4) := fun i h => by
    rw [trn i h]
    refine turnT_spec A hf hω e2 (I.ok _ (List.getElem_mem h)) ?_ ?_
    · have := o1.get (i := i) (by rw [List.length_map]; exact h) (by omega)
      simpa using this
    · have := m1.get (i := i) (by omega) (by omega)
      simpa [hV] using this
  refine ⟨?_, ?_, ?_⟩
  · rw [val]
    refine List.forall₂_iff_get.2 ⟨by rw [List.length_map, lZ], fun i h1 h2 => ⟨List.get_mem _ _, ?_⟩⟩
    simpa using (spec i h1).1
  · refine (split_few (O := O) (T := (bitT Y Bs).val) ?_ (by rw [val, List.length_map]; omega)).trans (Nat.add_le_add_left o3 _)
    refine List.forall₂_iff_get.2 ⟨by rw [List.length_zip, val, List.length_map]; omega, fun i h1 h2 => ?_⟩
    have h1 : i < Bs.length := h1
    simp only [List.get_eq_getElem, List.getElem_zip, val, List.getElem_map, trn i h1]
    intro sp
    have pos := splits_pos (I.ok _ (List.getElem_mem h1)).runs ((I.ok _ (List.getElem_mem h1)).hull A hf)
    have a := m1.get (i := i) (by omega) (by omega)
    have c := o1.get (i := i) (by rw [List.length_map]; exact h1) (by omega)
    simp only [List.get_eq_getElem, List.getElem_map, hV, List.getElem_zipWith] at a c
    rcases a with ⟨a, -⟩ | ⟨q, r, a, -, -⟩
    · exfalso
      rw [a] at sp
      unfold turnT at sp
      simp only at sp
      split at sp
      · simp [Turn.isSplit] at sp
      · split_ifs at sp <;> simp [Turn.isSplit] at sp
    · unfold Bit.quest at a
      split_ifs at a with lt
      rcases c with ⟨-, c⟩ | ⟨q', y, -, c, -⟩
      · left
        refine constOf_none pos ?_
        unfold Bit.block at c
        rw [if_pos lt.1, Option.map_eq_none_iff] at c
        exact c
      · right; exact ⟨by rw [c]; rfl, lt.2⟩
  · have tc : (Z.map fun x => (turnT Y x).cost).sum ≤ 4 * bitRuns Bs + (16 * ω ^ 4 + 4) * Bs.length := by
      have e : Z.map (fun x => (turnT Y x).cost) = List.zipWith (fun S x => (turnT Y (S, x)).cost) Bs (List.zipWith Prod.mk O M) := by rw [hZ, List.map_zipWith]
      have le : ∀ {A : List ℕ} {B : List Bit}, List.Forall₂ (fun a (S : Bit) => a ≤ 4 * S.runs.length + (16 * ω ^ 4 + 4)) A B → A.sum ≤ 4 * bitRuns B + (16 * ω ^ 4 + 4) * B.length := by
        intro A B h
        induction h with
        | nil => simp
        | cons a _ ih =>
          simp only [bitRuns, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.mul_add] at ih ⊢; omega
      refine le (List.forall₂_iff_get.2 ⟨by rw [List.length_map, lZ], fun i h1 h2 => ?_⟩)
      simpa using (spec i h2).2
    have eq : (bitT Y Bs).cost = (Bs.length + 1) + ((optT (groupB Y) (Bs.map Bit.block)).cost + ((zipT Bit.quest Bs O).cost + ((optT (pointsG Y) V).cost + ((zipT Prod.mk O M).cost + ((zipT Prod.mk Bs (List.zipWith Prod.mk O M)).cost + ((Z.map fun x => (turnT Y x).cost).sum + Z.length + 1)))))) := by
      simp only [bitT, cost_bind, val_bind, val_mapL, cost_mapL, cost_traverseL, ← hO, z1, ← hV, ← hM, z2, z3, ← hZ]
    rw [List.length_map] at o2
    rw [lZ] at eq
    rw [eq]
    have l1 : (16 * ω ^ 4 + 4) * Bs.length ≤ (16 * ω ^ 4 + 4) * N := Nat.mul_le_mul_left _ ln
    have l2 : (16 * ω ^ 4 + 18) * N = (16 * ω ^ 4 + 4) * N + 14 * N := by ring
    have dY : depthOf Y = 2 * (L n + L (C.I.own W u D).length) := rfl
    rw [dY] at m2
    unfold bitN
    omega
end

end RangeLIS.Short.Grp
