import RangeLIS.Curve.GCall

/-!
# One group: `callT` builds a right call

**Paper:** `lem:group-points`.

`called`: the arrays for a right list of requests; `callT_cost`: what they cost.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.High (sumL sumL_nil sumL_cons sumL_le sumL_const low)
open RangeLIS.Curve.Pass (Probe)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (last last_cost_le last_iff last_range Down wide_spec)

variable {σ τ α : Type} {N : Nums} {V : View σ τ} {G : Stand σ τ} {Φ : Family} {M : Mat} {n k r q miss κ B : ℕ} {L : List Probe}

theorem forall_get {β : Type} {R : α → β → Prop} : ∀ {L : List α} {A : List β}, List.Forall₂ R L A → ∀ {i : ℕ} {a : α}, L[i]? = some a → ∃ b, A[i]? = some b ∧ R a b
  | x :: _, y :: _, .cons h _, 0, a, e => ⟨y, rfl, by
      have : x = a := by simpa using e
      rw [← this]; exact h⟩
  | _, _, .cons _ h, i + 1, a, e => forall_get h (i := i) (a := a) (by simpa using e)

theorem forall_right {β : Type} {R : α → β → Prop} : ∀ {L : List α} {A : List β}, List.Forall₂ R L A → ∀ b ∈ A, ∃ a ∈ L, R a b
  | _, _, .cons h h', b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, a1, a2⟩ := forall_right h' b hb
      exact ⟨a, List.mem_cons_of_mem _ a1, a2⟩

/-- The exits of right requests are in the group. -/
theorem Base.exits (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) : ∀ j ∈ L.map Probe.j, V.d ≤ j ∧ j ≤ V.e := fun j hj => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hj
  have a := hL.asked p hp
  have c := hB.family.clip p.i p.i a.name.1 le_rfl a.name.2
  have := a.pair
  rw [hB.ends.1, hB.ends.2]; omega

theorem Listed.exits_up (hL : Listed Φ M L) : (L.map Probe.j).Pairwise (· ≤ ·) := List.pairwise_map.2 (hL.order.imp fun h => h.2)

/-- The requests of a cell are an interval, from its first request to the end that is found by bisection. -/
theorem endOf_spec {J : Array Probe} (up : ∀ i i' : ℕ, i ≤ i' → i' < J.size → (J.getD i ⟨0, 0, 0, 0, []⟩).j ≤ (J.getD i' ⟨0, 0, 0, 0, []⟩).j) {D : CellS σ τ} {a : ℕ} (ha : a < J.size)
    (first : ∀ i : ℕ, i < J.size → exit (J.getD i ⟨0, 0, 0, 0, []⟩).j D.box = true → a ≤ i) (at_ : exit (J.getD a ⟨0, 0, 0, 0, []⟩).j D.box = true) :
    (a : ℤ) < endOf J D ∧ endOf J D ≤ J.size ∧ ∀ i : ℕ, i < J.size → (a ≤ i ∧ (i : ℤ) < endOf J D ↔ exit (J.getD i ⟨0, 0, 0, 0, []⟩).j D.box = true) := by
  have dn : Down 0 ((J.size : ℤ) - 1) fun i => (return decide ((J.getD i.toNat ⟨0, 0, 0, 0, []⟩).j ≤ D.box.c₂) : Steps Bool) := fun i i' h1 h2 h3 h => by
    simp only [val_pure, decide_eq_true_eq] at h ⊢
    exact (up i.toNat i'.toNat (by omega) (by omega)).trans h
  have key : ∀ i : ℕ, i < J.size → ((J.getD i ⟨0, 0, 0, 0, []⟩).j ≤ D.box.c₂ ↔ (i : ℤ) < endOf J D) := fun i hi => by
    have := last_iff dn (i := i) (by omega) (by omega)
    simp only [val_pure, decide_eq_true_eq, Int.toNat_natCast] at this
    rw [this, endOf]; omega
  have rg := last_range (fun i => (return decide ((J.getD i.toNat ⟨0, 0, 0, 0, []⟩).j ≤ D.box.c₂) : Steps Bool)) (lo := 0) (hi := (J.size : ℤ) - 1) (by omega)
  refine ⟨(key a ha).1 (exit_iff.1 at_).2, by unfold endOf; omega, fun i hi => ⟨fun ⟨h1, h2⟩ => exit_iff.2 ⟨(exit_iff.1 at_).1.trans (up a i h1 hi), (key i hi).2 h2⟩, fun h => ⟨first i hi h, (key i hi).1 (exit_iff.1 h).2⟩⟩⟩

theorem called (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) :
    let c := (callT N V L).val
    Called N G Φ n r L c.1 c.2 ((walkT V.high CellS.box 0 [] none 0 (L.map Probe.j)).val.1.map Prod.fst) := by
  intro c
  have hv := hB.view
  have ex := hB.exits hL
  have up := hL.exits_up
  obtain ⟨cw, W⟩ := walkGood
  have few := fun j hj => hv.few j (ex j hj).1 (ex j hj).2
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := W (CellS σ τ) V.high CellS.box G.cells r κ (L.map Probe.j) up fun j hj =>
    ⟨(hv.high j (ex j hj).1 (ex j hj).2).1, (hv.high j (ex j hj).1 (ex j hj).2).2, by rw [(hv.high j (ex j hj).1 (ex j hj).2).1]; exact (few j hj).1⟩
  obtain ⟨o1, -, -, o4, o5, -⟩ := W (LowS τ) V.low LowS.box G.lows r κ (L.map Probe.j) up fun j hj =>
    ⟨(hv.low j (ex j hj).1 (ex j hj).2).1, (hv.low j (ex j hj).1 (ex j hj).2).2, by rw [(hv.low j (ex j hj).1 (ex j hj).2).1]; exact (few j hj).2⟩
  have cv : c = _ := callT_val N V L
  set H := walkT V.high CellS.box 0 [] none 0 (L.map Probe.j) with hH
  set O := walkT V.low LowS.box 0 [] none 0 (L.map Probe.j) with hO
  have inG : ∀ x ∈ H.val.1, x.1 ∈ G.cells := fun x hx => ((h2 x.1).1 (List.mem_map_of_mem hx)).1
  have lays : ∀ x ∈ H.val.1, x.1.layers.length ≤ r := fun x hx => (hv.layers x.1 (inG x hx)).2
  have sv := (seenT_spec (J := L.toArray) (H := H.val.1) lays).1
  rw [sv] at cv
  set A := layersOf (endOf L.toArray) 0 H.val.1 with hA
  have reqd : ∀ i : ℕ, i < L.length → L[i]? = some (c.1.req i) := fun i hi => by
    rw [cv]; simp [Call.req, hi]
  have getd : ∀ i : ℕ, i < L.length → L.toArray.getD i ⟨0, 0, 0, 0, []⟩ = c.1.req i := fun i hi => by rw [cv]; simp [Call.req]
  have mem : ∀ i : ℕ, i < L.length → c.1.req i ∈ L := fun i hi => List.mem_of_getElem? (reqd i hi)
  have ups : ∀ i i' : ℕ, i ≤ i' → i' < L.length → (c.1.req i).j ≤ (c.1.req i').j := fun i i' h1 h2 => by
    have a := reqd i (by omega)
    have b := reqd i' h2
    rcases h1.lt_or_eq with h | rfl
    · obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.1 a
      obtain ⟨_, b⟩ := List.getElem?_eq_some_iff.1 b
      have := List.pairwise_iff_getElem.1 hL.order i i' (by omega) h2 h
      rw [← a, ← b]; exact this.2
    · exact le_rfl
  have cA : c.1.A = A.toArray := by rw [cv]
  have cO : c.1.O = (O.val.1.map Prod.fst).toArray := by rw [cv]
  have cS : c.1.S = O.val.2.toArray := by rw [cv]
  have ct : c.2 = (mostT H.val.2).val := by rw [cv]
  have cg : c.1.g = (DynLIS.CubeBlock.K3.wide (max A.length (O.val.1.map Prod.fst).length)).val.1 := by rw [cv]
  have cK : c.1.K = (L.map fun p => (mergeT p.runs).val.toArray).toArray := by rw [cv]
  have cJ : c.1.J = L.toArray := by rw [cv]
  have cd' : c.1.d = N.d := by rw [cv]
  clear_value c
  have lenA : A.length = sumL (H.val.1.map Prod.fst) fun D => D.layers.length := by
    have := layersOf_count (e := endOf L.toArray) (fun _ => true) H.val.1 0
    simpa using this
  have most := mostT_spec (r := r) (s := r) H.val.2 fun N hN => by
    obtain ⟨j, hj, h, -⟩ := forall_right h4 N hN
    refine ⟨by rw [← List.length_map (f := Prod.snd), h.length_eq]; exact (few j hj).1, fun x hx => ?_⟩
    have : x.2 ∈ G.cells.filter fun x => exit j x.box := h.mem_iff.1 (List.mem_map_of_mem hx)
    exact (hv.layers _ (List.mem_filter.1 this).1).2
  have jsl : ∀ i : ℕ, i < L.length → (L.map Probe.j)[i]? = some (c.1.req i).j := fun i hi => by rw [List.getElem?_map, reqd i hi]; rfl
  have atA : ∀ (v : ℕ) Y, c.1.A[v]? = some Y → Y ∈ A := fun v Y h => by rw [cA] at h; exact List.mem_of_getElem? (by simpa using h)
  constructor
  · rw [cJ]; simp
  · exact cd'
  · intro i i1 i2
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le i1
    exact reqd m (by omega)
  · -- names and corrections
    intro i i1 i2
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le i1
    have hm : m < L.length := by rw [cJ] at i2; simpa using i2
    have as := hL.asked _ (mem m hm)
    refine ⟨as.name, (mergeT (c.1.req m).runs).val, ?_, ?_, ?_⟩
    · have := reqd m hm
      simp only [Call.corr, Int.toNat_natCast, cK, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, this, Option.map_some, Option.getD_some]
    · obtain ⟨⟨m1, m2⟩, -⟩ := mergeT_spec _ rfl as.runs
      refine ⟨splits_congr (fun x x1 x2 => ?_) m1, m2⟩
      have := as.sites.1
      have e : ∀ F : Mat, low Φ.l Φ.Λ F (c.1.req m).i x = F (c.1.req m).i x := fun F => by unfold low; rw [if_neg (by omega)]
      rw [e, Family.old, e]; rfl
    · obtain ⟨⟨m1, -⟩, -⟩ := mergeT_spec _ rfl as.runs
      have a := as.sites
      have b := hB.family.small
      have d := hB.family.clip _ _ as.name.1 le_rfl as.name.2
      have := splits_short (by omega) m1
      omega
  · exact h1
  · rw [cA]; exact layersOf_lay _ _
  · intro v Y h
    obtain ⟨x, -, -, x2, -, -, x3, x4⟩ := layersOf_mem (atA v Y h)
    exact ⟨x.1, by rw [List.getElem?_map]; simpa using congrArg (Option.map Prod.fst) x2, x3, x4⟩
  · intro v D h
    rw [List.getElem?_map] at h
    obtain ⟨x, x1, rfl⟩ := Option.map_eq_some_iff.1 h
    have := layersOf_cell (e := endOf L.toArray) (k := 0) x1
    rw [cA]; simpa using this
  · rintro D hD ⟨p, hp, h⟩
    exact (h2 D).2 ⟨hD, p.j, List.mem_map_of_mem hp, h⟩
  · -- the interval of the requests of a cell
    intro v Y h
    obtain ⟨x, x0, -, x2, x3, x4, x5, -⟩ := layersOf_mem (atA v Y h)
    obtain ⟨y1, y2⟩ := h3 x x0
    obtain ⟨-, j, hj, hx⟩ := (h2 x.1).1 (List.mem_map_of_mem x0)
    obtain ⟨m, hm⟩ := List.getElem?_of_mem hj
    have m1 := (y2 m j hm).1 hx
    have m2 : m < L.length := by have := (List.getElem?_eq_some_iff.1 hm).1; simpa using this
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le y1
    have a1 : a < L.length := by omega
    have Js : L.toArray.size = L.length := by simp
    obtain ⟨z1, z2, z3⟩ := endOf_spec (J := L.toArray) (D := x.1) (a := a) (fun i i' i1 i2 => by rw [getd i (by omega), getd i' (by omega)]; exact ups i i' i1 (by omega)) (by omega)
      (fun i i1 i2 => by rw [getd i (by omega)] at i2; have := (y2 i _ (jsl i (by omega))).1 i2; omega) (by rw [getd a a1]; exact (y2 a _ (jsl a a1)).2 ha.symm)
    rw [x3, x4, x5]
    refine ⟨y1, by omega, by omega, fun i i1 i2 => ?_⟩
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le i1
    have := z3 m (by omega)
    rw [getd m (by omega), exit_iff] at this
    rw [← this]; omega
  · -- the number of layers at one exit
    intro p hp
    obtain ⟨m, hm⟩ := List.getElem?_of_mem hp
    obtain ⟨N', n1, n2, -⟩ := forall_get h4 (i := m) (a := p.j) (by rw [List.getElem?_map, hm]; rfl)
    have e := layersOf_count (e := endOf L.toArray) (fun z => exit p.j z) H.val.1 0
    rw [cA, ct, List.toList_toArray, e]
    refine (sumL_subperm (subperm_filter h1 _) _).trans ?_
    have : (sumL (G.cells.filter fun D => exit p.j D.box) fun D => D.layers.length) = sumL N' fun x => x.2.layers.length := by
      have e := High.sumL_map (h := Prod.snd) (l := N') (f := fun D : CellS σ τ => D.layers.length)
      rw [← e]
      exact ((n2.map fun D => D.layers.length).sum_eq).symm
    rw [this]
    exact most.1 N' (List.mem_of_getElem? n1)
  · rw [ct]; exact most.2.1
  · rw [cO]; exact o1
  · intro i i1 i2
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le i1
    obtain ⟨N', n1, n2, n3⟩ := forall_get o4 (jsl m (by omega))
    have e : c.1.S.getD (m : ℤ).toNat [] = N' := by
      simp only [Int.toNat_natCast, cS, Array.getD_eq_getD_getElem?, List.getElem?_toArray, n1, Option.getD_some]
    rw [e]
    exact ⟨n2, fun q hq => by rw [cO]; simpa using n3 q hq⟩
  · intro i i1 i2
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le i1
    obtain ⟨N', n1, -⟩ := forall_get o4 (jsl m (by omega))
    have e : c.1.S.getD (m : ℤ).toNat [] = N' := by
      simp only [Int.toNat_natCast, cS, Array.getD_eq_getD_getElem?, List.getElem?_toArray, n1, Option.getD_some]
    rw [e]
    exact walk_names V.low LowS.box _ 0 [] none 0 .nil (by simp) N' (List.mem_of_getElem? n1)
  · obtain ⟨w1, w2, w3, -⟩ := wide_spec (max A.length (O.val.1.map Prod.fst).length)
    have e1 : c.1.A.size = A.length := by rw [cA]; simp
    have e2 : c.1.O.size = (O.val.1.map Prod.fst).length := by rw [cO]; simp
    rw [e1, e2, cg]
    have : ((max A.length (O.val.1.map Prod.fst).length : ℕ) : ℤ) < ((2 ^ (DynLIS.CubeBlock.K3.wide (max A.length (O.val.1.map Prod.fst).length)).val.1 : ℕ) : ℤ) := by push_cast at w1 ⊢; rw [← w2]; omega
    have := Int.ofNat_lt.1 this
    exact ⟨(le_max_left _ _).trans_lt this, (le_max_right _ _).trans_lt this, w3⟩
  · have e1 : c.1.A.size = A.length := by rw [cA]; simp
    have e2 : c.1.O.size = O.val.1.length := by rw [cO]; simp
    rw [e1, e2, lenA]
    rw [List.length_map] at h5 o5
    refine ⟨?_, o5⟩
    calc _ ≤ sumL (H.val.1.map Prod.fst) fun _ => r := sumL_le fun D hD => (hv.layers D ((h2 D).1 hD).1).2
      _ = H.val.1.length * r := by rw [sumL_const, List.length_map]
      _ ≤ r * L.length * r := Nat.mul_le_mul_right _ h5
      _ = r * r * L.length := by ring

end RangeLIS.Curve.One
