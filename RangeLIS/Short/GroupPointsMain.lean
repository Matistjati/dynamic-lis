import RangeLIS.Short.GroupKeys

/-!
# Short proof: lem:group-points, the whole list

`pointsG_spec`: "the present values `F^f_i(z)`, the sites and the reports of all pairs are found in `≲ 1 + ℓ + ν + k + Σ P_c` time", for questions of which fewer than half of the layers are lost.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box Ordered)
open RangeLIS.Curve.High (sumL joinL joinL_spec shareL_spec)
open RangeLIS.Curve.One (byT byT_spec)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.Short.Pass

/-- The factor of the time of one list of questions: `≲ 1`. -/
def bigG (w ω : ℕ) : ℕ := (50 + 9 * w) * ω ^ 3 * bigP w ω

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

/-- All terms of all pairs, and the order in each term. -/
theorem items_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {qs : List Quest} (hqs : ∀ q ∈ qs, Quest.Half C W (X.group f) D f u q ∧ q.z₁ = q.z₂) (o : qs.Pairwise Quest.Before) :
    let Y := stationOf n C W K X u D f
    let I := qs.map fun q => (questT Y q).val
    (∀ x ∈ I.flatten, ∃ q ∈ qs, ItOk (X.group f) C W u D f q x) ∧ (∀ l ∈ I, l.Pairwise fun x y => keyOf Y x ≠ keyOf Y y) ∧ I.flatten.Pairwise fun x y => keyOf Y x = keyOf Y y → x.v.Before y.v := by
  intro Y I
  have mem : ∀ l ∈ I, ∃ q ∈ qs, l = (questT Y q).val := fun l hl => by obtain ⟨q, h1, h2⟩ := List.mem_map.1 hl; exact ⟨q, h1, h2.symm⟩
  have one : ∀ l ∈ I, l.Pairwise fun x y => keyOf Y x ≠ keyOf Y y := fun l hl => by
    obtain ⟨q, hq, rfl⟩ := mem l hl
    obtain ⟨s1, s2, -⟩ := questT_spec A hf (hqs q hq).1
    exact s2.imp_of_mem fun {x y} hx hy h e => h (key_eq A hf (s1 x hx).term (s1 y hy).term e).1
  refine ⟨fun x hx => ?_, one, List.pairwise_flatten.2 ⟨fun l hl => (one l hl).imp fun h e => absurd e h, ?_⟩⟩
  · obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
    obtain ⟨q, hq, rfl⟩ := mem l hl
    exact ⟨q, hq, (questT_spec A hf (hqs q hq).1).1 x hx⟩
  · refine List.pairwise_map.2 (o.imp_of_mem fun {q q'} hq hq' h x hx y hy _ => ?_)
    exact visit_before ((questT_spec A hf (hqs q hq).1).1 x hx) ((questT_spec A hf (hqs q' hq').1).1 y hy) (hqs q hq).2 h

open Classical in
/-- **The lists of the terms.** -/
theorem lists_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) {qs : List Quest} (hqs : ∀ q ∈ qs, Quest.Half C W (X.group f) D f u q ∧ q.z₁ = q.z₂) (o : qs.Pairwise Quest.Before) (len : qs.length ≤ (n + 1) ^ 2) :
    let Y := stationOf n C W K X u D f
    let J := (qs.map fun q => (questT Y q).val).flatten
    let r := byT (keyOf Y) (fun _ => termT Y (depthOf Y)) (depthOf Y) 0 (keyMax Y) J
    List.Forall₂ (fun x r => Says C W D f (qOf x) x r) J r.val ∧
      r.cost ≤ bigP (depthOf Y) ω * (ω * κ * (7 * (ω * ω) * (C.I.own W u D).length + cφ * (ω * ω * C.evts W u D f)) + cρ * (ω * ω * C.evts W u D f)) + sumL J (itemPrice (depthOf Y) ω κ) + (9 * depthOf Y + 1) * J.length + 1 := by
  intro Y J r
  obtain ⟨i1, i2, i3⟩ := items_spec A hf hqs o
  have V := A.parts.group f hf.1 hf.2
  obtain ⟨Pt, H⟩ := exists_chain A hf.2
  obtain ⟨P, T, hP⟩ := V.tree
  obtain ⟨d1, d2, d3⟩ := depth_ok n (C.I.own W u D).length
  have dY : depthOf Y = 2 * (L n + L (C.I.own W u D).length) := rfl
  rw [← dY] at d1 d2 d3
  -- the names of each term
  have hull : ∀ t : {j // j ∈ (X.group f).all.val}, ∃ ab : ℤ × ℤ, (∃ q ∈ qs, (P t).End q.z₁) → Hull qs (P t).toTerm ab.1 ab.2 := fun t => by
    by_cases c : ∃ q ∈ qs, (P t).End q.z₁
    · obtain ⟨a, b, h⟩ := exists_hull c; exact ⟨(a, b), fun _ => h⟩
    · exact ⟨(0, 0), fun h => absurd h c⟩
  choose ab hab using hull
  set F := Finset.univ.filter (fun t => NameHull (qs.map ptBox) (P t).toTerm (ab t).1 (ab t).2) with hF
  set price := fun t => termPrice (depthOf Y) ω κ cφ cρ (nFam (3 * (C.I.own W u D).length) Pt (P t).toTerm (ab t).1 (ab t).2) (seen W (C.slab C.I f) u D (P t).X₀ (P t).C₁) with hprice
  let key : {j // j ∈ (X.group f).all.val} → ℕ := fun t => (((P t).X₀ - Y.d) * (Y.e - Y.d + 1) + ((P t).C₀ - Y.d)).toNat
  have top : keyMax Y ≤ (n + 1) ^ 2 := by
    have r := range_ok A
    show ((C.I.e - C.I.d + 1) * (C.I.e - C.I.d + 1)).toNat ≤ _
    rw [Int.toNat_le]; push_cast; nlinarith
  have sp := byT_spec (key := keyOf Y) (g := fun _ => termT Y (depthOf Y)) (R := fun x r => Says C W D f (qOf x) x r) (B := fun k => ∑ t ∈ F.filter (fun t => key t = k), price t) (w := itemPrice (depthOf Y) ω κ) (L₀ := J) (fun k Q hs hne hk => by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil Q hne
      obtain ⟨q, hq, ix⟩ := i1 x (hs.subset hx)
      have mem : x.j ∈ (X.group f).all.val := (V.term x.j).2.1.2 (by rw [ix.term]; simp)
      have eP := hP ⟨x.j, mem⟩ x.t ix.term
      have hu := hab ⟨x.j, mem⟩ ⟨q, hq, by rw [eP]; exact ix.fin⟩
      have own : ∀ y ∈ Q, (y.j = x.j ∧ y.t = x.t) ∧ ∃ q ∈ qs, ItOk (X.group f) C W u D f q y := fun y hy => by
        obtain ⟨q', hq', iy⟩ := i1 y (hs.subset hy)
        exact ⟨key_eq A hf iy.term ix.term ((hk y hy).trans (hk x hx).symm), q', hq', iy⟩
      have pw : Q.Pairwise fun x y => x.v.Before y.v := (i3.sublist hs).imp_of_mem fun {a c} ha hc h => h ((hk a ha).trans (hk c hc).symm)
      have lQ : Q.length ≤ (n + 1) ^ 2 := (same_len i2 hs hk).trans (by rw [List.length_map]; exact len)
      have inF : (⟨x.j, mem⟩ : {j // j ∈ (X.group f).all.val}) ∈ F.filter fun t => key t = k := by
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hull_names hu⟩, ?_⟩
        rw [← hk x hx]
        show (((P ⟨x.j, mem⟩).toTerm.X₀ - Y.d) * (Y.e - Y.d + 1) + ((P ⟨x.j, mem⟩).toTerm.C₀ - Y.d)).toNat = _
        rw [eP]; rfl
      have le : price ⟨x.j, mem⟩ ≤ ∑ t ∈ F.filter (fun t => key t = k), price t := Finset.single_le_sum (f := price) (fun _ _ => Nat.zero_le _) inF
      have pe : price ⟨x.j, mem⟩ = termPrice (depthOf Y) ω κ cφ cρ (nFam (3 * (C.I.own W u D).length) Pt x.t.box (ab ⟨x.j, mem⟩).1 (ab ⟨x.j, mem⟩).2) (seen W (C.slab C.I f) u D x.t.box.X₀ x.t.box.C₁) := by
        rw [← eP]
      rw [eP] at hu
      obtain ⟨t1, t2⟩ := termT_spec A hf hω H (fun q hq => (hqs q hq).1) ix.term hu d3 (by nlinarith) hne lQ own pw
      exact ⟨t1, t2.trans (Nat.add_le_add_right (pe ▸ le) _)⟩) (depthOf Y) 0 (keyMax Y) J (List.Sublist.refl _)
    (fun x hx => by obtain ⟨q, hq, ix⟩ := i1 x hx; exact ⟨Nat.zero_le _, (key_le A hf ix.term).1⟩) (by rw [Nat.zero_add]; exact lt_of_le_of_lt top d2)
  refine ⟨sp.1, sp.2.trans ?_⟩
  have sum : ∑ k ∈ Finset.Icc 0 (keyMax Y), ∑ t ∈ F.filter (fun t => key t = k), price t ≤ ∑ t ∈ F, price t := by
    simp only [Finset.sum_filter (s := F)]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [Finset.sum_ite_eq]; split_ifs <;> simp
  have all := sum_prices A hf H (bs := qs.map ptBox) (ordered_quests o fun q hq => (hqs q hq).2) (fun c hc => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hc; exact ⟨le_rfl, le_rfl⟩) T (lo := fun t => (ab t).1) (hi := fun t => (ab t).2) (depthOf Y)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (sum.trans all) _) _) _

/-- The arithmetic of the time. -/
theorem time_sum {w ω κ cφ cρ k kf l R P : ℕ} (hω : 1 ≤ ω) (hκ : 1 ≤ κ) (hP : 1 ≤ P) :
    P * (ω * κ * (7 * (ω * ω) * k + cφ * (ω * ω * kf)) + cρ * (ω * ω * kf)) + ω ^ 3 * κ * (32 + 9 * w + 4 * P) * (l + R) + 7 ≤ (50 + 9 * w) * ω ^ 3 * P * groupN κ cφ cρ (l + R) k kf := by
  have w3 : ω * ω ≤ ω ^ 3 := by calc ω * ω = ω * ω * 1 := by ring
                                   _ ≤ ω * ω * ω := Nat.mul_le_mul_left _ hω
                                   _ = ω ^ 3 := by ring
  have o3 : 1 ≤ ω ^ 3 := Nat.one_le_pow _ _ hω
  have e : (50 + 9 * w) * ω ^ 3 * P * groupN κ cφ cρ (l + R) k kf = (50 + 9 * w) * (ω ^ 3 * P * κ) + (50 + 9 * w) * (ω ^ 3 * P * κ * (l + R)) + (50 + 9 * w) * (ω ^ 3 * P * κ * k) + (50 + 9 * w) * (ω ^ 3 * P * κ * (cφ * kf)) + (50 + 9 * w) * (ω ^ 3 * P * (cρ * kf)) := by
    unfold groupN; ring
  have a1 : P * (ω * κ * (7 * (ω * ω) * k + cφ * (ω * ω * kf)) + cρ * (ω * ω * kf)) ≤ 7 * (ω ^ 3 * P * κ * k) + ω ^ 3 * P * κ * (cφ * kf) + ω ^ 3 * P * (cρ * kf) := by
    calc _ = 7 * (ω ^ 3 * P * κ * k) + ω ^ 3 * P * κ * (cφ * kf) + ω * ω * (P * (cρ * kf)) := by ring
      _ ≤ 7 * (ω ^ 3 * P * κ * k) + ω ^ 3 * P * κ * (cφ * kf) + ω ^ 3 * (P * (cρ * kf)) := by gcongr
      _ = _ := by ring
  have a2 : ω ^ 3 * κ * (32 + 9 * w + 4 * P) * (l + R) ≤ (36 + 9 * w) * (ω ^ 3 * P * κ * (l + R)) := by
    have : 32 + 9 * w + 4 * P ≤ (36 + 9 * w) * P := by nlinarith
    calc _ ≤ ω ^ 3 * κ * ((36 + 9 * w) * P) * (l + R) := by gcongr
      _ = _ := by ring
  have a3 : 1 ≤ ω ^ 3 * P * κ := Nat.mul_pos (Nat.mul_pos o3 hP) hκ
  rw [e]
  have m : ∀ c x : ℕ, c ≤ 50 → c * x ≤ (50 + 9 * w) * x := fun c x h => Nat.mul_le_mul_right _ (by omega)
  have b1 := m 7 (ω ^ 3 * P * κ) (by omega)
  have b2 : (36 + 9 * w) * (ω ^ 3 * P * κ * (l + R)) ≤ (50 + 9 * w) * (ω ^ 3 * P * κ * (l + R)) := Nat.mul_le_mul_right _ (by omega)
  have b3 := m 7 (ω ^ 3 * P * κ * k) (by omega)
  have b4 := m 1 (ω ^ 3 * P * κ * (cφ * kf)) (by omega)
  have b5 := m 1 (ω ^ 3 * P * (cρ * kf)) (by omega)
  omega

end

end RangeLIS.Short.Grp
