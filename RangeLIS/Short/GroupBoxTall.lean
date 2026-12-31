import RangeLIS.Short.GroupBoxTerm

/-!
# Short proof: lem:group-boxes, the program for one marked high term

**`highB_spec`**; **`boxT_spec`** for every marked term.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box Ordered)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ} {P : Mk (X.group f) → Placed}

/-- **A marked high term.** -/
theorem highB_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) (hP : ∀ t, (P t).toTerm = (tvOf (X.group f) t.1).box) (t : Mk (X.group f)) (hb : (tvOf (X.group f) t.1).body = .high (lays (tvOf (X.group f) t.1))) {B : List Pre}
    (H : Boxes C W (X.group f) D f u (tvOf (X.group f) t.1) B) :
    let r := boxM (stationOf n C W K X u D f) t.1 (tvOf (X.group f) t.1) B
    (∃ Ws, TermOut C W (X.group f) u D f P t B r.val (cφ * seen W (C.slab C.I f) u D (tvOf (X.group f) t.1).box.X₀ (tvOf (X.group f) t.1).box.C₁) Ws) ∧
      r.cost ≤ 70 * ω ^ 2 * (κ * (B.length + 1) + cρ * seen W (C.slab C.I f) u D (tvOf (X.group f) t.1).box.X₀ (tvOf (X.group f) t.1).box.C₁) := by
  classical
  have ht := (mk_term A hf t.2).1
  have nn := names_ne A hf H
  obtain ⟨Pt, hPt⟩ := exists_chain A hf.2
  have dp := (depth_ok n (C.I.own W u D).length).2.2
  have hs := high_sit A hf hω hPt ht hb ⟨le_rfl, nn, le_rfl⟩ dp (by nlinarith)
  set ls := lays (tvOf (X.group f) t.1) with hls
  set φ := cφ * seen W (C.slab C.I f) u D (tvOf (X.group f) t.1).box.X₀ (tvOf (X.group f) t.1).box.C₁ with hφ
  set ρ := cρ * seen W (C.slab C.I f) u D (tvOf (X.group f) t.1).box.X₀ (tvOf (X.group f) t.1).box.C₁ with hρ
  have hQ : ls.length ≤ ω := ((term_good A hf ht).high ls hb).2.2.1
  -- the reports of the corners
  have two := fun p hp => twoT_spec A hf (H.good p hp).1 ht hb (H.good p hp).2
  have ok := fun p hp => pre_ok A hf (H.good p hp).1 ht (H.good p hp).2
  obtain ⟨N, pf, rfl⟩ : ∃ N, ∃ pf : Fin N → Pre, B = List.ofFn pf := ⟨_, list_ofFn B⟩
  have mem : ∀ i, pf i ∈ List.ofFn pf := fun i => (List.mem_ofFn' _ _).2 ⟨i, rfl⟩
  have oo := pairwise_ofFn'.1 H.ord
  set tw : Fin N → Two := fun i => (twoT t.1 (pf i)).val with htw
  have ctw := cost_traverseL_le (twoT t.1) (List.ofFn pf) (2 * ω + 2) fun p hp => (two p hp).2.1
  -- the layers
  have lay := fun q : Fin ls.length => layB_spec (hs.lay q) (P := List.ofFn tw) (fun p hp => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
      have hi := ok _ (mem i)
      rw [htw]; dsimp only; rw [(two _ (mem i)).1]
      exact ⟨hi, hi.1.names⟩)
    (fun p hp a ha => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
      have := ((two _ (mem i)).2.2.1 q).1 a ha
      rw [htw]; dsimp only; rw [(two _ (mem i)).1]; exact this)
    (fun p hp a ha => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
      have := ((two _ (mem i)).2.2.1 q).2 a ha
      rw [htw]; dsimp only; rw [(two _ (mem i)).1]; exact this)
    (pairwise_ofFn'.2 fun i j ij => by
      rw [htw]; dsimp only; rw [(two _ (mem i)).1, (two _ (mem j)).1]; exact oo i j ij)
  choose g gv ga using fun q => forall_ofFn (lay q).1
  have cl := cost_traverseL_le (layB (List.ofFn tw)) (List.ofFn fun q : Fin ls.length => layDesk K f t.1 q.1 ls[q]) (14 * (ω * κ) * (N + 1) + 2 * ρ + 8 * N + 8) fun x hx => by
    obtain ⟨q, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    have := (lay q).2.2.2
    rwa [List.length_ofFn] at this
  -- the lists of the boxes
  obtain ⟨f1, f2⟩ := foldT_ofFn (fun (a : Option (Job × Option ℤ)) r => a.bind Prod.snd :: r) (fun _ : Fin N => []) g (List.finRange ls.length)
  simp only [fold_rows] at f1
  rw [List.length_finRange] at f2
  set V : Fin N → List (Option ℤ) := fun i => (List.finRange ls.length).map fun q => (g q i).bind Prod.snd with hV
  have dc := fun i => decT_spec (ls.length / L n ^ 3) (tvOf (X.group f) t.1).box (pf i) (V i)
  have lV : ∀ i, (V i).length = ls.length := fun i => by rw [hV]; simp
  have cd := cost_traverseL_le (decT (ls.length / L n ^ 3) (tvOf (X.group f) t.1).box) (List.ofFn fun i => (pf i, V i)) (ls.length * (ls.length + 2) + 1) fun x hx => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    have := (dc i).2; rwa [lV] at this
  obtain ⟨d1, d2⟩ := desks_val K f t.1 ls 0
  simp only [Nat.zero_add] at d1
  have tr : ∀ {β : Type} (h : Fin ls.length → β), List.ofFn h = (List.finRange ls.length).map h := fun h => List.ofFn_eq_map
  have z2 := (zipT_spec Prod.mk (List.ofFn pf) (List.ofFn V)).2
  rw [List.length_ofFn] at z2 ctw cl cd
  intro r
  have hr : r = boxM (stationOf n C W K X u D f) t.1 (tvOf (X.group f) t.1) (List.ofFn pf) := rfl
  have e2 : (stationOf n C W K X u D f).K = K ∧ (stationOf n C W K X u D f).f = f ∧ (stationOf n C W K X u D f).n = n := ⟨rfl, rfl, rfl⟩
  unfold boxM at hr
  rw [hb] at hr
  dsimp only at hr
  rw [e2.1, e2.2.1, e2.2.2] at hr
  have emp : (List.ofFn pf).map (fun _ => ([] : List (Option ℤ))) = List.ofFn fun _ : Fin N => [] := by rw [List.map_ofFn]; rfl
  have etw : (List.ofFn pf).map (fun p => (twoT t.1 p).val) = List.ofFn tw := by rw [List.map_ofFn]; rfl
  have elay : (List.ofFn fun q : Fin ls.length => layDesk K f t.1 q.1 ls[q]).map (fun k => (layB (List.ofFn tw) k).val) = (List.finRange ls.length).map fun q => List.ofFn (g q) := by
    rw [tr, List.map_map]; exact List.map_congr_left fun q _ => gv q
  have edec : (List.ofFn fun i => (pf i, V i)).map (fun e => (decT (ls.length / L n ^ 3) (tvOf (X.group f) t.1).box e).val) = List.ofFn fun i => (decT (ls.length / L n ^ 3) (tvOf (X.group f) t.1).box (pf i, V i)).val := by rw [List.map_ofFn]; rfl
  have val : r.val = List.ofFn fun i => (decT (ls.length / L n ^ 3) (tvOf (X.group f) t.1).box (pf i, V i)).val := by
    rw [hr]
    simp only [val_bind, val_traverseL, val_mapL, val_lenL, d1, emp, etw, elay, f1, zipT_ofFn, edec]
  have cost : r.cost ≤ 70 * ω ^ 2 * (κ * (N + 1) + ρ) := by
    refine le_trans ?_ (high_cost hω A.size.2.2 hQ ctw cl f2 cd (e := 4 * ls.length + 4 * N + 10) le_rfl)
    rw [hr]
    simp only [cost_bind, val_bind, val_traverseL, val_mapL, val_lenL, cost_mapL, cost_lenL, d1, d2, emp, etw, elay, f1, zipT_ofFn, List.length_ofFn]
    omega
  -- the works
  have en : W.n = n := A.truth.2.1
  let jb : Fin N → ℕ → Option Job := fun i q => if h : q < ls.length then (g ⟨q, h⟩ i).map Prod.fst else none
  have jbq : ∀ i (q : Fin ls.length), jb i q.1 = (g q i).map Prod.fst := fun i q => dif_pos q.2
  have gd : ∀ i (q : Fin ls.length), ∀ y ∈ g q i, JobAt (tvOf (X.group f) t.1).box (gAt C W f u) (gAt C W f D) (ls[q].at_ W (C.slab C.I f) u) (ls[q].at_ W (C.slab C.I f) D) (pf i) y := fun i q y hy => by
    have := (ga q i).2 y hy
    rwa [show (tw i).p = pf i from (two _ (mem i)).1] at this
  refine ⟨⟨List.ofFn fun i => workOf (X.group f) (pf i) (.high t) none (jb i), forall_ofFn' fun i => ⟨rfl, ?_, Or.inr rfl, fun t' h => ?_⟩, ?_, ?_, fun γ => ?_, fun γ => ?_⟩, by rw [List.length_ofFn]; exact cost⟩
  · refine work_good A hf (H.good _ (mem i)).1 (fun h => by cases h) (fun h => by cases h) fun t' h => ?_
    obtain rfl := Kind.high.inj h
    have S := (ok _ (mem i)).1
    refine ⟨⟨_, hb⟩, fun x z h => ?_, fun γ j hj => ?_⟩
    · rw [hP]; exact ⟨⟨S.inX.1.1.trans h.1.1, h.1.2.trans S.inX.2.2⟩, S.ends.1.trans h.2.1, h.2.2.trans S.ends.2⟩
    · have hj : j ∈ jb i γ.1 := hj
      rw [jbq] at hj
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hj
      rw [hP]; exact (gd i γ y hy).1
  · obtain rfl := Kind.high.inj h
    have := (two _ (mem i)).2.2.2 (n := n) (g := fun q => (jb i q.1).isSome = true) fun q => by
      rw [jbq, Option.isSome_map]; exact (ga q i).1
    show 3 * (ls.length / L W.n ^ 3) < _
    rw [en]
    exact this.trans_le (Finset.card_le_card fun q hq => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩)
  · rw [val, List.map_ofFn]
    congr 1; funext i
    rw [(dc i).1]
    show _ = Work.out (workOf (X.group f) (pf i) (.high t) none (jb i)) _
    unfold Work.out
    show _ = if (pf i).d₁ = (pf i).d₂ ∧ ∃ ξ' : ℤ, ls.length / L W.n ^ 3 < _ ∧ ((pf i).d₁ = ξ' ∨ (P t).toTerm.X₁ < (pf i).o₁ ∨ (pf i).o₂ < (P t).toTerm.X₀) then some (pf i).d₁ else none
    refine if_congr (and_congr_right fun _ => exists_congr fun ξ => ?_) rfl rfl
    rw [hP t, en]
    refine and_congr_left fun _ => ?_
    rw [← count_univ (fun γ => (workOf (X.group f) (pf i) (.high t) none (jb i)).vote (stepOf C W (X.group f) u D f P) t γ = some ξ) (fun q => (g q i).bind Prod.snd) ξ fun q => ?_]
    · refine iff_of_eq (congrArg _ (congrArg Finset.card ?_))
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · unfold Work.vote
      show (jb i q.1).bind _ = _ ↔ _
      rw [jbq, show ((stepOf C W (X.group f) u D f P).P t).toTerm = (tvOf (X.group f) t.1).box from hP t]
      cases e : g q i with
      | none => simp
      | some y =>
        rw [Option.map_some, Option.bind_some, Option.bind_some, (gd i q y e).2]; exact Iff.rfl
  · refine (List.countP_eq_zero.2 fun w hw => ?_).trans_le (Nat.zero_le _)
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hw
    intro h
    have := (of_decide_eq_true h).1
    cases this
  · have := (lay γ).2.1
    rw [gv, count_ofFn] at this
    rw [count_ofFn]
    refine le_trans (List.countP_mono_left fun i _ h => ?_) this
    obtain ⟨j, hj, e⟩ := of_decide_eq_true h
    have hj : j ∈ jb i γ.1 := hj
    rw [jbq] at hj
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hj
    rw [hy]; simp [e]
  · have := (lay γ).2.2.1
    rw [gv, count_ofFn] at this
    rw [count_ofFn]
    refine le_trans (List.countP_mono_left fun i _ h => ?_) this
    obtain ⟨j, hj, e⟩ := of_decide_eq_true h
    have hj : j ∈ jb i γ.1 := hj
    rw [jbq] at hj
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hj
    rw [hy]; simp [e]

/-- **The boxes of one marked term.** -/
theorem boxT_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) (hP : ∀ t, (P t).toTerm = (tvOf (X.group f) t.1).box) (t : Mk (X.group f)) {B : List Pre}
    (good : ∀ p ∈ B, PreGood C W (X.group f) D f u p ∧ inT (tvOf (X.group f) t.1).box p = true) (ord : B.Pairwise After) :
    let r := boxT (stationOf n C W K X u D f) t.1 (tvOf (X.group f) t.1) B
    (∃ Ws, TermOut C W (X.group f) u D f P t B r.val (cφ * seen W (C.slab C.I f) u D (tvOf (X.group f) t.1).box.X₀ (tvOf (X.group f) t.1).box.C₁) Ws) ∧
      r.cost ≤ 70 * ω ^ 2 * (κ * (B.length + 1) + cρ * seen W (C.slab C.I f) u D (tvOf (X.group f) t.1).box.X₀ (tvOf (X.group f) t.1).box.C₁) := by
  intro r
  have hr : r = boxT (stationOf n C W K X u D f) t.1 (tvOf (X.group f) t.1) B := rfl
  unfold boxT at hr
  by_cases ne : B = []
  · subst ne
    rw [hr]
    exact ⟨⟨[], .nil, rfl, by simp, fun _ => by simp, fun _ => by simp⟩, by simp⟩
  rw [if_neg (by simpa using ne)] at hr
  have H : Boxes C W (X.group f) D f u (tvOf (X.group f) t.1) B := ⟨ne, good, ord⟩
  rw [hr]
  cases hb : (tvOf (X.group f) t.1).body with
  | ord s =>
    obtain ⟨h1, h2⟩ := ordB_spec A hf t hb H (P := P)
    refine ⟨h1, h2.trans ?_⟩
    have w0 : 1 ≤ ω ^ 2 := Nat.one_le_pow _ _ hω
    have x := Nat.le_mul_of_pos_left (κ * (B.length + 1) + cρ * seen W (C.slab C.I f) u D (tvOf (X.group f) t.1).box.X₀ (tvOf (X.group f) t.1).box.C₁) w0
    have e : 4 * κ * (B.length + 1) = 4 * (κ * (B.length + 1)) := by ring
    rw [e, Nat.mul_assoc]; omega
  | high ls => exact highB_spec A hf hω hP t (high_lays hb).1 H

end

end RangeLIS.Short.Grp
