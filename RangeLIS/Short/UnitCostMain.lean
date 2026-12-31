import RangeLIS.Short.UnitCostState

/-!
# Short proof, **the costs of a group**: the clauses `birth` and `run` of `GroupClaims`

**Paper:** `lem:units` (d), `lem:structure-time`, `lem:prices`.

**`group_cost`**: for every right life of a group, and every prefix of its commands: the birth costs at most `K ω L^κ (1 + m + g |src|)`, the commands `K ω L^κ (N S + q g² S ⌊(m+N)/S²⌋)`, all weights of new terms, all births of units, all walks, sortings and names included.  The factor `ω`: a new unit reads the list of its terms.  The exponent has the summand `b`, because the events of a unit are at most `n^b`, and they are sorted.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeOuter (lg)

variable {b h k u t τ D D' ω K Λ X e₀ : ℕ} {W : Truth} {r : Life} {E : Env} {G : Given} {A : Makers} {P : Part}

namespace Pay

/-! ### The birth -/

/-- The units of a new tree have only been born. -/
theorem build_new : ∀ (f : ℕ) (d e : ℤ) (Z : List PaperText.Below.Pt), ∀ P ∈ (build G D f d e Z).parts, P = ⟨P.kind, P.G, [], 0, none⟩ ∧ (P.kind = .leaf ∨ P.kind = .cross)
  | 0, d, e, Z, P, hP => by rw [List.mem_singleton.1 hP]; exact ⟨rfl, Or.inl rfl⟩
  | f + 1, d, e, Z, P, hP => by
    unfold build at hP
    split_ifs at hP
    · rw [List.mem_singleton.1 hP]; exact ⟨rfl, Or.inl rfl⟩
    · rcases List.mem_cons.1 hP with rfl | hP
      · exact ⟨rfl, Or.inr rfl⟩
      · rcases List.mem_append.1 hP with hP | hP
        · exact build_new f _ _ _ P hP
        · exact build_new f _ _ _ P hP

theorem new_money (h : P = ⟨P.kind, P.G, [], 0, none⟩) (q : ¬ (P.kind = .fixTrans ∨ P.kind = .fixLeg)) : money A X P = Part.keys (birthX X) P := by
  have hs : P.sus = none := by rw [h]
  have hc : P.cs = [] := by rw [h]
  rw [keys_none hs]
  unfold money birthX
  rw [hs, hc, run_nil, if_neg q]; show _ + 2 * 0 + X * 0 + 0 = _; ring

/-- At the birth everything paid is births. -/
theorem val_birth (r : Life) (D : ℕ) : Val A X (State.birth r.G) = keys (birthX X) ((State.birth r.G).jobs D) := by
  rw [jobs_keys]
  unfold Val
  have t : (State.birth r.G).tree.sum (money A X) = (State.birth r.G).tree.sum (Part.keys (birthX X)) := by
    unfold Tree.sum
    refine congrArg _ (List.map_congr_left fun P hP => ?_)
    obtain ⟨a, c⟩ := build_new _ _ _ _ P hP
    exact new_money a (by rcases c with c | c <;> rw [c] <;> simp)
  have s : (State.birth r.G).start.toList.map (money A X) = (State.birth r.G).start.toList.map (Part.keys (birthX X)) := by
    refine List.map_congr_left fun P hP => ?_
    have hP := Option.mem_toList.1 hP
    unfold State.birth at hP; dsimp only at hP
    split_ifs at hP
    cases hP
    unfold startOf; split_ifs
    · exact new_money rfl (by simp)
    · exact new_money rfl (by simp)
  rw [t, s]; rfl

theorem cred_birth (c m : ℕ) (r : Life) : Cred c m (State.birth r.G) = 0 := by
  have z : ∀ P : Part, P.k = 0 → credit c m P = 0 := fun P h => by unfold credit; rw [h, Nat.mul_zero]
  unfold Cred
  have t : (State.birth r.G).tree.sum (credit c m) = 0 := by
    unfold Tree.sum
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
    exact z P (by rw [(build_new _ _ _ _ P hP).1])
  have s : ((State.birth r.G).start.toList.map (credit c m)).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
    have hP := Option.mem_toList.1 hP
    unfold State.birth at hP; dsimp only at hP
    split_ifs at hP
    cases hP; exact z _ (by unfold startOf; split_ifs <;> rfl)
  rw [t, s]

/-- **The birth of the group**, with the weights of all terms. -/
theorem birth_cost (R : Ready A W E ω K h r) (hΛ : Sorts W Λ) (hX : Rates (2 * ω) K Λ X e₀) : r.gbirth (groupWith ruleOf A) ≤ 2 * Val A X (State.birth r.G) := by
  have hr := R.ok.right
  obtain ⟨fT, fS⟩ := all_fair R (Nat.zero_le _)
  have ok := clk_ok R (Nat.zero_le _)
  have lab := hr.place.labels
  have few : r.G.Z.length ≤ W.n := by
    have := pts_few (J := r.G.I) (D := r.G.I.D₀) R.ok.truth lab.2.1
    rw [show r.G.Z = _ from hr.list]; omega
  -- the steps
  have c1 := build_cost (A := A) (ω := 2 * ω) (K := K) (F := wtG A W (clk W r 0)) (G := r.G) (D := r.G.I.D₀) hX (r.G.I.e - r.G.I.d).toNat (Z := r.G.Z) [] fT
  have c : ((groupWith ruleOf A).birth r.G).cost ≤ Val A X (State.birth r.G) := by
    show (UState.birthT A r.G).cost + 0 ≤ (([] : List Job).map _).sum + (build r.G r.G.I.D₀ (r.G.I.e - r.G.I.d).toNat r.G.I.d r.G.I.e r.G.Z).sum (money A X) + ((State.birth r.G).start.toList.map (money A X)).sum
    have fS : ∀ P, (State.birth r.G).start = some P → Cheap A K P := fS
    change _ ≤ _ + 0 at c1
    unfold UState.birthT State.birth at *
    dsimp only at fS ⊢
    by_cases q : r.G.src = []
    · have q' : r.G.src.isEmpty = true := by rw [q]; rfl
      rw [cost_bind, if_pos q', if_pos q]
      simp only [cost_pure, List.map_nil, List.sum_nil, Option.toList_none]
      omega
    · have q' : ¬ r.G.src.isEmpty = true := by simpa using q
      rw [if_neg q] at fS ⊢
      have s := startT_cost (A := A) hΛ hX few (fS _ rfl)
      rw [cost_bind, if_neg q']
      simp only [cost_bind, cost_pure, List.map_nil, List.sum_nil, Option.toList_some, List.map_singleton, List.sum_singleton]
      omega
  -- the weights
  have w : (((groupWith ruleOf A).view (r.gplay (groupWith ruleOf A) 0)).all.val.map (Life.weight ((groupWith ruleOf A).view (r.gplay (groupWith ruleOf A) 0)))).sum ≤ Val A X (State.birth r.G) := by
    rw [group_play R 0 (Nat.zero_le _)]
    have e : ((groupWith ruleOf A).view (groupUp A r.G (clk W r 0))).all.val.map (Life.weight ((groupWith ruleOf A).view (groupUp A r.G (clk W r 0)))) = ((upT A r.G.I.D₀ (clk W r 0).tree).gatherT (fun _ => true) GView.all []).val.map (wtG A W (clk W r 0)) := by
      refine List.map_congr_left fun j _ => ?_
      rw [weight_eq]
      show wt ((upT A _ _).termT r.G.sd.n j).val = _
      rw [hr.seed]; rfl
    rw [e]
    have g := gather_sum (A := A) (t := r.G.I.D₀) (wtG A W (clk W r 0)) GView.all (money A X) (clk W r 0).tree [] fun P hP => by
      have w := fT P hP
      obtain ⟨a, c⟩ := build_new _ _ _ _ P hP
      have p := new_pay (H := P.G) (κ := P.kind) (V := (upOf A P r.G.I.D₀).view) hX c w.cheap.1 (by
        have := up_none (A := A) (τ := r.G.I.D₀) (P := P) (by rw [a])
        rwa [show P.cs = [] by rw [a]] at this) w.heavy w.all
      rw [← a] at p
      have e : ((upOf A P r.G.I.D₀).view.all.val.map fun i => wtG A W (clk W r 0) ((upOf A P r.G.I.D₀).name i)) = (upOf A P r.G.I.D₀).view.all.val.map fun j => wt ((upOf A P r.G.I.D₀).view.term j).val := List.map_congr_left fun j _ => w.named j
      rw [e]; unfold toll at p; omega
    refine g.trans ?_
    unfold Val
    show (State.birth r.G).tree.sum _ + 0 ≤ _
    omega
  unfold Life.gbirth
  omega

/-! ### All commands -/

open Classical in
theorem prefix_cost (R : Ready A W E ω K h r) (hΛ : Sorts W Λ) (hX : Rates (2 * ω) K Λ X e₀) : ∀ k ≤ r.cs.length,
    ∑ i ∈ Finset.range k, r.gprice (groupWith ruleOf A) i + Val A X (State.birth r.G) + Cred (2 * e₀) (if r.fin k then 1 else 2) (clk W r k) ≤ Val A X (clk W r k)
  | 0, _ => by
    rw [Finset.range_zero, Finset.sum_empty, show clk W r 0 = State.birth r.G from rfl, cred_birth]; omega
  | k + 1, hk => by
    have ih := prefix_cost R hΛ hX k (by omega)
    have s := step_cost R hΛ hX (k := k) hk
    rw [Finset.sum_range_succ]; omega

/-- Everything paid is in the bills of the jobs. -/
theorem val_bill (s : State) (D : ℕ) : Val A X s ≤ keys (birthX X) (s.jobs D) + ((s.jobs D).map (runX A X)).sum := by
  have two : ∀ Js : List Job, (Js.map (billJ A X)).sum = keys (birthX X) Js + (Js.map (runX A X)).sum := fun Js => by unfold keys billJ; rw [List.sum_map_add]
  rw [← two]
  have ps : ∀ Us : List Part, (Us.map (money A X)).sum ≤ ((Us.flatMap fun U => U.jobs D).map (billJ A X)).sum := by
    intro Us
    induction Us with
    | nil => exact le_rfl
    | cons U Us ih =>
      have := (bill_part (A := A) (X := X) U D).1
      rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]; omega
  have p := ps s.parts
  unfold State.jobs Val
  rw [List.map_append, List.sum_append]
  unfold State.parts at p ⊢
  rw [List.map_append, List.sum_append] at p
  unfold Tree.sum
  omega

/-! ### The numbers -/

/-- The price of sorting. -/
theorem sorts (hW : W.Ok b) : Sorts W (12 * ((b + 2) * L W.n) + 30) := fun N hN => by
  have h1 : lg N ≤ lg (W.n + W.n ^ b) := DynLIS.CubeBlock.K3.lg_le_of_lt (lt_of_le_of_lt (by have := hW.short; omega) (DynLIS.CubeBlock.K3.lt_two_pow_lg _))
  have h2 := Curve.Ind.Mild.lg_add W.n (W.n ^ b)
  have h3 := DynLIS.CubeBlock.K3.lg_pow_le W.n b
  have h4 := Nat.mul_le_mul_left (b + 2) (Curve.Text.lg_le_L W.n)
  have h5 : (b + 2) * lg W.n = lg W.n + (b + 1) * lg W.n := by ring
  omega

theorem const_le {l : ℕ} (six : 6 ≤ l) (h1 : 1 ≤ ω) (h2 : 1 ≤ K) (hΛ : Λ = 12 * ((b + 2) * l) + 30) (hX : X = 3 * Λ + 4 * K + 2 * (2 * ω * K) + 2 * (2 * ω) + 180) : 2 * (2 * K + 3 * X) ≤ K * ω * l ^ (b + 7) := by
  have p : ∀ b : ℕ, 12 * b + 29 ≤ 6 ^ (b + 2) := fun b => by
    induction b with
    | zero => norm_num
    | succ b ih => rw [show b + 1 + 2 = (b + 2) + 1 from rfl, pow_succ]; omega
  have l0 : 1 ≤ Λ := by omega
  have kw : 1 ≤ K * ω := Nat.mul_pos h2 h1
  have m1 : Λ ≤ K * ω * Λ := Nat.le_mul_of_pos_left _ kw
  have m2 : K * ω ≤ K * ω * Λ := Nat.le_mul_of_pos_right _ l0
  have m3 : K ≤ K * ω := Nat.le_mul_of_pos_right _ h1
  have m4 : ω ≤ K * ω := Nat.le_mul_of_pos_left _ h2
  have m5 : 2 * ω * K = 2 * (K * ω) := by ring
  have q : 2 * (2 * K + 3 * X) ≤ 1296 * (K * ω * Λ) := by
    rw [hX, m5]
    clear hΛ hX
    generalize K * ω * Λ = y at *
    generalize K * ω = x at *
    omega
  have l1 : Λ ≤ l ^ (b + 3) := by
    calc Λ ≤ (12 * b + 29) * l := by rw [hΛ]; nlinarith
      _ ≤ l ^ (b + 2) * l := Nat.mul_le_mul_right _ ((p b).trans (Nat.pow_le_pow_left six _))
      _ = _ := by ring
  have m6 : 1296 ≤ l ^ 4 := (by norm_num : 1296 ≤ 6 ^ 4).trans (Nat.pow_le_pow_left six 4)
  calc 2 * (2 * K + 3 * X) ≤ 1296 * (K * ω * Λ) := q
    _ ≤ l ^ 4 * (K * ω * l ^ (b + 3)) := Nat.mul_le_mul m6 (Nat.mul_le_mul_left _ l1)
    _ = _ := by ring

end Pay

/-! ### The end -/

open Pay

/-- The exponent, without `b`. -/
def costκ : ℕ := 34

/-- **The costs of the group**: the clauses `birth` and `run` of `GroupClaims`. -/
theorem group_cost (R : Ready A W E ω K h r) :
    r.gbirth (groupWith ruleOf A) ≤ K * ω * L E.n ^ (costκ + E.b) * (1 + r.G.Z.length + r.G.N.g * r.G.src.length) ∧
    ∀ k ≤ r.cs.length, ∑ i ∈ Finset.range k, r.gprice (groupWith ruleOf A) i ≤ K * ω * L E.n ^ (costκ + E.b) * runB r k (mass r k) := by
  classical
  have hW := R.ok.truth
  have hr := R.ok.right
  obtain ⟨nice, g1, gS⟩ := R.quota
  obtain ⟨Λ, eΛ⟩ : ∃ Λ, Λ = 12 * ((E.b + 2) * L W.n) + 30 := ⟨_, rfl⟩
  obtain ⟨X, eX⟩ : ∃ X, X = 3 * Λ + 4 * K + 2 * (2 * ω * K) + 2 * (2 * ω) + 180 := ⟨_, rfl⟩
  have hΛ : Sorts W Λ := by rw [eΛ]; exact sorts hW
  have hX : Rates (2 * ω) K Λ X 20 := ⟨by rw [eX], le_rfl⟩
  have num : ∀ y, 2 * ((2 * K + 3 * X) * gam (L W.n) (Curve.Sample.bins W.n) * y) ≤ K * ω * L E.n ^ (costκ + E.b) * y := fun y => by
    have c := const_le (b := E.b) (Curve.Text.six_le W.n) R.one.1 R.one.2 eΛ eX
    rw [← R.ok.size]
    calc _ = 2 * (2 * K + 3 * X) * gam (L W.n) (Curve.Sample.bins W.n) * y := by ring
      _ ≤ K * ω * L W.n ^ (E.b + 7) * L W.n ^ 27 * y := Nat.mul_le_mul_right _ (Nat.mul_le_mul c (gam_le W.n))
      _ = _ := by unfold costκ; ring
  have bB : ∀ a : Kind × Given, birthX X a ≤ (2 * K + 3 * X) * birthB a := fun a => (birthX_le X a).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨?_, fun k hk => ?_⟩
  · refine (birth_cost R hΛ hX).trans (le_trans (Nat.mul_le_mul_left 2 ?_) (num _))
    rw [val_birth r r.G.I.D₀]
    refine clock_birth (heights R.ok) g1 gS (birthX X) (fun J hJ => ?_) W.n
    have o := (jobs_ok hW nice.quota.1 hr (Nat.zero_le _) J hJ).2
    refine ⟨o.1, fun q => ?_, bB _⟩
    have o := o.2; rw [q] at o; exact o.1
  · have c := prefix_cost R hΛ hX k hk
    have v := val_bill (A := A) (X := X) (clk W r k) (r.date k)
    have p := clock_run hW nice hr (heights R.ok) g1 gS hk (birthX X) (runX A X) (K := 2 * K + 3 * X) fun J hJ => by
      refine ⟨bB _, ?_⟩
      have j := (job_price R.good.times R.ok R.cap hk J hJ).2
      have S1 : 1 ≤ J.life.G.N.S := by
        rw [((jobs_ok hW nice.quota.1 hr hk J hJ).2).1]; omega
      have ev : (evs J.life.cs).length ≤ runP J := by
        rw [← job_events]
        have : J.life.events J.len ≤ J.life.events J.len * J.life.G.N.S := Nat.le_mul_of_pos_right _ S1
        unfold runP runB; omega
      have ev := Nat.mul_le_mul_left (2 * X) ev
      unfold runX
      calc _ ≤ 2 * (K * runP J) + 2 * X * runP J := Nat.add_le_add (Nat.mul_le_mul_left _ j) ev
        _ = (2 * K + 2 * X) * runP J := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    rw [val_birth r r.G.I.D₀] at c
    have n := num (runB r k (mass r k))
    change keys (birthX X) ((clk W r k).jobs (r.date k)) + (((clk W r k).jobs (r.date k)).map (runX A X)).sum ≤ _ at p
    omega

end RangeLIS.Short.Clock
