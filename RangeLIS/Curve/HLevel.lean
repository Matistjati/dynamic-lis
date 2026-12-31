import RangeLIS.Curve.HCost

/-!
# Letter H, proofs 20: one depth (H3, "All bisections at a depth are batched by layer")

**Paper:** `thm:ordered-maxima`, `lem:peak`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Store (Splits)

variable {ι σ α β γ : Type}

theorem zip3 {P : α → β → Prop} {Q : α → γ → Prop} {l : List α} {r : List β} {s : List γ} (h1 : List.Forall₂ P l r) (h2 : List.Forall₂ Q l s) : ∀ q ∈ l.zip (r.zip s), q.1 ∈ l ∧ P q.1 q.2.1 ∧ Q q.1 q.2.2 := fun q hq => by
  obtain ⟨n, n1, rfl⟩ := List.mem_iff_getElem.1 hq
  have l1 := h1.length_eq
  have l2 := h2.length_eq
  rw [List.length_zip, List.length_zip] at n1
  rw [List.getElem_zip, List.getElem_zip]
  exact ⟨List.getElem_mem _, (List.forall₂_iff_get.1 h1).2 n (by omega) (by omega), (List.forall₂_iff_get.1 h2).2 n (by omega) (by omega)⟩

theorem forall_map {P : β → γ → Prop} {f : α → β} {g : α → γ} {l : List α} : List.Forall₂ P (l.map f) (l.map g) ↔ ∀ x ∈ l, P (f x) (g x) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]

variable [DecidableEq ι] {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {A v : ι → ℕ} {pr t L : ℕ}

set_option maxHeartbeats 1000000 in
/-- **One depth.**  Every block gets its step; the whole costs one sum over blocks, layers, loads, flags and variations. -/
theorem level_spec (h : G.Ok t) (hE : E.Good G I F pr) (hB : G.Budget A v) (hp : 1 ≤ pr) {D miss d fuel : ℕ} (hD : G.Dense D miss) (hd : d ≤ D) (hfu : t * L < fuel) {Ns : List (Node ι σ)}
    (hN : ∀ N ∈ Ns, NodeOk G I d N) (ord : Ns.Pairwise Before) (hf : ∀ N ∈ Ns, ∀ Y ∈ N.lay, Fuel G L N.mid Y) :
    let r := level E G.box G.j L G.dl G.dh fuel Ns
    ∃ rs : List (Ans ι × List (Node ι σ)), List.Forall₂ (fun N r => StepOk G I D miss d N r.1 r.2) Ns rs ∧ r.val = (rs.map Prod.fst, (rs.map Prod.snd).flatten) ∧
      r.cost ≤ 500 * ((t + 1) * (L + 1) * (pr * (L + 1) * (1 + Ns.length + sumL Ns (Node.mass G) + F + sumL G.vis v))) := by
  -- the runs
  have jl : ∀ N ∈ Ns, (N.js E G.box G.j G.dl G.dh).val = (N.lay.filter fun Y => Y.On G.box (G.j N.mid) (N.s0 G.dl) (N.s1 G.dh)).map (jobOf E G.box N.mid (N.s0 G.dl) (N.s1 G.dh)) := fun N hn => (js_eq (w := ⟨N, [], none, []⟩) h hE (hN N hn)).1
  have askJ : ∀ N ∈ Ns, (∀ q ∈ (N.js E G.box G.j G.dl G.dh).val.map Job.ask, AskOk G N q) ∧ (((N.js E G.box G.j G.dl G.dh).val.map Job.ask).map Ask.c).Nodup := fun N hn => by
    have hn' := hN N hn
    have m := Node.mid_rng hn'
    have g := hn'.rng
    rw [jl N hn, List.map_map]
    constructor
    · intro q hq
      obtain ⟨Y, y1, rfl⟩ := List.mem_map.1 hq
      obtain ⟨y3, y4⟩ := List.mem_filter.1 y1
      obtain ⟨q1, q2, q3⟩ := (hn'.lay Y y3).pivots h g.1 g.2.2 m.1 m.2
      refine ⟨Y, y3, of_decide_eq_true y4, ?_⟩
      rw [Function.comp_apply, jobOf_ask]
      exact ⟨rfl, rfl, rfl, rfl, le_rfl, q2, le_rfl⟩
    · rw [List.map_map]
      have : ∀ l : List (Lay ι σ), l.map (Ask.c ∘ (Job.ask ∘ jobOf E G.box N.mid (N.s0 G.dl) (N.s1 G.dh))) = l.map Lay.c := fun l => List.map_congr_left fun Y _ => by
        show (jobOf E G.box _ _ _ Y).ask.c = _; rw [jobOf_ask]; rfl
      rw [this]
      exact hn'.nodup.sublist (List.filter_sublist.map _)
  set qj : List (Job ι σ) := (Ns.map fun N => (N.js E G.box G.j G.dl G.dh).val).flatten with hqj
  have fj : qj.map Job.ask = (Ns.map fun N => (N.js E G.box G.j G.dl G.dh).val.map Job.ask).flatten := by rw [hqj, List.map_flatten, List.map_map]; rfl
  have A1 : G.Asks (qj.map Job.ask) := by
    rw [fj]
    exact asks_ok (nd := id) h hN (by rw [List.map_id]; exact ord) (fun N hn => (askJ N hn).1) fun N hn => (askJ N hn).2
  obtain ⟨R1, R2, R3⟩ := hE.runs _ A1
  have R1' : List.Forall₂ (fun J r => Splits (Known G J) J.ask.hi J.ask.lo r) qj (runsOf E qj).val := List.forall₂_map_left_iff.1 R1
  obtain ⟨K1, K2, K3⟩ := ask_all (f := runsOf E) R1'
  -- the other terms
  have O := hE.other (Ns.map (Node.slot G.dl G.dh)) fun q hq => by
    obtain ⟨N, hn, rfl⟩ := List.mem_map.1 hq
    have hn' := hN N hn
    have m := Node.mid_rng hn'
    have g := hn'.rng
    obtain ⟨x, hx⟩ := exists_first h.sites (G.goal N.mid)
    have w1 := hn'.wins N.mid x m.1 m.2 hx
    have w2 := h.given N.mid x (by omega) (by omega) hx
    exact ⟨⟨by show 0 ≤ N.mid; omega, by show N.mid < G.b; omega⟩, ⟨hn'.ends.1.trans (le_max_right _ _), (max_le w2.1 w1.1).trans (le_min w2.2 w1.2), (min_le_right _ _).trans hn'.ends.2⟩, le_max_left _ _, min_le_left _ _⟩
  have O := O <| List.pairwise_map.2 <| ord.imp_of_mem fun {N N'} hn hn' b => by
    have m := Node.mid_rng (hN N hn)
    have m' := Node.mid_rng (hN N' hn')
    exact ⟨by show N.mid ≤ N'.mid; have := b.1; omega, (min_le_right _ _).trans (b.2.1.trans (le_max_right _ _))⟩
  have O1 : List.Forall₂ (fun N o => G.Cand (N.slot G.dl G.dh) o) Ns (E.other (Ns.map (Node.slot G.dl G.dh))).val := List.forall₂_map_left_iff.1 O.1
  have K1' : List.Forall₂ (fun N r => List.Forall₂ (fun J r => Splits (Known G J) J.ask.hi J.ask.lo r) (N.js E G.box G.j G.dl G.dh).val r) Ns (ask (runsOf E) (Ns.map fun N => (N.js E G.box G.j G.dl G.dh).val)).val := List.forall₂_map_left_iff.1 K1
  set rsv := (ask (runsOf E) (Ns.map fun N => (N.js E G.box G.j G.dl G.dh).val)).val with hrsv
  set osv := (E.other (Ns.map (Node.slot G.dl G.dh))).val with hosv
  have l1 := K1'.length_eq
  have l2 := O1.length_eq
  -- the sites
  have Z := zips_eq E G.box G.j L G.dl G.dh fuel Ns rsv osv l1.symm l2.symm hrsv hosv
  dsimp only at Z
  set W₀ : List (Wk ι σ) := (Ns.zip (rsv.zip osv)).map fun q => ⟨q.1, q.2.1, q.2.2, []⟩ with hW₀
  have w0 : ∀ w ∈ W₀, w.N ∈ Ns ∧ List.Forall₂ (fun J r => Splits (Known G J) J.ask.hi J.ask.lo r) (w.N.js E G.box G.j G.dl G.dh).val w.rs ∧ G.Cand (w.N.slot G.dl G.dh) w.o := fun w hw => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
    exact zip3 K1' O1 q hq
  have n0 : W₀.map Wk.N = Ns := by
    rw [hW₀, List.map_map]
    exact List.map_fst_zip (by rw [List.length_zip]; omega)
  clear_value W₀
  have off0 : ∀ w ∈ W₀, _ := fun w hw => wk_offers (fuel := fuel) h hE hD hd hfu (hN _ (w0 w hw).1) (hf _ (w0 w hw).1) (w0 w hw).2.1 (w0 w hw).2.2
  have A2 : G.Asks (W₀.map (Wk.ps E G.box G.j L G.dl G.dh fuel)).flatten := asks_ok (nd := Wk.N) h (fun w hw => hN _ (w0 w hw).1) (by rw [n0]; exact ord) (fun w hw => (off0 w hw).1) fun w hw => (off0 w hw).2.1
  obtain ⟨S1, S2⟩ := hE.sites _ A2 fun q hq => by
    obtain ⟨l, hl, hq⟩ := List.mem_flatten.1 hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hl
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hq
    rfl
  obtain ⟨T1, T2, -⟩ := ask_all (f := E.sites) S1
  have lz : (ask E.sites (W₀.map (Wk.ps E G.box G.j L G.dl G.dh fuel))).val.length = Ns.length := by
    have := T1.length_eq; rw [List.length_map] at this; rw [← this, ← n0, List.length_map]
  obtain ⟨⟨z1, z2, z3, z4, z5⟩, z6, z7⟩ := Z _ rfl lz
  set W : List (Wk ι σ) := (Ns.zip (rsv.zip (osv.zip (ask E.sites (W₀.map (Wk.ps E G.box G.j L G.dl G.dh fuel))).val))).map fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩ with hW
  clear_value W
  rw [← z4, z5] at T1
  have T1' := forall_map.1 T1
  have K1'' := K1'
  rw [← z1, ← z2] at K1''
  have K1'' := forall_map.1 K1''
  have O1' := O1
  rw [← z1, ← z3] at O1'
  have O1' := forall_map.1 O1'
  have mem : ∀ w ∈ W, w.N ∈ Ns := fun w hw => by rw [← z1]; exact List.mem_map_of_mem hw
  have st := fun w hw => wk_step (fuel := fuel) h hE hp hD hd hfu (hN _ (mem w hw)) (hf _ (mem w hw)) (K1'' w hw) (O1' w hw) (T1' w hw)
  refine ⟨W.map fun w => (w.r E G.box G.j L G.dl G.dh fuel).val, ?_, ?_, ?_⟩
  · have : List.Forall₂ (fun N r => StepOk G I D miss d N r.1 r.2) (W.map Wk.N) (W.map fun w => (w.r E G.box G.j L G.dl G.dh fuel).val) := forall_map.2 fun w hw => (st w hw).1
    rwa [z1] at this
  · rw [z6, List.map_map, List.map_map]; rfl
  · -- the costs
    have ow : sumL W (Wk.own E G.box G.j L G.dl G.dh fuel) ≤ 200 * ((t + 1) * (L + 1) * (pr * (L + 1) * sumL W fun w => 1 + w.N.mass G + sumL w.rs List.length + varJ G (w.N.js E G.box G.j G.dl G.dh).val)) := by
      refine (sumL_le fun w hw => (st w hw).2).trans (le_of_eq ?_)
      have : ∀ x : ℕ, 200 * ((t + 1) * (L + 1) * (pr * (L + 1) * x)) = x * (200 * ((t + 1) * (L + 1) * (pr * (L + 1)))) := fun x => by ring
      simp only [this]
      rw [sumL_mul]
    have e1 : sumL W (fun w => w.N.mass G) = sumL Ns (Node.mass G) := by rw [← z1, sumL_map]
    have e2 : sumL W (fun w => sumL w.rs List.length) = sumL (runsOf E qj).val List.length := by rw [← K3, sumL_flatten, ← z2, sumL_map]
    have e3 : sumL W (fun w => varJ G (w.N.js E G.box G.j G.dl G.dh).val) = sumL (qj.map Job.ask) (fun q => vary (G.Y q.c q.i q.s0 q.s1) q.lo q.hi) := by
      rw [sumL_map, hqj, sumL_flatten, sumL_map, ← z1, sumL_map]; rfl
    have va := vary_all h hB A1
    have lj : sumL (Ns.map fun N => (N.js E G.box G.j G.dl G.dh).val) List.length ≤ sumL Ns (Node.mass G) := by
      rw [sumL_map]
      refine sumL_le fun N hn => (js_len (w := ⟨N, [], none, []⟩) h hE (hN N hn)).trans ?_
      show N.lay.length ≤ N.mass G
      unfold Node.mass; rw [sumL_add, sumL_const]; omega
    have qlen : ∀ {α : Type} (l : List (List α)), l.flatten.length = sumL l List.length := fun l => List.length_flatten
    have lj' : (qj.map Job.ask).length ≤ sumL Ns (Node.mass G) := by rw [List.length_map, hqj, qlen]; exact lj
    have lp : sumL (W₀.map (Wk.ps E G.box G.j L G.dl G.dh fuel)) List.length ≤ sumL Ns (Node.mass G) := by
      refine le_trans ?_ lj
      rw [sumL_map, sumL_map, ← n0, sumL_map]
      refine sumL_le fun w hw => ?_
      have := (off0 w hw).2.2
      unfold Wk.ps; rw [List.length_map]; exact this
    have rl : (runsOf E qj).cost = (E.runs (qj.map Job.ask)).cost + (qj.length + 1) := by unfold runsOf; simp only [val_bind, cost_bind, val_mapL, cost_mapL]; omega
    have ql : qj.length = (qj.map Job.ask).length := by rw [List.length_map]
    have R2' : sumL (runsOf E qj).val List.length ≤ (qj.map Job.ask).length + F := R2
    rw [← z5] at z7
    rw [T2, K2, rl] at z7
    have O2 := O.2
    rw [List.length_map] at O2 K2 z7
    have lW : W.length = Ns.length := by rw [← z1, List.length_map]
    have lW₀ : W₀.length = Ns.length := by rw [← n0, List.length_map]
    have sp : sumL W (fun w => 1 + w.N.mass G + sumL w.rs List.length + varJ G (w.N.js E G.box G.j G.dl G.dh).val) = Ns.length + sumL Ns (Node.mass G) + sumL (runsOf E qj).val List.length + sumL (qj.map Job.ask) (fun q => vary (G.Y q.c q.i q.s0 q.s1) q.lo q.hi) := by
      rw [sumL_add, sumL_add, sumL_add, sumL_const, e1, e2, e3, lW, Nat.mul_one]
    rw [sp] at ow
    rw [qlen] at S2
    rw [List.length_map] at z7
    set M := sumL Ns (Node.mass G)
    set Q := 1 + Ns.length + M + F + sumL G.vis v with hQ
    have P1 : 1 ≤ pr * (L + 1) := Nat.mul_pos hp (Nat.succ_pos L)
    have g0 : ∀ x y : ℕ, x ≤ y → pr * x ≤ (t + 1) * (L + 1) * (pr * (L + 1) * y) := fun x y le => by
      have a1 : pr * x ≤ pr * (L + 1) * y := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega)) le
      exact a1.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have g1 : ∀ x y : ℕ, x ≤ y → x ≤ (t + 1) * (L + 1) * (pr * (L + 1) * y) := fun x y le => (Nat.le_mul_of_pos_left x hp).trans (g0 x y le)
    have b1 := g0 (1 + (qj.map Job.ask).length + F) Q (by omega)
    have b2 := g0 (1 + Ns.length + F) Q (by omega)
    have b3 := g0 (1 + sumL (W₀.map (Wk.ps E G.box G.j L G.dl G.dh fuel)) List.length + F) Q (by omega)
    have b4 := g1 Q Q le_rfl
    have b5 : 200 * ((t + 1) * (L + 1) * (pr * (L + 1) * (Ns.length + M + sumL (runsOf E qj).val List.length + sumL (qj.map Job.ask) fun q => vary (G.Y q.c q.i q.s0 q.s1) q.lo q.hi))) ≤ 400 * ((t + 1) * (L + 1) * (pr * (L + 1) * Q)) := by
      have : 400 * ((t + 1) * (L + 1) * (pr * (L + 1) * Q)) = 200 * ((t + 1) * (L + 1) * (pr * (L + 1) * (2 * Q))) := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    set X := (t + 1) * (L + 1) * (pr * (L + 1) * Q)
    have c1 := ow.trans b5
    omega

end RangeLIS.Curve.High
