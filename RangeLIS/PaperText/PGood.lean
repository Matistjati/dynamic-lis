import RangeLIS.PaperText.PRead

/-!
# The selector of a layer keeps its contract (`lem:pick`)

* `Inv`: the state of the selector with the legs `s`, the points `P` and `j` events since the last build.
* `build_ok`, `event_ok`, `read_ok`: the three operations, from the contracts of the shared selector (`selGood`, `lem:shared`) and of the masks (`maskGood`, `lem:ends`).
* **`pickT_good`**: the contract `LayerPick` of `PSpec.lean` for the program `pickT`, for any legs. Nothing is assumed.
The whole lemma, for a history of the points, is `lem_layer` in `PLayer.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.Steps
open RangeLIS.BelowHalf.Store (MaskGood maskGood)
open RangeLIS.BelowHalf.Sel (SelGood selGood)
open RangeLIS.PaperText.E (OnePer Anti ch len pivList)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

namespace Pick

variable {σ : Type} {q : PickBox} {L : PickLegs σ} {a b : ℤ} {k H κ : ℕ} {p : ℤ → E.Pt} {P P' : Finset E.Pt} {s s' : σ} {st : State σ} {j : ℕ} {Rt Rm : Price}

/-- The price of a question to a tree, and of one to a step function. -/
def treeU (Rt : Price) (n κ : ℕ) : ℕ := Rt.unit (2 * n) (one n κ)
def maskU (Rm : Price) (n : ℕ) : ℕ := Rm.unit (2 * n) 0

/-- **The state is right** for the legs `s` and the points `P`; `j` events are in the log. -/
structure Inv (Rt Rm : Price) (q : PickBox) (L : PickLegs σ) (κ : ℕ) (ab : ℤ × ℤ) (k : ℕ) (p : ℤ → E.Pt) (H : ℕ) (st : State σ) (s : σ) (P : Finset E.Pt) (j : ℕ) : Prop where
  ys : Heights k p st.ys
  mid : st.mid = (firstAt st.ys q.z1).val
  now : st.now = s
  pts : PickPts q ab.1 ab.2 H P
  reads : PickReads L κ q ab.1 ab.2 k p s P
  age : j < q.D
  few : st.big = none → k ≤ q.D
  many : ∀ B, st.big = some B → q.D < k ∧ B.num = j ∧ B.log.length = j ∧
    ∃ P₀, Trees q L κ ab.1 ab.2 k p st.ys (treeU Rt q.n κ) P₀ B ∧ LogOk q ab.1 ab.2 k p (maskU Rm q.n) P₀ P B.log

theorem heights_of (k : ℕ) (p : ℤ → E.Pt) : Heights k p ((pivList k p).map Prod.snd).toArray where
  size := by simp [pivList]
  get i h := by simp [pivList, hgt, h]

theorem build_ok (hR : SelGood Rt) (hq : PickLayer q a b k p) (hP : PickPts q a b H P) (hr : PickReads L κ q a b k p s P) : let r := buildT q L (pivList k p) s
    Inv Rt Rm q L κ (a, b) k p H r.val s P 0 ∧ r.cost ≤ (2 * (treeU Rt q.n κ + 1) + look q.n + 3) * (1 + k + H) := by
  have hy := heights_of k p
  have hl : (pivList k p).length = k := by simp [pivList]
  obtain ⟨-, -, c⟩ := firstAt_does hq hy q.z1
  obtain ⟨⟨t1, t2⟩, t3, t4⟩ := startT_does hR hq hy hP.one hP.len hr
  change _ ≤ 2 * (treeU Rt q.n κ + 1) * (1 + k + H) at t4
  have e : (2 * (treeU Rt q.n κ + 1) + look q.n + 3) * (1 + k + H) = 2 * (treeU Rt q.n κ + 1) * (1 + k + H) + (look q.n + 3) * (1 + k + H) := by ring
  have e2 : look q.n + 3 * (1 + k) ≤ (look q.n + 3) * (1 + k + H) := by nlinarith [Nat.zero_le (look q.n * (k + H)), Nat.zero_le H]
  have eq : buildT q L (pivList k p) s = (do
    let hs ← mapL Prod.snd (pivList k p)
    let ys ← toArrayL hs
    let mid ← firstAt ys q.z1
    if ys.size ≤ q.D then return ⟨ys, mid, s, none⟩
    else
      let b ← startT q L ys mid s
      return ⟨ys, mid, s, some b⟩) := rfl
  rw [eq]
  simp only [val_bind, cost_bind, val_mapL, cost_mapL, val_toArrayL, cost_toArrayL, val_ite, cost_ite, val_pure, cost_pure, List.length_map, hl, hy.size]
  split_ifs with h
  · exact ⟨⟨hy, rfl, rfl, hP, hr, hq.period, fun _ => h, fun B hB => absurd hB (by simp)⟩, by omega⟩
  · refine ⟨⟨hy, rfl, rfl, hP, hr, hq.period, fun hB => absurd hB (by simp), fun B hB => ?_⟩, by omega⟩
    obtain rfl := Option.some.inj hB
    exact ⟨not_le.1 h, t2, by rw [t1]; rfl, P, t3, by rw [t1]; exact LogOk.nil⟩

theorem event_ok (hR : SelGood Rt) (hM : MaskGood Rm) (hq : PickLayer q a b k p) (h : Inv Rt Rm q L κ (a, b) k p H st s P j) (hP : PickPts q a b H P') (hs : PickStep P P')
    (hr : PickReads L κ q a b k p s' P') {rep : PickReport} (hc : PickChanged q a b k p rep P P') : let r := eventT q L st s' rep
    (j + 1 < q.D ∧ Inv Rt Rm q L κ (a, b) k p H r.val s' P' (j + 1) ∧ r.cost ≤ (2 * maskU Rm q.n + 2) * (1 + k)) ∨
      (j + 1 = q.D ∧ Inv Rt Rm q L κ (a, b) k p H r.val s' P' 0 ∧ r.cost ≤ (2 * (treeU Rt q.n κ + 1) + 1) * (1 + k + H)) := by
  have age := h.age
  rcases e : st.big with _ | B
  · have hk := h.few e
    simp only [eventT, e, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    have new : ∀ j', j' < q.D → Inv Rt Rm q L κ (a, b) k p H ⟨st.ys, st.mid, s', none⟩ s' P' j' := fun j' hj => ⟨h.ys, h.mid, rfl, hP, hr, hj, fun _ => hk, fun B hB => absurd hB (by simp)⟩
    rcases (show j + 1 ≤ q.D from age).lt_or_eq with g | g
    · exact Or.inl ⟨g, new _ g, by nlinarith [Nat.zero_le (maskU Rm q.n * (1 + k))]⟩
    · exact Or.inr ⟨g, new _ hq.period, by nlinarith [Nat.zero_le (treeU Rt q.n κ * (1 + k + H))]⟩
  · obtain ⟨m1, m2, m3, P₀, m4, m5⟩ := h.many B e
    simp only [eventT, e, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, m2]
    split_ifs with g
    · obtain ⟨e1, e2⟩ := entryT_does hM hq h.ys (by omega) hs h.pts.one hP.one hc
      refine Or.inl ⟨g, ⟨h.ys, h.mid, rfl, hP, hr, g, fun hB => absurd hB (by simp), fun B' hB => ?_⟩, ?_⟩
      · obtain rfl := Option.some.inj hB
        exact ⟨m1, rfl, by rw [List.length_cons, m3], P₀, ⟨m4.low, m4.high⟩, m5.cons e1 hs h.pts.one hP.one⟩
      · change _ ≤ (2 * maskU Rm q.n + 1) * (1 + k) at e2
        have : (2 * maskU Rm q.n + 2) * (1 + k) = (2 * maskU Rm q.n + 1) * (1 + k) + (1 + k) := by ring
        omega
    · obtain ⟨⟨t1, t2⟩, t3, t4⟩ := startT_does hR hq h.ys hP.one hP.len hr
      rw [← h.mid] at t1 t2 t3 t4
      refine Or.inr ⟨by omega, ⟨h.ys, h.mid, rfl, hP, hr, hq.period, fun hB => absurd hB (by simp), fun B' hB => ?_⟩, ?_⟩
      · obtain rfl := Option.some.inj hB
        exact ⟨m1, t2, by rw [t1]; rfl, P', t3, by rw [t1]; exact LogOk.nil⟩
      · change _ ≤ 2 * (treeU Rt q.n κ + 1) * (1 + k + H) at t4
        have : (2 * (treeU Rt q.n κ + 1) + 1) * (1 + k + H) = 2 * (treeU Rt q.n κ + 1) * (1 + k + H) + (1 + k + H) := by ring
        omega

/-- the steps of a query for one part -/
def readU (Rt Rm : Price) (n κ : ℕ) : ℕ := (2 * maskU Rm n + 1) + 4 + (16 * (lg (2 * n) + 2) + 1) + (4 * (2 * (treeU Rt n κ + 2 * κ) + 1) + 1)

/-- **A query**: "Fewer than `D` entries give `O(1+D)` parts." -/
theorem read_ok (hq : PickLayer q a b k p) (h : Inv Rt Rm q L κ (a, b) k p H st s P j) {x z : ℤ} (hb : InBox q x z) : let r := readT q L st x z
    PickAnswer a b k p P x z r.val ∧ r.cost ≤ readU Rt Rm q.n κ * (1 + min q.D k) := by
  have hr := h.reads
  rw [← h.now] at hr
  have age := h.age; have hs := h.ys.size
  rcases e : st.big with _ | B
  · have hk := h.few e
    obtain ⟨r1, r2⟩ := allT_does h.ys hr hb k le_rfl
    simp only [readT, e, hs]
    refine ⟨(r1.mono fun i hi _ => hi.1.2).answer, r2.trans ?_⟩
    rw [min_eq_right hk]
    unfold readU
    nlinarith [Nat.zero_le (maskU Rm q.n * (1 + k)), Nat.zero_le (lg (2 * q.n) * (1 + k)), Nat.zero_le (treeU Rt q.n κ * (1 + k)), Nat.zero_le (κ * (1 + k))]
  · obtain ⟨m1, m2, m3, P₀, m4, m5⟩ := h.many B e
    obtain ⟨c1, c2, c3⟩ := cutsT_does (log := B.log) (x := x) (z := z) (U := maskU Rm q.n) fun e he => (m5.ends x z hb e he).2
    have hn := size_le hq
    obtain ⟨s1, s2, s3, s4⟩ := sorted_does (N := 2 * q.n) ((k : ℤ) :: (cutsT x z B.log).val) (4 * j + 1) (by rw [List.length_cons, c1, m3]) (by omega)
    have pos : ∀ v ∈ (k : ℤ) :: (cutsT x z B.log).val, 0 ≤ v := fun v hv => by
      rcases List.mem_cons.1 hv with rfl | hv
      · omega
      · obtain ⟨e, he, hv⟩ := (c3 v).1 hv
        obtain ⟨⟨d1, d2, d3, d4⟩, -⟩ := m5.ends x z hb e he
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨p1, p2⟩ := partsT_does hq h.ys h.mid m4 m5 hr hb _ 0 (List.pairwise_cons.2 ⟨fun v hv => pos v ((s2 v).1 hv), s1⟩) fun v hv => Or.inr ((s2 v).2 (List.mem_cons_of_mem _ hv))
    simp only [readT, e, val_bind, cost_bind, val_lenL, cost_lenL, val_ofPair, cost_ofPair, hs, c1, m3]
    refine ⟨(p1.mono fun i hi _ => ⟨hi.1.1, k, (s2 _).2 List.mem_cons_self, hi.1.2⟩).answer, ?_⟩
    rw [s3] at p2
    rw [m3] at c2
    rw [min_eq_left m1.le]
    unfold readU
    generalize maskU Rm q.n = V at *
    generalize 2 * (treeU Rt q.n κ + 2 * κ) + 1 = W at *
    generalize lg (2 * q.n) + 2 = l at *
    have g1 : (2 * V + 1) * j + 1 ≤ (2 * V + 1) * (1 + q.D) := by
      have := Nat.mul_le_mul_left (2 * V + 1) age.le
      rw [Nat.mul_add]; omega
    have g2 : 4 * (4 * j + 1) * l ≤ 16 * l * (1 + q.D) := by nlinarith [Nat.zero_le (l * q.D), Nat.mul_le_mul_left l age.le]
    have g3 : W * (4 * j + 1) ≤ 4 * W * (1 + q.D) := by nlinarith [Nat.zero_le (W * q.D), Nat.mul_le_mul_left W age.le]
    have g4 : (2 * V + 1 + 4 + (16 * l + 1) + (4 * W + 1)) * (1 + q.D) = (2 * V + 1) * (1 + q.D) + 4 * (1 + q.D) + 16 * l * (1 + q.D) + (1 + q.D) + 4 * W * (1 + q.D) + (1 + q.D) := by ring
    rw [g4]; omega

end Pick

/-- **`lem:pick` for the program `pickT`**: build `O~(1+k+H)`, an event `O~(1+k)`, but the `D`-th since the last build `O~(1+k+H)`, a query `O~(1+min(D,k))` in the worst case, right for the
current legs. For any states of the legs, any readers of them. -/
def pickT_good : {R : Price // ∀ σ : Type, ∃ inv, LayerPick (pickT (σ := σ)) inv R} := by
  obtain ⟨Rt, hR⟩ := selGood
  obtain ⟨Rm, hM⟩ := maskGood
  obtain ⟨R, h⟩ : Cheap fun n κ => (2 * (Rt.unit (2 * n) (κ + (lg (2 * n) * (0 + 1) + 1)) + 1) + (lg (2 * n) * (0 + 1) + 1) + 3) + (2 * Rm.unit (2 * n) 0 + 2) +
    ((2 * Rm.unit (2 * n) 0 + 1) + 4 + (16 * (lg (2 * n) + 2) + 1) + (4 * (2 * (Rt.unit (2 * n) (κ + (lg (2 * n) * (0 + 1) + 1)) + 2 * κ) + 1) + 1)) := by cheap
  refine ⟨R, fun σ => ⟨Pick.Inv Rt Rm, fun q L κ a b k H p hq => ?_⟩⟩
  have h' : (2 * (Pick.treeU Rt q.n κ + 1) + Pick.look q.n + 3) + (2 * Pick.maskU Rm q.n + 2) + Pick.readU Rt Rm q.n κ ≤ R.unit q.n κ := h q.n κ
  refine ⟨fun s P hP hr => ?_, fun st s P j s' P' rep hi hP hs hr hc => ?_, fun st s P j x z hi h1 h2 h3 h4 => ?_⟩
  · obtain ⟨a1, a2⟩ := Pick.build_ok (Rm := Rm) hR hq hP hr
    exact ⟨a1, a2.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · rcases Pick.event_ok hR hM hq hi hP hs hr hc with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · exact Or.inl ⟨a1, a2, a3.trans (Nat.mul_le_mul_right _ (by omega))⟩
    · exact Or.inr ⟨a1, a2, a3.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · obtain ⟨a1, a2⟩ := Pick.read_ok hq hi ⟨h1, h2, h3, h4⟩
    exact ⟨a1, a2.trans (Nat.mul_le_mul_right _ (by omega))⟩

end RangeLIS.PaperText.Below
