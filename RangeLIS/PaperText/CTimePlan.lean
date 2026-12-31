import RangeLIS.PaperText.CTimeBuildC

/-! # Time, 37: the build of a copy, second part: the sum over the windows, and the builder -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q τ b1 lam : ℕ} {b2 : ℕ → ℕ → ℕ} {C : View Q} {D : ℕ} {Sc : Scores C.S C.M C.Y τ b1 b2} {rf : ℕ → Steps ℤ}

/-- **All trees of one scale**, in `Õ(M)`: "the windows of a scale have at most `2M` points together". -/
theorem mkRow_spec (hC : IsView C) (hK : C.K = C.P0.image Prod.snd) (hD : IsScale C.S C.M D) {l : List (PWin Q Sc.σ1 Sc.σ2)} (h : IsPRow C Sc D l)
    (hrf : RdF C rf τ) (hl : 1 ≤ lam) (hlam : C.Y + 1 ≤ 2 ^ lam) :
    IsRow C Sc 0 C.K lam D (mkRow Sc rf l).val ∧ (mkRow Sc rf l).cost ≤ 9300 * ((Q + 1) * (C.M * (lam ^ 2 * (lam + 2 * τ)))) := by
  have lw := lem_windows hC.hS hC.hY hC.P0 hD
  have M1 : 1 ≤ C.M := hC.hS.trans hC.hSM
  have one := fun w (hw : w ∈ l) => mkWin_spec (Sc := Sc) (rf := rf) hC hK hD ((h.set _).2 ⟨w, hw, rfl⟩) (h.ok w hw) hrf hl hlam
  have g0 : ∀ i (hi : i < l.length), l.toArray[i]! = l[i] := fun i hi => by simp [hi]
  have g1 : ∀ i (hi : i < l.length), (mkRow Sc rf l).val[i]! = (mkWin Sc rf l[i]).val := fun i hi => by simp [mkRow, hi]
  have sz : (mkRow Sc rf l).val.size = l.length := by simp [mkRow]
  have nd : (l.map PWin.W).Nodup := by
    refine List.nodup_iff_injective_getElem.2 fun ⟨i, hi⟩ ⟨j, hj⟩ e => ?_
    rw [List.length_map] at hi hj
    simp only [List.getElem_map] at e
    have key : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i].W ≠ l[j].W := fun i j hi hj hij e => by
      have := h.arr.hi i j hij (by simpa using hj); rw [g0 i hi, g0 j hj, e] at this; exact lt_irrefl _ this
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd e (key i j hi hj h1)
    · exact Fin.ext h1
    · exact absurd e.symm (key j i hj hi h1)
  have tf : (l.map PWin.W).toFinset = windows C.M C.Y C.P0 D := by
    ext W; rw [List.mem_toFinset, List.mem_map]; exact (h.set W).symm
  have len1 : l.length ≤ 1 + C.M := by
    have : #(windows C.M C.Y C.P0 D) = l.length := by rw [← tf, List.toFinset_card_of_nodup nd, List.length_map]
    rw [← this]; exact lw.2.1.1.trans (Nat.add_le_add_left (Nat.div_le_self _ _) 1)
  have sum1 : (l.map fun w => #(inWin C.P0 w.W)).sum ≤ 2 * C.M := by
    have := List.sum_toFinset (fun W => #(inWin C.P0 W)) nd
    rw [tf, List.map_map] at this
    exact (le_of_eq this.symm).trans lw.2.1.2.2.2
  constructor
  · refine ⟨⟨fun i j hij hj => ?_, fun i j hij hj => ?_, fun z i hi hz => ?_⟩, ?_, fun W => ?_, fun i hi => ?_⟩
    · rw [sz] at hj; rw [g1 i (by omega), g1 j hj, (one _ (List.getElem_mem _)).2.1, (one _ (List.getElem_mem _)).2.1]
      have := h.arr.lo i j hij (by simpa using hj); rwa [g0 i (by omega), g0 j hj] at this
    · rw [sz] at hj; rw [g1 i (by omega), g1 j hj, (one _ (List.getElem_mem _)).2.1, (one _ (List.getElem_mem _)).2.1]
      have := h.arr.hi i j hij (by simpa using hj); rwa [g0 i (by omega), g0 j hj] at this
    · rw [sz] at hi; rw [g1 i (by omega), (one _ (List.getElem_mem _)).2.1] at hz; rw [g1 (i+3) hi, (one _ (List.getElem_mem _)).2.1]
      have := h.arr.three z i (by simpa using hi) (by rw [g0 i (by omega)]; exact hz); rwa [g0 (i+3) hi] at this
    · rw [sz]
      refine le_trans ?_ hlam
      have : #(range l.length) ≤ #(range (C.Y + 1)) := by
        refine card_le_card_of_injOn (fun i => (l.toArray[i]!).W.2) (fun i hi => ?_) fun i hi j hj e => ?_
        · have hi := mem_range.1 (mem_coe.1 hi)
          have hW := (h.set _).2 ⟨l[i], List.getElem_mem hi, rfl⟩
          have := (windows_basic hC.P0 (hD.pos hC.hS).1 hC.hY hW).2.1
          dsimp only; rw [g0 i hi]; exact mem_coe.2 (mem_range.2 (by omega))
        · have hi := mem_range.1 (mem_coe.1 hi); have hj := mem_range.1 (mem_coe.1 hj)
          rcases lt_trichotomy i j with h1 | h1 | h1
          · have := h.arr.hi i j h1 (by simpa using hj); dsimp only at e; omega
          · exact h1
          · have := h.arr.hi j i h1 (by simpa using hi); dsimp only at e; omega
      simpa using this
    · rw [h.set, sz]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
        exact ⟨i, hi, by rw [g1 i hi]; exact (one _ (List.getElem_mem _)).2.1⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨l[i], List.getElem_mem _, by rw [g1 i hi]; exact (one _ (List.getElem_mem _)).2.1.symm⟩
    · rw [sz] at hi; rw [g1 i hi]
      obtain ⟨u1, u2, u3, -⟩ := one l[i] (List.getElem_mem _)
      exact ⟨u1, by rw [u2]; exact u3⟩
  · have hc := traverse_sum (mkWin Sc rf) _ l fun w hw => (one w hw).2.2.2
    have p := (pow_facts (τ := τ) hl).1
    simp only [mkRow, cost_bind, cost_toArrayL, val_traverseL, List.length_map]
    generalize lam ^ 2 * (lam + 2 * τ) = X at *
    have e1 : ∀ l : List (PWin Q Sc.σ1 Sc.σ2), (l.map fun w => 2300 * ((Q + 1) * ((#(inWin C.P0 w.W) + 1) * X))).sum = 2300 * ((Q + 1) * (((l.map fun w => #(inWin C.P0 w.W)).sum + l.length) * X)) := by
      intro l; induction l with
      | nil => simp
      | cons w l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    rw [e1] at hc
    have e2 : 2300 * ((Q + 1) * (((l.map fun w => #(inWin C.P0 w.W)).sum + l.length) * X)) ≤ 2300 * ((Q + 1) * ((4 * C.M) * X)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
    have e3 : 2300 * ((Q + 1) * ((4 * C.M) * X)) = 9200 * ((Q + 1) * (C.M * X)) := by ring
    have e4 : 1 * (C.M * 1) ≤ (Q + 1) * (C.M * X) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ p)
    omega

/-- **All trees of a copy, `Õ(M)`.** -/
theorem mkCopy_spec (hC : IsView C) (hK : C.K = C.P0.image Prod.snd) {G : List (List (PWin Q Sc.σ1 Sc.σ2))} (h : IsPlan C Sc G) (hrf : RdF C rf τ) (hl : 1 ≤ lam) (hlam : C.Y + 1 ≤ 2 ^ lam) :
    IsCopy C Sc 0 C.K lam (mkCopy Sc rf G).val ∧ (mkCopy Sc rf G).cost ≤ 9302 * ((Q + 1) * (Nat.log 2 C.M + 1) * (C.M * (lam ^ 2 * (lam + 2 * τ)))) := by
  have row := fun l D (hD : IsScale C.S C.M D) (hr : IsPRow C Sc D l) => mkRow_spec (Sc := Sc) (rf := rf) hC hK hD hr hrf hl hlam
  constructor
  · refine ⟨by simp only [mkCopy, val_traverseL, List.length_map]; exact h.len, fun a ha => ?_, fun D hD => ?_⟩
    · simp only [mkCopy, val_traverseL] at ha
      obtain ⟨l, hl', rfl⟩ := List.mem_map.1 ha
      obtain ⟨D, hD, hr⟩ := h.sound l hl'; exact ⟨D, hD, (row l D hD hr).1⟩
    · obtain ⟨l, hl', hr⟩ := h.full D hD
      exact ⟨_, by simp only [mkCopy, val_traverseL]; exact List.mem_map.2 ⟨l, hl', rfl⟩, (row l D hD hr).1⟩
  · have hc := cost_traverseL_le (mkRow Sc rf) G _ fun l hl' => by obtain ⟨D, hD, hr⟩ := h.sound l hl'; exact (row l D hD hr).2
    refine hc.trans ?_
    have p := (pow_facts (τ := τ) hl).1
    have M1 : 1 ≤ C.M := hC.hS.trans hC.hSM
    have v : 1 * (1 * 1) ≤ (Q + 1) * (C.M * (lam ^ 2 * (lam + 2 * τ))) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul M1 p)
    have e : (Q + 1) * (Nat.log 2 C.M + 1) * (C.M * (lam ^ 2 * (lam + 2 * τ))) = (Q + 1) * (C.M * (lam ^ 2 * (lam + 2 * τ))) * (Nat.log 2 C.M + 1) := by ring
    rw [e]
    generalize (Q + 1) * (C.M * (lam ^ 2 * (lam + 2 * τ))) = Z at *
    have hn := h.len
    have N1 : 1 ≤ Nat.log 2 C.M + 1 := by omega
    generalize Nat.log 2 C.M + 1 = N at *
    have e1 : (9300 * Z + 1) * G.length ≤ 9301 * Z * N := Nat.mul_le_mul (by omega) hn
    have e2 : 9302 * (Z * N) = 9301 * Z * N + Z * N := by ring
    have e3 : 1 ≤ Z * N := Nat.mul_pos (by omega) N1
    omega

variable {c : Par} {χ : Fin Q → ℕ} {β : ℕ}

/-- **Black box: the plan of a copy**, all of `Build` except the trees: the windows of all scales with their rows, the ranks and the layers with their pivots, the first structures for the
scores ((F1) and (F2)), and the search tree of the keys, from the array, in at most `β` steps. It does not read the profile. -/
structure Planner (c : Par) (Q : ℕ) (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) (β : ℕ) where
  plan : (Fin Q → ℕ) → Array (Option ℤ) → ℕ → Steps (List (List (PWin Q Sc.σ1 Sc.σ2)) × Dc.δ)
  ok : ∀ {χ : Fin Q → ℕ} {A : Arr} {a k}, Small c.n c.U A → Cells c A a → 1 ≤ k → k ≤ c.n' →
    (∀ f, IsPlan (viewOf c.S c.M c.Y χ [blk c.M (pts c.n c.U A) k] (blk c.M (pts c.n c.U A) k) f) Sc (plan χ a k).val.1) ∧
    Dc.rep (Hist.keys [blk c.M (pts c.n c.U A) k]) (plan χ a k).val.2 ∧ (plan χ a k).cost ≤ β

/-- The price of a build: the plan, and all trees. -/
def buildPrice (Q M lam τ β : ℕ) : ℕ := β + 9302 * ((Q + 1) * (Nat.log 2 M + 1) * (M * (lam ^ 2 * (lam + 2 * τ))))

/-- **`Build`**: the plan, and then "the trees are built from the leaves upwards". -/
def Planner.builder {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ} (Pl : Planner c Q Sc Dc β) (hS : 1 ≤ c.S) (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) :
    Builder c Q Sc Dc lam (buildPrice Q c.M lam τ β) where
  build χ a k t := do
    let p ← Pl.plan χ a k
    let G ← mkCopy Sc (Dc.rank t) p.1
    return (G, p.2)
  ok := fun {χ A a k t} hA ha k1 k2 ht => by
    obtain ⟨p1, p2, p3⟩ := Pl.ok (χ := χ) hA ha k1 k2
    have hP := isPts_block hS hA k1
    have hf := (cnt_tails hS hA (k-1)).1
    have e : ∀ P : Finset (ℕ × ℕ), Hist.keys [P] = P.image Prod.snd := fun P => by simp [Hist.keys]
    have hV : IsView (viewOf c.S c.M c.Y χ [blk c.M (pts c.n c.U A) k] (blk c.M (pts c.n c.U A) k) (cnt (c.tails A (k-1)))) :=
      ⟨hS, by change c.S ≤ c.S ^ 2; rw [pow_two]; exact Nat.le_mul_of_pos_left _ hS, Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), hP, hP,
        fun d hd => mem_keys (List.mem_singleton_self _) hd, fun d hd => mem_keys (List.mem_singleton_self _) hd, hf⟩
    obtain ⟨u1, u2⟩ := mkCopy_spec (rf := Dc.rank t) hV (e _) (p1 _) (fun z hz => Dc.rank_ok ht z hz) hl hlam
    change (mkCopy Sc (Dc.rank t) (Pl.plan χ a k).val.1).cost ≤ 9302 * ((Q + 1) * (Nat.log 2 c.M + 1) * (c.M * (lam ^ 2 * (lam + 2 * τ)))) at u2
    simp only [val_bind, cost_bind, val_pure, cost_pure, add_zero]
    refine ⟨?_, p2, by unfold buildPrice; omega⟩
    have e2 : Hist.keys0 [blk c.M (pts c.n c.U A) k] = Hist.keys [blk c.M (pts c.n c.U A) k] := by rw [e]; rfl
    rw [e2]; exact u1

end RangeLIS.PaperText.Cube
