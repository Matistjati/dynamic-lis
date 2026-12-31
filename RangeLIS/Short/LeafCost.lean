import RangeLIS.Short.LeafPrice

/-!
# Leaf units, part 22: the costs

**Paper (short proof):** `lem:small`, `lem:prices`: "`≲ 1 + m` for the birth, `≲ S` for each event".

`event_le`, `finish_le`: one command costs `≤ c S` (for `finish`: for each event of the period); **`run_cost`**: all commands; **`birth_cost`**: the birth and the weights of all terms.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps WaveLIS
open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Little hiding Dense
open RangeLIS.Curve.Ind (Truth Place)
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.BelowHalf.Store (Table tableGood)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Little.Parts} {W : Truth} {q : Site} {r : Life} {E : Env}

theorem up {a S : ℕ} (h : 1 ≤ S) : a ≤ a * S := Nat.le_mul_of_pos_right _ h

theorem gap_le (h : 1 ≤ q.S) : gapUnit q (exactOf P q) (rectsOf P q * q.S) ≤ gapOf P q * q.S := by
  unfold gapUnit gapOf
  dsimp only
  generalize (Log.price₂.1).unit q.n 0 = l
  generalize q.ws.length = w
  generalize exactOf P q + 1 = c
  generalize rectsOf P q = R
  generalize q.S = S at *
  have X : R * S + 1 ≤ (R + 1) * S := by rw [Nat.add_mul, Nat.one_mul]; omega
  have cX : c * (R * S + 1) ≤ c * ((R + 1) * S) := Nat.mul_le_mul_left _ X
  have w1 : w * (2 * (R * S + 1) + 2 * (c * (R * S + 1)) + 1) ≤ w * ((2 * (R + 1) + 2 * (c * (R + 1)) + 1) * S) := by
    refine Nat.mul_le_mul_left _ ?_
    have e : (2 * (R + 1) + 2 * (c * (R + 1)) + 1) * S = 2 * ((R + 1) * S) + 2 * (c * ((R + 1) * S)) + S := by ring
    rw [e]; omega
  have l1 := up (a := l) h
  have l2 := up (a := w + 1) h
  have e : (l + (w + 1) + (w * (2 * (R + 1) + 2 * (c * (R + 1)) + 1) + 1) + (R + 1 + c * (R + 1))) * S =
      l * S + (w + 1) * S + (w * ((2 * (R + 1) + 2 * (c * (R + 1)) + 1) * S) + S) + ((R + 1) * S + c * ((R + 1) * S)) := by ring
  rw [e]; omega

theorem event_le (h : 1 ≤ q.S) : eventUnit P q (exactOf P q) (rectsOf P q * q.S) ≤ actOf P q * q.S := by
  have g := gap_le (P := P) h
  unfold eventUnit actOf
  generalize gapUnit q (exactOf P q) (rectsOf P q * q.S) = x at *
  generalize gapOf P q = y at *
  generalize (3 * q.look + (q.ws.length + 1) * (2 * (exactOf P q * (rectsOf P q + 1)) + 1) + 2) * q.fan + 1 = z
  generalize P.step q = p
  generalize q.look = k
  generalize q.fan = f
  generalize q.S = S at *
  have a : f * (2 * k + x + 2 * k + 1) ≤ f * ((4 * k + y + 1) * S) := by
    refine Nat.mul_le_mul_left _ ?_
    have e : (4 * k + y + 1) * S = 4 * (k * S) + y * S + S := by ring
    have := up (a := k) h
    rw [e]; omega
  have b := up (a := f) h
  have e : (p + f * (4 * k + y + 1) + 2 * f + 4 + z) * S = p * S + f * ((4 * k + y + 1) * S) + 2 * (f * S) + 4 * S + z * S := by ring
  rw [e]; omega

theorem finish_le (h : 1 ≤ q.S) : finishUnit q (exactOf P q) (rectsOf P q * q.S) ≤ actOf P q * q.S := by
  unfold finishUnit actOf
  generalize P.step q + q.fan * (4 * q.look + gapOf P q + 1) + 2 * q.fan + 4 = p
  generalize exactOf P q = c
  generalize rectsOf P q = R
  generalize q.look = k
  generalize q.ws.length + 1 = w
  generalize q.fan = f
  generalize q.S = S at *
  have X : R * S + 1 ≤ (R + 1) * S := by rw [Nat.add_mul, Nat.one_mul]; omega
  have a : w * (2 * (c * (R * S + 1)) + 1) ≤ w * ((2 * (c * (R + 1)) + 1) * S) := by
    refine Nat.mul_le_mul_left _ ?_
    have := Nat.mul_le_mul_left c X
    have e : (2 * (c * (R + 1)) + 1) * S = 2 * (c * ((R + 1) * S)) + S := by ring
    rw [e]; omega
  have b : (k + w * (2 * (c * (R * S + 1)) + 1) + 2 + 2 * k) * f ≤ ((3 * k + w * (2 * (c * (R + 1)) + 1) + 2) * S) * f := by
    refine Nat.mul_le_mul_right _ ?_
    have := up (a := k) h
    have e : (3 * k + w * (2 * (c * (R + 1)) + 1) + 2) * S = 3 * (k * S) + w * ((2 * (c * (R + 1)) + 1) * S) + 2 * S := by ring
    rw [e]; omega
  have e : (p + ((3 * k + w * (2 * (c * (R + 1)) + 1) + 2) * f + 1)) * S = p * S + ((3 * k + w * (2 * (c * (R + 1)) + 1) + 2) * S) * f + S := by ring
  rw [e]
  have := Nat.zero_le (p * S)
  omega

/-- **All commands**: `≲ S` for each event. -/
theorem run_cost (hP : P.Good K V) (h : Alive W E r) : ∀ k ≤ r.cs.length, ∑ i ∈ Finset.range k, r.gprice (leafOf K siteOf) i ≤ 2 * actOf P (siteOf r.G) * (r.events k * r.G.N.S) := by
  have w := h.ok.right
  have S1 : 1 ≤ (siteOf r.G).S := by obtain ⟨S, -⟩ := sit_of h; have := S.given.site.bins; omega
  have hN := nice_all P (siteOf r.G)
  have pr : ∀ {k : ℕ} {D : ℕ} {c : Cmd}, r.cs[k]? = some (D, c) → r.gprice (leafOf K siteOf) k = ((r.gplay (leafOf K siteOf) k).act K D c).cost := fun {k D c} e => by
    unfold Life.gprice
    rw [e]
    change ((r.gplay (leafOf K siteOf) k).act K D c).cost + 0 + 0 = _
    rfl
  have st : ∀ {k : ℕ} {D : ℕ} {c : Cmd}, r.cs[k]? = some (D, c) → _ := fun {k D c} e => (one_step hP h hN e (life_state hP h hN k (List.getElem?_eq_some_iff.1 e).1.le)).2
  intro k hk
  have p := paid (f := r.gprice (leafOf K siteOf)) (C := actOf P (siteOf r.G) * r.G.N.S) w (fun i D v e => ?_) (fun i D e => ?_) (fun i D e => ?_) k hk
  · refine le_trans (Nat.le_add_right _ _) (p.trans (le_of_eq (by ring)))
  · rw [pr e]; exact (st e).trans (event_le S1)
  · rw [pr e]; exact Nat.le_zero.1 (st e)
  · rw [pr e]; exact (st e).trans (Nat.mul_le_mul_right _ (finish_le S1))

/-- **The birth**, with the weights of all terms. -/
theorem birth_cost (hP : P.Good K V) (h : Alive W E r) : r.gbirth (leafOf K siteOf) ≤ birthOf P (siteOf r.G) * (1 + r.G.Z.length) := by
  obtain ⟨S, hZ⟩ := sit_of h
  have hG := S.given
  have tf := tree_facts hG
  have S1 : 1 ≤ (siteOf r.G).S := by have := hG.site.bins; omega
  have w := h.ok.right
  have fl := life_state hP h (nice_all P (siteOf r.G)) 0 (Nat.zero_le _)
  rw [Life.saved_zero, Life.date_zero] at fl
  have wd := wide_all P (siteOf r.G) le_rfl
  obtain ⟨-, c0⟩ := birth_eq hP h
  have c1 := (tri_build hP triangleGood.2 hG).2
  have c2 := (Little.items_spec (partOf (siteOf r.G) (listOf W r.G.I r.G.I.D₀)) []).2
  have few := tf.few
  have pts := points_le (q := siteOf r.G) S
  have c4 := (tableGood.2 Gap (ents (siteOf r.G) W r.G.I r.G.I.D₀).length 0 (ents (siteOf r.G) W r.G.I r.G.I.D₀).length (Int.natCast_nonneg _) (by omega)).1.2.trans (look_le S)
  have c3 : (traverseL (infoT (triOf K (siteOf r.G) W r.G.I r.G.I.D₀ r.G.I.D₀)) (ents (siteOf r.G) W r.G.I r.G.I.D₀)).cost ≤
      infoUnit (siteOf r.G) * (((ents (siteOf r.G) W r.G.I r.G.I.D₀).map fun e => e.pts.length).sum + (ents (siteOf r.G) W r.G.I r.G.I.D₀).length) + (ents (siteOf r.G) W r.G.I r.G.I.D₀).length + 1 := by
    rw [cost_traverseL]
    have a := sum_mul_le (ents (siteOf r.G) W r.G.I r.G.I.D₀) (fun e => (infoT (triOf K (siteOf r.G) W r.G.I r.G.I.D₀ r.G.I.D₀) e).cost) (fun e => infoUnit (siteOf r.G) + infoUnit (siteOf r.G) * e.pts.length) 1 fun e he => by
      obtain ⟨-, -, -, -, a⟩ := info_spec S hP he
      rw [Nat.mul_one]; exact a.trans (le_of_eq (by ring))
    rw [Nat.mul_one, sum_lin] at a
    refine Nat.add_le_add_right (Nat.add_le_add_right (a.trans (le_of_eq (by ring))) _) _
  -- the weights
  have we : (((leafOf K siteOf).view (r.gplay (leafOf K siteOf) 0)).all.val.map (Life.weight ((leafOf K siteOf).view (r.gplay (leafOf K siteOf) 0)))).sum ≤
      sizeUnit (siteOf r.G) * (1 + (listOf W r.G.I r.G.I.D₀).length) + (siteOf r.G).fan * (listOf W r.G.I r.G.I.D₀).length := by
    have z := sizes_le S hP le_rfl le_rfl S.given.story.span fl wd
    set s := r.gplay (leafOf K siteOf) 0
    change (s.ids.map (Life.weight (s.view K))).sum ≤ _
    change (s.ids.map fun j => ((((s.term K j).val.map TermView.size).getD 0))).sum * _ ≤ _ at z
    rw [fl.ids, List.map_map] at z ⊢
    have two : (ents (siteOf r.G) W r.G.I r.G.I.D₀).map (Life.weight (s.view K) ∘ BelowHalf.Entry.id) =
        (ents (siteOf r.G) W r.G.I r.G.I.D₀).map fun e => ((fun j => ((((s.term K j).val.map TermView.size).getD 0))) ∘ BelowHalf.Entry.id) e + e.pts.length := List.map_congr_left fun e he => by
      obtain ⟨x, g, -, -, a3, -⟩ := term_val S hP le_rfl le_rfl S.given.story.span fl wd he
      change Life.weight (s.view K) e.id = (((s.term K e.id).val.map TermView.size).getD 0) + e.pts.length
      unfold Life.weight
      change (match (s.term K e.id).val with | some τ => τ.size + τ.points | none => 1) = _
      rw [a3]; rfl
    rw [two, List.sum_map_add]
    refine Nat.add_le_add ?_ pts
    refine Nat.le_of_mul_le_mul_right (z.trans ?_) S1
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have := up (a := (listOf W r.G.I r.G.I.D₀).length) S1
    rw [Nat.add_mul, Nat.one_mul]; omega
  unfold Life.gbirth
  have c0' : ((leafOf K siteOf).birth r.G).cost = _ := c0
  rw [c0', hZ]
  have ws : (siteOf r.G).ws.length = r.G.sd.χ.toList.length := rfl
  unfold birthOf
  rw [ws]
  change (partOf (siteOf r.G) (listOf W r.G.I r.G.I.D₀)).entries.length + 3 * _ ≤ _ at few
  change _ ≤ (ents (siteOf r.G) W r.G.I r.G.I.D₀).length + 3 * _ + 1 at c2
  change (ents (siteOf r.G) W r.G.I r.G.I.D₀).length + 3 * _ ≤ _ at few
  generalize (listOf W r.G.I r.G.I.D₀).length = m at *
  generalize (ents (siteOf r.G) W r.G.I r.G.I.D₀).length = l at *
  generalize ((ents (siteOf r.G) W r.G.I r.G.I.D₀).map fun e => e.pts.length).sum = y at *
  generalize infoUnit (siteOf r.G) = i at *
  generalize sizeUnit (siteOf r.G) = z at *
  generalize (siteOf r.G).fan = f at *
  generalize P.birth triangleGood.1 (siteOf r.G) = t at *
  generalize (siteOf r.G).look = k at *
  generalize r.G.sd.χ.toList.length = x at *
  have l1 : l ≤ 4 * (f * (1 + m)) := by have : 4 * f * (m + 1) = 4 * (f * (1 + m)) := by ring
                                        omega
  have f1 : f * m ≤ f * (1 + m) := Nat.mul_le_mul_left _ (by omega)
  have i1 : i * (y + l) ≤ i * (5 * (f * (1 + m))) := Nat.mul_le_mul_left _ (by omega)
  have x1 := up (a := x + 1) (S := 1 + m) (by omega)
  have k1 := up (a := k) (S := 1 + m) (by omega)
  have few' : l + 3 * (partOf (siteOf r.G) (listOf W r.G.I r.G.I.D₀)).splits ≤ 4 * (f * (1 + m)) := few.trans (le_of_eq (by ring))
  have t1 : t * (m + 1) = t * (1 + m) := by ring
  have e : (x + 1 + t + (4 * f + 1) + (i * (5 * f) + 4 * f + 1) + 3 * (4 * f + 1) + k + z + f) * (1 + m) =
      (x + 1) * (1 + m) + t * (1 + m) + (4 * (f * (1 + m)) + (1 + m)) + (i * (5 * (f * (1 + m))) + 4 * (f * (1 + m)) + (1 + m)) + 3 * (4 * (f * (1 + m)) + (1 + m)) + k * (1 + m) + z * (1 + m) + f * (1 + m) := by ring
  rw [e]
  omega

end RangeLIS.Short.Leaf
