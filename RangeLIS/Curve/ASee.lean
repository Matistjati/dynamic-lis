import RangeLIS.Curve.ATurn
import RangeLIS.Curve.ANum
import RangeLIS.Curve.TTriangle

/-!
# T4: the two passes over the generations at an event

**Paper:** `lem:regions`.

"At each event only the path containing that point in its span sees the event" (`see_spec`); "At retirement build …" (`end_spec`).  Every other record stays.
`turns_span`: the points of a span after an event.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf.Piece (Turns)

/-! ### Points in a span -/

theorem ptsOf_sorted {b : Box} {Z : List Point} (h : Sorted Z) : Sorted (ptsOf b Z) := h.filter _

theorem mem_ptsOf {b : Box} {Z : List Point} {z : Point} : z ∈ ptsOf b Z ↔ z ∈ Z ∧ b.Sees z.2 := by simp [ptsOf]

theorem Sorted.nodup {Z : List Point} (h : Sorted Z) : Z.Nodup := h.imp fun {a b} (q : a.1 < b.1) e => by rw [e] at q; exact lt_irrefl _ q

theorem ptsOf_erase {b : Box} {Z : List Point} (h : Sorted Z) (z : Point) : ptsOf b (Z.erase z) = if b.Sees z.2 then (ptsOf b Z).erase z else ptsOf b Z := by
  have nd := Sorted.nodup h
  have nd' := Sorted.nodup (ptsOf_sorted (b := b) h)
  have s1 : Sorted (ptsOf b (Z.erase z)) := ptsOf_sorted (h.sublist List.erase_sublist)
  split_ifs with c
  · refine sorted_ext s1 ((ptsOf_sorted h).sublist List.erase_sublist) fun x => ?_
    rw [mem_ptsOf, nd.mem_erase_iff, nd'.mem_erase_iff, mem_ptsOf]; tauto
  · refine sorted_ext s1 (ptsOf_sorted h) fun x => ?_
    rw [mem_ptsOf, nd.mem_erase_iff, mem_ptsOf]
    exact ⟨fun q => ⟨q.1.2, q.2⟩, fun q => ⟨⟨fun e => c (by rw [← e]; exact q.2), q.1⟩, q.2⟩⟩

theorem turns_span {b : Box} {Z Z' : List Point} {z : Point} {up : Bool} (h : Sorted Z) (h' : Sorted Z') (t : Turns up z Z Z') :
    (b.Sees z.2 → Turns up z (ptsOf b Z) (ptsOf b Z')) ∧ (¬ b.Sees z.2 → ptsOf b Z' = ptsOf b Z) := by
  cases up with
  | true =>
    obtain ⟨a, rfl⟩ := t
    refine ⟨fun c => ⟨mem_ptsOf.2 ⟨a, c⟩, by rw [ptsOf_erase h', if_pos c]⟩, fun c => by rw [ptsOf_erase h', if_neg c]⟩
  | false =>
    obtain ⟨a, rfl⟩ := t
    refine ⟨fun c => ⟨mem_ptsOf.2 ⟨a, c⟩, by rw [ptsOf_erase h, if_pos c]⟩, fun c => by rw [ptsOf_erase h, if_neg c]⟩

/-! ### The event at the generations of the path -/

def seenLog (z : Point) (up : Bool) (r : GenLog) : GenLog := { r with seen := r.seen + 1, shelf := (r.shelf.put z up).val }

theorem see_spec (z : Point) (up : Bool) (c : ℕ) : ∀ (L : List ℕ) (G : Array GenLog), L.Nodup → (∀ i ∈ L, i < G.size) → (∀ i ∈ L, ∀ r, G[i]? = some r → (r.shelf.put z up).cost ≤ c) →
    (seeT z up L G).val.size = G.size ∧ (∀ j, (seeT z up L G).val[j]? = if j ∈ L then (G[j]?).map (seenLog z up) else G[j]?) ∧ (seeT z up L G).cost ≤ (c + 2) * L.length + 1
  | [], G, _, _, _ => ⟨rfl, fun j => by simp [seeT], by simp [seeT]⟩
  | i :: L, G, nd, hi, hc => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    have si := hi i List.mem_cons_self
    have e : G[i]? = some G[i] := Array.getElem?_eq_getElem si
    have oth : ∀ j, j ≠ i → (G.setIfInBounds i (seenLog z up G[i]))[j]? = G[j]? := fun j h => Array.getElem?_setIfInBounds_ne (Ne.symm h)
    obtain ⟨a, b, d⟩ := see_spec z up c L (G.setIfInBounds i (seenLog z up G[i])) n2 (fun j hj => by rw [Array.size_setIfInBounds]; exact hi j (List.mem_cons_of_mem _ hj)) fun j hj r hr => by
      rw [oth j fun q => n1 (q ▸ hj)] at hr; exact hc j (List.mem_cons_of_mem _ hj) r hr
    have ev : (seeT z up (i :: L) G).val = (seeT z up L (G.setIfInBounds i (seenLog z up G[i]))).val := by
      simp only [seeT, val_bind, e, val_writeA]; rfl
    refine ⟨by rw [ev, a, Array.size_setIfInBounds], fun j => ?_, ?_⟩
    · rw [ev, b]
      by_cases q : j = i
      · subst q
        rw [if_neg n1, if_pos List.mem_cons_self, e, Array.getElem?_setIfInBounds_self_of_lt si]; rfl
      · rw [oth j q]
        by_cases m : j ∈ L
        · rw [if_pos m, if_pos (List.mem_cons_of_mem _ m)]
        · rw [if_neg m, if_neg (by simp [q, m])]
    · have h := hc i List.mem_cons_self _ e
      have : (seeT z up (i :: L) G).cost = 1 + ((G[i].shelf.put z up).cost + (1 + (seeT z up L (G.setIfInBounds i (seenLog z up G[i]))).cost)) := by
        simp only [seeT, cost_bind, cost_tick, val_bind, e, val_writeA, cost_writeA]; rfl
      rw [this, List.length_cons, Nat.mul_succ]; omega

/-! ### The retirements -/

def shutLog (b : ℤ) (n : ℕ) (Z : List Point) (r : GenLog) : GenLog :=
  { r with stop := some n, index := some (changeT r.g.dom.r₁ r.g.dom.c₂ (triangleT Z b r.g.dom.r₁ r.g.dom.c₂).val.2 r.base).val }

def endCost (b : ℤ) (Z : List Point) (r : GenLog) : ℕ := (triangleT Z b r.g.dom.r₁ r.g.dom.c₂).cost + (changeT r.g.dom.r₁ r.g.dom.c₂ (triangleT Z b r.g.dom.r₁ r.g.dom.c₂).val.2 r.base).cost + 2

theorem end_spec (b : ℤ) (n : ℕ) : ∀ (L : List Shut) (G : Array GenLog), (L.map Shut.i).Nodup → (∀ x ∈ L, x.i < G.size) →
    (endT b n L G).val.size = G.size ∧ (∀ x ∈ L, (endT b n L G).val[x.i]? = (G[x.i]?).map (shutLog b n x.pts)) ∧ (∀ j, j ∉ L.map Shut.i → (endT b n L G).val[j]? = G[j]?) ∧
      (endT b n L G).cost = (L.map fun x => ((G[x.i]?).map (endCost b x.pts)).getD 0).sum + 1
  | [], G, _, _ => ⟨rfl, by simp, fun _ _ => rfl, rfl⟩
  | x :: L, G, nd, hi => by
    rw [List.map_cons] at nd
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    have si := hi x List.mem_cons_self
    have e : G[x.i]? = some G[x.i] := Array.getElem?_eq_getElem si
    have oth : ∀ j, j ≠ x.i → (G.setIfInBounds x.i (shutLog b n x.pts G[x.i]))[j]? = G[j]? := fun j h => Array.getElem?_setIfInBounds_ne (Ne.symm h)
    have ne : ∀ x' ∈ L, x'.i ≠ x.i := fun x' h q => n1 (q ▸ List.mem_map_of_mem h)
    obtain ⟨a, b1, c, d⟩ := end_spec b n L (G.setIfInBounds x.i (shutLog b n x.pts G[x.i])) n2 fun x' h => by rw [Array.size_setIfInBounds]; exact hi x' (List.mem_cons_of_mem _ h)
    have ev : (endT b n (x :: L) G).val = (endT b n L (G.setIfInBounds x.i (shutLog b n x.pts G[x.i]))).val := by
      simp only [endT, val_bind, e, val_writeA]; rfl
    refine ⟨by rw [ev, a, Array.size_setIfInBounds], fun x' h => ?_, fun j h => ?_, ?_⟩
    · rw [ev]
      rcases List.mem_cons.1 h with rfl | h
      · rw [c _ n1, e, Array.getElem?_setIfInBounds_self_of_lt si]; rfl
      · rw [b1 x' h, oth _ (ne x' h)]
    · rw [List.map_cons, List.mem_cons, not_or] at h
      rw [ev, c j h.2, oth j h.1]
    · have : (endT b n (x :: L) G).cost = endCost b x.pts G[x.i] + (endT b n L (G.setIfInBounds x.i (shutLog b n x.pts G[x.i]))).cost := by
        simp only [endT, cost_bind, cost_tick, val_bind, e, val_writeA, cost_writeA, endCost]
        show _ = _ + (endT b n L (G.setIfInBounds x.i (shutLog b n x.pts G[x.i]))).cost
        simp only [shutLog]; omega
      rw [this, d, List.map_cons, List.sum_cons, e]
      have q : (L.map fun x' : Shut => (((G.setIfInBounds x.i (shutLog b n x.pts G[x.i]))[x'.i]?).map (endCost b x'.pts)).getD 0) = L.map fun x' : Shut => ((G[x'.i]?).map (endCost b x'.pts)).getD 0 :=
        List.map_congr_left fun x' h => by rw [oth _ (ne x' h)]
      rw [q, Option.map_some, Option.getD_some, add_assoc]

/-! ### New generations -/

theorem enters_spec (fx : Fix) (Qs : ℕ) : ∀ (L : List Plan) (E : List Gen) (G : Array GenLog), L.length = E.length → let G' := (entersT fx Qs L E G).val
    G'.size = G.size + L.length ∧ (∀ j < G.size, G'[j]? = G[j]?) ∧ (∀ n (h : n < L.length) (h' : n < E.length), G'[G.size + n]? = some (enterT fx Qs L[n] E[n]).val) ∧
      (entersT fx Qs L E G).cost = ((L.zip E).map fun x => (enterT fx Qs x.1 x.2).cost + 2).sum + 1
  | [], [], G, _ => ⟨rfl, fun _ _ => rfl, fun n h => absurd h (Nat.not_lt_zero _), rfl⟩
  | [], _ :: _, _, h => absurd h (by simp)
  | _ :: _, [], _, h => absurd h (by simp)
  | P :: L, g :: E, G, h => by
    have s : (G.push (enterT fx Qs P g).val).size = G.size + 1 := Array.size_push _
    obtain ⟨a, b, c, d⟩ := enters_spec fx Qs L E (G.push (enterT fx Qs P g).val) (by simpa using h)
    have ev : (entersT fx Qs (P :: L) (g :: E) G).val = (entersT fx Qs L E (G.push (enterT fx Qs P g).val)).val := rfl
    intro G'
    refine ⟨?_, fun j hj => ?_, fun n h1 h2 => ?_, ?_⟩
    · show (entersT fx Qs (P :: L) (g :: E) G).val.size = _
      rw [ev, a, s, List.length_cons]; omega
    · show (entersT fx Qs (P :: L) (g :: E) G).val[j]? = _
      rw [ev, b j (by omega), Array.getElem?_push_lt hj, Array.getElem?_eq_getElem hj]
    · show (entersT fx Qs (P :: L) (g :: E) G).val[_]? = _
      rw [ev]
      cases n with
      | zero => rw [Nat.add_zero, b _ (by omega), Array.getElem?_push_size]; rfl
      | succ n =>
        have := c n (by simpa using h1) (by simpa using h2)
        rw [s, show G.size + 1 + n = G.size + (n + 1) by omega] at this
        rw [this]; rfl
    · have : (entersT fx Qs (P :: L) (g :: E) G).cost = 1 + ((enterT fx Qs P g).cost + (1 + (entersT fx Qs L E (G.push (enterT fx Qs P g).val)).cost)) := rfl
      rw [this, d, List.zip_cons_cons, List.map_cons, List.sum_cons]; show _ = (enterT fx Qs P g).cost + 2 + _ + 1; omega

end RangeLIS.Curve.Ind.Logs
