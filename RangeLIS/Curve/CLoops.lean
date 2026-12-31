import RangeLIS.Curve.CSense

/-!
# The composition: what its loops do

**Paper:** `thm:levels`.

Values and costs of the small programs of `CMake.lean` and of the lives of `CLife.lean`, each for any state.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

/-! ### Lives -/

section Lives
variable {σ : Type} {birth : Steps σ} {f : ℕ → Ev → σ → Steps σ} {close : ℕ → σ → Steps σ}

theorem runT_snoc (v : ℕ × Ev) : ∀ (L : List (ℕ × Ev)) (x : σ), (runT f (L ++ [v]) x).val = (f v.1 v.2 (runT f L x).val).val ∧ (runT f (L ++ [v]) x).cost = (runT f L x).cost + (f v.1 v.2 (runT f L x).val).cost + 1
  | [], x => by
    constructor
    · rfl
    · simp only [List.nil_append, runT, cost_bind, cost_tick, cost_pure, val_bind, val_pure]; omega
  | w :: L, x => by
    have h := runT_snoc v L (f w.1 w.2 x).val
    refine ⟨h.1, ?_⟩
    simp only [List.cons_append, runT, cost_bind, cost_tick, val_bind] at h ⊢
    rw [h.2]; omega

theorem lifeL_event (evs : List (ℕ × Ev)) (v : ℕ × Ev) : let x := lifeL birth f close evs none; (lifeL birth f close (evs ++ [v]) none).val = (f v.1 v.2 x.val).val ∧
    (lifeL birth f close (evs ++ [v]) none).cost = x.cost + (f v.1 v.2 x.val).cost + 1 := by
  have h := runT_snoc (f := f) v evs birth.val
  refine ⟨h.1, ?_⟩
  simp only [lifeL, cost_bind, val_bind, cost_pure, val_pure] at h ⊢
  rw [h.2]; omega

theorem lifeL_close (evs : List (ℕ × Ev)) (D : ℕ) : let x := lifeL birth f close evs none; (lifeL birth f close evs (some D)).val = (close D x.val).val ∧
    (lifeL birth f close evs (some D)).cost = x.cost + (close D x.val).cost := by
  refine ⟨rfl, ?_⟩
  simp only [lifeL, cost_bind, val_bind, cost_pure, val_pure]; omega

theorem lifeL_birth : (lifeL birth f close [] none).val = birth.val ∧ (lifeL birth f close [] none).cost = birth.cost + 1 := by
  refine ⟨rfl, ?_⟩
  simp only [lifeL, runT, cost_bind, cost_tick, cost_pure]

theorem lifeL_mono (evs : List (ℕ × Ev)) (shut : Option ℕ) : (lifeL birth f close evs none).cost ≤ (lifeL birth f close evs shut).cost := by
  cases shut with
  | none => exact le_rfl
  | some D => rw [(lifeL_close evs D).2]; omega

end Lives

/-! ### Arrays -/

variable {T : Tools} {A A' : Maker}

theorem addCellsT_spec : ∀ (L : List (Box × Cell T A A')) (C : Array (Cell T A A')), let r := addCellsT L C
    r.val.2.toList = C.toList ++ L.map Prod.snd ∧ r.val.1 = L.mapIdx (fun i x => (⟨C.size + i, x.1⟩ : Term)) ∧ r.cost = 2 * L.length + 1
  | [], C => ⟨by simp [addCellsT], by simp [addCellsT], by simp [addCellsT]⟩
  | x :: L, C => by
    obtain ⟨h1, h2, h3⟩ := addCellsT_spec L (C.push x.2)
    refine ⟨?_, ?_, ?_⟩
    · show (addCellsT L (C.push x.2)).val.2.toList = _
      rw [h1]; simp
    · show (⟨C.size, x.1⟩ : Term) :: (addCellsT L (C.push x.2)).val.1 = _
      rw [h2, List.mapIdx_cons]
      congr 1
      refine List.ext_getElem (by simp) fun i _ _ => ?_
      simp only [List.getElem_mapIdx, Array.size_push]
      congr 1; omega
    · show 1 + (1 + 0 + ((addCellsT L (C.push x.2)).cost + 0)) = _
      rw [h3, List.length_cons]; omega

theorem storeL_length {α : Type} : ∀ (L : List (ℕ × α)) (l : List α), (storeL L l).val.length = l.length ∧ (storeL L l).cost = L.length + 1
  | [], l => ⟨rfl, rfl⟩
  | x :: L, l => by
    have h := storeL_length L (l.set x.1 x.2)
    refine ⟨h.1.trans (List.length_set), ?_⟩
    show 1 + (storeL L (l.set x.1 x.2)).cost = _
    rw [h.2, List.length_cons]; omega

theorem storeT_spec (o m : ℕ) : ∀ (L : List (ℕ × (T.small.High ⊕ T.small.Flat))) (C : Array (Cell T A A')) (l : List (T.small.High ⊕ T.small.Flat)), l.length = m → o + m ≤ C.size →
    (∀ i < m, C[o + i]? = l[i]?.map smallCell) → let r := storeT o m L C
      (r.val.size = C.size ∧ (∀ i < m, r.val[o + i]? = (storeL L l).val[i]?.map smallCell) ∧ ∀ j, (j < o ∨ o + m ≤ j) → r.val[j]? = C[j]?) ∧ r.cost ≤ 2 * L.length + 1
  | [], C, l, _, _, h => ⟨⟨rfl, h, fun _ _ => rfl⟩, by simp [storeT]⟩
  | x :: L, C, l, hl, hC, h => by
    by_cases hx : x.1 < m
    · have e : storeT o m (x :: L) C = (do tick; let C' ← writeA C (o + x.1) (smallCell x.2); storeT o m L C') := by rw [storeT]; simp only [hx, if_true]
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := storeT_spec o m L (C.setIfInBounds (o + x.1) (smallCell x.2)) (l.set x.1 x.2) (by rw [List.length_set, hl]) (by simpa using hC) (fun i hi => by
        rw [Array.getElem?_setIfInBounds, List.getElem?_set]
        by_cases hi' : x.1 = i
        · subst hi'
          rw [if_pos rfl, if_pos (by omega), if_pos rfl, if_pos (by omega)]; rfl
        · rw [if_neg (by omega), if_neg hi']; exact h i hi)
      rw [e]
      refine ⟨⟨h1.trans (by simp), h2, fun j hj => (h3 j hj).trans ?_⟩, ?_⟩
      · rw [Array.getElem?_setIfInBounds, if_neg (by omega)]
      · show 1 + (1 + (storeT o m L (C.setIfInBounds (o + x.1) (smallCell x.2))).cost) ≤ _
        rw [List.length_cons]; omega
    · have e : storeT o m (x :: L) C = (do tick; storeT o m L C) := by rw [storeT]; simp only [hx, if_false]
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := storeT_spec o m L C l hl hC h
      have e' : l.set x.1 x.2 = l := List.set_eq_of_length_le (by omega)
      rw [e]
      refine ⟨⟨h1, fun i hi => (h2 i hi).trans ?_, h3⟩, ?_⟩
      · show _ = (storeL L (l.set x.1 x.2)).val[i]?.map smallCell
        rw [e']
      · show 1 + (storeT o m L C).cost ≤ _
        rw [List.length_cons]; omega

/-! ### Large cells -/

variable (fh : (T.high A).St → Steps (T.high A).St) (fl : (T.low A').St → Steps (T.low A').St)

/-- One cell of a large crossing after a program. -/
def onCell : Cell T A A' → Steps (Cell T A A')
  | .inl (.inr x) => do let y ← fh x; return .inl (.inr y)
  | .inr (.inr x) => do let y ← fl x; return .inr (.inr y)
  | c => return c

theorem cellsT_spec : ∀ (L : List Term) (C : Array (Cell T A A')), (L.map Term.name).Nodup → let r := cellsT fh fl L C
    (r.val.size = C.size ∧ (∀ t ∈ L, r.val[t.name]? = C[t.name]?.map fun c => (onCell fh fl c).val) ∧ ∀ j, j ∉ L.map Term.name → r.val[j]? = C[j]?) ∧
    r.cost ≤ (L.map fun t => (C[t.name]?.map fun c => (onCell fh fl c).cost).getD 0).sum + 2 * L.length + 1
  | [], C, _ => ⟨⟨rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩, by simp [cellsT]⟩
  | t :: L, C, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    -- the state after the first term
    obtain ⟨C', e, s1, s2, s3⟩ : ∃ C' : Array (Cell T A A'), ((cellsT fh fl (t :: L) C).val = (cellsT fh fl L C').val ∧
        (cellsT fh fl (t :: L) C).cost ≤ (C[t.name]?.map fun c => (onCell fh fl c).cost).getD 0 + 2 + (cellsT fh fl L C').cost) ∧ C'.size = C.size ∧
        C'[t.name]? = C[t.name]?.map (fun c => (onCell fh fl c).val) ∧ ∀ j, j ≠ t.name → C'[j]? = C[j]? := by
      rw [cellsT]
      rcases hc : C[t.name]? with _ | (x | x) | (x | x)
      · exact ⟨C, ⟨rfl, by simp only [hc, cost_bind, cost_tick, Option.map_none, Option.getD_none]; omega⟩, rfl, by rw [hc]; rfl, fun _ _ => rfl⟩
      · exact ⟨C, ⟨rfl, by simp only [hc, cost_bind, cost_tick, Option.map_some, Option.getD_some, onCell, cost_pure]; omega⟩, rfl, by rw [hc]; rfl, fun _ _ => rfl⟩
      · have hs : t.name < C.size := (Array.getElem?_eq_some_iff.1 hc).1
        refine ⟨C.setIfInBounds t.name (.inl (.inr (fh x).val)), ⟨rfl, ?_⟩, by simp, ?_, fun j hj => ?_⟩
        · simp only [cost_bind, cost_tick, Option.map_some, Option.getD_some, onCell, cost_pure, cost_writeA, val_writeA]; omega
        · rw [Array.getElem?_setIfInBounds, if_pos rfl, if_pos hs]; rfl
        · rw [Array.getElem?_setIfInBounds, if_neg (Ne.symm hj)]
      · exact ⟨C, ⟨rfl, by simp only [hc, cost_bind, cost_tick, Option.map_some, Option.getD_some, onCell, cost_pure]; omega⟩, rfl, by rw [hc]; rfl, fun _ _ => rfl⟩
      · have hs : t.name < C.size := (Array.getElem?_eq_some_iff.1 hc).1
        refine ⟨C.setIfInBounds t.name (.inr (.inr (fl x).val)), ⟨rfl, ?_⟩, by simp, ?_, fun j hj => ?_⟩
        · simp only [cost_bind, cost_tick, Option.map_some, Option.getD_some, onCell, cost_pure, cost_writeA, val_writeA]; omega
        · rw [Array.getElem?_setIfInBounds, if_pos rfl, if_pos hs]; rfl
        · rw [Array.getElem?_setIfInBounds, if_neg (Ne.symm hj)]
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := cellsT_spec L C' hn.2
    have ne : ∀ u ∈ L, u.name ≠ t.name := fun u hu h => hn.1 (h ▸ List.mem_map_of_mem hu)
    refine ⟨⟨(congrArg Array.size e.1).trans (h1.trans s1), fun u hu => ?_, fun j hj => ?_⟩, e.2.trans ?_⟩
    · rw [e.1]
      rcases List.mem_cons.1 hu with rfl | hu
      · rw [h3 _ hn.1, s2]
      · rw [h2 u hu, s3 _ (ne u hu)]
    · rw [List.map_cons, List.mem_cons, not_or] at hj
      rw [e.1, h3 j hj.2, s3 j hj.1]
    · have e5 : (L.map fun t => (C'[t.name]?.map fun c => (onCell fh fl c).cost).getD 0) = L.map fun t => (C[t.name]?.map fun c => (onCell fh fl c).cost).getD 0 :=
        List.map_congr_left fun u hu => by rw [s3 _ (ne u hu)]
      rw [e5] at h4
      rw [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- A loop over generations, with an invariant that depends on the part already done. -/
theorem eachT_ind {σ α : Type} (f : α → σ → Steps σ) (P : List α → σ → ℕ → Prop) (hs : ∀ l x s c, P l s c → P (l ++ [x]) (f x s).val (c + (f x s).cost + 1)) :
    ∀ (L l : List α) (s : σ) (c : ℕ), P l s c → ∃ c', P (l ++ L) (eachT f L s).val c' ∧ c + (eachT f L s).cost = c' + 1
  | [], l, s, c, h => ⟨c, by rw [List.append_nil]; exact h, rfl⟩
  | x :: L, l, s, c, h => by
    obtain ⟨c', h1, h2⟩ := eachT_ind f P hs L (l ++ [x]) (f x s).val _ (hs l x s c h)
    refine ⟨c', by rw [List.append_assoc] at h1; exact h1, ?_⟩
    show c + (1 + ((f x s).cost + (eachT f L (f x s).val).cost)) = _
    omega

end RangeLIS.Curve.Ind.Comp
