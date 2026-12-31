module

public import RangeLIS.BelowHalf.FileDefs
public import RangeLIS.BelowHalf.GridPhase
public import RangeLIS.GapRun

/-!
# Range LIS with both operations below `√n`, part 2: the phases of rewritten slots

A piece `old` of the slots becomes `new`; the slots before and after it stay.
* `gone`, `come`: the slots that lose an index, and those that get one; an index that stays in its slot is in neither.
* **`gone_legal`, `come_legal`**: first `gone`, then `come` is a legal list that turns the old slots into the new ones, if the new ones are proper.
  Between the two parts the slots are `kept`: exactly what is the same before and after. The other order is not legal: an index that moves would be
  in two slots.
* `clearsS_spec`, `fillsS_spec`, `ownS_spec`: the counted programs of `FileDefs.lean` compute these.
* `gapStep_turns`: the slots that one operation of the tree rewrites are consecutive, each written once (used by all of this).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps Gap

/-! ### Lists -/

/-- What a slot with `c` loses when it becomes `d`. -/
def lose (c d : Option ℕ) : Option ℕ := if c = d then none else c

/-- The erasing phases, the first slot being number `k`. -/
def gone : ℕ → Slots → Slots → List Phase
  | k, c :: old, d :: new => (lose c d).toList.map (fun q => ⟨k, q, false⟩) ++ gone (k + 1) old new
  | _, _, _ => []

/-- The filling phases. -/
def come : ℕ → Slots → Slots → List Phase
  | k, c :: old, d :: new => (lose d c).toList.map (fun q => ⟨k, q, true⟩) ++ come (k + 1) old new
  | _, _, _ => []

/-- What is in both. -/
def kept : Slots → Slots → Slots
  | c :: old, d :: new => (if c = d then c else none) :: kept old new
  | _, _ => []

theorem after_append (f : Slots) (zs zs' : List Phase) : after f (zs ++ zs') = after (after f zs) zs' := List.foldl_append

theorem act_mid (X Y : Slots) (c : Option ℕ) (q : ℕ) (b : Bool) :
    Phase.act (X ++ c :: Y) ⟨X.length, q, b⟩ = X ++ (if b then some q else none) :: Y := by
  rw [Phase.act, List.set_append_right _ _ le_rfl]; simp

theorem get_mid (X Y : Slots) (c : Option ℕ) : (X ++ c :: Y)[X.length]? = some c := by
  rw [List.getElem?_append_right le_rfl]; simp

theorem gone_legal (n : ℕ) (Y : Slots) : ∀ (old new X : Slots), old.length = new.length →
    Legal n (X ++ old ++ Y) (gone X.length old new) ∧ after (X ++ old ++ Y) (gone X.length old new) = X ++ kept old new ++ Y
  | [], [], X, _ => ⟨trivial, rfl⟩
  | c :: old, d :: new, X, h => by
    have ih := gone_legal n Y old new (X ++ [if c = d then c else none]) (by simpa using h)
    rw [List.length_append, List.length_singleton] at ih
    have e : ∀ (x : Option ℕ) (W : Slots), X ++ [x] ++ W ++ Y = X ++ x :: (W ++ Y) := fun x W => by simp
    rw [e, e] at ih
    have e' : ∀ (x : Option ℕ) (W : Slots), X ++ x :: W ++ Y = X ++ x :: (W ++ Y) := fun x W => by simp
    rw [gone, kept, e', e']
    by_cases hcd : c = d
    · simp only [lose, hcd, if_true, Option.toList_none, List.map_nil, List.nil_append] at ih ⊢
      exact ih
    · cases c with
      | none => simp only [lose, hcd, if_false, Option.toList_none, List.map_nil, List.nil_append] at ih ⊢; exact ih
      | some q =>
        simp only [lose, hcd, if_false, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at ih ⊢
        have a := act_mid X (old ++ Y) (some q) q false
        simp only [Bool.false_eq_true, if_false] at a
        refine ⟨⟨by unfold Phase.Ok; simpa using get_mid X (old ++ Y) (some q), by rw [a]; exact ih.1⟩, ?_⟩
        rw [after, List.foldl_cons, a]; exact ih.2
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem owners_kept : ∀ old new : Slots, (owners (kept old new)).Sublist (owners new)
  | c :: old, d :: new => by
    rw [kept, owners_cons, owners_cons]
    refine List.Sublist.append ?_ (owners_kept old new)
    split_ifs with h
    · rw [h]
    · exact List.nil_sublist _
  | [], _ => List.nil_sublist _
  | _ :: _, [] => List.nil_sublist _

theorem come_legal {n : ℕ} (Y : Slots) : ∀ (old new X : Slots), old.length = new.length → Proper n (X ++ new ++ Y) →
    Legal n (X ++ kept old new ++ Y) (come X.length old new) ∧ after (X ++ kept old new ++ Y) (come X.length old new) = X ++ new ++ Y
  | [], [], X, _, _ => ⟨trivial, rfl⟩
  | c :: old, d :: new, X, h, hp => by
    have e : ∀ (x : Option ℕ) (W : Slots), X ++ [x] ++ W ++ Y = X ++ x :: (W ++ Y) := fun x W => by simp
    have e' : ∀ (x : Option ℕ) (W : Slots), X ++ x :: W ++ Y = X ++ x :: (W ++ Y) := fun x W => by simp
    have ih := come_legal Y old new (X ++ [d]) (by simpa using h) (by rwa [e, ← e'])
    rw [List.length_append, List.length_singleton, e, e] at ih
    rw [e'] at hp
    rw [come, kept, e', e']
    by_cases hcd : c = d
    · simp only [lose, hcd, if_true, Option.toList_none, List.map_nil, List.nil_append] at ih ⊢
      exact ih
    · have hdc : ¬ d = c := fun h => hcd h.symm
      cases d with
      | none => simp only [lose, hcd, hdc, if_false, Option.toList_none, List.map_nil, List.nil_append] at ih ⊢; exact ih
      | some q =>
        simp only [lose, hcd, hdc, if_false, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at ih ⊢
        have a := act_mid X (kept old new ++ Y) none q true
        simp only [if_true] at a
        have nd := hp.1
        rw [owners_append, owners_cons] at nd
        have nd' : (q :: (owners X ++ owners (new ++ Y))).Nodup :=
          (List.perm_middle (l₁ := owners X) (a := q) (l₂ := owners (new ++ Y))).nodup_iff.1 nd
        have hq : q ∉ owners (X ++ none :: (kept old new ++ Y)) := fun hm => by
          refine (List.nodup_cons.1 nd').1 ?_
          rw [owners_append, owners_cons, Option.toList_none, List.nil_append, owners_append] at hm
          rw [owners_append]
          rcases List.mem_append.1 hm with h1 | h1
          · exact List.mem_append_left _ h1
          · rcases List.mem_append.1 h1 with h2 | h2
            · exact List.mem_append_right _ (List.mem_append_left _ ((owners_kept old new).subset h2))
            · exact List.mem_append_right _ (List.mem_append_right _ h2)
        have hn : q < n := hp.2 q (by rw [owners_append, owners_cons]; simp)
        refine ⟨⟨?_, by rw [a]; exact ih.1⟩, ?_⟩
        · unfold Phase.Ok
          rw [if_pos rfl]
          exact ⟨get_mid X _ none, hn, hq⟩
        · rw [after, List.foldl_cons, a]; exact ih.2
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h

theorem gone_fill : ∀ (old new : Slots) (k : ℕ), ∀ z ∈ gone k old new, z.fill = false
  | c :: old, d :: new, k, z, hz => by
    rcases List.mem_append.1 hz with h | h
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 h; rfl
    · exact gone_fill old new _ z h
  | [], _, _, _, h => by simp [gone] at h
  | _ :: _, [], _, _, h => by simp [gone] at h

theorem come_fill : ∀ (old new : Slots) (k : ℕ), ∀ z ∈ come k old new, z.fill = true
  | c :: old, d :: new, k, z, hz => by
    rcases List.mem_append.1 hz with h | h
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 h; rfl
    · exact come_fill old new _ z h
  | [], _, _, _, h => by simp [come] at h
  | _ :: _, [], _, _, h => by simp [come] at h

theorem length_lose (c d : Option ℕ) : (lose c d).toList.length ≤ c.toList.length ∧ c.toList.length ≤ 1 := by
  unfold lose; cases c <;> split_ifs <;> simp

theorem length_gone : ∀ (old new : Slots) (k : ℕ), (gone k old new).length ≤ (owners old).length ∧ (gone k old new).length ≤ new.length
  | c :: old, d :: new, k => by
    have h1 := length_gone old new (k + 1)
    have h2 := length_lose c d
    rw [gone, owners_cons, List.length_append, List.length_append, List.length_map, List.length_cons]
    omega
  | [], _, _ => by simp [gone]
  | _ :: _, [], _ => by simp [gone]

theorem length_come : ∀ (old new : Slots) (k : ℕ), (come k old new).length ≤ (owners new).length ∧ (come k old new).length ≤ new.length
  | c :: old, d :: new, k => by
    have h1 := length_come old new (k + 1)
    have h2 := length_lose d c
    rw [come, owners_cons, List.length_append, List.length_append, List.length_map, List.length_cons]
    omega
  | [], _, _ => by simp [come]
  | _ :: _, [], _ => by simp [come]

/-! ### The counted programs -/

theorem getD_mid {own : Array (Option ℕ)} {X Y : Slots} {c : Option ℕ} (h : own.toList = X ++ c :: Y) : own.getD X.length none = c := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, h, get_mid]; rfl

theorem clearsS_spec (own : Array (Option ℕ)) (Y : Slots) (acc : List Phase) : ∀ (new : Arr) (old X : Slots), old.length = new.length →
    own.toList = X ++ old ++ Y → (clearsS own (wr X.length new) acc).val = gone X.length old (new.map decode) ++ acc ∧
      (clearsS own (wr X.length new) acc).cost = new.length + 1
  | [], [], X, _, _ => ⟨rfl, rfl⟩
  | d :: new, c :: old, X, h, ho => by
    have ih := clearsS_spec own Y acc new old (X ++ [c]) (by simpa using h) (by simpa using ho)
    rw [List.length_append, List.length_singleton] at ih
    have g : own.getD X.length none = c := getD_mid (Y := old ++ Y) (by simpa using ho)
    simp only [wr, clearsS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, ih.1, ih.2, g, List.map_cons, gone, List.length_cons]
    refine ⟨?_, by omega⟩
    cases c with
    | none => simp [lose]
    | some q =>
      cases hd : decode d with
      | none => simp [lose]
      | some q' => by_cases hq : q = q' <;> simp [lose, hq]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h

theorem fillsS_spec (own : Array (Option ℕ)) (Y : Slots) (acc : List Phase) : ∀ (new : Arr) (old X : Slots), old.length = new.length →
    own.toList = X ++ old ++ Y → (fillsS own (wr X.length new) acc).val = come X.length old (new.map decode) ++ acc ∧
      (fillsS own (wr X.length new) acc).cost = new.length + 1
  | [], [], X, _, _ => ⟨rfl, rfl⟩
  | d :: new, c :: old, X, h, ho => by
    have ih := fillsS_spec own Y acc new old (X ++ [c]) (by simpa using h) (by simpa using ho)
    rw [List.length_append, List.length_singleton] at ih
    have g : own.getD X.length none = c := getD_mid (Y := old ++ Y) (by simpa using ho)
    simp only [wr, fillsS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, ih.1, ih.2, g, List.map_cons, come, List.length_cons]
    refine ⟨?_, by omega⟩
    cases hd : decode d with
    | none => simp [lose]
    | some q =>
      cases c with
      | none => simp [lose]
      | some q' => by_cases hq : q = q' <;> simp [lose, hq]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h

theorem ownS_spec (Y : Slots) : ∀ (new : Arr) (own : Array (Option ℕ)) (old X : Slots), old.length = new.length →
    own.toList = X ++ old ++ Y → (ownS own (wr X.length new)).val.toList = X ++ new.map decode ++ Y ∧
      (ownS own (wr X.length new)).cost = 2 * new.length + 1
  | [], own, [], X, _, ho => ⟨ho, rfl⟩
  | d :: new, own, c :: old, X, h, ho => by
    have hs : (own.setIfInBounds X.length (decode d)).toList = (X ++ [decode d]) ++ old ++ Y := by
      rw [Array.toList_setIfInBounds, ho, List.append_assoc, List.set_append_right _ _ le_rfl]; simp
    have ih := ownS_spec Y new _ old (X ++ [decode d]) (by simpa using h) hs
    rw [List.length_append, List.length_singleton] at ih
    simp only [wr, ownS, val_bind, cost_bind, cost_tick, val_writeA, cost_writeA, ih.1, ih.2, List.length_cons]
    exact ⟨by simp, by omega⟩
  | [], _, _ :: _, _, h, _ => by simp at h
  | _ :: _, _, [], _, h, _ => by simp at h

/-! ### What the tree rewrites -/

/-- The rewritten slots are consecutive, and each is written once. -/
theorem gapStep_turns {n s H : ℕ} (hf : Fits n s H) {xs : List ℤ} {G : GapSt} (h : GInv n s H xs G) (o : SqrtIndel.Op) :
    Turns 0 (Gap.slots s G.lay) (Gap.slots s (gapStep G o).val.1.lay) (gapStep G o).val.2 := by
  have hc := h.cnt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have none : Turns 0 (Gap.slots s G.lay) (Gap.slots s G.lay) [] := ⟨[], [], [], Gap.slots s G.lay, by simp, by simp, rfl, rfl⟩
  cases o with
  | ins i y =>
    simp only [gapStep, h1, h2, h3, h4, hc]
    by_cases hi : xs.length < n ∧ i ≤ xs.length
    · rw [if_pos hi]
      exact (insLay_spec y 0 i h5 (by omega) (by rw [hc]; exact hi.1.trans_le hf.cap)).2.2.2.1
    · rw [if_neg hi]; exact none
  | del i =>
    simp only [gapStep, h1, h2, h3, h4, hc]
    by_cases hi : i < xs.length
    · rw [if_pos hi]
      exact (delLay_spec 0 i h5 (by omega)).2.2.2.1
    · rw [if_neg hi]; exact none

end RangeLIS.BelowHalf
