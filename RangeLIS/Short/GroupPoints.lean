import RangeLIS.Short.GroupTerm

/-!
# Short proof: lem:group-points, the program for a whole list

**Paper:** `lem:group-points`: "We ask for each pair the terms that contain its end … Each term gets the list of its pairs … A pair takes the largest value and then the least site."

* `questT`: the terms of one pair whose sites meet `[x_-, x_+]`, each with the cut runs and the reports of the neighbours.
* `termT`: the list of one term.
* `pointsG`: all pairs; the lists of the terms are made by `byT` with the key `keyOf` (the lower corner of the term), and the answers go back by `shareL`.
* `pickF`: the largest value, then the least site; the reports of its term.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs cutLowT cutHighT)
open RangeLIS.Curve.Text (L)
open RangeLIS.Short.Pass
open OldRow (Old Req)

/-- One pair in one term. -/
structure Item where
  t : TermView
  j : ℕ
  v : Visit

/-- What the neighbour has reported for the layers of the term `j`. -/
def repArr (r : Option Rep) (j : ℕ) : Steps (Array (Option ℤ)) :=
  match r.bind Rep.high with
  | none => pure #[]
  | some h => if h.1 = j then toArrayL h.2 else pure #[]

section
variable {τ : Type} (Y : Station τ)

/-- The pair in the term `j`, if its sites meet `[x_-, x_+]`. -/
def visT (q : Quest) (j : ℕ) : Steps (Option Item) := do
  let t ← Y.G.term j
  match t with
  | none => return none
  | some t =>
    if cutHigh t.box (q.up.map trip) < cutLow t.box (q.lo.map trip) then return none else do
      let P ← cutLowT (cutHigh t.box (q.up.map trip)) q.runs
      let P ← cutHighT (cutLow t.box (q.lo.map trip)) P
      let rl ← repArr q.lo j
      let ru ← repArr q.up j
      return some ⟨t, j, ⟨q.i, q.z₁, q.lo, q.up, rl, ru, cutLow t.box (q.lo.map trip), cutHigh t.box (q.up.map trip), P⟩⟩

/-- All terms of a pair. -/
def questT (q : Quest) : Steps (List Item) := do
  let J ← Y.G.ends q.z₁
  let o ← traverseL (visT Y q) J
  someT o

/-- The desks and helpers of the layers of the term `j`, from the layer `q` on. -/
def desksT (K : Desk τ) (f j : ℕ) : ℕ → List LayerView → Steps (List (LayDesk τ))
  | _, [] => do tick; return []
  | q, l :: ls => do tick; let r ← desksT K f j (q + 1) ls; return layDesk K f j q l :: r

/-- **All pairs of one term.** -/
def termT (w : ℕ) : List Item → Steps (List TAns)
  | [] => return []
  | x :: Q => do
    let V ← mapL Item.v (x :: Q)
    match x.t.body with
    | .ord s => ordT (Y.K.live Y.f x.j) s.diff x.t.box w V
    | .high ls => do
      let Ks ← desksT Y.K Y.f x.j 0 ls
      highT x.t.box w Ks V

/-- The lower corner of the term as a number: different terms of a group have different corners (`key_inj`). -/
def keyOf (x : Item) : ℕ := ((x.t.box.X₀ - Y.d) * (Y.e - Y.d + 1) + (x.t.box.C₀ - Y.d)).toNat
def keyMax : ℕ := ((Y.e - Y.d + 1) * (Y.e - Y.d + 1)).toNat

/-- The depth of all recursions. -/
def depthOf : ℕ := 2 * (L Y.n + L Y.k)
end

/-- What one term offers a pair: value, site, reports. -/
def offerF (x : Item × TAns) : Option (ℤ × ℤ × Option (ℕ × List (Option ℤ))) :=
  x.2.1.map fun s => (s.1, s.2, match x.1.t.body with | .ord _ => none | .high _ => some (x.1.j, x.2.2))

/-- "the largest value and then the least site" -/
def pickF (a r : Option (ℤ × ℤ × Option (ℕ × List (Option ℤ)))) : Option (ℤ × ℤ × Option (ℕ × List (Option ℤ))) :=
  match a, r with
  | some a, some r => if r.1 < a.1 ∨ (r.1 = a.1 ∧ a.2.1 < r.2.1) then some a else some r
  | some a, none => some a
  | none, r => r

def pickT : List (Item × TAns) → Steps (Option (ℤ × ℤ × Option (ℕ × List (Option ℤ))))
  | [] => do tick; return none
  | x :: X => do tick; let r ← pickT X; return pickF (offerF x) r

/-- The report of a pair. -/
def repOf (q : Quest) (o : Option (ℤ × ℤ × Option (ℕ × List (Option ℤ)))) : Rep := match o with
  | some u => ⟨q.i, q.z₁, u.2.1, u.1, u.2.2⟩
  | none => ⟨q.i, q.z₁, 0, 0, none⟩

/-- **Program of lem:group-points.** -/
def pointsG {τ : Type} (Y : Station τ) (qs : List Quest) : Steps (List Rep) := do
  let I ← traverseL (questT Y) qs
  let J ← Curve.High.joinL I
  let A ← Curve.One.byT (keyOf Y) (fun _ => termT Y (depthOf Y)) (depthOf Y) 0 (keyMax Y) J
  let B ← zipT Prod.mk J A
  let G ← Curve.High.shareL I B
  let o ← traverseL pickT G
  zipT repOf qs o

/-! ### The pick -/

theorem pick_spec : ∀ X : List (Item × TAns), (pickT X).cost = X.length + 1 ∧ ((pickT X).val = none → ∀ x ∈ X, offerF x = none) ∧
    ∀ r, (pickT X).val = some r → (∃ x ∈ X, offerF x = some r) ∧ ∀ x ∈ X, ∀ a, offerF x = some a → a.1 < r.1 ∨ (a.1 = r.1 ∧ r.2.1 ≤ a.2.1)
  | [] => by simp [pickT]
  | x :: X => by
    obtain ⟨h1, h2, h3⟩ := pick_spec X
    simp only [pickT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    refine ⟨by omega, fun h => ?_, fun r h => ?_⟩
    · cases ex : offerF x <;> cases er : (pickT X).val <;> rw [ex, er] at h <;> simp only [pickF] at h
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        exacts [ex, h2 er y hy]
      · cases h
      · cases h
      · split_ifs at h
    · cases ex : offerF x with
      | none =>
        rw [ex] at h
        have h : (pickT X).val = some r := by cases er : (pickT X).val <;> rw [er] at h <;> simpa [pickF] using h
        obtain ⟨⟨y, hy, k1⟩, k2⟩ := h3 r h
        refine ⟨⟨y, List.mem_cons_of_mem _ hy, k1⟩, fun y hy a ha => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · rw [ex] at ha; cases ha
        · exact k2 y hy a ha
      | some a =>
        rw [ex] at h
        cases er : (pickT X).val with
        | none =>
          rw [er] at h; simp only [pickF, Option.some.injEq] at h; subst h
          refine ⟨⟨x, List.mem_cons_self, ex⟩, fun y hy a' ha => ?_⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · rw [ex] at ha; cases ha; exact Or.inr ⟨rfl, le_rfl⟩
          · rw [h2 er y hy] at ha; cases ha
        | some r' =>
          rw [er] at h; simp only [pickF] at h
          obtain ⟨⟨y, hy, k1⟩, k2⟩ := h3 r' er
          split_ifs at h with c <;> cases h
          · refine ⟨⟨x, List.mem_cons_self, ex⟩, fun y hy a' ha => ?_⟩
            rcases List.mem_cons.1 hy with rfl | hy
            · rw [ex] at ha; cases ha; exact Or.inr ⟨rfl, le_rfl⟩
            · have := k2 y hy a' ha; omega
          · refine ⟨⟨y, List.mem_cons_of_mem _ hy, k1⟩, fun y hy a' ha => ?_⟩
            rcases List.mem_cons.1 hy with rfl | hy
            · rw [ex] at ha; cases ha; omega
            · exact k2 y hy a' ha

theorem desks_val {τ : Type} (K : Desk τ) (f j : ℕ) : ∀ (ls : List LayerView) (q : ℕ), (desksT K f j q ls).val = List.ofFn (fun i : Fin ls.length => layDesk K f j (q + i.1) ls[i]) ∧ (desksT K f j q ls).cost = ls.length + 1
  | [], q => by simp [desksT]
  | l :: ls, q => by
    obtain ⟨h1, h2⟩ := desks_val K f j ls (q + 1)
    simp only [desksT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, h2, List.length_cons]
    refine ⟨?_, by omega⟩
    rw [List.ofFn_succ]
    congr 1
    congr 1; funext i
    show layDesk K f j (q + 1 + i.1) ls[i.1] = layDesk K f j (q + (i.1 + 1)) (l :: ls)[i.1 + 1]
    rw [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1]

theorem repArr_spec (r : Option Rep) (j : ℕ) : (∀ q p, (repArr r j).val.getD q none = some p ↔ ∃ s ∈ r, ∃ ps, s.high = some (j, ps) ∧ ps[q]? = some (some p)) ∧
    ∀ m, (∀ s ∈ r, ∀ ps, s.high = some (j, ps) → ps.length ≤ m) → (repArr r j).cost ≤ m + 1 := by
  unfold repArr
  cases r with
  | none => simp
  | some s =>
    simp only [Option.bind_some, Option.mem_def, Option.some.injEq, exists_eq_left']
    cases e : s.high with
    | none => simp
    | some h =>
      obtain ⟨j', ps⟩ := h
      dsimp only
      split_ifs with c
      · subst c
        refine ⟨fun q p => ?_, fun m hm => ?_⟩
        · simp only [val_toArrayL, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left']
          rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
          cases ps[q]? <;> simp
        · have := hm s rfl ps e
          simp only [cost_toArrayL]; omega
      · refine ⟨fun q p => ?_, fun m _ => by simp⟩
        simp only [val_pure, Option.some.injEq, Prod.mk.injEq]
        constructor
        · intro h; simp at h
        · rintro ⟨ps', ⟨h, -⟩, -⟩; exact absurd h c

end RangeLIS.Short.Grp
