import RangeLIS.Curve.APlan

/-!
# D2 and T4: the quotas after an event

**Paper:** `def:group`, `lem:regions`.

"At this quota retire it and apply the same rule with its new count"; "In a later renewal of the crossing replace its data … only"; "Once split it never merges".

`turn_spec`: `turnT` gives the next tree, and the generations that close: exactly those that see the event and have reached their quota.  With any new generations on the regions that it returns, the change of the partition is an `Event` of T4.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open WaveLIS (Point)

theorem _root_.RangeLIS.Curve.Event.glue {y : ℤ} {s : ℕ} {A A' B B' : List Gen} (h : Event y s A A') (h' : Event y s B B') : Event y s (A ++ B) (A' ++ B') := by
  induction h with
  | nil => exact h'
  | stay g _ ih => exact .stay g ih
  | stop g a b c _ ih => rw [List.cons_append, List.append_assoc]; exact .stop g a b c ih

/-- The new generations `m, m+1, …` are on the regions `L`, born at the clock `s`. -/
def Fed (g : ℕ → Gen) (s m : ℕ) (L : List Plan) : Prop := ∀ n (h : n < L.length), (g (m + n)).dom = L[n].dom ∧ (g (m + n)).birth = s

theorem Fed.split {g : ℕ → Gen} {s m : ℕ} {L L' : List Plan} (h : Fed g s m (L ++ L')) : Fed g s m L ∧ Fed g s (m + L.length) L' := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have := h n (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hn] at this
  · have := h (L.length + n) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (by omega), ← add_assoc] at this
    simpa using this

theorem Fed.doms {g : ℕ → Gen} {s m : ℕ} {L : List Plan} (h : Fed g s m L) : ((List.range' m L.length).map g).map Gen.dom = L.map Plan.dom ∧ ∀ r ∈ (List.range' m L.length).map g, r.birth = s := by
  refine ⟨List.ext_getElem (by simp) fun n n1 n2 => ?_, fun r hr => ?_⟩
  · simp only [List.length_map] at n2
    simpa using (h n n2).1
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    rw [List.mem_range'_1] at hi
    have := (h (i - m) (by omega)).2
    rwa [show m + (i - m) = i by omega] at this

/-- The regions that come instead of the closed ones. -/
def newOf (L : List Shut) : List Plan := L.flatMap Shut.plans

/-- What is known of the generations before `turnT`. -/
structure Ready (S : ℕ) (R : Finset ℤ) (G : Array GenLog) (T : Dyad) : Prop where
  size : ∀ i ∈ T.list, i < G.size
  nodup : T.list.Nodup
  large : ∀ i ∈ T.list, ¬ (genOf G i).dom.Small → S ^ 2 < held R (genOf G i).dom
  pts : ∀ i ∈ T.list, ∀ r, G[i]? = some r → ∀ z ∈ (r.shelf.list).val, r.g.dom.Sees z.2

/-- One generation that closes. -/
structure ShutOk (S : ℕ) (R : Finset ℤ) (G : Array GenLog) (y : ℤ) (x : Shut) : Prop where
  gen : ∃ r, G[x.i]? = some r ∧ x.g = r.g ∧ x.pts = (r.shelf.list).val ∧ r.quota ≤ r.seen
  sees : x.g.dom.Sees y
  rule : ∀ P ∈ x.plans, PlanOk S R x.pts P
  parts : Renew x.g.dom (x.plans.map Plan.dom)

/-- The price of a closing: read the points, count, and apply the rule. -/
def shutCost (k E : ℕ) (G : Array GenLog) (x : Shut) : ℕ := ((G[x.i]?).map fun r => (r.shelf.list).cost).getD 0 + E * ((2 * k + 8) * x.plans.length + 3 * x.pts.length) + 3

/-- **A part of the partition after the event**: from the numbers `V` to `V'`, with the generations `L` that close; the new ones have the numbers `m … m' - 1`. -/
structure Moved (S : ℕ) (R : Finset ℤ) (G : Array GenLog) (y : ℤ) (V V' : List ℕ) (m : ℕ) (L : List Shut) (m' : ℕ) : Prop where
  next : m' = m + (newOf L).length
  mem : ∀ i, i ∈ V' ↔ (i ∈ V ∧ i ∉ L.map Shut.i) ∨ (m ≤ i ∧ i < m')
  nodup : V'.Nodup
  step : ∀ (g : ℕ → Gen) (s : ℕ), (∀ i ∈ V, g i = genOf G i) → Fed g s m (newOf L) → Event y s (V.map (genOf G)) (V'.map g)
  shut : ∀ x ∈ L, ShutOk S R G y x
  order : (L.map Shut.i).Sublist (V.filter fun i => decide ((genOf G i).dom.Sees y))
  all : ∀ i ∈ V, ∀ r, G[i]? = some r → r.g.dom.Sees y → r.quota ≤ r.seen → i ∈ L.map Shut.i

structure Turned (S k E : ℕ) (R : Finset ℤ) (G : Array GenLog) (y : ℤ) (T : Dyad) (l h : ℤ) (m : ℕ) (o : Dyad × List Shut × ℕ) (cost : ℕ) : Prop where
  moved : Moved S R G y T.list o.1.list m o.2.1 o.2.2
  fits : ∀ (g : ℕ → Gen) (s : ℕ), (∀ i ∈ T.list, g i = genOf G i) → Fed g s m (newOf o.2.1) → o.1.Fits (fun i => (g i).dom) l h
  cost : cost ≤ 4 * (T.list.countP fun i => decide ((genOf G i).dom.Sees y)) + (o.2.1.map (shutCost k E G)).sum + 1

variable {S k E : ℕ} {C : Count} {R : Finset ℤ} {G : Array GenLog} {y : ℤ}

theorem genOf_some {i : ℕ} {r : GenLog} (h : G[i]? = some r) : genOf G i = r.g := by unfold genOf; rw [h]

theorem Moved.shut_mem {V V' : List ℕ} {m m' : ℕ} {L : List Shut} (M : Moved S R G y V V' m L m') {i : ℕ} (h : i ∈ L.map Shut.i) : i ∈ V := (List.mem_filter.1 (M.order.subset h)).1

/-- Nothing closes. -/
theorem Moved.idle {V : List ℕ} {m : ℕ} (nd : V.Nodup) (n : ∀ i ∈ V, ∀ r, G[i]? = some r → r.g.dom.Sees y → ¬ r.quota ≤ r.seen) : Moved S R G y V V m [] m where
  next := rfl
  mem i := ⟨fun h => Or.inl ⟨h, List.not_mem_nil⟩, fun h => h.elim And.left fun h => absurd h.2 (not_lt.2 h.1)⟩
  nodup := nd
  step g s e _ := by rw [List.map_congr_left e]; exact Event.same _ _ _
  shut x hx := absurd hx List.not_mem_nil
  order := List.nil_sublist _
  all i hi r a b c := absurd c (n i hi r a b)

theorem newOf_append (L L' : List Shut) : newOf (L ++ L') = newOf L ++ newOf L' := List.flatMap_append

theorem Moved.append {V₁ V₁' V₂ V₂' : List ℕ} {m m₁ m₂ : ℕ} {L₁ L₂ : List Shut} (M : Moved S R G y V₁ V₁' m L₁ m₁) (M' : Moved S R G y V₂ V₂' m₁ L₂ m₂) (nd : (V₁ ++ V₂).Nodup) (sz : ∀ i ∈ V₁ ++ V₂, i < m) :
    Moved S R G y (V₁ ++ V₂) (V₁' ++ V₂') m (L₁ ++ L₂) m₂ := by
  have n1 := M.next
  have n2 := M'.next
  have dj := (List.nodup_append.1 nd).2.2
  have s1 : ∀ i ∈ V₁, i < m := fun i hi => sz i (List.mem_append_left _ hi)
  have s2 : ∀ i ∈ V₂, i < m := fun i hi => sz i (List.mem_append_right _ hi)
  refine ⟨by rw [newOf_append, List.length_append]; omega, fun i => ?_, List.nodup_append.2 ⟨M.nodup, M'.nodup, fun a ha b hb e => ?_⟩, fun g s e f => ?_, fun x hx => ?_, ?_, fun i hi r a b c => ?_⟩
  · simp only [List.mem_append, List.map_append, M.mem, M'.mem]
    have q1 : i ∈ V₁ → i ∉ L₂.map Shut.i := fun a b => dj i a i (M'.shut_mem b) rfl
    have q2 : i ∈ V₂ → i ∉ L₁.map Shut.i := fun a b => dj i (M.shut_mem b) i a rfl
    have q3 : (m ≤ i ∧ i < m₂) ↔ (m ≤ i ∧ i < m₁) ∨ (m₁ ≤ i ∧ i < m₂) := by omega
    rw [q3]
    generalize (m ≤ i ∧ i < m₁) = u; generalize (m₁ ≤ i ∧ i < m₂) = v
    constructor
    · rintro ((⟨x, z⟩ | x) | (⟨x, z⟩ | x))
      · exact Or.inl ⟨Or.inl x, fun h => h.elim z (q1 x)⟩
      · exact Or.inr (Or.inl x)
      · exact Or.inl ⟨Or.inr x, fun h => h.elim (q2 x) z⟩
      · exact Or.inr (Or.inr x)
    · rintro (⟨x | x, z⟩ | (x | x))
      · exact Or.inl (Or.inl ⟨x, fun h => z (Or.inl h)⟩)
      · exact Or.inr (Or.inl ⟨x, fun h => z (Or.inr h)⟩)
      · exact Or.inl (Or.inr x)
      · exact Or.inr (Or.inr x)
  · subst e
    rcases (M.mem a).1 ha with h | h <;> rcases (M'.mem a).1 hb with h' | h'
    · exact dj a h.1 a h'.1 rfl
    · have := s1 a h.1; omega
    · have := s2 a h'.1; omega
    · omega
  · rw [newOf_append] at f
    obtain ⟨f1, f2⟩ := f.split
    rw [← n1] at f2
    rw [List.map_append, List.map_append]
    exact (M.step g s (fun i hi => e i (List.mem_append_left _ hi)) f1).glue (M'.step g s (fun i hi => e i (List.mem_append_right _ hi)) f2)
  · rcases List.mem_append.1 hx with h | h
    · exact M.shut x h
    · exact M'.shut x h
  · rw [List.map_append, List.filter_append]; exact M.order.append M'.order
  · rw [List.map_append]
    rcases List.mem_append.1 hi with h | h
    · exact List.mem_append_left _ (M.all i h r a b c)
    · exact List.mem_append_right _ (M'.all i h r a b c)

theorem Turned.idle {T : Dyad} {l h : ℤ} {m c : ℕ} (F : T.Fits (fun i => (genOf G i).dom) l h) (nd : T.list.Nodup) (n : ∀ i ∈ T.list, ∀ r, G[i]? = some r → r.g.dom.Sees y → ¬ r.quota ≤ r.seen)
    (hc : c ≤ 4 * (T.list.countP fun i => decide ((genOf G i).dom.Sees y)) + 1) : Turned S k E R G y T l h m (T, [], m) c :=
  ⟨.idle nd n, fun g s e _ => F.congr fun i hi => by rw [e i hi], by simpa using hc⟩

theorem tri_turn {i : ℕ} {l h : ℤ} {m : ℕ} (ok : C.Ok k 0 R) (h0 : 0 ≤ l) (h2 : h < 2 ^ k) (hE : Nat.clog 2 (h - l + 1).toNat + 1 ≤ E) (hy : l < y ∧ y ≤ h)
    (F : (Dyad.leaf i).Fits (fun i => (genOf G i).dom) l h) (Y : Ready S R G (.leaf i)) :
    Turned S k E R G y (.leaf i) l h m (triTurnT S k C G i l h m).val ((triTurnT S k C G i l h m).cost + 1) := by
  have im : i ∈ (Dyad.leaf i).list := by simp [Dyad.list]
  have hi := Y.size i im
  have e : G[i]? = some G[i] := Array.getElem?_eq_getElem hi
  have d : G[i].g.dom = tri l h := by have := F.2; simp only [genOf_some e] at this; exact this
  have sees : G[i].g.dom.Sees y := by rw [d]; exact hy
  have one : ((Dyad.leaf i).list.countP fun i => decide ((genOf G i).dom.Sees y)) = 1 := by simp [Dyad.list, genOf_some e, sees]
  simp only [triTurnT, e, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
  by_cases c : G[i].seen < G[i].quota
  · simp only [ite_eq_left c]
    refine .idle F Y.nodup (fun j hj r a _ => ?_) (by rw [one]; omega)
    obtain rfl : j = i := by simpa [Dyad.list] using hj
    rw [e] at a; obtain rfl := Option.some.inj a; omega
  · simp only [ite_eq_right c]
    obtain ⟨P, cP⟩ := plans_spec (S := S) ok ((h - l).toNat + 1) (Z := (G[i].shelf.list).val) (i := m) h0 F.1 h2 (Nat.lt_succ_self _) fun z hz => by
      have := Y.pts i im _ e z hz; rwa [d] at this
    set p := (plansT S k C ((h - l).toNat + 1) l h (G[i].shelf.list).val m)
    have w : newOf [(⟨i, G[i].g, (G[i].shelf.list).val, p.val.1⟩ : Shut)] = p.val.1 := by simp [newOf]
    refine ⟨⟨by rw [w]; exact P.next, fun j => ?_, by rw [P.names]; exact List.nodup_range', fun g s e1 e2 => ?_, fun x hx => ?_, ?_, fun j hj r _ _ _ => by simpa [Dyad.list] using hj⟩, fun g s _ e2 => ?_, ?_⟩
    · simp only [P.names, List.mem_range'_1, P.next, Dyad.list, List.map_cons, List.map_nil, List.mem_singleton]
      constructor
      · exact Or.inr
      · rintro (⟨a, b⟩ | a)
        · exact absurd a b
        · exact a
    · rw [w] at e2
      obtain ⟨u, v⟩ := e2.doms
      rw [← P.names] at u v
      have f := P.fits (fun i => (g i).dom) (by rw [← u, List.map_map]; rfl)
      have q := Event.stop (y := y) (s := s) G[i].g sees (R := p.val.2.1.list.map g) (by rw [d]; refine .split ?_; rw [List.map_map]; exact f.parts) v .nil
      simpa [Dyad.list, genOf_some e] using q
    · obtain rfl := List.mem_singleton.1 hx
      refine ⟨⟨_, e, rfl, rfl, not_lt.1 c⟩, sees, P.rule, ?_⟩
      show Renew G[i].g.dom _
      rw [d]; refine .split ?_
      have g1 : p.val.2.1.list.map (fun n => (p.val.1.map Plan.dom).getD (n - m) (tri 0 0)) = p.val.1.map Plan.dom := by
        rw [P.names]; refine List.ext_getElem (by simp) fun n n1 n2 => ?_
        simp only [List.length_map] at n2
        simp [n2]
      have := (P.fits _ g1).parts
      rwa [g1] at this
    · simp [Dyad.list, genOf_some e, sees]
    · rw [w] at e2
      obtain ⟨u, v⟩ := e2.doms
      rw [← P.names] at u
      exact P.fits (fun i => (g i).dom) (by rw [← u, List.map_map]; rfl)
    · rw [one]
      have := cP.trans (Nat.mul_le_mul_right _ hE)
      simp only [List.map_cons, List.map_nil, List.sum_singleton, shutCost, e, Option.map_some, Option.getD_some]
      omega

/-- The crossing of a node: its new number, and the generation that closes. -/
theorem cross_turn {i : ℕ} {l h : ℤ} {m : ℕ} (ok : C.Ok k 0 R) (h0 : 0 ≤ l) (o : l < h) (h2 : h < 2 ^ k) (hE : 1 ≤ E) (hy : l < y ∧ y ≤ h) (hi : i < G.size) (d : (genOf G i).dom = cross l h)
    (hl : S ^ 2 < held R (cross l h)) (hp : ∀ r, G[i]? = some r → ∀ z ∈ (r.shelf.list).val, r.g.dom.Sees z.2) : let t := crossTurnT k C G i l h m
    (t.val = (i, [], m) ∧ t.cost = 1 ∧ ∀ r, G[i]? = some r → ¬ r.quota ≤ r.seen) ∨
    ∃ x : Shut, t.val = (m, [x], m + 1) ∧ x.i = i ∧ ShutOk S R G y x ∧ (∃ P, x.plans = [P] ∧ P.dom = cross l h) ∧ x.g = genOf G i ∧ t.cost + 2 ≤ shutCost k E G x := by
  have e : G[i]? = some G[i] := Array.getElem?_eq_getElem hi
  rw [genOf_some e] at d
  obtain ⟨p1, p2⟩ := held_spec ok (b := cross l h) h0 o.le h2
  have p1' : (heldT k C l h).val = held R (cross l h) := p1
  have p2' : (heldT k C l h).cost = 2 * k + 2 := p2
  simp only [crossTurnT, e, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, p1', p2']
  by_cases c : G[i].seen < G[i].quota
  · refine Or.inl ⟨by rw [ite_eq_left c], by rw [ite_eq_left c], fun r a => ?_⟩
    obtain rfl := Option.some.inj a; omega
  · refine Or.inr ⟨_, by rw [ite_eq_right c], rfl, ⟨⟨_, e, rfl, rfl, not_lt.1 c⟩, ?_, fun P hP => ?_, ?_⟩, ⟨_, rfl, rfl⟩, (genOf_some e).symm, ?_⟩
    · show G[i].g.dom.Sees y
      rw [d]; exact hy
    · obtain rfl := List.mem_singleton.1 hP
      refine ⟨rfl, (List.filter_eq_self.2 fun z hz => ?_).symm, fun n => absurd n (not_small_cross o), fun _ => hl⟩
      have := hp _ e z hz; rw [d] at this; exact decide_eq_true this
    · show Renew G[i].g.dom _
      rw [d]; exact .same _
    · rw [ite_eq_right c]
      simp only [shutCost, e, Option.map_some, Option.getD_some, List.length_singleton]
      have : 1 * ((2 * k + 8) * 1 + 3 * (G[i].shelf.list).val.length) ≤ E * ((2 * k + 8) * 1 + 3 * (G[i].shelf.list).val.length) := Nat.mul_le_mul_right _ hE
      omega

/-- The new number of a crossing. -/
theorem cross_moved {i : ℕ} {l h : ℤ} {m : ℕ} (ok : C.Ok k 0 R) (h0 : 0 ≤ l) (o : l < h) (h2 : h < 2 ^ k) (hE : 1 ≤ E) (hy : l < y ∧ y ≤ h) (hi : i < G.size) (hm : i < m) (d : (genOf G i).dom = cross l h)
    (hl : S ^ 2 < held R (cross l h)) (hp : ∀ r, G[i]? = some r → ∀ z ∈ (r.shelf.list).val, r.g.dom.Sees z.2) : let t := crossTurnT k C G i l h m
    Moved S R G y [i] [t.val.1] m t.val.2.1 t.val.2.2 ∧ (∀ (g : ℕ → Gen) (s : ℕ), g i = genOf G i → Fed g s m (newOf t.val.2.1) → (g t.val.1).dom = cross l h) ∧ t.val.2.1.length ≤ 1 ∧
      t.cost + 2 * t.val.2.1.length ≤ (t.val.2.1.map (shutCost k E G)).sum + 1 := by
  have sees : (genOf G i).dom.Sees y := by rw [d]; exact hy
  rcases cross_turn ok h0 o h2 hE hy hi d hl hp with ⟨a, b, c⟩ | ⟨x, a, b, c, ⟨P, u, v⟩, w, z⟩
  · intro t
    rw [show t.val = _ from a]
    refine ⟨.idle (List.nodup_singleton _) fun j hj r e _ => ?_, fun g s e _ => by rw [e, d], Nat.zero_le _, by simpa using (show t.cost = 1 from b).le⟩
    obtain rfl := List.mem_singleton.1 hj
    exact c r e
  · intro t
    rw [show t.val = _ from a]
    have nw : newOf [x] = [P] := by simp [newOf, u]
    refine ⟨⟨by rw [nw]; rfl, fun j => ?_, List.nodup_singleton _, fun g s _ f => ?_, fun x' hx => ?_, ?_, fun j hj r _ _ _ => by simpa [b] using hj⟩, fun g s _ f => ?_, le_rfl, ?_⟩
    · simp only [List.mem_singleton, List.map_cons, List.map_nil, b]; omega
    · rw [nw] at f
      have f0 := f 0 Nat.one_pos
      refine .stop (R := [g m]) _ sees ?_ (fun r hr => ?_) .nil
      · rw [d, List.map_singleton, show (g m).dom = cross l h from f0.1.trans v]; exact .same _
      · obtain rfl := List.mem_singleton.1 hr; exact f0.2
    · obtain rfl := List.mem_singleton.1 hx; exact c
    · simp [b, sees]
    · rw [nw] at f; exact (f 0 Nat.one_pos).1.trans v
    · simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_singleton]; exact Nat.le_succ_of_le (by have : t.cost + 2 ≤ _ := z; omega)

/-- **The quotas after an event.** -/
theorem turn_spec (ok : C.Ok k 0 R) : ∀ {T : Dyad} {l h : ℤ} {m : ℕ}, 0 ≤ l → h < 2 ^ k → Nat.clog 2 (h - l + 1).toNat + 1 ≤ E → T.Fits (fun i => (genOf G i).dom) l h → Ready S R G T → G.size ≤ m →
    Turned S k E R G y T l h m (turnT S k C G y T l h m).val (turnT S k C G y T l h m).cost
  | .leaf i, l, h, m, h0, h2, hE, F, Y, sz => by
    by_cases hy : l < y ∧ y ≤ h
    · have t := tri_turn (y := y) (m := m) ok h0 h2 hE hy F Y
      have e : turnT S k C G y (.leaf i) l h m = (do tick; triTurnT S k C G i l h m) := by rw [turnT, ite_eq_left hy]
      rw [e]; simp only [val_bind, cost_bind, cost_tick]; rw [add_comm 1]; exact t
    · have e : turnT S k C G y (.leaf i) l h m = (do tick; return (.leaf i, [], m)) := by rw [turnT, ite_eq_right hy]
      rw [e]
      refine .idle F Y.nodup (fun j hj r a b => ?_) (by simp)
      obtain rfl : j = i := by simpa [Dyad.list] using hj
      have := F.2; simp only [genOf_some a] at this; rw [this] at b; exact absurd b hy
  | .node i A B, l, h, m, h0, h2, hE, F, Y, sz => by
    by_cases hy : l < y ∧ y ≤ h
    swap
    · have e : turnT S k C G y (.node i A B) l h m = (do tick; return (.node i A B, [], m)) := by rw [turnT, ite_eq_right hy]
      rw [e]
      refine .idle F Y.nodup (fun j hj r a b => ?_) (by simp)
      have q := F.far hy
      rw [List.filter_eq_nil_iff] at q
      exact absurd (decide_eq_true (by simpa [genOf_some a] using b)) (q j hj)
    have o := F.1
    have hm := half_bounds o
    have lst : (Dyad.node i A B).list = [i] ++ (A.list ++ B.list) := rfl
    have nd := Y.nodup
    rw [lst] at nd
    have nd' := (List.nodup_append.1 nd).2.1
    have im : i ∈ (Dyad.node i A B).list := by simp [lst]
    have iA : ∀ j ∈ A.list, j ∈ (Dyad.node i A B).list := fun j hj => by simp [lst, hj]
    have iB : ∀ j ∈ B.list, j ∈ (Dyad.node i A B).list := fun j hj => by simp [lst, hj]
    have szm : ∀ j ∈ (Dyad.node i A B).list, j < m := fun j hj => (Y.size j hj).trans_le sz
    have d : (genOf G i).dom = cross l h := F.2.1
    have YA : Ready S R G A := ⟨fun j hj => Y.size j (iA j hj), (List.nodup_append.1 nd').1, fun j hj => Y.large j (iA j hj), fun j hj => Y.pts j (iA j hj)⟩
    have YB : Ready S R G B := ⟨fun j hj => Y.size j (iB j hj), (List.nodup_append.1 nd').2.1, fun j hj => Y.large j (iB j hj), fun j hj => Y.pts j (iB j hj)⟩
    have hl := Y.large i im (by rw [d]; exact not_small_cross o)
    rw [d] at hl
    obtain ⟨c1, c2, c3, c4⟩ := cross_moved (m := m) ok h0 o h2 (by omega : 1 ≤ E) hy (Y.size i im) (szm i im) d hl (Y.pts i im)
    have cs : (genOf G i).dom.Sees y := by rw [d]; exact hy
    set c := crossTurnT k C G i l h m
    have m1 : m ≤ c.val.2.2 := by rw [c1.next]; omega
    have ek := Nat.clog_of_two_le (b := 2) (n := (h - l + 1).toNat) (by norm_num) (by omega)
    have mA : Nat.clog 2 (half l h - l + 1).toNat ≤ Nat.clog 2 (((h - l + 1).toNat + 2 - 1) / 2) := Nat.clog_mono_right _ (by unfold half; omega)
    have mB : Nat.clog 2 (h - (half l h + 1) + 1).toNat ≤ Nat.clog 2 (((h - l + 1).toNat + 2 - 1) / 2) := Nat.clog_mono_right _ (by unfold half; omega)
    have cnt : (Dyad.node i A B).list.countP (fun i => decide ((genOf G i).dom.Sees y)) = 1 + (A.list.countP (fun i => decide ((genOf G i).dom.Sees y)) + B.list.countP fun i => decide ((genOf G i).dom.Sees y)) := by
      rw [lst, List.countP_append, List.countP_append]; simp [cs]
    by_cases hs : y ≤ half l h
    · have t := turn_spec (m := c.val.2.2) ok h0 (by omega) (by omega) F.2.2.1 YA (sz.trans m1)
      have e : turnT S k C G y (.node i A B) l h m = (do
          tick
          let c ← crossTurnT k C G i l h m
          let a ← turnT S k C G y A l (half l h) c.2.2
          let L ← appendL c.2.1 a.2.1
          return (.node c.1 a.1 B, L, a.2.2)) := by rw [turnT, ite_eq_left hy]; simp only [ite_eq_left hs]
      rw [e]
      simp only [val_bind, cost_bind, cost_tick, val_pure, cost_pure, val_appendL, cost_appendL]
      set a := turnT S k C G y A l (half l h) c.val.2.2
      have m2 := t.moved.next
      have bf : Moved S R G y B.list B.list a.val.2.2 [] a.val.2.2 := .idle YB.nodup fun j hj r u v => by
        have q := F.2.2.2.far (y := y) (by omega)
        rw [List.filter_eq_nil_iff] at q
        exact absurd (decide_eq_true (by simpa [genOf_some u] using v)) (q j hj)
      have M := c1.append (t.moved.append bf nd' fun j hj => (szm j (by rw [lst]; exact List.mem_append_right _ hj)).trans_le m1) nd szm
      rw [List.append_nil] at M
      refine ⟨M, fun g s e1 f => ?_, ?_⟩
      · rw [newOf_append] at f
        obtain ⟨f1, f2⟩ := f.split
        rw [← c1.next] at f2
        exact ⟨o, c2 g s (e1 i im) f1, t.fits g s (fun j hj => e1 j (iA j hj)) f2, F.2.2.2.congr fun j hj => by rw [e1 j (iB j hj)]⟩
      · have := t.cost
        have c4' : c.cost + 2 * c.val.2.1.length ≤ (c.val.2.1.map (shutCost k E G)).sum + 1 := c4
        have c3' : c.val.2.1.length ≤ 1 := c3
        rw [cnt, List.map_append, List.sum_append, show crossTurnT k C G i l h m = c from rfl]; omega
    · have t := turn_spec (m := c.val.2.2) ok (by omega) h2 (by omega) F.2.2.2 YB (sz.trans m1)
      have e : turnT S k C G y (.node i A B) l h m = (do
          tick
          let c ← crossTurnT k C G i l h m
          let b ← turnT S k C G y B (half l h + 1) h c.2.2
          let L ← appendL c.2.1 b.2.1
          return (.node c.1 A b.1, L, b.2.2)) := by rw [turnT, ite_eq_left hy]; simp only [ite_eq_right hs]
      rw [e]
      simp only [val_bind, cost_bind, cost_tick, val_pure, cost_pure, val_appendL, cost_appendL]
      set b := turnT S k C G y B (half l h + 1) h c.val.2.2
      have af : Moved S R G y A.list A.list c.val.2.2 [] c.val.2.2 := .idle YA.nodup fun j hj r u v => by
        have q := F.2.2.1.far (y := y) (by omega)
        rw [List.filter_eq_nil_iff] at q
        exact absurd (decide_eq_true (by simpa [genOf_some u] using v)) (q j hj)
      have M := c1.append (af.append t.moved nd' fun j hj => (szm j (by rw [lst]; exact List.mem_append_right _ hj)).trans_le m1) nd szm
      rw [List.nil_append] at M
      refine ⟨M, fun g s e1 f => ?_, ?_⟩
      · rw [newOf_append] at f
        obtain ⟨f1, f2⟩ := f.split
        rw [← c1.next] at f2
        exact ⟨o, c2 g s (e1 i im) f1, F.2.2.1.congr fun j hj => by rw [e1 j (iA j hj)], t.fits g s (fun j hj => e1 j (iB j hj)) f2⟩
      · have := t.cost
        have c4' : c.cost + 2 * c.val.2.1.length ≤ (c.val.2.1.map (shutCost k E G)).sum + 1 := c4
        have c3' : c.val.2.1.length ≤ 1 := c3
        rw [cnt, List.map_append, List.sum_append, show crossTurnT k C G i l h m = c from rfl]; omega

end RangeLIS.Curve.Ind.Logs
