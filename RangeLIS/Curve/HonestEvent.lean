import RangeLIS.Curve.HonestClose
import RangeLIS.Curve.HonestNames

/-!
# D6: one event of the group

**Paper:** `lem:setup`.

`event_cost`: what `eventT` costs, call by call: the logs; the terms and the births in `pot`; `move` for the generations that stay, `start` for the new ones; and `slack w` steps, for `w` generations that see the event, which belong to no generation.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {A A' : Maker}

/-- The generations of a state, without what changes. -/
def bases (s : GroupSt T A A') : List Base := s.gens.toList.map GenRec.b

theorem bases_keys (s : GroupSt T A A') : bases s = (keys s).map Prod.fst := by unfold bases keys; rw [List.map_map]; rfl

theorem Tagged.bases_eq {s s' : GroupSt T A A'} (h : Tagged s s') : Honest.bases s' = Honest.bases s := by
  refine List.ext_getElem? fun i => ?_
  unfold Honest.bases
  rw [List.getElem?_map, List.getElem?_map, Array.getElem?_toList, Array.getElem?_toList]
  exact h.bases i

theorem Grow.bases_eq {D : ℕ} {s s' : GroupSt T A A'} {N : List Base} (h : Grow D s s' N) : Honest.bases s' = Honest.bases s ++ N := by
  rw [bases_keys, bases_keys, h.keys, List.map_append, List.map_map]
  congr 1
  exact List.map_id N

theorem searches_keys {s s' : GroupSt T A A'} {i : ℕ} (h : (keys s')[i]? = (keys s)[i]?) : s'.searches i = s.searches i := by
  rw [keys_get, keys_get] at h
  have := congrArg (fun o => Option.bind o Prod.snd) h
  simp only [Option.bind_map] at this
  exact this

theorem staysT_spec (X : List (Gen × List Plan)) : ∀ L : List Gen, (staysT X L).val = L.filter (fun g => decide (g.name ∉ X.map fun x => x.1.name)) ∧ (staysT X L).cost = L.length * (X.length + 2) + 1
  | [] => ⟨rfl, by simp [staysT]⟩
  | g :: L => by
    obtain ⟨h1, h2⟩ := staysT_spec X L
    constructor
    · show (if X.filter (fun x => decide (x.1.name = g.name)) = [] then g :: (staysT X L).val else (staysT X L).val) = _
      rw [h1, List.filter_cons]
      have : X.filter (fun x => decide (x.1.name = g.name)) = [] ↔ g.name ∉ X.map fun x => x.1.name := by
        rw [List.filter_eq_nil_iff, List.mem_map]
        simp only [decide_eq_true_eq, not_exists, not_and]
      by_cases hg : g.name ∉ X.map fun x => x.1.name
      · rw [if_pos (this.2 hg), if_pos (by simpa using hg)]
      · rw [if_neg (fun h => hg (this.1 h)), if_neg (by simpa using hg)]
    · show 1 + ((X.length + 1) + ((staysT X L).cost + 0)) = _
      rw [h2, List.length_cons, Nat.add_mul]; omega

/-- The steps of an event that belong to no generation, if `w` generations see it. -/
def slack (w : ℕ) : ℕ := w * w + 12 * w + 5

/-- The history after an event. -/
def after (h : Hist) (D : ℕ) (v : Ev) (seen X : List ℕ) : Hist := fun i => if i ∈ X then ((h i).1 ++ [(D, v)], some D) else if i ∈ seen then ((h i).1 ++ [(D, v)], none) else h i

/-- **One event.**  `o`: what the logs say of it. -/
theorem event_cost (q : Lent) (D : ℕ) (v : Ev) {s : GroupSt T A A'} {h : Hist} (ha : All s h) : let R := T.log.event s.fx D v s.logs; let o := R.val.2; let r := eventT q D v s
    (∀ g ∈ o.1, Open s h g) → (o.1.map Gen.name).Nodup → (o.2.map Prod.fst).Sublist o.1 →
    ∃ N : List Base, (All r.val (after h D v (o.1.map Gen.name) (o.2.map fun x => x.1.name)) ∧ bases r.val = bases s ++ N ∧ (∀ b ∈ N, b.D = D)) ∧ (r.val.fx = s.fx ∧ r.val.fam = s.fam ∧ (s.fam = none → (∀ i, s.searches i = none) → ∀ i, r.val.searches i = none)) ∧
      pot s h + r.cost ≤ pot r.val (after h D v (o.1.map Gen.name) (o.2.map fun x => x.1.name)) + (R.cost + (T.log.put (N.map Base.g) R.val.1).cost) +
        ((o.1.filter fun g => decide (g.name ∉ o.2.map fun x => x.1.name)).map fun g => ((s.searches g.name).map fun n => (T.name.move (r.val.ask q) g D v n).cost).getD 0).sum +
        (match s.fam with
          | none => 0
          | some f => (N.map fun b => (T.name.start (r.val.ask q) f.1 f.2 b.g D).cost).sum) + 3 * (o.1.map loopOf).sum + slack o.1.length := by
  intro R o r h1 h2 h3
  let s₀ : GroupSt T A A' := { s with logs := R.val.1, clock := s.clock + 1 }
  have a0 : All s₀ h := ⟨ha.base, ha.kept, ha.apart, ha.fresh⟩
  have p0 : pot s₀ h = pot s h := rfl
  -- the event
  obtain ⟨h', ⟨b1, b2⟩, b3, b4⟩ := events_loop D v o.1 s₀ h a0 h1 h2
  have xn : (o.2.map fun x => x.1.name).Sublist (o.1.map Gen.name) := by
    have := h3.map Gen.name; rwa [List.map_map] at this
  -- the closings
  obtain ⟨h'', c1, ⟨N, c2, c3⟩, c4, c5⟩ := closes_loop D o.2 _ h' b1 (fun x hx => by
    have hg : x.1 ∈ o.1 := h3.subset (List.mem_map_of_mem hx)
    obtain ⟨⟨k, e1, e2⟩, _⟩ := h1 _ hg
    exact ⟨⟨k, b2.keys ▸ e1, e2⟩, by rw [b3, if_pos (List.mem_map_of_mem hg)]⟩) (xn.nodup h2)
  have he : h'' = after h D v (o.1.map Gen.name) (o.2.map fun x => x.1.name) := by
    funext i
    rw [c4 i, b3 i]; unfold after
    by_cases hi : i ∈ o.2.map fun x => x.1.name
    · rw [if_pos hi, if_pos hi, if_pos (xn.subset hi)]
    · rw [if_neg hi, if_neg hi]
  let s₁ := (eachT (genEventT D v) o.1 s₀).val
  let u := closesT D o.2 s₁
  let P := T.log.put u.val.1 u.val.2.logs
  let s₂ : GroupSt T A A' := { u.val.2 with logs := P.val }
  have c1' : All s₂ h'' := ⟨c1.base, c1.kept, c1.apart, c1.fresh⟩
  obtain ⟨d1, d2⟩ := staysT_spec o.2 o.1
  -- the searches of those that stay
  have g2 := b2.grow c2
  obtain ⟨e1, e2⟩ := change_loop q (fun K g => T.name.move K g D v) (fun _ => 0) (fun g s' => changeT (T.name.move (s'.ask q) g D v) g s') (fun g s' => ⟨rfl, (Nat.zero_add _).symm⟩) (staysT o.2 o.1).val s₂
    (by rw [d1]; exact h2.sublist (List.filter_sublist.map _))
  let M := eachT (fun g s' => changeT (T.name.move (s'.ask q) g D v) g s') (staysT o.2 o.1).val s₂
  have hr : r = (do
    let _ ← R; let _ ← eachT (genEventT D v) o.1 s₀; let _ ← u; let _ ← P; let _ ← staysT o.2 o.1; let _ ← M
    match M.val.fam with
      | none => return M.val
      | some f => eachT (startT q f D) u.val.1 M.val) := rfl
  have fam : M.val.fam = s.fam := e1.rest.2.2.2.1.trans g2.rest.2.2.2.1
  have fx : M.val.fx = s.fx := e1.rest.1.trans g2.rest.1
  have logs : u.val.2.logs = R.val.1 := g2.rest.2.2.1
  -- the first searches of the new ones
  obtain ⟨Z, f1, f2, f3⟩ : ∃ Z : ℕ, r.val.fx = M.val.fx ∧ Tagged M.val r.val ∧ (r.cost = R.cost + (eachT (genEventT D v) o.1 s₀).cost + u.cost + P.cost + (staysT o.2 o.1).cost + M.cost + Z ∧ Z ≤ (match s.fam with
          | none => 0
          | some f => (N.map fun b => (T.name.start (r.val.ask q) f.1 f.2 b.g D).cost).sum) + 2 * N.length + 1) := by
    rw [hr]
    simp only [val_bind, cost_bind]
    rw [fam]
    rcases s.fam with _ | f
    · exact ⟨0, rfl, .refl _, by simp only [cost_pure]; omega, Nat.zero_le _⟩
    · obtain ⟨g1, g2⟩ := start_loop q f D u.val.1 M.val
      refine ⟨(eachT (startT q f D) u.val.1 M.val).cost, g1.rest.1, g1, by simp only; omega, ?_⟩
      simp only at g2 ⊢
      rw [g1.ask q]
      rw [show u.val.1 = N.map Base.g from c3, List.map_map, List.length_map] at g2
      rw [show u.val.1 = N.map Base.g from c3]
      exact g2
  have tg : Tagged s₂ r.val := e1.trans f2
  obtain ⟨t1, t2⟩ := tg.all c1'
  have p2 : pot s₂ h'' = pot u.val.2 h'' := rfl
  refine ⟨N, ⟨he ▸ t1, ?_, c2.date⟩, ⟨f1.trans fx, tg.rest.2.2.2.1.trans g2.rest.2.2.2.1, fun hf hs => ?_⟩, ?_⟩
  · rw [tg.bases_eq]; exact g2.bases_eq
  · have n₂ : ∀ i, s₂.searches i = none := fun i => by
      have e : s₂.searches i = ((keys u.val.2)[i]?).bind Prod.snd := by rw [keys_get, Option.bind_map]; rfl
      rw [e, g2.keys, List.getElem?_append]
      split_ifs
      · have := hs i
        rw [show s.searches i = ((keys s)[i]?).bind Prod.snd by rw [keys_get, Option.bind_map]; rfl] at this
        exact this
      · rw [List.getElem?_map, Option.bind_map]; cases N[i - (keys s₀).length]? <;> rfl
    have eM : M.val = s₂ := change_none _ (fun s' g => T.name.move (s'.ask q) g D v) (fun _ _ => rfl) _ s₂ n₂
    have er : r.val = M.val := by
      rw [hr]; simp only [val_bind]; rw [fam, hf]; rfl
    rw [er, eM]; exact n₂
  · rw [← he, t2, p2]
    have hP : P.cost = (T.log.put (N.map Base.g) R.val.1).cost := by show (T.log.put u.val.1 u.val.2.logs).cost = _; rw [logs, show u.val.1 = N.map Base.g from c3]
    have w1 : o.2.length ≤ o.1.length := by have := h3.length_le; rwa [List.length_map] at this
    have w2 : (staysT o.2 o.1).val.length ≤ o.1.length := by rw [d1]; exact List.length_filter_le _ _
    have hs : ((staysT o.2 o.1).val.map fun g => ((s₂.searches g.name).map fun n => (T.name.move (s₂.ask q) g D v n).cost).getD 0) =
        (o.1.filter fun g => decide (g.name ∉ o.2.map fun x => x.1.name)).map fun g => ((s.searches g.name).map fun n => (T.name.move (r.val.ask q) g D v n).cost).getD 0 := by
      rw [d1]
      refine List.map_congr_left fun g hg => ?_
      obtain ⟨⟨k, e1, _⟩, _⟩ := h1 g (List.mem_filter.1 hg).1
      have : s₂.searches g.name = s.searches g.name := searches_keys (s := s) (s' := u.val.2) (by rw [g2.get e1]; exact e1.symm)
      rw [this, tg.ask q]
    rw [hs] at e2
    have hN : u.val.1.length = N.length := by rw [show u.val.1 = N.map Base.g from c3, List.length_map]
    have hz : ((staysT o.2 o.1).val.map fun _ : Gen => 0).sum = 0 := by simp
    have w3 : o.1.length * (o.2.length + 2) ≤ o.1.length * o.1.length + 2 * o.1.length := by nlinarith
    rw [f3.1, hP]
    have b4 : pot s h + (eachT (genEventT D v) o.1 s₀).cost ≤ pot s₁ h' + (o.1.map loopOf).sum + 3 * o.1.length + 1 := b4
    have c5 : pot s₁ h' + u.cost + 3 * u.val.1.length ≤ pot u.val.2 h'' + 2 * (o.2.map fun x => loopOf x.1).sum + 5 * o.2.length + 1 := c5
    have w4 : (o.2.map fun x => loopOf x.1).sum ≤ (o.1.map loopOf).sum := by
      have := (h3.map loopOf).sum_le_sum fun _ _ => Nat.zero_le _
      rwa [List.map_map] at this
    have e2 : M.cost ≤ _ + _ + 2 * (staysT o.2 o.1).val.length + 1 := e2
    have f4 := f3.2
    unfold slack
    omega

end RangeLIS.Curve.Ind.Comp.Honest
