import RangeLIS.Curve.HonestTurn

/-!
# D6: the whole state of a group, and the loop over the generations that see an event

**Paper:** `lem:setup`.

`All s h`: every generation of the state `s` consists of the lives that `h` tells: for the number `i`, the events that it has heard, and its closing date.  `pot s h`: what all these lives are worth in the bill (`pay`).  Each command of the composition costs at most what `pot` grows by, and a few steps for each generation that it touches.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open WaveLIS (Point)

variable {T : Tools} {A A' : Maker}

/-- For each number of a generation: its events, and its closing date. -/
abbrev Hist := ℕ → List (ℕ × Ev) × Option ℕ

/-- **Every generation consists of its lives.** -/
structure All (s : GroupSt T A A') (h : Hist) : Prop where
  base : ∀ (i : ℕ) (x : GenRec T), s.gens[i]? = some x → x.b.g.name = i ∧ BaseOk T s.fx x.b
  kept : ∀ (i : ℕ) (x : GenRec T), s.gens[i]? = some x → Kept s.fx s.cells x (h i).1 (h i).2
  apart : ∀ (i j : ℕ) (x y : GenRec T), i < j → s.gens[i]? = some x → s.gens[j]? = some y → x.b.o + x.b.m ≤ y.b.o
  fresh : ∀ i, s.gens.size ≤ i → h i = ([], none)

/-- What a generation has in the bill, without the logs and the searches. -/
def pay (T : Tools) (A A' : Maker) (fx : Fix) (b : Base) (p : List (ℕ × Ev) × Option ℕ) : ℕ :=
  8 * (b.g.terms.length + 1) + (if b.P.dom.Small then 0 else (T.cut (plot fx b)).cost) + 4 * gcost T A A' fx b p.1 p.2

def pot (s : GroupSt T A A') (h : Hist) : ℕ := ∑ i ∈ Finset.range s.gens.size, (s.gens[i]?.map fun x => pay T A A' s.fx x.b (h i)).getD 0

/-- What the programs for the terms do not change in a generation. -/
def key (x : GenRec T) : Base × Option T.name.St := (x.b, x.names)
def keys (s : GroupSt T A A') : List (Base × Option T.name.St) := s.gens.toList.map key

/-- Only the arrays may differ, with the same keys. -/
structure Same (s s' : GroupSt T A A') : Prop where
  rest : s'.fx = s.fx ∧ s'.clock = s.clock ∧ s'.logs = s.logs ∧ s'.fam = s.fam ∧ s'.opens = s.opens
  keys : keys s' = keys s

theorem Same.refl (s : GroupSt T A A') : Same s s := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
theorem Same.trans {s s' s'' : GroupSt T A A'} (h : Same s s') (h' : Same s' s'') : Same s s'' := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := h; obtain ⟨⟨b1, b2, b3, b4, b5⟩, b6⟩ := h'
  exact ⟨⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩, b6.trans a6⟩

theorem keys_get (s : GroupSt T A A') (i : ℕ) : (keys s)[i]? = s.gens[i]?.map key := by
  unfold keys; rw [List.getElem?_map, Array.getElem?_toList]

theorem keys_length (s : GroupSt T A A') : (keys s).length = s.gens.size := by unfold keys; simp

theorem get_of_keys {s : GroupSt T A A'} {i : ℕ} {k : Base × Option T.name.St} (h : (keys s)[i]? = some k) : ∃ x, s.gens[i]? = some x ∧ key x = k := by
  rw [keys_get, Option.map_eq_some_iff] at h; exact h

/-- **One generation has changed.** -/
theorem All.turn {s s' : GroupSt T A A'} {h : Hist} {i : ℕ} {x x' : GenRec T} {p : List (ℕ × Ev) × Option ℕ} (ha : All s h) (hx : s.gens[i]? = some x) (ht : Turn s s' i x x') (hk : Kept s.fx s'.cells x' p.1 p.2) :
    (All s' (Function.update h i p) ∧ Same s s') ∧ ∀ c e, pay T A A' s.fx x.b (h i) + c ≤ pay T A A' s.fx x.b p + e → pot s h + c ≤ pot s' (Function.update h i p) + e := by
  have hi : i < s.gens.size := (Array.getElem?_eq_some_iff.1 hx).1
  have back : ∀ (j : ℕ) (y : GenRec T), s'.gens[j]? = some y → ∃ y₀ : GenRec T, s.gens[j]? = some y₀ ∧ y.b = y₀.b := fun j y hy => by
    by_cases hj : j = i
    · subst hj; rw [ht.this] at hy; obtain rfl := Option.some.inj hy; exact ⟨x, hx, ht.base.1⟩
    · rw [ht.others j hj] at hy; exact ⟨y, hy, rfl⟩
  refine ⟨⟨⟨fun j y hy => ?_, fun j y hy => ?_, fun j k y z hjk hy hz => ?_, fun j hj => ?_⟩, ht.rest, ?_⟩, fun c e hc => ?_⟩
  · obtain ⟨y₀, h1, h2⟩ := back j y hy
    rw [h2, ht.rest.1]; exact ha.base j y₀ h1
  · rw [ht.rest.1]
    by_cases hj : j = i
    · subst hj; rw [ht.this] at hy; obtain rfl := Option.some.inj hy
      rw [Function.update_self]; exact hk
    · rw [ht.others j hj] at hy
      rw [Function.update_of_ne hj]
      have hb := (ha.base j y hy).2
      refine (ha.kept j y hy).congr rfl rfl ht.size.2.ge (fun c h1 h2 => ht.out c ?_) fun a => (hb.cut a).1
      rcases Nat.lt_or_gt_of_ne hj with hj | hj
      · have := ha.apart j i y x hj hy hx; omega
      · have := ha.apart i j x y hj hx hy; omega
  · obtain ⟨y₀, h1, h2⟩ := back j y hy
    obtain ⟨z₀, h3, h4⟩ := back k z hz
    rw [h2, h4]; exact ha.apart j k y₀ z₀ hjk h1 h3
  · rw [ht.size.1] at hj
    rw [Function.update_of_ne (by omega)]; exact ha.fresh j hj
  · refine List.ext_getElem? fun j => ?_
    rw [keys_get, keys_get]
    by_cases hj : j = i
    · subst hj; rw [ht.this, hx, Option.map_some, Option.map_some]; unfold key; rw [ht.base.1, ht.base.2]
    · rw [ht.others j hj]
  · have mem : i ∈ Finset.range s.gens.size := Finset.mem_range.2 hi
    unfold pot
    rw [ht.size.1, ← Finset.add_sum_erase _ _ mem, ← Finset.add_sum_erase (Finset.range s.gens.size) _ mem, hx, ht.this, Option.map_some, Option.map_some, Option.getD_some, Option.getD_some, Function.update_self, ht.rest.1, ht.base.1]
    have : ∑ j ∈ (Finset.range s.gens.size).erase i, (s.gens[j]?.map fun x => pay T A A' s.fx x.b (h j)).getD 0 = ∑ j ∈ (Finset.range s.gens.size).erase i, (s'.gens[j]?.map fun x => pay T A A' s.fx x.b (Function.update h i p j)).getD 0 :=
      Finset.sum_congr rfl fun j hj => by
        have := Finset.ne_of_mem_erase hj
        rw [ht.others j this, Function.update_of_ne this]
    omega

/-- The generation `g` is in the state, and has not closed. -/
def Open (s : GroupSt T A A') (h : Hist) (g : Gen) : Prop := (∃ k, (keys s)[g.name]? = some k ∧ k.1.g = g) ∧ (h g.name).2 = none

theorem Open.get {s : GroupSt T A A'} {h : Hist} {g : Gen} (o : Open s h g) (ha : All s h) : ∃ x, s.gens[x.b.g.name]? = some x ∧ x.b.g = g ∧ BaseOk T s.fx x.b ∧ Kept s.fx s.cells x (h g.name).1 none := by
  obtain ⟨⟨k, h1, h2⟩, h3⟩ := o
  obtain ⟨x, h4, rfl⟩ := get_of_keys h1
  have h2 : x.b.g = g := h2
  have hk := ha.kept _ x h4
  rw [h3] at hk
  exact ⟨x, by rw [h2]; exact h4, h2, (ha.base _ x h4).2, hk⟩

/-- The steps of an event at `g` besides those of the terms. -/
def loopOf (g : Gen) : ℕ := if g.dom.Small then 0 else g.terms.length

/-- **The event at all generations that see it.** -/
theorem events_loop (D : ℕ) (v : Ev) : ∀ (L : List Gen) (s : GroupSt T A A') (h : Hist), All s h → (∀ g ∈ L, Open s h g) → (L.map Gen.name).Nodup → let r := eachT (genEventT D v) L s
    ∃ h' : Hist, (All r.val h' ∧ Same s r.val) ∧ (∀ i, h' i = if i ∈ L.map Gen.name then ((h i).1 ++ [(D, v)], none) else h i) ∧ pot s h + r.cost ≤ pot r.val h' + (L.map loopOf).sum + 3 * L.length + 1
  | [], s, h, ha, _, _ => ⟨h, ⟨ha, .refl s⟩, fun i => by simp, by simp [eachT]⟩
  | g :: L, s, h, ha, ho, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨x, x1, x2, x3, x4⟩ := (ho g List.mem_cons_self).get ha
    obtain ⟨x', t1, t2, t3⟩ := genEvent D v x1 x3 x4
    rw [x2] at t1 t2 t3
    rw [x2] at x1
    obtain ⟨⟨a1, a2⟩, a3⟩ := ha.turn (p := ((h g.name).1 ++ [(D, v)], none)) x1 t1 t2
    have op := (ho g List.mem_cons_self).2
    have c := a3 (genEventT D v g s).cost (loopOf g + 2) (by unfold pay loopOf; rw [op]; simp only; omega)
    obtain ⟨h', b1, b2, b3⟩ := events_loop D v L _ _ a1 (fun g' hg' => by
      have ne : g'.name ≠ g.name := fun e => hn.1 (e ▸ List.mem_map_of_mem hg')
      obtain ⟨⟨k, h1, h2⟩, h3⟩ := ho g' (List.mem_cons_of_mem _ hg')
      exact ⟨⟨k, a2.keys ▸ h1, h2⟩, by rw [Function.update_of_ne ne]; exact h3⟩) hn.2
    refine ⟨h', ⟨b1.1, a2.trans b1.2⟩, fun i => ?_, ?_⟩
    · rw [b2 i, List.map_cons]
      by_cases hi : i = g.name
      · subst hi
        rw [if_neg hn.1, if_pos List.mem_cons_self, Function.update_self]
      · rw [Function.update_of_ne hi]
        simp only [List.mem_cons, hi, false_or]
    · show pot s h + (1 + ((genEventT D v g s).cost + (eachT (genEventT D v) L (genEventT D v g s).val).cost)) ≤ pot (eachT (genEventT D v) L (genEventT D v g s).val).val h' + _ + _ + _
      rw [List.map_cons, List.sum_cons, List.length_cons]
      omega

end RangeLIS.Curve.Ind.Comp.Honest
