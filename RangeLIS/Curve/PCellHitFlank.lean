import RangeLIS.Curve.PCellHit

/-!
# D6, one event on the span of a flank and of a layer: **`Flank.hit_spec`**

**Paper:** `lem:setup`.

The state after the event is right, the bills of the groups have grown by what the groups have spent, and the rest costs `≲ 1`: "A single physical event updates a bounded number of these groups per layer".
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.PaperText.Below (Ev bits evsAt)
open RangeLIS.BelowHalf.Store (Table tableGood)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log)
open DynLIS.CubeOuter (Price)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D : ℕ} {F : Flank A} {T : ℕ → ℕ} {v : Ev}

/-- A table has one meaning. -/
theorem table_eq {α : Type} {lo hi i : ℤ} {K : Table α} {G G' : ℤ → Option α} (h : Table.Is lo hi K G) (h' : Table.Is lo hi K G') (h1 : lo ≤ i) (h2 : i ≤ hi) : G i = G' i := by
  have t := tableGood.2 α (hi - lo).toNat lo hi (h1.trans h2) (by omega)
  exact ((t.2 K G h i h1 h2).1.1).symm.trans (t.2 K G' h' i h1 h2).1.1

/-- The event log of the span with one more event. -/
theorem push_evs {n : ℕ} {E : Log ℤ} {I : Place} (h : ∃ day slot, E.Is n day slot ∧ day 0 = I.D₀ ∧ (List.range' 1 E.size).map (fun j => (day j, slot j)) = (I.dated W I.D₀ D).map fun v => (v.1, v.2.c.1)) (h0 : I.D₀ ≤ D) (hv : I.own W D (D + 1) = [v])
    (few : E.size < n) : let E' := (E.push (D + 1) v.c.1).val
    (∃ day slot, E'.Is n day slot ∧ day 0 = I.D₀ ∧ (List.range' 1 E'.size).map (fun j => (day j, slot j)) = (I.dated W I.D₀ (D + 1)).map fun v => (v.1, v.2.c.1)) ∧ (E.push (D + 1) v.c.1).cost ≤ Log.price.1.unit n 0 := by
  obtain ⟨day, slot, e1, e2, e3⟩ := h
  have last : day E.size ≤ D := by
    rcases Nat.eq_zero_or_pos E.size with z | z
    · rw [z, e2]; exact h0
    · have m : (day E.size, slot E.size) ∈ (List.range' 1 E.size).map fun j => (day j, slot j) := List.mem_map_of_mem (List.mem_range'_1.2 ⟨z, by omega⟩)
      rw [e3] at m
      obtain ⟨x, hx, e⟩ := List.mem_map.1 m
      have := (Place.dated_mem hx).2
      rw [show day E.size = x.1 from (congrArg Prod.fst e).symm]; exact this
  let day' : ℕ → ℕ := fun i => if i ≤ E.size then day i else D + (i - E.size)
  let slot' : ℕ → ℤ := fun i => if i ≤ E.size then slot i else v.c.1
  have mono : StrictMono day' := strictMono_nat_of_lt_succ fun i => by
    show (if i ≤ E.size then day i else _) < if i + 1 ≤ E.size then day (i + 1) else _
    by_cases a : i + 1 ≤ E.size
    · rw [if_pos (by omega), if_pos a]; exact e1.mono (Nat.lt_succ_self i)
    · rw [if_neg a]
      by_cases b : i ≤ E.size
      · rw [if_pos b]
        obtain rfl : i = E.size := by omega
        omega
      · rw [if_neg b]; omega
  have is : E.Is n day' slot' := e1.congr mono (fun i hi => if_pos hi) fun i hi => if_pos hi
  have hD : day' (E.size + 1) = D + 1 := by show (if _ then _ else _) = _; rw [if_neg (by omega)]; omega
  have hs : slot' (E.size + 1) = v.c.1 := by show (if _ then _ else _) = _; rw [if_neg (by omega)]
  obtain ⟨p1, p2, p3⟩ := ((Log.price.2 ℤ n).2 E day' slot' is).1 (D + 1) v.c.1 few hD hs
  refine ⟨⟨day', slot', p1, (if_pos (Nat.zero_le _)).trans e2, ?_⟩, p3⟩
  rw [p2, List.range'_1_concat, List.map_append, Place.dated_succ _ h0, hv, List.map_append, ← e3]
  congr 1
  · exact List.map_congr_left fun j hj => by
      have := (List.mem_range'_1.1 hj).2
      show (day' j, slot' j) = _
      rw [show day' j = day j from if_pos (by omega), show slot' j = slot j from if_pos (by omega)]
  · rw [List.map_singleton, Nat.add_comm 1, hD, hs]; rfl

namespace Flank

/-- What an event costs outside the groups. -/
def hitC (n b B : ℕ) : ℕ := (b + 3 + 2 * tableGood.1.unit (16 * n) 0 + 1) * (B + 1) + 2 + Log.price.1.unit n 0

theorem hit_spec {N : Num} {q κ : ℕ} (h : F.Good Z W p k κ₀ B fan T D) (hW : W.Ok B) (own : F.Own W N q T κ) {b : ℕ} (hb : fan ≤ 2 ^ b ∧ F.net.width < 2 ^ b) (h1 : D + 1 ≤ W.es.length) (hv : F.J.own W D (D + 1) = [v]) (due : ∀ i, T i ≤ D + 1 ↔ i ≤ F.log.size)
    (hr : ∀ r ∈ F.net.roles, (F.spot r).Rank W p k (D + 1)) (few : F.evs.size < W.n) : let x := F.hitT b (D + 1) v
    x.val.Good Z W p k κ₀ B fan T (D + 1) ∧ x.val.Own W N q T κ ∧ ∀ X, F.Bill Z W p k κ₀ T D X → ∃ X', x.val.Bill Z W p k κ₀ T (D + 1) X' ∧ X + x.cost ≤ X' + hitC W.n b B := by
  intro x
  have h0 := h.place.2.1
  obtain ⟨a1, a2, a3⟩ := Pass.at_spec hb.1 F.net h.tree h.below.1 h.below.2 hb.2 v.c.1
  obtain ⟨R, hR⟩ : ∃ R, R = (F.net.atT b v.c.1).val := ⟨_, rfl⟩
  rw [← hR] at a1 a2
  have nds : F.net.roles.Nodup := h.below.2.of_map _
  have sub : ∀ r ∈ R, r ∈ F.net.roles := fun r hr => ((a2 r).1 hr).1
  have ndi : (R.map Role.id).Nodup := by
    have pm := (List.perm_ext_iff_of_nodup a1 (nds.filter fun r => decide (r.Holds v.c.1))).2 fun r => by rw [a2 r, List.mem_filter, decide_eq_true_eq]
    exact (pm.map Role.id).nodup_iff.2 (h.below.2.sublist ((List.filter_sublist).map _))
  have len : R.length ≤ B + 1 := by
    have net := h.net hW (le_refl D)
    have := net.few v.c.1
    rw [List.countP_eq_length_filter] at this
    have pm := (List.perm_ext_iff_of_nodup a1 (nds.filter fun r => decide (r.Holds v.c.1))).2 fun r => by rw [a2 r, List.mem_filter, decide_eq_true_eq]
    rw [pm.length_eq]; exact this.trans h.sizes.1.2
  -- the program
  obtain ⟨E', hE⟩ : ∃ E', E' = (F.evs.push (D + 1) v.c.1).val := ⟨_, rfl⟩
  obtain ⟨K', hK⟩ : ∃ K', K' = (F.hitsT (D + 1) v R F.kids).val := ⟨_, rfl⟩
  have ev : x.val = { F with kids := K', evs := E' } := by rw [hE, hK, hR]; rfl
  have ec : x.cost = (F.net.atT b v.c.1).cost + ((F.hitsT (D + 1) v R F.kids).cost + (F.evs.push (D + 1) v.c.1).cost) := by rw [hR]; rfl
  obtain ⟨F', hF⟩ : ∃ F' : Flank A, F' = { F with kids := K', evs := E' } := ⟨_, rfl⟩
  have same : F.Same F' := by rw [hF]; exact ⟨rfl, rfl⟩
  have lend : ∀ r, F'.lend r = F.lend r := fun r => by rw [hF]; rfl
  have size : F'.log.size = F.log.size := by rw [hF]
  have past : ∀ m ≤ F.log.size, T m ≤ D := fun m hm => (h.dates.2 m).2 hm
  have inside : ∀ r ∈ F.net.roles, F.J.a ≤ r.x ∧ r.y ≤ F.J.b := fun r hr => ⟨(Pass.Nest.Ok.role h.tree r hr).1.1, (Pass.Nest.Ok.role h.tree r hr).1.2.2⟩
  obtain ⟨es, esc⟩ := push_evs h.evs h0 hv few
  -- the groups after the loop, for any true table before it
  have loop : ∀ G : ℤ → Option (Kid A), F.kids.hi - F.kids.lo ≤ 16 * W.n → Table.Is F.kids.lo F.kids.hi F.kids G → (∀ r ∈ F.net.roles, F.kids.lo ≤ r.id ∧ (r.id : ℤ) ≤ F.kids.hi) →
      (∃ G', Table.Is F.kids.lo F.kids.hi K' G' ∧ ∀ r ∈ F.net.roles, G' r.id = if r.Holds v.c.1 then (G r.id).map (Kid.next F (D + 1) v r) else G r.id) ∧
      (F.hitsT (D + 1) v R F.kids).cost ≤ (2 * tableGood.1.unit (16 * W.n) 0 + 1) * (B + 1) + 1 + (F.net.roles.map fun r => if r.Holds v.c.1 then ((G r.id).map (Kid.toll F (D + 1) v r)).getD 0 else 0).sum := fun G hm hG hid => by
    obtain ⟨⟨G', i1, i2, i3⟩, i4⟩ := hits_spec (F := F) (D := D + 1) (v := v) (m := 16 * W.n) (by exact_mod_cast hm) R F.kids G hG ndi fun r hr => hid r (sub r hr)
    refine ⟨⟨G', by rw [hK]; exact i1, fun r hr => ?_⟩, ?_⟩
    · by_cases c : r.Holds v.c.1
      · rw [if_pos c]; exact i3 r ((a2 r).2 ⟨hr, c⟩)
      · rw [if_neg c]
        refine i2 _ fun r' hr' e => c ?_
        have : r' = r := List.inj_on_of_nodup_map h.below.2 (sub r' hr') hr (Int.ofNat_inj.1 e)
        rw [← this]; exact ((a2 r').1 hr').2
    · rw [sum_holds a1 nds a2] at i4
      exact i4.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) _) _)
  rw [ev, ← hF]
  refine ⟨?_, ?_, fun X hX => ?_⟩
  · -- the invariant
    obtain ⟨G, k1, k2, k3⟩ := h.kids
    obtain ⟨⟨G', j1, j2⟩, -⟩ := loop G k1 k2 fun r hr => (k3 r hr).1
    have kids : ∃ G, K'.hi - K'.lo ≤ 16 * W.n ∧ Table.Is K'.lo K'.hi K' G ∧ ∀ r ∈ F.net.roles, (K'.lo ≤ r.id ∧ (r.id : ℤ) ≤ K'.hi) ∧
        (r.q < r.p → G r.id = none) ∧ (r.p ≤ r.q → ∃ K s, G r.id = some K ∧ K.Is Z W p k κ₀ F' T (D + 1) r s) := by
      rw [j1.lo_eq, j1.hi_eq]
      refine ⟨G', k1, j1, fun r hr => ⟨(k3 r hr).1, fun e => ?_, fun e => ?_⟩⟩
      · rw [j2 r hr, (k3 r hr).2.1 e]; split_ifs <;> rfl
      · obtain ⟨c, s, g1, g2⟩ := (k3 r hr).2.2 e
        obtain ⟨n1, -⟩ := g2.step same (lend r) size h1 hv (inside r hr).1 (inside r hr).2 past (‹∀ r ∈ F.net.roles, (F.spot r).Rank W p k (D + 1)› r hr)
        refine ⟨_, _, ?_, n1⟩
        rw [j2 r hr, g1]; split_ifs <;> rfl
    rw [hF] at kids ⊢
    exact ⟨⟨h.place.1, h0.trans (Nat.le_succ _), h1⟩, h.names, h.order, h.labels, h.tree, h.below, h.sizes, h.log, ⟨h.dates.1, due⟩, by rw [hE]; exact es, h.score, kids⟩
  · rw [hF]; exact ⟨own.wide, own.start, own.ways, own.base, own.prof⟩
  · -- the bill
    obtain ⟨s, ⟨G, k2, k3⟩, hX⟩ := hX
    obtain ⟨_, k1, -, k4⟩ := h.kids
    obtain ⟨⟨G', j1, j2⟩, j3⟩ := loop G k1 k2 fun r hr => (k4 r hr).1
    refine ⟨_, ⟨fun r => (s r).step F D v r, ⟨G', ?_, fun r hr e => ?_⟩, rfl⟩, ?_⟩
    · rw [hF]; show Table.Is K'.lo K'.hi K' G'; rw [j1.lo_eq, j1.hi_eq]; exact j1
    · have hr : r ∈ F.net.roles := by rw [hF] at hr; exact hr
      obtain ⟨c, g1, g2⟩ := k3 r hr e
      obtain ⟨n1, -⟩ := g2.step same (lend r) size h1 hv (inside r hr).1 (inside r hr).2 past (‹∀ r ∈ F.net.roles, (F.spot r).Rank W p k (D + 1)› r hr)
      refine ⟨_, ?_, n1⟩
      rw [j2 r hr, g1]; split_ifs <;> rfl
    · have net : F'.net.roles = F.net.roles := by rw [hF]
      rw [net]
      obtain ⟨g, hg⟩ : ∃ g : Role → ℕ, g = fun r => if r.Holds v.c.1 then ((G r.id).map (Kid.toll F (D + 1) v r)).getD 0 else 0 := ⟨_, rfl⟩
      rw [← hg] at j3
      have nameless : ∀ r ∈ F.net.roles, ¬ r.p ≤ r.q → g r = 0 := fun r hr e => by
        obtain ⟨G₀, m1, m2, m3⟩ := h.kids
        have t1 := (table_eq k2 m2 (k4 r hr).1.1 (k4 r hr).1.2)
        rw [hg]
        show (if _ then ((G r.id).map _).getD 0 else 0) = 0
        rw [t1, (m3 r hr).2.1 (not_le.1 e)]; split_ifs <;> rfl
      have s1 : ((F.net.roles.filter fun r => decide (r.p ≤ r.q)).map g).sum = (F.net.roles.map g).sum := by
        rw [sum_filter]
        refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
        by_cases e : r.p ≤ r.q
        · rw [if_pos e]
        · rw [if_neg e, nameless r hr e]
      have s2 : ((F.net.roles.filter fun r => decide (r.p ≤ r.q)).map fun r => ((s r).step F D v r).spent W.seed) = (F.net.roles.filter fun r => decide (r.p ≤ r.q)).map fun r => (s r).spent W.seed + g r := by
        refine List.map_congr_left fun r hr => ?_
        obtain ⟨hr, e⟩ := List.mem_filter.1 hr
        obtain ⟨c, g1, g2⟩ := k3 r hr (of_decide_eq_true e)
        obtain ⟨-, n2⟩ := g2.step same (lend r) size h1 hv (inside r hr).1 (inside r hr).2 past (‹∀ r ∈ F.net.roles, (F.spot r).Rank W p k (D + 1)› r hr)
        rw [n2, hg]
        show _ = _ + if _ then ((G r.id).map _).getD 0 else 0
        rw [g1]; rfl
      rw [s2, List.sum_map_add, s1, ← hX, ec]
      have m : (b + 3) * F.m ≤ (b + 3) * (B + 1) := Nat.mul_le_mul_left _ h.sizes.1.2
      have hc : hitC W.n b B = (b + 3) * (B + 1) + (2 * tableGood.1.unit (16 * W.n) 0 + 1) * (B + 1) + 2 + Log.price.1.unit W.n 0 := by unfold hitC; ring
      rw [hc]
      omega

end Flank

end RangeLIS.Curve.Ind.Tall
