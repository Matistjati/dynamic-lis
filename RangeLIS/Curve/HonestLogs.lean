import RangeLIS.Curve.HonestDates
import RangeLIS.Curve.HonestEvent
import RangeLIS.Curve.HonestExpose

/-!
# D6: what the proof needs from the logs, and the state after `k` commands

**Paper:** `lem:setup`.

`LogFacts`: **the only facts about the logs that `HonestPart` uses**, each about one call of `LogTool` in a true life.  They follow from `LogOk` as soon as the generations are `Named` (this is a part of the invariant of the state).
`Stand`: after `k` commands every generation consists of its lives, with the events that its region has seen until now, or until its closing.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker}

/-- **What the logs do in the life `r`**, with the constant `K`. -/
structure LogFacts (K : ℕ) (W : Truth) (r : Script (composeMake T B N A A')) : Prop where
  /-- the first partition: exactly the generations that the birth has made -/
  first : ∀ g, g ∈ (meaning₀ W r).G.V 0 ↔ g ∈ (bases (r.play W.seed 0)).map Base.g
  /-- the birth of the logs -/
  birth : let fx := (r.play W.seed 0).fx; (T.log.birth fx r.Z).cost + (T.log.put ((bases (r.play W.seed 0)).map Base.g) (T.log.birth fx r.Z).val.1).cost ≤ K * (r.Z.length + N.S)
  /-- one event: who sees it, who closes, who is new, and the cost -/
  event : ∀ m D v, r.cs[m]? = some (D, .event v) → let G := (meaning₀ W r).G; let s := r.play W.seed m; let o := (T.log.event s.fx D v s.logs).val.2; let c := r.I.loc W (r.dateAt m)
    (o.1 = (G.V c).filter (fun g => decide (g.dom.Sees v.c.2)) ∧ (o.2.map Prod.fst).Sublist o.1 ∧ ∀ g ∈ o.1, g ∈ o.2.map Prod.fst ↔ g ∉ G.V (r.I.loc W D)) ∧
    (∀ g, g ∈ G.V (r.I.loc W D) ∧ g ∉ G.V c ↔ g ∈ ((bases (r.play W.seed (m + 1))).drop s.gens.size).map Base.g) ∧
    logCost W r m ≤ K * N.S + K * (o.2.map fun x => N.S + held (r.I.recs W r.now (r.I.loc W D)) x.1.dom).sum
  /-- a height at a new family: the generations that see it -/
  sees : ∀ m D L, r.cs[m]? = some (D, .expose L) → ∀ y, (T.log.sees (r.play W.seed m).logs y).val = ((meaning₀ W r).G.V (r.I.loc W D)).filter (fun g => decide (g.dom.Sees y)) ∧ (T.log.sees (r.play W.seed m).logs y).cost ≤ K

/-! ### One command -/

theorem play_succ {W : Truth} {r : Script (composeMake T B N A A')} {m D : ℕ} {c : Cmd Took} (h : r.cs[m]? = some (D, c)) :
    r.play W.seed (m + 1) = (actT (r.Q (m + 1)) (r.play W.seed m) D c).val ∧ r.price W.seed m = (actT (r.Q (m + 1)) (r.play W.seed m) D c).cost := by
  constructor
  · rw [Script.play]; simp only [h]; rfl
  · unfold Script.price; simp only [h]; rfl

/-- The events that the region of `b` has seen since its birth, until `v`. -/
def sawTo (W : Truth) (I : Place) (b : Base) (v : ℕ) : List (ℕ × Ev) := seenBy b.P.dom (I.dated W b.D v)

/-- **The state after `k` commands**, with the history `h`. -/
structure Stand (W : Truth) (r : Script (composeMake T B N A A')) (k : ℕ) (h : Hist) : Prop where
  all : All (r.play W.seed k) h
  date : ∀ b ∈ bases (r.play W.seed k), r.I.D₀ ≤ b.D ∧ b.D ≤ r.dateAt k
  made : ∀ g, g ∈ (meaning₀ W r).G.made (r.I.loc W (r.dateAt k)) ↔ g ∈ (bases (r.play W.seed k)).map Base.g
  live : ∀ (i : ℕ) (b : Base), (bases (r.play W.seed k))[i]? = some b → b.g ∈ (meaning₀ W r).G.V (r.I.loc W (r.dateAt k)) → h i = (sawTo W r.I b (r.dateAt k), none)
  shut : ∀ (i : ℕ) (b : Base), (bases (r.play W.seed k))[i]? = some b → b.g ∉ (meaning₀ W r).G.V (r.I.loc W (r.dateAt k)) →
    let v := r.I.until_ W (meaning₀ W r).G b.g (r.dateAt k); (b.D ≤ v ∧ v ≤ r.dateAt k) ∧ h i = (sawTo W r.I b v, some v)
  fam : (r.play W.seed k).fam = none ↔ r.starts k = []
  quiet : (r.play W.seed k).fam = none → ∀ i, (r.play W.seed k).searches i = none
  fx : (r.play W.seed k).fx = (r.play W.seed 0).fx

variable {W : Truth} {r : Script (composeMake T B N A A')} {k D : ℕ} {h : Hist}

theorem bases_get (s : GroupSt T A A') (i : ℕ) : (bases s)[i]? = s.gens[i]?.map GenRec.b := by unfold bases; rw [List.getElem?_map, Array.getElem?_toList]
theorem bases_len (s : GroupSt T A A') : (bases s).length = s.gens.size := by unfold bases; simp

/-- The number of a generation is its name. -/
theorem All.num {s : GroupSt T A A'} (ha : All s h) {i : ℕ} {b : Base} (hb : (bases s)[i]? = some b) : b.g.name = i ∧ BaseOk T s.fx b := by
  rw [bases_get, Option.map_eq_some_iff] at hb
  obtain ⟨x, h1, rfl⟩ := hb
  exact ha.base i x h1

theorem All.find {s : GroupSt T A A'} (ha : All s h) {g : Gen} (hg : g ∈ (bases s).map Base.g) : ∃ b, (bases s)[g.name]? = some b ∧ b.g = g := by
  obtain ⟨b, h1, rfl⟩ := List.mem_map.1 hg
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h1
  exact ⟨b, by rw [(ha.num hi).1]; exact hi, rfl⟩

theorem All.gens_nodup {s : GroupSt T A A'} (ha : All s h) : ((bases s).map fun b => b.g.name).Nodup := by
  have : (bases s).map (fun b => b.g.name) = List.range (bases s).length := by
    refine List.ext_getElem (by simp) fun i h1 _ => ?_
    rw [List.length_map] at h1
    rw [List.getElem_map, List.getElem_range]
    exact (ha.num (List.getElem?_eq_getElem h1)).1
  rw [this]; exact List.nodup_range

theorem open_of {s : GroupSt T A A'} {g : Gen} {b : Base} (h1 : (bases s)[g.name]? = some b) (h2 : b.g = g) (h3 : (h g.name).2 = none) : Open s h g := by
  rw [bases_keys, List.getElem?_map, Option.map_eq_some_iff] at h1
  obtain ⟨k', h4, h5⟩ := h1
  exact ⟨⟨k', h4, by rw [h5]; exact h2⟩, h3⟩

theorem Stand.open_ (hs : Stand W r k h) {g : Gen} (hg : g ∈ (meaning₀ W r).G.V (r.I.loc W (r.dateAt k))) : Open (r.play W.seed k) h g := by
  obtain ⟨b, h1, h2⟩ := hs.all.find ((hs.made g).1 (History.mem_made.2 ⟨_, le_rfl, hg⟩))
  exact open_of h1 h2 (by rw [hs.live _ b h1 (by rw [h2]; exact hg)])

theorem mem_made_succ {G : History} {c : ℕ} {g : Gen} : g ∈ G.made (c + 1) ↔ g ∈ G.made c ∨ g ∈ G.V (c + 1) := by
  rw [History.mem_made, History.mem_made]
  constructor
  · rintro ⟨s, h1, h2⟩
    rcases Nat.lt_or_ge s (c + 1) with h | h
    · exact .inl ⟨s, by omega, h2⟩
    · obtain rfl : s = c + 1 := by omega
      exact .inr h2
  · rintro (⟨s, h1, h2⟩ | h)
    · exact ⟨s, by omega, h2⟩
    · exact ⟨_, le_rfl, h⟩

theorem starts_succ {A : Maker} {r : Script A} {m : ℕ} {c : ℕ × Cmd A.Cap} (h : r.cs[m]? = some c) : r.starts (m + 1) = r.starts m ++ if c.2.change then [c.1] else [] := by
  unfold Script.starts
  rw [List.take_add_one, h, List.filter_append, List.map_append]
  congr 1
  by_cases hc : c.2.change = true <;> simp [hc]

/-! ### The dates of the events -/

theorem sawTo_step (b : Base) {u v : ℕ} (h1 : b.D ≤ u) (h2 : u ≤ v) : sawTo W r.I b v = sawTo W r.I b u ++ seenBy b.P.dom (r.I.dated W u v) := by
  unfold sawTo seenBy; rw [Place.dated_cut h1 h2, List.filter_append]

/-- At an event the clock goes on by one, and its height is that of the event. -/
theorem event_clock {Z : Spec (composeMake T B N A A')} {S κ₀ : ℕ} (hr : r.Right Z W S κ₀) (hsh : Shows W r.I (meaning₀ W r).G r.now) {m : ℕ} {v : Ev} (hm : r.cs[m]? = some (D, .event v)) :
    r.dateAt m < D ∧ r.I.dated W (r.dateAt m) D = [(D, v)] ∧ r.I.loc W D = r.I.loc W (r.dateAt m) + 1 ∧ (meaning₀ W r).G.y (r.I.loc W (r.dateAt m) + 1) = v.c.2 ∧ r.I.date W (r.I.loc W D) = D := by
  obtain ⟨h1, h2⟩ := r.event_step hr hm
  have hl : m ≤ r.cs.length := (List.getElem?_eq_some_iff.1 hm).1.le
  obtain ⟨g1, _⟩ := Script.dateAt_ge hr hl
  have ins := hr.inside _ (List.mem_of_getElem? hm)
  have h3 : r.I.loc W D = r.I.loc W (r.dateAt m) + 1 := by rw [Script.loc_step g1 h1.le, h2]; rfl
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · have e1 : r.I.own W (r.dateAt m) D = [v] := by
      have := Place.dated_len (I := r.I) (W := W) h1.le
      rw [h2] at this
      have mem : v ∈ r.I.own W (r.dateAt m) D := by
        have hv : (D, v) ∈ r.I.dated W (r.dateAt m) D := by rw [h2]; exact List.mem_singleton_self _
        unfold Place.dated at hv
        obtain ⟨D', h4, h5⟩ := List.mem_flatMap.1 hv
        obtain ⟨v', h6, h7⟩ := List.mem_map.1 h5
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h7
        rw [List.mem_range'_1] at h4
        rw [Place.own_split (show r.dateAt m ≤ D' - 1 by omega) (Nat.sub_le _ _)]
        exact List.mem_append_right _ h6
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 this.symm
      rw [hx] at mem ⊢; rw [List.mem_singleton.1 mem]
    have e2 : r.I.own W r.I.D₀ r.now = r.I.own W r.I.D₀ (r.dateAt m) ++ (v :: r.I.own W D r.now) := by
      rw [Place.own_split (g1.trans h1.le) ins.2, Place.own_split g1 h1.le, e1]; simp
    have lt : r.I.loc W (r.dateAt m) < (r.I.own W r.I.D₀ r.now).length := by rw [e2, List.length_append, List.length_cons]; unfold Place.loc; omega
    rw [hsh.heights _ lt]
    have : (r.I.own W r.I.D₀ r.now)[r.I.loc W (r.dateAt m)]? = some v := by
      rw [e2, List.getElem?_append_right (by unfold Place.loc; exact le_rfl)]; unfold Place.loc; simp
    rw [List.getElem?_eq_getElem lt] at this
    rw [Option.some.inj this]
  · unfold Place.date
    refine le_antisymm (Nat.sInf_le ⟨ins.1, rfl⟩) (le_csInf ⟨D, ins.1, rfl⟩ fun D' ⟨h4, h5⟩ => ?_)
    by_contra hlt
    have h6 : D' ≤ D := by omega
    have h7 := Script.loc_step (r := r) (W := W) h4 h6
    rcases Nat.lt_or_ge D' (r.dateAt m) with h8 | h8
    · have := Place.loc_mono (W := W) (I := r.I) h4 h8.le; omega
    · have h9 : (D, v) ∈ r.I.dated W D' D := by
        have : (D, v) ∈ r.I.dated W (r.dateAt m) D := by rw [h2]; exact List.mem_singleton_self _
        rw [Place.dated_cut h8 h6] at this
        rcases List.mem_append.1 this with h | h
        · have := (Place.dated_in h).2; simp only at this; omega
        · exact h
      have := List.length_pos_of_mem h9
      omega

end RangeLIS.Curve.Ind.Comp.Honest
