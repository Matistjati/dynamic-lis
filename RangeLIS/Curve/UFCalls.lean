import RangeLIS.Curve.UFFrame
import RangeLIS.Curve.USStDefs
import RangeLIS.Curve.WNPart

/-!
# The price of one call: `NameCalls` for the composition

**Paper:** `lem:regions`.

`CallCosts`: what the three loops `start`, `move`, `set` of the searches cost, each in the state **after** the whole command: this is proved together with the values.  From it, `name_calls`: the fields of `NameCalls`, with the family that the state knows (`fam_right`) and the dates of the generations (`Lived`).

| field | why |
|---|---|
| `none_` | without a family `eventT` stops before the searches |
| `names` | a generation has one date of birth, and two events have two dates: one `start`; after its birth one `move` for each event that it sees |
| `exposed` | `set` is called only if a change cuts `g`; then `1 ≤ touch L g.dom` pays for what the loop does once |
| `opened` | an opening is only noted |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')}

/-- What a call after the command `m` may read. -/
abbrev deskAt (W : Truth) (r : Script (composeMake T B N A A')) (m : ℕ) : Desk₀ := (r.play W.seed (m + 1)).ask (r.Q (m + 1))

/-- **The prices of the three programs**, for the calls that the group makes.  `π`: the date of the last family. -/
structure CallCosts (W : Truth) (r : Script (composeMake T B N A A')) (K : ℕ) : Prop where
  /-- a birth, or the first family -/
  start : ∀ m D c, r.cs[m]? = some (D, c) → ∀ π, (r.starts (m + 1)).getLast? = some π → ∀ g ∈ (meaning W r).G.V (r.I.loc W D), (c.change = false ∧ r.I.date W g.birth = D ∨ (∃ L, c = .expose L) ∧ r.starts m = [] ∧ π = D) →
    (T.name.start (deskAt W r m) r.φ.real π g D).cost ≤ K * (1 + g.terms.length + (g.terms.map (startP W r.I (deskAt W r m).kit r.φ.count D)).sum)
  /-- an event that `g` sees and survives -/
  move : ∀ m v e, r.cs[m]? = some (v + 1, .event e) → r.starts (m + 1) ≠ [] → ∀ g ∈ (meaning W r).G.V (r.I.loc W (v + 1)), g.dom.Sees e.c.2 → r.I.date W g.birth ≤ v → ∀ n, (r.play W.seed m).searches g.name = some n →
    (T.name.move (deskAt W r m) g (v + 1) e n).cost ≤ K * (1 + g.terms.length + ((g.terms.filter fun C => decide (C.dom.Sees e.c.2)).map (moveP W r.I (depthAt W r (m + 1)) (deskAt W r m).kit r.φ.count (r.I.date W g.birth) v)).sum)
  /-- the next real family, if one of its changes `L'` cuts `g` -/
  set : ∀ m D L, r.cs[m]? = some (D, .expose L) → r.starts m ≠ [] → ∀ g ∈ (meaning W r).G.V (r.I.loc W D), ∀ n, (r.play W.seed m).searches g.name = some n → let L' := cutting L g; L' ≠ [] →
    (T.name.set (deskAt W r m) g D L' n).cost ≤ K * (1 + L'.length + (g.terms.map fun C => touch L' C.dom).sum)

/-! ### The changes that cut a generation -/

theorem unitsOf_filter (p : Shift → Bool) (L : List Shift) : unitsOf (L.filter p) ≤ unitsOf L := by
  unfold unitsOf
  exact ((List.filter_sublist (p := p) (l := L)).map _).sum_le_sum fun _ _ => Nat.zero_le _

theorem length_le_units (L : List Shift) : L.length ≤ unitsOf L := by
  induction L with
  | nil => simp
  | cons u L ih => unfold unitsOf at ih ⊢; rw [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem cutting_eq (L : List Shift) (g : Gen) : unitsOf (cutting L g) = touch L g.dom := by
  unfold touch cutting cuts
  congr 1
  refine List.filter_congr fun u _ => ?_
  rw [← Bool.decide_or, decide_eq_decide]
  omega

theorem touch_cutting (L : List Shift) (g : Gen) (b : Box) : touch (cutting L g) b ≤ touch L b := by
  unfold touch cutting
  rw [List.filter_filter]
  have e : (L.filter fun u => decide ((b.r₁ < u.2.1 ∧ u.2.1 ≤ b.r₂) ∨ (b.r₁ ≤ u.2.2.1 ∧ u.2.2.1 < b.r₂)) && (cuts u.2.1 g || cuts (u.2.2.1 + 1) g)) =
      (L.filter fun u => decide ((b.r₁ < u.2.1 ∧ u.2.1 ≤ b.r₂) ∨ (b.r₁ ≤ u.2.2.1 ∧ u.2.2.1 < b.r₂))).filter fun u => cuts u.2.1 g || cuts (u.2.2.1 + 1) g := by
    rw [List.filter_filter]; exact List.filter_congr fun _ _ => Bool.and_comm _ _
  rw [e]
  exact unitsOf_filter _ _

/-! ### One call -/

/-- The state has the date of the birth. -/
theorem born_date (hl : Lived W r) {k D m : ℕ} (hk : r.Upto k D) {g : Gen} (hg : g ∈ (meaning W r).G.made (r.I.loc W D)) (hm : m ≤ r.cs.length) {x : GenRec T} (hx : (r.play W.seed m).gens[g.name]? = some x) : x.b.D = r.I.date W g.birth := by
  obtain ⟨s, hs, hg⟩ := History.mem_made.1 hg
  obtain ⟨P, u, v, shut, h⟩ := hl.at_ k D hk s hs g hg
  obtain ⟨y, y1, y2⟩ := base_play (W := W) (r := r) hm _ x hx
  have h1 := h.born.1
  unfold born final at h1
  rw [y1, Option.map_some, Option.some.injEq, Prod.mk.injEq, y2] at h1
  exact h1.2.trans h.living.birth.symm

variable {Z : Spec (composeMake T B N A A')} {S κ₀ K w : ℕ}

/-- Without a family an event has no searches. -/
theorem event_none (hr : r.Right Z W S κ₀) {m D : ℕ} {v : Ev} (hm : r.cs[m]? = some (D, .event v)) (h : r.starts (m + 1) = []) (g : Gen) : nameCost W r m g = 0 := by
  have hf := fam_right (W := W) hr (m + 1)
  rw [h] at hf
  unfold nameCost
  simp only [hm, hf, List.getLast?_nil, Option.map_none]

/-- **The call at an event**: a birth, or a generation that sees it, or nothing. -/
theorem event_call (hr : r.Right Z W S κ₀) (hG : (meaning W r).G.Good w) (hl : Lived W r) (hc : CallCosts W r K) {k D m d : ℕ} (hk : r.Upto k D) {g : Gen} (hg : g ∈ (meaning W r).G.made (r.I.loc W D)) {e : Ev} (hmk : m < k) (hm : r.cs[m]? = some (d, .event e)) :
    (r.I.date W g.birth = d → nameCost W r m g ≤ K * (1 + g.terms.length + (g.terms.map (startP W r.I (deskAt W r m).kit r.φ.count d)).sum)) ∧
    (r.I.date W g.birth ≠ d → nameCost W r m g = 0 ∨ ∃ v, d = v + 1 ∧ g.dom.Sees e.c.2 ∧ g ∈ (meaning W r).G.V (r.I.loc W (v + 1)) ∧ r.I.date W g.birth ≤ v ∧
      nameCost W r m g ≤ K * (1 + g.terms.length + ((g.terms.filter fun C => decide (C.dom.Sees e.c.2)).map (moveP W r.I (depthAt W r (m + 1)) (deskAt W r m).kit r.φ.count (r.I.date W g.birth) v)).sum)) := by
  have hml : m + 1 ≤ r.cs.length := (List.getElem?_eq_some_iff.1 hm).1
  have hf := fam_right (W := W) hr (m + 1)
  rcases hs : (r.starts (m + 1)).getLast? with _ | π
  · have z := event_none hr hm (List.getLast?_eq_none_iff.1 hs) g
    exact ⟨fun _ => by rw [z]; exact Nat.zero_le _, fun _ => .inl z⟩
  rw [hs, Option.map_some] at hf
  have ne : r.starts (m + 1) ≠ [] := fun h => by rw [h] at hs; simp at hs
  rcases hx : (r.play W.seed (m + 1)).gens[g.name]? with _ | x
  · have z : nameCost W r m g = 0 := by unfold nameCost; simp only [hm, hf, hx]
    exact ⟨fun _ => by rw [z]; exact Nat.zero_le _, fun _ => .inl z⟩
  have hD := born_date hl hk hg hml hx
  have hD₀ := (hr.inside _ (List.mem_of_getElem? hm)).1
  constructor
  · intro hb
    have z : nameCost W r m g = (T.name.start (deskAt W r m) r.φ.real π g d).cost := by
      unfold nameCost; simp only [hm, hf, hx]; rw [if_pos (hD.trans hb)]
    rw [z]
    refine hc.start m d _ hm π hs g ?_ (.inl ⟨rfl, hb⟩)
    obtain ⟨s, h1, h2⟩ := History.mem_made.1 hg
    have := (life_ends (I := r.I) (W := W) hG hk.le.2.1 h1 h2).1.2
    rw [← hb, this]
    exact hG.since h2 le_rfl (hG.birth_le h2)
  · intro hb
    by_cases hv : g.dom.Sees e.c.2 ∧ g ∈ (meaning₀ W r).G.V (r.I.loc W d)
    · have b1 : r.I.date W g.birth ≤ d := Place.date_le hD₀ (hG.birth_le hv.2)
      obtain ⟨v, rfl⟩ : ∃ v, d = v + 1 := ⟨d - 1, by omega⟩
      have z : nameCost W r m g = (((r.play W.seed m).searches g.name).map fun n => (T.name.move (deskAt W r m) g (v + 1) e n).cost).getD 0 := by
        unfold nameCost; simp only [hm, hf, hx]; rw [if_neg (by rw [hD]; exact hb), if_pos hv]
      rcases hn : (r.play W.seed m).searches g.name with _ | n
      · left; rw [z, hn]; rfl
      · right
        refine ⟨v, rfl, hv.1, hv.2, by omega, ?_⟩
        rw [z, hn]
        exact hc.move m v e hm ne g hv.2 hv.1 (by omega) n hn
    · left; unfold nameCost; simp only [hm, hf, hx]; rw [if_neg (by rw [hD]; exact hb), if_neg hv]

end RangeLIS.Curve.Ind.Comp
