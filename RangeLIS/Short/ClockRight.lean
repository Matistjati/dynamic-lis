import RangeLIS.Short.ClockPoints

/-!
# Short proof, the clock: one more command in a right life

**Paper:** `sec:periods`.

`Right.push`: when a right life stays right with one more command; `Right.wait`: when nothing concerns the part for a while.  `Ended`: the last command was `finish`, so a save is not over.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

/-- "The save has begun, and is not over": the last command was `finish`. -/
def Ended (cs : List (ℕ × Cmd)) : Prop := ∃ D, cs.getLast? = some (D, .finish)

theorem ended_push {cs : List (ℕ × Cmd)} {c : ℕ × Cmd} : Ended (cs ++ [c]) ↔ c.2 = .finish := by
  unfold Ended; rw [List.getLast?_concat]
  constructor
  · rintro ⟨D, h⟩; rw [Option.some.inj h]
  · intro h; exact ⟨c.1, by rw [← h]⟩

theorem not_ended_nil : ¬ Ended [] := by rintro ⟨D, h⟩; cases h

variable {G : Given} {cs : List (ℕ × Cmd)} {c : ℕ × Cmd} {now now' : ℕ}

/-! ### Dates and numbers after one more command -/

theorem saved_push {k : ℕ} (h : k ≤ cs.length) : (⟨G, cs ++ [c], now'⟩ : Life).saved k = (⟨G, cs, now⟩ : Life).saved k := by
  unfold Life.saved; simp only [List.take_append_of_le_length h]

/-- The date of the last save after all commands. -/
def last (G : Given) (cs : List (ℕ × Cmd)) : ℕ := (⟨G, cs, 0⟩ : Life).saved cs.length

theorem saved_all : (⟨G, cs, now⟩ : Life).saved cs.length = last G cs := rfl

theorem last_nil : last G [] = G.I.D₀ := rfl

theorem last_push : last G (cs ++ [c]) = if c.2.isRenew then c.1 else last G cs := by
  unfold last Life.saved
  simp only [List.take_length, List.filter_append]
  cases h : c.2.isRenew <;> simp [h]

theorem evs_push : evs (cs ++ [c]) = evs cs ++ (c.2.event?.map fun v => (c.1, v)).toList := by
  unfold evs; rw [List.filterMap_append]
  cases h : c.2.event? <;> simp [h]

theorem evs_told (vs : List (ℕ × Ev)) : evs (told vs) = vs := by
  unfold evs told; rw [List.filterMap_map]
  exact List.filterMap_some (l := vs)

theorem evs_count : (evs cs).length = cs.countP fun c => c.2.event?.isSome := by
  induction cs with
  | nil => rfl
  | cons c l ih =>
    unfold evs at *
    rw [List.countP_cons]
    cases h : c.2.event? <;> simp [h, ih]

/-! ### Right lives -/

variable {W : Truth}

theorem own_flat {J : Place} {D D' : ℕ} (h : D ≤ D') : J.dated W D D' = [] ↔ J.own W D D' = [] := by
  rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, Place.dated_len h]

theorem Right.evs {r : Life} (h : r.Right W) : evs r.cs = r.G.I.dated W r.G.I.D₀ r.now := h.events

/-- Nothing concerns the part for a while. -/
theorem Right.wait (h : (⟨G, cs, now⟩ : Life).Right W) (h1 : now ≤ now') (h2 : now' ≤ W.es.length) (h3 : G.I.dated W now now' = []) : (⟨G, cs, now'⟩ : Life).Right W where
  seed := h.seed
  place := h.place
  list := h.list
  srcs := h.srcs
  few := h.few
  span := ⟨h.span.1.trans h1, h2⟩
  inside c hc := ⟨(h.inside c hc).1, (h.inside c hc).2.trans h1⟩
  order := h.order
  events := by
    show _ = G.I.dated W G.I.D₀ now'
    rw [Place.dated_cut h.span.1 h1, show G.I.dated W now now' = [] from h3, List.append_nil]; exact h.events
  finish := h.finish
  renew := h.renew

/-- **One more command.** -/
theorem Right.push (h : (⟨G, cs, now⟩ : Life).Right W) (h1 : now ≤ now') (h2 : now' ≤ W.es.length) (hc : c.1 = now')
    (hv : G.I.dated W now now' = (c.2.event?.map fun v => (c.1, v)).toList)
    (hf : Ended cs → c.2 = .renew) (hr : c.2 = .renew → cs.getLast? = some (now', .finish))
    (he : c.2 = .finish → 0 < (G.I.own W (last G cs) now').length) : (⟨G, cs ++ [c], now'⟩ : Life).Right W where
  seed := h.seed
  place := h.place
  list := h.list
  srcs := h.srcs
  few := h.few
  span := ⟨h.span.1.trans h1, h2⟩
  inside x hx := by
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨(h.inside x hx).1, (h.inside x hx).2.trans h1⟩
    · rw [List.mem_singleton.1 hx, hc]; exact ⟨h.span.1.trans h1, le_rfl⟩
  order := by
    show (cs ++ [c]).Pairwise _
    rw [List.pairwise_append]
    refine ⟨h.order, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton.1 hy, hc]
    have h3 : x.1 ≤ now := (h.inside x hx).2
    refine ⟨h3.trans h1, fun q => lt_of_le_of_lt h3 ?_⟩
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 q
    have : (c.1, v) ∈ G.I.dated W now now' := by rw [hv, hv']; simp
    have := (Place.dated_in this).1
    rw [← hc]; exact this
  events := by
    show Clock.evs (cs ++ [c]) = G.I.dated W G.I.D₀ now'
    rw [evs_push, Place.dated_cut h.span.1 h1, hv]; congr 1; exact h.events
  finish k D hk := by
    change (cs ++ [c])[k]? = _ at hk
    show 0 < (G.I.own W ((⟨G, cs ++ [c], now'⟩ : Life).saved k) D).length ∧ (k + 1 < (cs ++ [c]).length → (cs ++ [c])[k + 1]? = _)
    rcases Nat.lt_trichotomy k cs.length with h4 | h4 | h4
    · rw [List.getElem?_append_left h4] at hk
      obtain ⟨a, a'⟩ := h.finish k D hk
      rw [saved_push (now := now) h4.le]
      refine ⟨a, fun _ => ?_⟩
      rcases Nat.lt_or_ge (k + 1) cs.length with h5 | h5
      · rw [List.getElem?_append_left h5]; exact a' h5
      · have h6 : k + 1 = cs.length := by omega
        have h7 : cs.getLast? = some (D, .finish) := by rw [List.getLast?_eq_getElem?, ← h6]; exact hk
        have h8 := hf ⟨D, h7⟩
        have h9 := hr h8
        rw [h7] at h9
        rw [h6, List.getElem?_append_right le_rfl, Nat.sub_self]
        have : D = now' := by injection h9 with e; injection e
        show some c = _
        rw [this, ← hc, ← h8]
    · subst h4
      rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hk
      have hk' : c = (D, .finish) := Option.some.inj hk
      rw [saved_push (now := now) le_rfl, saved_all]
      refine ⟨?_, fun h5 => by rw [List.length_append] at h5; simp at h5⟩
      have : D = now' := by rw [← hc, hk']
      rw [this]; exact he (by rw [hk'])
    · rw [List.getElem?_eq_none (by rw [List.length_append]; simp; omega)] at hk; cases hk
  renew k D hk := by
    change (cs ++ [c])[k]? = _ at hk
    show 1 ≤ k ∧ (cs ++ [c])[k - 1]? = _
    rcases Nat.lt_trichotomy k cs.length with h4 | h4 | h4
    · rw [List.getElem?_append_left h4] at hk
      obtain ⟨a, a'⟩ := h.renew k D hk
      exact ⟨a, by rw [List.getElem?_append_left (by omega)]; exact a'⟩
    · subst h4
      rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hk
      have hk' : c = (D, .renew) := Option.some.inj hk
      have h9 := hr (by rw [hk'])
      have : D = now' := by rw [← hc, hk']
      have h10 : 1 ≤ cs.length := by
        cases cs with
        | nil => cases h9
        | cons => simp
      refine ⟨h10, ?_⟩
      rw [List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?, h9, this]
    · rw [List.getElem?_eq_none (by rw [List.length_append]; simp; omega)] at hk; cases hk

/-- A life with events only, from a true list. -/
theorem right_told (hs : G.sd = W.seed) (hp : G.I.Ok W) (hl : G.Z = ptsOf W G.I G.I.D₀)
    (hq : (∀ v ∈ G.src, (G.I.a ≤ v.1 ∧ v.1 ≤ G.I.b) ∧ G.I.d ≤ v.2 ∧ v.2 ≤ G.I.e) ∧ G.src.Pairwise fun v v' => v.2 < v'.2 ∧ v'.1 ≤ v.1)
    (hw : 2 * G.N.g * G.src.length ≤ G.N.S) (h1 : G.I.D₀ ≤ now) (h2 : now ≤ W.es.length) : (⟨G, told (G.I.dated W G.I.D₀ now), now⟩ : Life).Right W where
  seed := hs
  place := hp
  list := hl
  srcs := hq
  few := hw
  span := ⟨h1, h2⟩
  inside c hc := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
    have := Place.dated_in hv; exact ⟨this.1.le, this.2⟩
  order := by
    show (told _).Pairwise _
    unfold told; rw [List.pairwise_map]
    exact (Place.dated_rise _ _).imp fun h => ⟨h.le, fun _ => h⟩
  events := evs_told _
  finish k D hk := by
    have hk : (told (G.I.dated W G.I.D₀ now))[k]? = some (D, .finish) := hk
    unfold told at hk; rw [List.getElem?_map, Option.map_eq_some_iff] at hk
    obtain ⟨v, -, h⟩ := hk; cases h
  renew k D hk := by
    have hk : (told (G.I.dated W G.I.D₀ now))[k]? = some (D, .renew) := hk
    unfold told at hk; rw [List.getElem?_map, Option.map_eq_some_iff] at hk
    obtain ⟨v, -, h⟩ := hk; cases h

theorem told_not_ended (vs : List (ℕ × Ev)) : ¬ Ended (told vs) := by
  rintro ⟨D, h⟩
  unfold told at h; rw [List.getLast?_map, Option.map_eq_some_iff] at h
  obtain ⟨v, -, h⟩ := h; cases h

end RangeLIS.Short.Clock
