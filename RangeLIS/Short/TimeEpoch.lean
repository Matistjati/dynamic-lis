import RangeLIS.Short.TimeGroup
import RangeLIS.Short.PlanRoot

/-!
# Short proof, **lem:structure-time** without scores: the first events of an epoch, with all saves

**Paper:** `lem:structure-time`: "for every `k` the first `k` events of an epoch, with all saves, cost `≤ K k S` time, and at each date every present calculation has the desk of the last save."

* **`structure_time`**: the outermost group with a save after every `D = g² R` events.  The epoch begins at **any** date `e`, also between the two events of one assignment; `k` is any number of events, so the last period may be open.
* **`desk_of_last_save`**: for each unit in use, no event has concerned it between its own last `renew` (or its birth) and the last save of the group; so its points, and all that depends on them, are those of the last save, even if the unit was told nothing at that save.
* `age_bound`: a unit in use has an age of at most `u x`; `suspension_paid`: at least `u x / 2` own events, and at least one of them since `τ₀`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth rootPlace)
open RangeLIS.Curve.Above (aboveR)
open RangeLIS.Curve.Text (L)

variable {b k K ω : ℕ} {W : Truth} {r : Life}

/-- **lem:structure-time.** -/
theorem structure_time {A : Makers} {n S g T e m : ℕ} (hW : W.Ok b) (hn : W.n = n) (z : Sizes g T n S) (H : A.Ok ⟨b, n, T⟩ ω K T) (hm : m ≤ S * aboveR n S) (he : e + m ≤ W.es.length) :
    let r := rootLife ⟨S, g, T⟩ W (periodOf g S n) e m
    allCost A n r r.cs.length ≤ birthCost A r + K * L n ^ 27 * (5 * (m * S)) ∧ birthCost A r ≤ K * L n ^ 27 * (1 + n) := by
  intro r
  have pts : ∀ D, ((rootPlace W e).pop W D).card ≤ n := fun D => by rw [← hn]; exact root_pop' hW D
  have ok : r.Ok W ⟨b, n, T⟩ := ⟨hW, hn, ⟨rfl, z⟩, rootLife_right hW he⟩
  obtain ⟨h1, h2⟩ := group_times H ok fun D _ _ => cap_root z (pts D)
  have len : (ptsOf W (rootPlace W e) e).length ≤ n := by rw [pts_len]; exact pts e
  have S1 : 1 ≤ S := by have := (nice_of z).1.two; omega
  have ev : r.events r.cs.length = m := by unfold Life.events; rw [List.take_length]; exact rootCmds_events he
  have rn : r.finishes r.cs.length = m / periodOf g S n := by unfold Life.finishes; rw [List.take_length]; exact rootCmds_finishes he
  have B : runB r r.cs.length (mass r r.cs.length) ≤ 5 * (m * S) := by
    unfold runB mass; rw [ev, rn]; exact runB_le S1 z.root len hm
  refine ⟨(h2 _ le_rfl).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ B) _), h1.trans (Nat.mul_le_mul_left _ ?_)⟩
  show 1 + (ptsOf W (rootPlace W e) e).length + g * 0 ≤ _
  omega

/-- **Every unit in use has the desk of the last save.** -/
theorem desk_of_last_save (hW : W.Ok b) (hn : Nice W.n r.G.N.S) (hr : r.Right W) (hk : k ≤ r.cs.length) :
    ∀ U ∈ (clock (paper (quota W.n r.G.N.S)) r k).parts, U.G.I.own W (last U.G U.cs) (r.saved k) = [] ∧ ptsOf W U.G.I (last U.G U.cs) = ptsOf W U.G.I (r.saved k) := by
  intro U hU
  have f := ((clock_ok hW hn.quota.1 hr hk).good U hU).1
  refine ⟨f.saved.2, ?_⟩
  unfold ptsOf; rw [Curve.Ind.Comp.pop_stay hW f.saved.1 f.saved.2]

/-- **Lifetimes.** -/
theorem age_bound (hW : W.Ok b) (hn : Nice W.n r.G.N.S) (hr : r.Right W) (hk : k ≤ r.cs.length) :
    ∀ U ∈ (clock (paper (quota W.n r.G.N.S)) r k).parts, U.sus = none → U.age < quota W.n r.G.N.S * U.G.x ∧ (U.k = 0 → 2 * U.age < quota W.n r.G.N.S * U.G.x) := by
  intro U hU h
  have f := (((clock_ok hW hn.quota.1 hr hk).good U hU).1).young h
  exact ⟨f.1, fun q => f.2.1 (Or.inl q)⟩

/-- **Each suspension is paid**: by the age, and by an event since the date `τ₀` of the last save, which is the date of the structure. -/
theorem suspension_paid (hW : W.Ok b) (hn : Nice W.n r.G.N.S) (hr : r.Right W) (hk : k ≤ r.cs.length) :
    ∀ U ∈ (clock (paper (quota W.n r.G.N.S)) r k).parts, ∀ f, U.sus = some f →
      quota W.n r.G.N.S * U.G.x ≤ 2 * U.age ∧ U.age ≤ quota W.n r.G.N.S * U.G.x ∧ f.G.I.D₀ = r.saved k ∧ 0 < (U.G.I.own W (r.saved k) f.stop).length := by
  intro U hU f h
  have o := ((((clock_ok hW hn.quota.1 hr hk).good U hU).1).old f h).2
  exact ⟨o.age.1, o.age.2, by rw [o.made]; rfl, o.pos⟩

end RangeLIS.Short.Clock
