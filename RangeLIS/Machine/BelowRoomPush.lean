import RangeLIS.Machine.BelowTop
import RangeLIS.Machine.CubeRoomRules

/-!
# One phase, word by word

`push_code`: what the words of the new frame are, in terms of the words of the old one, read off the program `hPush.code`. Either the epoch goes on (then the age is one more, and the live structure reaches at most what
it reached before, the parameters, and three pairs for each step), or it is new or given up (then it reaches at most what is reached from the parameters and the mirror, and three pairs for each step). So nothing of an old epoch
stays reachable in the second case. The mirror and the parameters are not followed: they are bounded by their trees (`BelowRoomTree.lean`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.BelowRoom

open V State Space Sim CubeRoom
open Final (Heap)
open Final.Word
open C.RangeLIS.BelowHalf.Frame.Layers (hPush.code)

variable {M : Final.Machine} {σ : Setting} {T : ℕ} {a b c : V} {P Q A B : Pr} {s : Final.State} {x r : Final.Word}

/-- An instruction for arithmetic returns a number. -/
theorem prim_num {o : ℕ} (ho : 3 ≤ o ∧ o ≤ 8) (e : Final.prim M s o x = some r) : ∃ z, r = num z := by
  have k0 : (o : ℤ) ≠ 0 := by omega
  have k1 : (o : ℤ) ≠ 1 := by omega
  have k2 : (o : ℤ) ≠ 2 := by omega
  have k9 : (o : ℤ) ≠ 9 := by omega
  have k10 : (o : ℤ) ≠ 10 := by omega
  unfold Final.prim at e
  rw [ite_eq_right k0, ite_eq_right k10, ite_eq_right k9] at e
  simp only [Final.State.get, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at e
  obtain ⟨u, v, e1, e⟩ := e
  simp only [k1, k2, ite_false] at e
  split at e
  · simp only [Option.bind_eq_some_iff] at e
    obtain ⟨z, _, e⟩ := e
    split_ifs at e
    cases e
    exact ⟨_, rfl⟩
  · cases e

theorem HT.number {o : ℕ} (ho : 3 ≤ o ∧ o ≤ 8) : HT M T (Rule.bin o a b) P (.reach 0) := HT.seq (Q := .any) HT.any fun h cw x k f d rc hx fin => by
  obtain ⟨r, e, fin'⟩ := HT.prim_step d rc fin
  obtain ⟨z, rfl⟩ := prim_num ho e
  exact ⟨h, _, _, Ext.refl _, Rch.num z, fin'⟩

theorem HT.zero {z : ℤ} : HT M T (quote (int z)) P (.reach 0) := HT.const.weaken (fun _ _ h => h) fun _ _ h => by rw [show _ = _ from h]; exact Rch.num z

/-- A closure is called. -/
theorem HT.call {S : ℕ} (hP : ∀ h w, P.P h w → (Pr.pair (.pair (.tree c S) .any) .any).P h w) (hc : HT M T c P Q) : HT M T Machine.call P Q := fun h cw x k f d rc hx fin => by
  obtain ⟨p, _, w, rfl, h1, rfl, h2⟩ := rc
  have hx' := hx
  obtain ⟨a, u, v, rfl, h3, ⟨b, u', v', rfl, h4, h5, h6⟩, h7⟩ := hP h x hx
  exact hc d h5.1 hx' (fin.step d.busy (by simp [Final.step, Final.State.get, Final.Heap.at, h1, h3, h4]))

/-- Follow a way into the argument. -/
macro "track" : tactic => `(tactic| repeat first | exact HT.path_fst | exact HT.path_snd | exact HT.path_reach _ | apply HT.path_false | apply HT.path_true)

/-- The words of a frame: the parameters, the two limits and the credit (`n`), the mirror, the age, the epoch. -/
def frP (n e m a l : Pr) : Pr := .pair e (.pair n (.pair n (.pair m (.pair a (.pair n l)))))

/-- What the new mirror reaches (its tree is smaller, but this is enough). -/
noncomputable def mirR (Sm T : ℕ) : ℕ := Sm + 2 + 1 + (C.RangeLIS.BelowHalf.mirS.code).pairs + 3 * T
/-- What the epoch reaches after one more phase. -/
noncomputable def goR (D S T : ℕ) : ℕ := D + (S + (2 + (C.RangeLIS.BelowHalf.Phase.head.code).pairs + 3 * T + 2 + 1) + 1) + 1 + 0 + 1 + (seq (stopC Below.jobQ Below.pushP) meterOut).pairs + 3 * T
/-- What a new epoch reaches. -/
noncomputable def newR (D Sm T : ℕ) : ℕ := D + mirR Sm T + 1 + 0 + 1 + (seq (stopC Below.jobQ Below.renewP) stopOut).pairs + 3 * T

attribute [local irreducible] stopC Below.pushP Below.renewP meterOut stopOut C.RangeLIS.BelowHalf.mirS.code C.RangeLIS.BelowHalf.Phase.head.code

/-- **One phase.** `D`, `Sm`, `S`: what the parameters, the mirror and the epoch reach before it. -/
theorem push_code {D Sm S : ℕ} {age : ℤ} : HT M T hPush.code (.pair (frP .any (.reach D) (.reach Sm) (.num age) (.reach S)) (.reach 2))
    (.pair (.or (frP .any .any .any (.num (age + 1)) (.reach (goR D S T + 0 + 1))) (frP .any .any .any .any (.reach (newR D Sm T)))) .any) := by
  have off : ∀ {F M' : V} {E : Pr}, HT M T F E (frP .any (.reach D) (.reach Sm) (.num age) (.reach S)) →
      HT M T (both (seq (both F M') C.RangeLIS.BelowHalf.Frame.Frame.off.code) (quote (int 0))) E
        (.pair (.or (frP .any .any .any (.num (age + 1)) (.reach (goR D S T + 0 + 1))) (frP .any .any .any .any (.reach (newR D Sm T)))) .any) := fun hF => by
    refine HT.both ((HT.seq (HT.both hF (show HT M T _ _ .any from HT.any)) ?_).weaken (fun _ _ h => h) fun _ _ => .inr) HT.any
    unfold C.RangeLIS.BelowHalf.Frame.Frame.off.code
    exact HT.both HT.any (HT.both HT.any (HT.both HT.any (HT.both HT.any (HT.both HT.any (HT.both HT.any (HT.up HT.zero (Nat.zero_le _)))))))
  unfold C.RangeLIS.BelowHalf.Frame.Layers.hPush.code
  refine HT.tick (HT.bind (A := .reach (mirR Sm T)) ?_ (HT.cases_reach (S := S) ?_ ?_ ?_))
  · -- the mirror
    refine HT.on (HT.pr (S₁ := Sm) (S₂ := 2) ?_ ?_)
    · refine HT.seq (Q := frP .any (.reach D) (.reach Sm) (.num age) (.reach S)) ?_ ?_ <;> track
    · track
  · -- is there an epoch?
    refine HT.seq (Q := frP .any (.reach D) (.reach Sm) (.num age) (.reach S)) ?_ ?_ <;> track
  · -- the phase in the epoch
    refine HT.bind (A := .reach (goR D S T)) ?_ (HT.cases_reach (S := goR D S T) ?_ ?_ ?_)
    · unfold meterC
      refine HT.on (HT.pr (S₂ := 0) (HT.pr (S₁ := D) ?_ (HT.pr (S₁ := S) ?_ (HT.pr (S₂ := 2) (HT.on ?_) ?_))) (HT.number (by decide)))
      · refine HT.seq (Q := frP .any (.reach D) (.reach Sm) (.num age) (.reach S)) ?_ ?_ <;> track
      · track
      · track
      · refine HT.seq (Q := .reach 2) ?_ ?_ <;> track
    · track
    · -- it was not stopped
      refine HT.seq (HT.both (A := .reach (goR D S T)) (by track) HT.ident) (HT.seq (HT.both (show HT M T _ _ .any from HT.any) HT.ident) (HT.branch ?_ ?_))
      · -- the epoch goes on
        refine HT.both (HT.weaken (Q := frP .any .any .any (.num (age + 1)) (.reach (goR D S T + 0 + 1))) ?_ (fun _ _ h => h) fun _ _ => .inl) HT.any
        refine HT.both HT.any (HT.both HT.any (HT.both HT.any (HT.both HT.any (HT.both (HT.add ?_ HT.const) (HT.both HT.any (HT.pr (S₁ := goR D S T) (S₂ := 0) ?_ HT.zero))))))
        · refine HT.seq (Q := frP .any (.reach D) (.reach Sm) (.num age) (.reach S)) ?_ ?_ <;> track
        · track
      · -- a new epoch
        refine HT.bind (A := .reach (newR D Sm T)) ?_ (HT.both (HT.weaken (Q := frP .any .any .any .any (.reach (newR D Sm T))) ?_ (fun _ _ h => h) fun _ _ => .inr) HT.any)
        · unfold stopsC
          refine HT.on (HT.pr (S₂ := 0) (HT.pr (S₁ := D) (S₂ := mirR Sm T) ?_ ?_) (HT.seq (HT.both (show HT M T _ _ .any from HT.any) HT.ident) (HT.branch HT.zero (HT.number (by decide)))))
          · refine HT.seq (Q := frP .any (.reach D) (.reach Sm) (.num age) (.reach S)) ?_ ?_ <;> track
          · track
        · refine HT.both HT.any (HT.both HT.any (HT.both HT.any (HT.both HT.any (HT.both HT.any (HT.both HT.any ?_)))))
          track
    · -- it was stopped
      exact off (by track)
  · -- there is none
    exact off (by track)

end RangeLIS.Machine.BelowRoom
