import RangeLIS.Machine.BelowRoomPush
import RangeLIS.Machine.BelowRoomTree
import RangeLIS.Machine.BelowRoomRules

/-!
# One turn of the loop over the phases, on the heap machine

* `Stable`: a property of a word that only depends on what is reached from it (`Under.Keeps`). `For A a`: the word stands for `a`, as `A` says. `Fr σ F S`: the word stands for the frame `F`, and the epoch in it reaches at most
  `S` pairs; what the other parts reach is known from their trees. `fr_stable`: this is stable, so it can be an invariant of the loop.
* `second_turn`: `hPush F z` on such words: the result, the time, all pairs that are in use (at most what is reached from the arguments, and three for each step), and what the epoch reaches afterwards.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Frame.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Frame.R

namespace RangeLIS.Machine.BelowRoom

open V Space Sim CubeRoom
open RangeLIS.BelowHalf (Phase)
open RangeLIS.BelowHalf.Frame.Layers (GFrame hPush)
open Final (Heap)
open Final.Word

variable {M : Final.Machine} {σ : Setting} {α : Type} {h h' : Heap} {w : Final.Word} {P Q A B L : Pr} {S S' : ℕ} {c v : V}

/-! ### Properties that only depend on what is reached -/

def Stable (P : Pr) : Prop := ∀ (h h' : Heap) (w : Final.Word), Under.Keeps h h' w → P.P h w → P.P h' w

theorem stable_num {z : ℤ} : Stable (.num z) := fun _ _ _ _ e => e
theorem stable_tree {y : V} : Stable (.tree y S) := fun _ _ _ k ⟨r, F, y, h1, h2, h3, h4⟩ =>
  ⟨k.rep _ r, Rch.of_within (k.within (Rch.within (h := _) (v := .num 0) ⟨F, y, h1, h2, h3, h4⟩ (Rch.num 0) |>.mono (by simp) le_rfl)) (List.mem_singleton_self _) (k.rep _ h4)⟩
theorem stable_reach : Stable (.reach S) := fun _ _ _ k r => by
  obtain ⟨F, y, h1, h2, h3, h4⟩ := id r
  exact (stable_tree _ _ _ k (show (Pr.tree y S).P _ _ from ⟨h4, r⟩)).2
theorem stable_any : Stable .any := fun h h' w k ⟨S, r⟩ => ⟨S, stable_reach h h' w k r⟩
theorem Stable.pair (hA : Stable A) (hB : Stable B) : Stable (.pair A B) := fun h h' _ k ⟨a, u, v, e, h1, h2, h3⟩ => by
  subst e
  obtain ⟨e, k1, k2⟩ := k.at (show h.at (ptr a) = some (u, v) from h1)
  exact ⟨a, u, v, rfl, e, hA _ _ _ k1 h2, hB _ _ _ k2 h3⟩

/-- Both. -/
def And (A B : Pr) : Pr := ⟨fun h w => A.P h w ∧ B.P h w, fun e i => ⟨A.mono e i.1, B.mono e i.2⟩, fun i => A.rch i.1⟩
theorem Stable.and (hA : Stable A) (hB : Stable B) : Stable (And A B) := fun h h' w k i => ⟨hA h h' w k i.1, hB h h' w k i.2⟩

/-- The word stands for `a`. -/
def For (A : Ty α) (a : α) : Pr := ⟨fun h w => ∃ v, A.R 0 a v ∧ Rep h w v, fun e ⟨v, h1, h2⟩ => ⟨v, h1, h2.mono e⟩, fun ⟨_, _, h⟩ => ⟨_, Rch.tree h⟩⟩
theorem stable_for {A : Ty α} {a : α} : Stable (For A a) := fun _ _ _ k ⟨v, h1, h2⟩ => ⟨v, h1, k.rep _ h2⟩

/-- `S` bounds what is reached. -/
def Upto (P : Pr) (S : ℕ) : Prop := ∀ h w, P.P h w → Rch h w S
theorem upto_reach : Upto (.reach S) S := fun _ _ => id
theorem upto_num {z : ℤ} : Upto (.num z) 0 := fun _ _ e => by rw [show _ = _ from e]; exact Rch.num z
theorem upto_tree {y : V} : Upto (.tree y S) S := fun _ _ => And.right
theorem Upto.pair (hA : Upto A S) (hB : Upto B S') : Upto (.pair A B) (S + S' + 1) := fun _ _ ⟨_, _, _, e, h1, h2, h3⟩ => e ▸ Rch.pair h1 (hA _ _ h2) (hB _ _ h3)
theorem Upto.le (hA : Upto A S) (l : S ≤ S') : Upto A S' := fun h w i => (hA h w i).le l

/-! ### A frame -/

abbrev frameT (σ : Setting) : Ty GFrame := C.RangeLIS.BelowHalf.Frame.Frame.ty σ (Below.GState.ty σ)
abbrev phaseT (σ : Setting) : Ty Phase := C.RangeLIS.BelowHalf.Phase.ty σ

/-- What the parameters and the mirror reach. -/
def envS (F : GFrame) : ℕ := F.env.ws.length + 7
def mirS (F : GFrame) : ℕ := 4 * F.mirror.size + 2

def frN (F : GFrame) (S : ℕ) : Pr := frP (.reach 0) (.reach (envS F)) (.reach (mirS F)) (.num F.age) (.reach S)

/-- **The word stands for the frame `F`, and the epoch in it reaches at most `S` pairs.** -/
def Fr (σ : Setting) (F : GFrame) (S : ℕ) : Pr := And (For (frameT σ) F) (frN F S)

theorem fr_stable {F : GFrame} : Stable (Fr σ F S) := stable_for.and <|
  stable_reach.pair (stable_reach.pair (stable_reach.pair (stable_reach.pair (stable_num.pair (stable_reach.pair stable_reach)))))

theorem fr_upto {F : GFrame} : Upto (Fr σ F S) (envS F + mirS F + S + 6) := fun h w i =>
  (upto_reach.pair (upto_reach.pair (upto_reach.pair (upto_reach.pair (upto_num.pair (upto_reach.pair upto_reach)))))).le (by omega) h w i.2

theorem fr_le {F : GFrame} (i : (Fr σ F S).P h w) (l : S ≤ S') : (Fr σ F S').P h w :=
  ⟨i.1, pair_mono (fun _ _ => id) (fun _ _ => pair_mono (fun _ _ => id) fun _ _ => pair_mono (fun _ _ => id) fun _ _ => pair_mono (fun _ _ => id) fun _ _ => pair_mono (fun _ _ => id) fun _ _ =>
    pair_mono (fun _ _ => id) fun _ _ r => Rch.le r l) i.2⟩

/-- The parts that are stored as trees. -/
theorem fr_of {F : GFrame} (i : (For (frameT σ) F).P h w) (j : (frP .any .any .any A L).P h w) :
    (frP (.reach 0) (.reach (envS F)) (.reach (mirS F)) (.num F.age) L).P h w ∧ A.P h (.num F.age) := by
  obtain ⟨v, r, rep⟩ := i
  obtain ⟨e, U, Q, mi, age, cr, li⟩ := F
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, rfl, i1, i2, i3, i4, i5, i6, i7⟩ := r
  obtain ⟨a1, u1, w1, rfl, k1, ⟨-, r1⟩, j, rep⟩ := open_pair j rep
  obtain ⟨a2, u2, w2, rfl, k2, ⟨-, r2⟩, j, rep⟩ := open_pair j rep
  obtain ⟨a3, u3, w3, rfl, k3, ⟨-, r3⟩, j, rep⟩ := open_pair j rep
  obtain ⟨a4, u4, w4, rfl, k4, ⟨-, r4⟩, j, rep⟩ := open_pair j rep
  obtain ⟨a5, u5, w5, rfl, k5, ⟨ha, r5⟩, j, rep⟩ := open_pair j rep
  obtain ⟨a6, u6, w6, rfl, k6, ⟨-, r6⟩, j, rep⟩ := open_pair j rep
  have n5 : u5 = .num age := by rw [i5.1] at r5; exact r5
  subst n5
  exact ⟨⟨a1, u1, _, rfl, k1, (Rch.tree r1).le (env_pairs i1), a2, u2, _, rfl, k2, (Rch.tree r2).le (pairs_nat i2), a3, u3, _, rfl, k3, (Rch.tree r3).le (pairs_nat i3),
    a4, u4, _, rfl, k4, (Rch.tree r4).le (mirror_pairs i4), a5, _, _, rfl, k5, rfl, a6, u6, _, rfl, k6, (Rch.tree r6).le (pairs_nat i6), j⟩, ha⟩

/-! ### The second call: a phase -/

/-- The program that the closure of `push` returns. -/
noncomputable def phaseC : V := seq (both (path [false, true, true]) (path [true])) C.RangeLIS.BelowHalf.Frame.Layers.hPush.code

/-- What that closure is: the program, the function that made it (`f`), and the frame. -/
noncomputable def Mid (σ : Setting) (f : V) (Sf : ℕ) (F : GFrame) (S : ℕ) : Pr := .pair (.tree phaseC phaseC.pairs) (.pair (.tree f Sf) (Fr σ F S))

theorem mid_stable {f : V} {Sf : ℕ} {F : GFrame} : Stable (Mid σ f Sf F S) := stable_tree.pair (stable_tree.pair fr_stable)

noncomputable def timeK : ℕ := 12 + 6 + 3 + C.RangeLIS.BelowHalf.Frame.Layers.hPush.k + 2
/-- The steps of the machine for a phase of `c` counted steps. -/
noncomputable def phaseT' (σ : Setting) (c : ℕ) : ℕ := σ.L * (timeK + C.RangeLIS.BelowHalf.Frame.Layers.hPush.req * c) + 1

theorem second_turn (ag : Matches σ M) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room C.RangeLIS.BelowHalf.Frame.Layers.hPush.room) {F : GFrame} {z : Phase} {f vz : V} {Sf : ℕ}
    (safe : C.RangeLIS.BelowHalf.Frame.Layers.hPush.Safe σ F z) (le : (hPush F z).cost ≤ σ.lim) {cw u g zw : Final.Word} (hc : Rep h cw call) (hu : h.at u = some (g, zw))
    (hg : (Mid σ f Sf F S).P h g) (hz : Rep h zw vz) (rz : (phaseT σ).R 0 z vz) : ∃ h₂ r w, let T := phaseT' σ (hPush F z).cost
      Final.Runs M (V.pairs call + (phaseC.pairs + (Sf + (envS F + mirS F + S + 6) + 1) + 1 + 2 + 1) + 3 * T) T h cw u h₂ r ∧ h₂.at r = some (w, .num (hPush F z).cost) ∧
      ∃ S', (Fr σ (hPush F z).val S').P h₂ w ∧ ((hPush F z).val.age = F.age + 1 ∧ S' = goR (envS F) S T + 0 + 1 ∨ S' = newR (envS F) (mirS F) T) := by
  obtain ⟨a, u1, u2, rfl, e1, ⟨t1, -⟩, b, u3, u4, rfl, e2, ⟨t2, -⟩, ⟨vf, hF, rF⟩, i4⟩ := id hg
  have rg : Rep h (.ptr a) (pair phaseC (pair f vf)) := ⟨a, _, _, rfl, e1, t1, b, _, _, rfl, e2, t2, rF⟩
  have ru : Rep h u (pair (pair phaseC (pair f vf)) vz) := Under.pair_rep hu rg hz
  -- time and value
  have crt := C.RangeLIS.BelowHalf.Frame.Layers.hPush.cert whole slow F z room (K := C.RangeLIS.BelowHalf.Frame.Layers.hPush.req) (n := (hPush F z).cost) (ρ := pair (pair phaseC (pair f vf)) vz)
    (Below.input [false, true, true] rfl hF) (Below.input [true] rfl rz) le_rfl safe
  obtain ⟨v', hv', ev⟩ := Below.run_of crt le
  have ev' : Ev σ call (pair (pair phaseC (pair f vf)) vz) (pair v' (int (hPush F z).cost)) (phaseT' σ (hPush F z).cost) := by
    refine (Ev.call (c := phaseC) ev).mono ?_
    unfold phaseT' timeK
    rw [whole]
    simp only [List.length_cons, List.length_nil]
    exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨h₂, r, run, rr, ex, -⟩ := ev'.heap ag hc ru
  -- memory
  have U1 : Upto (Mid σ f Sf F S) (phaseC.pairs + (Sf + (envS F + mirS F + S + 6) + 1) + 1) := upto_tree.pair (upto_tree.pair fr_upto)
  have vz2 : vz.pairs ≤ 2 := phase_pairs rz
  have hx : (Pr.pair (Mid σ f Sf F S) (.reach 2)).P h u := by
    cases u with
    | num z => cases hu
    | ptr p => exact ⟨p, _, _, rfl, hu, hg, (Rch.tree hz).le vz2⟩
  have within := (Rch.tree hc).within ((U1.pair upto_reach) _ _ hx)
  have runs := (run.within within).1
  -- the words of the new frame
  have code : HT M (phaseT' σ (hPush F z).cost) call (.pair (Mid σ f Sf F S) (.reach 2))
      (.pair (.or (frP .any .any .any (.num (F.age + 1)) (.reach (goR (envS F) S (phaseT' σ (hPush F z).cost) + 0 + 1))) (frP .any .any .any .any (.reach (newR (envS F) (mirS F) (phaseT' σ (hPush F z).cost))))) .any) := by
    refine HT.call (c := phaseC) (S := phaseC.pairs) (fun h w i => ?_) ?_
    · obtain ⟨a, u, v, h1, h2, ⟨b, u', v', h3, h4, h5, h6⟩, h7⟩ := i
      exact ⟨a, u, v, h1, h2, ⟨b, u', v', h3, h4, h5, Pr.rch _ h6⟩, Pr.rch _ h7⟩
    · refine HT.seq (HT.both (HT.path_false (HT.path_true (HT.path_snd))) HT.path_snd) (push_code.weaken (fun h w i => pair_mono (fun h w i => ?_) (fun _ _ => id) i) fun _ _ => id)
      have any0 : ∀ h w, (Pr.reach 0).P h w → Pr.any.P h w := fun _ _ i => ⟨_, i⟩
      exact pair_mono (fun _ _ => id) (fun _ _ => pair_mono any0 fun _ _ => pair_mono any0 fun _ _ => pair_mono (fun _ _ => id) fun _ _ => pair_mono (fun _ _ => id) fun _ _ => pair_mono any0 fun _ _ => id) i.2
  obtain ⟨q, -⟩ := HT.runs code hc hx run le_rfl
  obtain ⟨p, w, c', rfl, e3, q, -⟩ := q
  obtain ⟨p', _, _, e4, e5, r1, r2⟩ := rr
  cases e4
  cases e3.symm.trans e5
  have fr' : (For (frameT σ) (hPush F z).val).P h₂ w := ⟨v', hv', r1⟩
  refine ⟨h₂, _, w, runs, by rw [show c' = .num _ from r2] at e3; exact e3, ?_⟩
  rcases q with q | q
  · obtain ⟨q1, q2⟩ := fr_of fr' q
    refine ⟨_, ⟨fr', q1⟩, .inl ⟨?_, rfl⟩⟩
    have := Final.Word.num.inj (show Final.Word.num _ = .num _ from q2)
    exact_mod_cast this
  · exact ⟨_, ⟨fr', (fr_of fr' q).1⟩, .inr rfl⟩

end RangeLIS.Machine.BelowRoom
