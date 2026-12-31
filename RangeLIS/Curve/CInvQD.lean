import RangeLIS.Curve.CInvQB
import RangeLIS.Curve.CInvQC
import RangeLIS.Curve.CInvF
import RangeLIS.Curve.HonestCount
import RangeLIS.Curve.UFFrame

/-!
# The openings in the state, and the generations before and at a command

**Paper:** `thm:levels`.

`play_opens`: the list of the openings is that of the commands `open_` so far.  `loan_of`: so `opened π` finds, for each artificial period, what the parent gave.  `stands`: after each command the state is as `Stand` says; `old_gen`: so every generation born so far has its number there.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {S κ₀ K w k m D : ℕ} {Z : Spec (composeMake T B N A A')} {h : Hist}

theorem stands (hr : r.Right Z W S κ₀) (hG : (meaning₀ W r).G.Good w) (hsh : Shows W r.I (meaning₀ W r).G r.now) (hL : LogFacts K W r) (hk : k ≤ r.cs.length) : ∃ h, Stand W r k h := by
  obtain ⟨-, h', a⟩ := bases_grow hr hG hsh hL (k := 0) k (by omega) (stand_birth hG hL).1.1
  rw [Nat.zero_add] at a
  exact ⟨h', a⟩

/-- A generation that is born has its number in the state. -/
theorem old_gen (hG : (meaning₀ W r).G.Good w) (hs : Stand W r m h) {s : ℕ} {g : Gen} (hg : g ∈ (meaning₀ W r).G.V s) (hb : g.birth ≤ r.I.loc W (r.dateAt m)) :
    g.name < (r.play W.seed m).gens.size ∧ ∃ b, (bases (r.play W.seed m))[g.name]? = some b ∧ b.g = g := by
  obtain ⟨b, h1, h2⟩ := hs.all.find ((hs.made g).1 (History.mem_made.2 ⟨g.birth, hb, hG.since hg le_rfl (hG.birth_le hg)⟩))
  exact ⟨(List.getElem?_eq_some_iff.1 h1).1.trans_eq (bases_len _), b, h1, h2⟩

/-! ### The openings -/

section Notes
variable {C : Type} {l : List (ℕ × Cmd C)}

/-- What an opening leaves in the list. -/
def noteOf (c : ℕ × Cmd C) : Option (ℕ × C × Low.Versions Low.Ver) := match c.2 with
  | .open_ C V => some (c.1, C, V)
  | _ => none

theorem noteOf_some {c : ℕ × Cmd C} {x : ℕ × C × Low.Versions Low.Ver} (h : noteOf c = some x) : c = (x.1, .open_ x.2.1 x.2.2) := by
  obtain ⟨D, _ | _ | ⟨C, V⟩⟩ := c
  · cases h
  · cases h
  · obtain rfl : (D, C, V) = x := Option.some.inj h
    rfl

theorem notes_succ {c : ℕ × Cmd C} (h : l[k]? = some c) : (l.take (k + 1)).filterMap noteOf = (l.take k).filterMap noteOf ++ (noteOf c).toList := by
  rw [List.take_add_one, h, List.filterMap_append]
  rcases hc : noteOf c with _ | x <;> simp [hc]

theorem notes_rise (h : l.Pairwise fun c c' => c.1 ≤ c'.1 ∧ (c.2.change = true → c.1 < c'.1)) : (l.filterMap noteOf).Pairwise fun x y => x.1 < y.1 := by
  rw [List.pairwise_filterMap]
  refine h.imp ?_
  intro a b hab x hx y hy
  rw [noteOf_some hx, noteOf_some hy] at hab
  exact hab.2 rfl

theorem rises_of {β : Type} {a : Array (ℕ × β)} (q : a.toList.Pairwise fun x y => x.1 < y.1) : Rises a := by
  rw [List.pairwise_iff_getElem] at q
  intro i j x y hij hx hy
  rw [← Array.getElem?_toList] at hx hy
  obtain ⟨i1, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨j1, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  exact q i j i1 j1 hij

end Notes

theorem birth_opens (N : Num) (sd : Seed) (I : Place) (Z : List WaveLIS.Point) : (birthT (T := T) (A := A) (A' := A') N sd I Z).val.opens = #[] := by
  rw [birthT_val]
  obtain ⟨-, -, -, -, h⟩ := Inv.born (T := T) (A := A) (A' := A') I.D₀ (T.log.birth ⟨N, sd, bits sd.n, I⟩ Z).val.2 (inv_blank ⟨N, sd, bits sd.n, I⟩ (T.log.birth ⟨N, sd, bits sd.n, I⟩ Z).val.1)
  exact h.2.2.2

theorem play_opens (hr : r.Right Z W S κ₀) (hG : (meaning₀ W r).G.Good w) (hsh : Shows W r.I (meaning₀ W r).G r.now) (hL : LogFacts K W r) : ∀ k, k ≤ r.cs.length → (r.play W.seed k).opens.toList = (r.cs.take k).filterMap noteOf
  | 0, _ => by
    show (birthT (T := T) (A := A) (A' := A') N W.seed r.I r.Z).val.opens.toList = _
    rw [birth_opens]; rfl
  | k + 1, hk => by
    have ih := play_opens hr hG hsh hL k (by omega)
    obtain ⟨h, hs⟩ := stands hr hG hsh hL (show k ≤ r.cs.length by omega)
    obtain ⟨⟨D, c⟩, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have p1 : r.play W.seed (k + 1) = (actT (r.Q (k + 1)) (r.play W.seed k) D c).val := (play_succ (W := W) hc).1
    refine Eq.trans ?_ ((congrArg (· ++ (noteOf (D, c)).toList) ih).trans (notes_succ hc).symm)
    rw [p1]
    cases c with
    | event v =>
      obtain ⟨⟨l1, l2, -⟩, -⟩ := hL.event k D v hc
      have in1 : ∀ g ∈ (T.log.event (GroupSt.fx (r.play W.seed k)) D v (GroupSt.logs (r.play W.seed k))).val.2.1, g ∈ (meaning₀ W r).G.V (r.I.loc W (r.dateAt k)) := fun g hg => by rw [l1] at hg; exact (List.mem_filter.1 hg).1
      obtain ⟨-, -, e, -⟩ := event_vals (r.Q (k + 1)) D v hs.all (fun g hg => hs.open_ (in1 g hg)) (by rw [l1]; exact (names_nodup hG _).sublist (List.filter_sublist.map _)) l2
      show (eventT _ D v _).val.opens.toList = _
      rw [e]; exact (List.append_nil _).symm
    | expose L =>
      have e : (exposeT (r.Q (k + 1)) D L (r.play W.seed k)).val.opens = GroupSt.opens (r.play W.seed k) := (exposeT_named (r.Q (k + 1)) D L (r.play W.seed k)).2.2.2.2.2.2.2
      show (exposeT _ D L _).val.opens.toList = _
      rw [e]; exact (List.append_nil _).symm
    | open_ C V =>
      show ((GroupSt.opens (r.play W.seed k)).push (D, C, V)).toList = _
      rw [Array.toList_push]; rfl

/-- **The loans**: `opened π` for each period so far. -/
theorem loan_of (hr : r.Right Z W S κ₀) (hG : (meaning₀ W r).G.Good w) (hsh : Shows W r.I (meaning₀ W r).G r.now) (hL : LogFacts K W r) (hk : k ≤ r.cs.length) {π : ℕ} (hπ : π ∈ r.starts k) :
    if r.φ.real then (GroupSt.opened (r.play W.seed k) π).val = none ∧ (GroupSt.opened (r.play W.seed k) π).cost ≤ 1 else
      ∃ m < k, ∃ C V, r.cs[m]? = some (π, .open_ C V) ∧ (GroupSt.opened (r.play W.seed k) π).val = some (C, V) ∧ (GroupSt.opened (r.play W.seed k) π).cost ≤ 2 * Nat.log 2 (k + 1) + 3 := by
  have op := play_opens hr hG hsh hL k hk
  have cmd : ∀ c ∈ r.cs, ∀ x, noteOf c = some x → r.φ.real = false := fun c hc x hx => by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    rw [noteOf_some hx] at hj
    exact (hr.opened j _ _ _ hj).1
  by_cases hφ : r.φ.real = true
  · rw [if_pos hφ]
    have e : (r.cs.take k).filterMap noteOf = [] := List.filterMap_eq_nil_iff.2 fun c hc => by
      rcases hx : noteOf c with _ | x
      · rfl
      · have := cmd c (List.mem_of_mem_take hc) x hx
        rw [hφ] at this; cases this
    rw [e] at op
    have sz : (GroupSt.opens (r.play W.seed k)).size = 0 := by rw [← Array.length_toList, op]; rfl
    obtain ⟨a1, a2⟩ := seek_none sz π
    exact ⟨a1, a2.le⟩
  · rw [if_neg hφ]
    unfold Script.starts at hπ
    obtain ⟨⟨π', c⟩, hc, e⟩ := List.mem_map.1 hπ
    dsimp only at e
    subst e
    obtain ⟨hc, ch⟩ := List.mem_filter.1 hc
    obtain ⟨m, hm⟩ := List.getElem?_of_mem hc
    have mk : m < k := by have := (List.getElem?_eq_some_iff.1 hm).1; rw [List.length_take] at this; omega
    rw [List.getElem?_take_of_lt mk] at hm
    cases c with
    | event v => cases ch
    | expose L => exact absurd (hr.exposed m _ L hm).1 hφ
    | open_ C V =>
      refine ⟨m, mk, C, V, hm, ?_⟩
      have mem : (π', C, V) ∈ (GroupSt.opens (r.play W.seed k)).toList := by
        rw [op]; exact List.mem_filterMap (f := noteOf).2 ⟨_, hc, rfl⟩
      obtain ⟨p, hp⟩ := List.getElem?_of_mem mem
      have hp := (Array.getElem?_toList (xs := GroupSt.opens (r.play W.seed k))).symm.trans hp
      have rise : Rises (GroupSt.opens (r.play W.seed k)) := rises_of (by rw [op]; exact notes_rise (hr.order.sublist (List.take_sublist _ _)))
      obtain ⟨a1, a2⟩ := seek_spec rise hp (GroupSt.opens (r.play W.seed k)).size 0 (GroupSt.opens (r.play W.seed k)).size (Nat.zero_le _) (Array.getElem?_eq_some_iff.1 hp).1 le_rfl (by omega)
      have sz : (GroupSt.opens (r.play W.seed k)).size ≤ k := by
        rw [← Array.length_toList, op]
        exact (List.length_filterMap_le _ _).trans (List.length_take_le _ _)
      refine ⟨a1, a2.trans ?_⟩
      have := Nat.log_mono_right (b := 2) (show (GroupSt.opens (r.play W.seed k)).size - 0 ≤ k + 1 by omega)
      omega

end RangeLIS.Curve.Ind.Comp.Honest
