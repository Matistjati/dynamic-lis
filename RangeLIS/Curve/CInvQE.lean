import RangeLIS.Curve.CInvQD
import RangeLIS.Curve.USLab
import RangeLIS.Curve.HonestPart

/-!
# The calls of the searches: `Quest.Calls`

**Paper:** `thm:levels`.

`calls_of`: in every right life of the composition the searches of the generations change exactly as `Calls` says, from the facts of the logs alone (`LogFacts`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {S κ₀ K w m D : ℕ} {Z : Spec (composeMake T B N A A')}

/-- **An event.** -/
theorem calls_event (hr : r.Right Z W S κ₀) (hG : (meaning₀ W r).G.Good w) (hsh : Shows W r.I (meaning₀ W r).G r.now) (hL : LogFacts K W r) {v : Ev} (hm : r.cs[m]? = some (D, .event v)) :
    (∀ π, (r.starts m).getLast? = some π → ∀ g ∈ (meaning₀ W r).G.V (r.I.loc W D), r.I.date W g.birth = D →
      (r.play W.seed (m + 1)).searches g.name = some (T.name.start (deskAt W r m) r.φ.real π g D).val) ∧
    ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning₀ W r).G.V s, r.I.date W g.birth < D →
      (g.dom.Sees v.c.2 → g ∈ (meaning₀ W r).G.V (r.I.loc W D) → (r.play W.seed (m + 1)).searches g.name = ((r.play W.seed m).searches g.name).map fun n => (T.name.move (deskAt W r m) g D v n).val) ∧
      (¬ (g.dom.Sees v.c.2 ∧ g ∈ (meaning₀ W r).G.V (r.I.loc W D)) → (r.play W.seed (m + 1)).searches g.name = (r.play W.seed m).searches g.name) := by
  have hl : m ≤ r.cs.length := (List.getElem?_eq_some_iff.1 hm).1.le
  obtain ⟨h, hs⟩ := stands hr hG hsh hL hl
  obtain ⟨d1, -, d3, -, d5⟩ := event_clock hr hsh hm
  obtain ⟨⟨l1, l2, l3⟩, l4, -⟩ := hL.event m D v hm
  have ge := (Script.dateAt_ge hr hl).1
  have p1 : r.play W.seed (m + 1) = (eventT (r.Q (m + 1)) D v (r.play W.seed m)).val := (play_succ (W := W) hm).1
  set o := (T.log.event (GroupSt.fx (r.play W.seed m)) D v (GroupSt.logs (r.play W.seed m))).val.2 with eo
  set c := r.I.loc W (r.dateAt m) with ec
  have in1 : ∀ g, g ∈ o.1 ↔ g ∈ (meaning₀ W r).G.V c ∧ g.dom.Sees v.c.2 := fun g => by rw [l1, List.mem_filter, decide_eq_true_eq]
  obtain ⟨N', e1, -, e3, e4, e5⟩ := event_vals (r.Q (m + 1)) D v hs.all (fun g hg => hs.open_ ((in1 g).1 hg).1) (by rw [← eo, l1]; exact (names_nodup hG c).sublist (List.filter_sublist.map _)) l2
  rw [← p1] at e1 e3 e4 e5
  rw [← eo] at e3 e4
  -- who is moved
  have stay : ∀ g, g ∈ (o.1.filter fun g => decide (g.name ∉ o.2.map fun x => x.1.name)) ↔ (g ∈ (meaning₀ W r).G.V c ∧ g.dom.Sees v.c.2) ∧ g ∈ (meaning₀ W r).G.V (r.I.loc W D) := fun g => by
    rw [List.mem_filter, decide_eq_true_eq, in1 g]
    refine and_congr_right fun hg => ?_
    have hc : g.name ∈ (o.2.map fun x => x.1.name) ↔ g ∈ o.2.map Prod.fst := by
      constructor
      · intro hn
        obtain ⟨x, hx, e⟩ := List.mem_map.1 hn
        have hx' : x.1 ∈ o.2.map Prod.fst := List.mem_map_of_mem hx
        obtain rfl := hG.names c c _ ((in1 _).1 (l2.subset hx')).1 _ hg.1 e
        exact hx'
      · intro hn
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
        exact List.mem_map.2 ⟨x, hx, rfl⟩
    rw [hc, l3 g ((in1 g).2 hg), not_not]
  refine ⟨fun π hπ g hg hb => ?_, fun s hs' g hg hb => ?_⟩
  · have bc : ¬ g.birth ≤ c := fun h => by
      have := Place.date_le (W := W) (I := r.I) ge h
      omega
    have new : g ∈ N'.map Base.g := by
      have e : (bases (r.play W.seed (m + 1))).drop (GroupSt.gens (r.play W.seed m)).size = N' := by
        rw [e1]; exact List.drop_left' (bases_len _)
      rw [← e]
      exact (l4 g).1 ⟨hg, fun h => bc (hG.birth_le h)⟩
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 new
    exact e5 (r.φ.real, π) (by rw [fam_right hr m, hπ]; rfl) b hb'
  · have bc : g.birth ≤ c := by
      have h1 := hG.birth_le hg
      by_contra h2
      have : g.birth = r.I.loc W D := by omega
      rw [this, d5] at hb
      exact lt_irrefl _ hb
    obtain ⟨sz, b, b1, b2⟩ := old_gen hG hs hg bc
    refine ⟨fun h1 h2 => e3 g ((stay g).2 ⟨⟨hG.since h2 bc (by omega), h1⟩, h2⟩), fun h1 => e4 _ sz fun hn => ?_⟩
    obtain ⟨g', hg', e⟩ := List.mem_map.1 hn
    obtain ⟨⟨a1, a2⟩, a3⟩ := (stay g').1 hg'
    obtain ⟨-, b', b1', b2'⟩ := old_gen hG hs a1 (hG.birth_le a1)
    rw [e, b1] at b1'
    obtain rfl : g' = g := by rw [← b2, ← b2', Option.some.inj b1']
    exact h1 ⟨a2, a3⟩

/-- **A new family of real names.** -/
theorem calls_expose (hr : r.Right Z W S κ₀) (hG : (meaning₀ W r).G.Good w) (hsh : Shows W r.I (meaning₀ W r).G r.now) (hL : LogFacts K W r)
    (hall : ∀ k D, r.Upto k D → ((T.log.kit (GroupSt.logs (r.play W.seed k))).all D).val = (meaning₀ W r).G.V (r.I.loc W D)) {L : List Shift} (hm : r.cs[m]? = some (D, .expose L)) :
    (r.starts m = [] → ∀ g ∈ (meaning₀ W r).G.V (r.I.loc W D), (r.play W.seed (m + 1)).searches g.name = some (T.name.start (deskAt W r m) true D g D).val) ∧
    (r.starts m ≠ [] → ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning₀ W r).G.V s,
      (g ∈ (meaning₀ W r).G.V (r.I.loc W D) → cutting L g ≠ [] → (r.play W.seed (m + 1)).searches g.name = ((r.play W.seed m).searches g.name).map fun n => (T.name.set (deskAt W r m) g D (cutting L g) n).val) ∧
      (¬ (g ∈ (meaning₀ W r).G.V (r.I.loc W D) ∧ cutting L g ≠ []) → (r.play W.seed (m + 1)).searches g.name = (r.play W.seed m).searches g.name)) := by
  have hl : m ≤ r.cs.length := (List.getElem?_eq_some_iff.1 hm).1.le
  obtain ⟨h, hs⟩ := stands hr hG hsh hL hl
  obtain ⟨d1, d2⟩ := r.change_step hr hm rfl
  have ge := (Script.dateAt_ge hr hl).1
  have lc : r.I.loc W D = r.I.loc W (r.dateAt m) := by rw [Script.loc_step ge d1, d2]; rfl
  have p1 : r.play W.seed (m + 1) = (exposeT (r.Q (m + 1)) D L (r.play W.seed m)).val := (play_succ (W := W) hm).1
  have old : ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning₀ W r).G.V s, _ := fun s hs' g hg => old_gen hG hs hg (lc ▸ (hG.birth_le hg).trans hs')
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨-, a⟩ := first_vals (r.Q (m + 1)) D L (hs.fam.2 h0) (hall m D (upto_cmd hr hm rfl)) (names_nodup hG _) fun g hg => (old _ le_rfl g hg).1
    rw [← p1] at a
    exact a
  · obtain ⟨P, hP⟩ := RangeLIS.BelowHalf.Store.tableGood
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 fun e => h0 (hs.fam.1 e)
    have seer : Seer (r.play W.seed m) ((meaning₀ W r).G.V (r.I.loc W D)) ((meaning₀ W r).G.V (r.I.loc W D)).length K :=
      ⟨fun y => hL.sees m D L hm y, fun y => List.length_filter_le _ _, ⟨names_nodup hG _, fun g hg => (old _ le_rfl g hg).1.le⟩, fun g hg => (hG.proper hg).1.2.2⟩
    obtain ⟨-, a1, a2⟩ := next_vals hP seer (r.Q (m + 1)) D L hf
    rw [← p1] at a1 a2
    refine fun s hs' g hg => ⟨a1 g, fun h1 => a2 _ fun g' hg' hc e => h1 ?_⟩
    obtain rfl := hG.names _ _ _ hg' _ hg e
    exact ⟨hg', hc⟩

/-- The numbers never change. -/
theorem play_fx (hr : r.Right Z W S κ₀) (hG : (meaning₀ W r).G.Good w) (hsh : Shows W r.I (meaning₀ W r).G r.now) (hL : LogFacts K W r) (k : ℕ) : (r.play W.seed k).fx = ⟨N, W.seed, bits W.n, r.I⟩ := by
  have z : (r.play W.seed 0).fx = ⟨N, W.seed, bits W.n, r.I⟩ := by
    show (birthT (T := T) (A := A) (A' := A') N W.seed r.I r.Z).val.fx = _
    rw [birthT_val]
    exact (Inv.born (T := T) (A := A) (A' := A') r.I.D₀ (T.log.birth ⟨N, W.seed, bits W.seed.n, r.I⟩ r.Z).val.2 (inv_blank ⟨N, W.seed, bits W.seed.n, r.I⟩ (T.log.birth ⟨N, W.seed, bits W.seed.n, r.I⟩ r.Z).val.1)).choose_spec.2.1.nums
  have small : ∀ k ≤ r.cs.length, (r.play W.seed k).fx = ⟨N, W.seed, bits W.n, r.I⟩ := fun k hk => by
    obtain ⟨h, hs⟩ := stands hr hG hsh hL hk
    exact hs.fx.trans z
  rcases Nat.le_total k r.cs.length with hk | hk
  · exact small k hk
  · rw [← small _ le_rfl]
    congr 1
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [play_none (List.getElem?_eq_none hk)]; exact ih

/-- **`Calls`**: which calls the group makes, on what, and what comes out. -/
theorem calls_of (hr : r.Right Z W S κ₀) (hG : (meaning₀ W r).G.Good w) (hsh : Shows W r.I (meaning₀ W r).G r.now) (hL : LogFacts K W r)
    (hall : ∀ k D, r.Upto k D → ((T.log.kit (GroupSt.logs (r.play W.seed k))).all D).val = (meaning₀ W r).G.V (r.I.loc W D)) : Quest.Calls W r where
  fx := play_fx hr hG hsh hL
  born _ _ _ hm := (calls_event hr hG hsh hL hm).1
  moved _ _ _ hm := (calls_event hr hG hsh hL hm).2
  first _ _ _ hm := (calls_expose hr hG hsh hL hall hm).1
  next _ _ _ hm := (calls_expose hr hG hsh hL hall hm).2
  opened m D C V hm i := by
    have p1 : r.play W.seed (m + 1) = (openT D C V (r.play W.seed m)).val := (play_succ (W := W) hm).1
    rw [p1]; exact searches_same rfl i
  loan _ _ hk _ hπ := loan_of hr hG hsh hL hk.le.1 hπ

end RangeLIS.Curve.Ind.Comp.Honest

namespace RangeLIS.Curve.Ind.Comp

/-- **`Calls` in every life of the composition**, from the contracts of the logs, the cut and the small triangles. -/
theorem calls_from {T : Tools} {B : ℕ} (hl : LogPart B T) : FromFacts B (compose T B) (sense T B) (fun N K _ _ Z Z' W r => Frame (sense T B) N K Z Z' W r) fun _ _ _ _ _ _ W r => Quest.Calls W r := by
  obtain ⟨b, hb⟩ := hl
  refine ⟨b, fun p st κ₀ K K' A A' Z Z' W r hB hS F => ?_⟩
  exact Honest.calls_of hS.right F.good F.shows (hb p st κ₀ K K' A A' Z Z' W r hB hS F) fun k D hk => by
    have := ((F.log k D hk).all D hk.le.2.1 le_rfl).1
    exact this

end RangeLIS.Curve.Ind.Comp
