import RangeLIS.PaperText.LSmallClose
import RangeLIS.PaperText.LSmallEpoch
import RangeLIS.PaperText.FSmallEvents

/-!
# The numbers that the whole program stores are small

**`text_stored_small_all`**, **`text_stored_small_events_all`**: `text_stored_small` and `text_stored_small_events` for `textT`, the program with all components of the text; same hypotheses, same bounds.  No hypothesis about a component is left.

In the two proofs the index is written out, `index (epochOps (joinT …))` and not `indexT`, as in `frame_allE`.  With the short name the statement is the same for Lean, but to compare two runs of differently named programs
under a projection cost the kernels con-leche and con-ron up to 31 GB.  Written out it takes less than 1 GB.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.All
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.BelowHalf.Scale (side)
open RangeLIS.BelowHalf.Words (Room getD_of term_of part_of)

/-- **An outer rectangle of the whole program** after at most `k` events. -/
def TermN (env : Env) (k : ℕ) : (joinT (leafT smallT) (lowA smallT) (highA smallT)).State → Prop
  | .leaf x => ∃ j ≤ k, LeafSizeT (LeafW env) env j x
  | .low x => ∃ j ≤ k, LowN smallT env env.E (NameST env.n env.E) (VerQ env env.E) (TktQ env env.E) j x
  | .high x => ∃ j ≤ k, HighN smallT env (NameST env.n env.E) (VerQ env env.E) j x

theorem termN_ok {env : Env} (hW : env.Large) : TermsE (joinT (leafT smallT) (lowA smallT) (highA smallT)) env (TermN env) where
  more {k k' s} h := match s with
    | .leaf _ => fun ⟨j, a, b⟩ => ⟨j, a.trans h, b⟩
    | .low _ => fun ⟨j, a, b⟩ => ⟨j, a.trans h, b⟩
    | .high _ => fun ⟨j, a, b⟩ => ⟨j, a.trans h, b⟩
  new {e} he even := by
    have g := grid_leaf env.n
    have x := hW.wide.X
    obtain ⟨s1, s2, s3⟩ := he.within.span
    cases k : e.term.kind with
    | leaf =>
      rw [show ((joinT (leafT smallT) (lowA smallT) (highA smallT)).build env e).val = .leaf ((leafT smallT).build env e).val by simp only [joinT, k]; rfl]
      refine ⟨0, le_rfl, leaf_newT (sizedLeaves env (by omega)) (by rw [abs_le]; omega) (by rw [abs_le]; omega) (fun z hz => ?_) (he.few.trans (by omega))⟩
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.within.cols z hz
      rw [abs_le, abs_le]; omega
    | low =>
      rw [show ((joinT (leafT smallT) (lowA smallT) (highA smallT)).build env e).val = .low ((lowA smallT).build env e).val by simp only [joinT, k]; rfl]
      exact ⟨0, le_rfl, low_newN (countsT env env.E) hW.wide he.within even he.mid.2⟩
    | high =>
      rw [show ((joinT (leafT smallT) (lowA smallT) (highA smallT)).build env e).val = .high ((highA smallT).build env e).val by simp only [joinT, k]; rfl]
      exact ⟨0, le_rfl, high_newN (countsT env env.E) hW.wide he.within even⟩
  push {k s z} up hk hz := by
    have g := grid_leaf env.n
    have x := hW.wide.X
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
    match s with
    | .leaf y => exact fun ⟨j, a, b⟩ => ⟨j + 1, by omega, leaf_pushT (sizedLeaves env (by omega)) (by omega) b ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩ up⟩
    | .low y => exact fun ⟨j, a, b⟩ => ⟨j + 1, by omega, low_pushN (countsT env env.E) b (by omega) (by rw [abs_le]; omega) ⟨a3, a4⟩ up⟩
    | .high y => exact fun ⟨j, a, b⟩ => ⟨j + 1, by omega, high_pushN (countsT env env.E) b (by omega) ⟨a3, a4⟩ up⟩

/-- A leaf. -/
theorem leaf_ofN {env : Env} {m k : ℕ} {B : ℤ} (r : Enough env m B) (hX : env.X ≤ leafH env.n) (hk : k ≤ env.E) {x : (leafT smallT).State} (h : LeafSizeT (LeafW env) env k x) : Num.leaf B x :=
  leaf_ofT r.room hX h fun _ => inner_of r.room hk h

/-- The tree of the file. -/
theorem cnt_ofN {B : ℤ} : ∀ {t : Gap.Lay}, Words.lay B t → Num.cnt B (TextFile.thinL t)
  | .leaf _ _, h => h.1
  | .node _ _ _, h => ⟨h.1, cnt_ofN h.2.1, cnt_ofN h.2.2⟩

section Epoch
variable {env : Env} {k : ℕ} {B : ℤ} (r : Enough env env.E B)
include r

variable (hX : env.X ≤ leafH env.n)
include hX

theorem tri_ofN (hk : k ≤ env.E) : ∀ s : (joinT (leafT smallT) (lowA smallT) (highA smallT)).State, TermN env k s → Num.tri B s
  | .leaf _, ⟨_, a, h⟩ => leaf_ofN r hX (a.trans hk) h
  | .low _, ⟨_, a, h⟩ => low_ofN r (a.trans hk) h
  | .high _, ⟨_, a, h⟩ => high_ofN r (a.trans hk) h

theorem epoch_ofN (hk : k ≤ env.E) {G : (epochA (leafT smallT) smallT).State} (h : EpochK (O := joinT (leafT smallT) (lowA smallT) (highA smallT)) env (TermN env) k G) : Num.epoch B G := by
  have g := r.big.grid; have x := r.room.X; have t := grid_two env.n; have p := h.part; have c := r.room.part
  refine ⟨part_of _ (fun e he => ?_) fun d hd => by have := p.divs d hd; rw [abs_le]; omega, fun s hs => by obtain ⟨i, e⟩ := getD_of hs; exact tri_ofN r hX hk s (h.terms i s e)⟩
  have s := p.entries e he
  have id : e.id < G.part.entries.length := by
    have m : e.id ∈ List.range' 0 G.part.entries.length := p.nums ▸ List.mem_map_of_mem he
    simpa using m
  have cnt : ((G.part.entries.length : ℕ) : ℤ) ≤ 1 + 6 * (2 * env.n + 1) * env.n ^ 2 := by exact_mod_cast p.count
  obtain ⟨s1, s2, s3⟩ := s.within.span
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := s.mid
  refine ⟨by omega, term_of (Y := 2 * env.n) ⟨by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega⟩ (by omega), fun z hz => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := s.within.cols z hz
  exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩

end Epoch

/-- **From the sizes of a file and a frame to the list `Small`.**  `f` are the slots that the frame knows; between two events of an assignment they are not those of the file. -/
theorem state_ofN (K e a c : ℕ) {A : List ℤ} (hA : 0 < A.length) (bits : List Bool) {A' : List ℤ} {D : File} {f : Slots} {fr : Frame (epochA (leafT smallT) smallT).State} (F : FileSize A.length A' D) (hf : ∀ p, some p ∈ f → p < A.length)
    (G : let env := Env.std A.length (side A.length) (2 * (buildS A).val.own.size) (Odds.drawS a c A.length bits).val
      FrameK (O := joinT (leafT smallT) (lowA smallT) (highA smallT)) env (TermN env) (cap K e A.length) f fr) :
    Num.state (2 ^ 64 * ((A.length : ℤ) + 2) ^ 5) (2 ^ 9 * (K * lg A.length ^ e * A.length)) (TextFile.thin D, fr) := by
  set n := A.length with hn
  have Y24 : 2 * (buildS A).val.own.size ≤ 24 * n := slots_le hA
  dsimp only at G
  have R := room (ws := (Odds.drawS a c n bits).val) hA Y24 (words_size a c n bits)
  have R' : Enough (Env.std n (side n) (2 * (buildS A).val.own.size) (Odds.drawS a c n bits).val) (Env.std n (side n) (2 * (buildS A).val.own.size) (Odds.drawS a c n bits).val).E (2 ^ 64 * ((n : ℤ) + 2) ^ 5) :=
    ⟨big_text hA Y24 _, R, le_rfl⟩
  have hX : (Env.std n (side n) (2 * (buildS A).val.own.size) (Odds.drawS a c n bits).val).X ≤ leafH n := by change 2 * (buildS A).val.own.size ≤ _; unfold leafH; omega
  obtain ⟨p1, p2, -⟩ := limits_size K e (n := n) hA
  have E1 : 1 ≤ side n ^ 5 := Nat.one_le_pow _ _ (by have := Scale.two_le_side n; omega)
  generalize (2 : ℤ) ^ 64 * ((n : ℤ) + 2) ^ 5 = B at R R' ⊢
  generalize 2 ^ 9 * (K * lg n ^ e * n) = C at p2 ⊢
  have hU : cap K e n ≤ C := (Nat.le_mul_of_pos_left _ E1).trans p2
  have X12 : (12 * n : ℤ) ≤ B := by
    have := R.leaf.1; change 2 * (leafH n : ℤ) + 4 ≤ B at this; unfold leafH at this; push_cast at this; omega
  have side' : ∀ j ≤ 9, ((side n ^ j : ℕ) : ℤ) ≤ B := fun j hj => by
    have h : ((side n ^ j : ℕ) : ℤ) ≤ 2 ^ 9 * n := by exact_mod_cast p1 j hj
    have := R.leaf.1; change 2 * (leafH n : ℤ) + 4 ≤ B at this; unfold leafH at this; push_cast at this; exact h.trans (by omega)
  obtain ⟨T, M, L⟩ := G
  obtain ⟨t1, t2, t3, t4⟩ := F.params
  have g2 : (D.gap.s : ℤ) ≤ B := by omega
  have g3 : (D.gap.H : ℤ) ≤ B := by omega
  have g4 : (D.gap.w : ℤ) ≤ B := by omega
  refine ⟨⟨g2, g3, g4, cnt_ofN (lay_of (by omega) _ F.tree), fun p hp => ?_⟩, ?_⟩
  · obtain ⟨i, h⟩ := getD_of hp
    have := F.own i p h; omega
  · have cr := T.credit_le
    have ag := T.age
    refine ⟨?_, T.U_eq.trans_le hU, T.Q_eq.trans_le hU, fun p hp => ?_, ?_, cr.trans p2, fun x hx => epoch_ofN R' hX ag.le (L x hx)⟩
    · refine T.env_eq.symm ▸ ?_
      exact ⟨by change (n : ℤ) ≤ B; omega, by simpa using side' 1 (by norm_num), R.X, R.ws, R.bins, side' 6 (by norm_num), by have := side' 8 (by norm_num); rw [show side n ^ 8 = (side n ^ 4) ^ 2 by ring] at this; exact this,
        side' 5 (by norm_num)⟩
    · have := hf p (by rw [← M]; simpa using hp); omega
    · have := side' 5 (by norm_num); change fr.age < side n ^ 5 at ag
      exact (show (fr.age : ℤ) ≤ B by omega)

/-- Both programs: that of the text, and the same with the file of the library. -/
abbrev indexT (K e a c : ℕ) : Index (List Bool) := index (epochA (leafT smallT) smallT) K e a c

/-- **All numbers that `textT` stores are small** ("Space" of a section of an earlier version of the text: every number has `O(1)` words), on every tape, against every policy, after any number `s` of operations, for an array of `n ≥ 1` values.  The statement is that of `text_stored_small` (`FSmall.lean`), with the same hypotheses and the
same two bounds, and what is said there about it holds here; `Num.state` (`LSmallWords.lean`) is the list for the new state.  Also `small_exponent` can be used: both bounds are at most `(n+2)^c'`. -/
theorem text_stored_small_all (K e a c : ℕ) (A : List ℤ) (hA : 0 < A.length) (bits : List Bool) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) :
    let n := A.length
    let S := textT K e a c
    let r := S.reach π s (S.start bits A).val []
    Num.state (2 ^ 64 * ((n : ℤ) + 2) ^ 5) (2 ^ 9 * (K * lg n ^ e * n)) r.1 ∧ r.1.1.keys = (arrayRun A r.2).toArray := by
  intro n S r
  obtain ⟨F, G⟩ := frame_allE K e a c A hA bits hπ s (termN_ok (std_large hA (slots_le hA) (Odds.drawS a c A.length bits).val))
  have q : r = _ := (TextFile.reach_slower (index (epochOps (joinT (leafT smallT) (lowA smallT) (highA smallT))) K e a c) bits A hπ s).1
  rw [q]
  refine ⟨state_ofN K e a c hA bits F (fun p hp => ?_) G, F.keys⟩
  obtain ⟨i, h⟩ := getD_of (a := File.own _) (by simpa [File.slots] using hp)
  exact F.own i p h

/-- **The same after every single event** of the next assignment `A[p] := v`: `R` is the file after the assignment with the list of its events, and for each prefix `zs` of this list the state is that when the grid has got the events `zs`.  As `text_stored_small_events` (`FSmallEvents.lean`). -/
theorem text_stored_small_events_all (K e a c : ℕ) (A : List ℤ) (hA : 0 < A.length) (bits : List Bool) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) {p : ℕ} (hp : p < A.length) (v : ℤ) :
    let n := A.length
    let S := textT K e a c
    let r := S.reach π s (S.start bits A).val []
    let R := (TextFile.assignT r.1.1 p v).val
    let B := 2 ^ 64 * ((n : ℤ) + 2) ^ 5
    (S.assign r.1 p v).val = (R.1, ((indexT K e a c).pushS r.1.2 R.2).val) ∧ (∀ z ∈ R.2, Small.event B z) ∧ R.1.keys = (arrayRun A (r.2 ++ [(p, v)])).toArray ∧
      ∀ zs, zs <+: R.2 → Num.state B (2 ^ 9 * (K * lg n ^ e * n)) (R.1, ((indexT K e a c).pushS r.1.2 zs).val) := by
  intro n S r R B
  obtain ⟨F, Q, G⟩ := frame_eventsE K e a c A hA bits hπ s hp v (termN_ok (std_large hA (slots_le hA) (Odds.drawS a c A.length bits).val))
  let r₀ := (service (index (epochOps (joinT (leafT smallT) (lowA smallT) (highA smallT))) K e a c)).reach π s ((service (index (epochOps (joinT (leafT smallT) (lowA smallT) (highA smallT))) K e a c)).start bits A).val []
  obtain ⟨q, inv⟩ : r = ((TextFile.thin r₀.1.1, r₀.1.2), r₀.2) ∧ FileInv (arrayRun A r₀.2) r₀.1.1 := TextFile.reach_slower (index (epochOps (joinT (leafT smallT) (lowA smallT) (highA smallT))) K e a c) bits A hπ s
  have eR : R = (TextFile.thin (assignS r₀.1.1 p v).val.1, (assignS r₀.1.1 p v).val.2) := by
    change (TextFile.assignT r.1.1 p v).val = _
    rw [q]; exact (TextFile.assignT_eq inv (by rw [length_arrayRun]; exact hp) v).1
  have e1 : S.assign r.1 p v = (do let R ← TextFile.assignT r.1.1 p v; let s ← (indexT K e a c).pushS r.1.2 R.2; return (R.1, s)) := rfl
  have e2 : ∀ x zs, (indexT K e a c).pushS x zs = (index (epochOps (joinT (leafT smallT) (lowA smallT) (highA smallT))) K e a c).pushS x zs := fun _ _ => rfl
  refine ⟨by rw [e1]; simp only [val_bind, val_pure]; rfl, ?_⟩
  rw [eR, q]
  refine ⟨fun z hz => ?_, F.keys, fun zs hz => ?_⟩
  · obtain ⟨z1, z2⟩ := Q z hz
    have big : (12 * A.length : ℤ) ≤ 2 ^ 64 * ((A.length : ℤ) + 2) ^ 5 := by
      have h : (1 : ℤ) ≤ ((A.length : ℤ) + 2) ^ 4 := one_le_pow₀ (by omega)
      calc (12 * A.length : ℤ) ≤ 2 ^ 64 * (((A.length : ℤ) + 2) * 1) := by omega
        _ ≤ 2 ^ 64 * (((A.length : ℤ) + 2) * ((A.length : ℤ) + 2) ^ 4) := by gcongr
        _ = _ := by ring
    exact ⟨by change (z.slot : ℤ) ≤ 2 ^ 64 * ((A.length : ℤ) + 2) ^ 5; omega, by change (z.idx : ℤ) ≤ 2 ^ 64 * ((A.length : ℤ) + 2) ^ 5; omega⟩
  · obtain ⟨f, hf, g⟩ := G zs hz
    rw [e2]
    exact state_ofN K e a c hA bits F (fun p hp => by obtain ⟨i, h⟩ := List.getElem?_of_mem hp; exact hf.2 p (mem_owners.2 ⟨i, h⟩)) g

end RangeLIS.PaperText.Below.All
