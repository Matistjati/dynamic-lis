import RangeLIS.Curve.SRawList

/-!
# S4, one raw factor: the four lines (7) and the listed ordinary terms

**Paper:** `lem:flags`, `lem:term-tests`.

"An interval needs just a search for a nonzero jump inside it.  Obtain these four lists of signed jumps by T2 and coalesce before testing."  `sweepT_spec`: one pass over the runs of a line and an ordered list of intervals; an interval is returned exactly if the line is not constant on it.  `lineT_spec`: at most `2 e` intervals per line and date.
`usualT_spec`: "Inside a listed ordinary term use its own screen."
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Store (Splits)
open Steps

variable {ι : Type}

/-! ### One pass -/

/-- `g` is constant on `[v.1, v.2]`. -/
def Still (g : ℤ → ℤ) (v : ℤ × ℤ) : Prop := ∃ c, ∀ x, v.1 ≤ x → x ≤ v.2 → g x = c

open Classical in
theorem sweepT_spec {g : ℤ → ℤ} {hi : ℤ} : ∀ (V : List (ℕ × ℤ × ℤ)) (P : List Piece) (lo : ℤ), Splits g hi lo P → P.IsChain (fun a b => a.2.2 ≠ b.2.2) → (∀ v ∈ V, lo ≤ v.2.1 ∧ v.2.1 ≤ v.2.2 ∧ v.2.2 ≤ hi) → V.Pairwise (fun v w => v.2.2 ≤ w.2.1) →
    (sweepT V P).cost ≤ V.length + P.length + 1 ∧ (sweepT V P).val.length ≤ V.countP (fun v => decide (¬ Still g v.2)) ∧ ∀ v ∈ V, v.1 ∉ (sweepT V P).val → Still g v.2
  | [], P, lo, _, _, _, _ => by rw [sweepT]; simp
  | v :: V, [], lo, h, _, hV, _ => by
    have := hV v List.mem_cons_self
    simp only [Splits] at h
    omega
  | v :: V, p :: P, lo, h, ch, hV, o => by
    have hv := hV v List.mem_cons_self
    have o' := List.pairwise_cons.1 o
    have h' := h
    simp only [Splits] at h
    obtain ⟨⟨p1, p2, p3⟩, p4, p5⟩ := h
    by_cases h1 : p.2.1 < v.2.1
    · have e : sweepT (v :: V) (p :: P) = (do tick; sweepT (v :: V) P) := by rw [sweepT]; simp only [if_pos h1]
      obtain ⟨a, b, c⟩ := sweepT_spec (v :: V) P (p.2.1 + 1) p5 ch.of_cons (fun w hw => by
        have := hV w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · omega
        · have := o'.1 w hw; omega) o
      rw [e]
      simp only [val_bind, cost_bind, cost_tick]
      rw [List.length_cons (as := P)]
      exact ⟨by omega, b, c⟩
    · obtain ⟨a, b, c⟩ := sweepT_spec V (p :: P) lo h' ch (fun w hw => hV w (List.mem_cons_of_mem _ hw)) o'.2
      have e : sweepT (v :: V) (p :: P) = (do tick; let R ← sweepT V (p :: P); if v.2.2 ≤ p.2.1 then return R else return v.1 :: R) := by
        conv_lhs => rw [sweepT]
        simp only [if_neg h1]
      rw [e]
      simp only [val_bind, cost_bind, cost_tick, val_ite, val_pure, cost_ite, cost_pure, ite_self, Nat.add_zero, List.length_cons (as := V)]
      by_cases h2 : v.2.2 ≤ p.2.1
      · have st : Still g v.2 := ⟨p.2.2, fun x h3 h4 => p4 x (by omega) (by omega)⟩
        simp only [if_pos h2]
        refine ⟨by omega, by rw [List.countP_cons]; omega, fun w hw hn => ?_⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact st
        · exact c w hw hn
      · have st : ¬ Still g v.2 := fun ⟨k, hk⟩ => by
          cases P with
          | nil => simp only [Splits] at p5; omega
          | cons p' P =>
            simp only [Splits] at p5
            obtain ⟨⟨q1, q2, q3⟩, q4, -⟩ := p5
            have e1 := p4 p.2.1 (by omega) le_rfl
            have e2 := q4 (p.2.1 + 1) le_rfl (by omega)
            have e3 := hk p.2.1 (by omega) (by omega)
            have e4 := hk (p.2.1 + 1) (by omega) (by omega)
            have ne := (List.isChain_cons_cons.1 ch).1
            omega
        simp only [if_neg h2]
        refine ⟨by omega, by rw [List.countP_cons, if_pos (decide_eq_true st), List.length_cons]; omega, fun w hw hn => ?_⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact absurd List.mem_cons_self hn
        · exact c w hw fun g' => hn (List.mem_cons_of_mem _ g')
termination_by V P => V.length + P.length

/-! ### One of the four lines -/

/-- The raw difference on a line: along `X` at an end of `Z` (`a = false`), or along `Z` at an end of `X`. -/
def lineAt (D : Mat) (z : Box) (a s : Bool) : ℤ → ℤ := if a then fun j => D (if s then z.r₂ else z.r₁) j else fun x => D x (if s then z.c₂ else z.c₁)

theorem lines_of {D : Mat} {b z : Box} (h : ∀ a s, Still (lineAt D z a s) (sideOf a b)) : Lines D b z := by
  refine ⟨fun j hj => ?_, fun x hx => ?_⟩
  · rcases hj with rfl | rfl
    · exact h false false
    · exact h false true
  · rcases hx with rfl | rfl
    · exact h true false
    · exact h true true

variable {R : RawS ι} {f : Factor} {lay : ι → Layer} {κ q : ℕ} {φ P : UsualS → ℕ} {ψ e P' : HighS ι → ℕ}

/-- The boxes of a list lie inside `z` and are ordered, at the date `d`. -/
structure InBox (d : Bool) (z : Box) (U : List (ℕ × Case (Notes ι))) : Prop where
  whole : ∀ x ∈ U, (x.2.box d).r₁ ≤ (x.2.box d).r₂ ∧ (x.2.box d).c₁ ≤ (x.2.box d).c₂
  inn : ∀ x ∈ U, within (x.2.box d) z = true
  ord : U.Pairwise fun x y => (x.2.box d).r₂ ≤ (y.2.box d).r₁ ∧ (x.2.box d).c₂ ≤ (y.2.box d).c₁

open Classical in
/-- "At most `2 k_C` internal jumps on each endpoint line": at most `2 e` intervals of an ordered list are not constant. -/
theorem line_count {D : Mat} {z : Box} {k : ℕ} (hk : Masks (boxS z) k D) {d : Bool} {U : List (ℕ × Case (Notes ι))} (hU : InBox d z U) (a s : Bool) : U.countP (fun x => decide (¬ Still (lineAt D z a s) (sideOf a (x.2.box d)))) ≤ 2 * k := by
  let g : Box → Box := fun b => if a then ⟨if s then z.r₂ else z.r₁, if s then z.r₂ else z.r₁, b.c₁, b.c₂⟩ else ⟨b.r₁, b.r₂, if s then z.c₂ else z.c₁, if s then z.c₂ else z.c₁⟩
  have hg : Strung fun i : Fin U.length => g ((U.get i).2.box d) := fun i i' h => by
    have := List.pairwise_iff_getElem.1 hU.ord i i' i.2 i'.2 h
    cases a
    · exact ⟨this.1, le_rfl⟩
    · exact ⟨le_rfl, this.2⟩
  rw [← places_get U fun x => ¬ Still (lineAt D z a s) (sideOf a (x.2.box d))]
  refine (places_mono fun i hi => fun ⟨c, hc⟩ => hi ⟨c, ?_⟩).trans (nonflat_two hk hg)
  have hm := List.get_mem U i
  have h1 := hU.whole _ hm; have h2 := hU.inn _ hm
  simp only [within, decide_eq_true_eq] at h2
  cases a
  · intro x hx hx'
    simp only [sideOf, Bool.false_eq_true, if_false] at hx hx'
    refine hc x _ ⟨⟨hx, hx'⟩, le_rfl, le_rfl⟩ ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> (try simp only [boxS, full]) <;> cases s <;> (try simp) <;> omega
  · intro x hx hx'
    simp only [sideOf, if_true] at hx hx'
    refine hc _ x ⟨⟨le_rfl, le_rfl⟩, hx, hx'⟩ ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> (try simp only [boxS, full]) <;> cases s <;> (try simp) <;> omega

theorem lineT_spec (hR : R.Good f lay κ q φ P ψ e P') {h : HighS ι} (hh : h ∈ R.high) {d : Bool} {U : List (ℕ × Case (Notes ι))} (hU : InBox d h.box U) (a s : Bool) :
    ((lineT h d U a s).val.length ≤ 2 * e h ∧ (lineT h d U a s).val.length ≤ U.length) ∧ (lineT h d U a s).cost ≤ 2 * P' h + 2 * U.length + 2 ∧ ∀ x ∈ U, x.1 ∉ (lineT h d U a s).val → Still (lineAt f.gain h.box a s) (sideOf a (x.2.box d)) := by
  classical
  obtain ⟨r, c⟩ := hR.edges h hh s
  obtain ⟨c1, c2⟩ := c a
  have run : Runs (lineAt f.gain h.box a s) (sideOf a h.box).1 (sideOf a h.box).2 (h.edge a s).val := by
    cases a
    · exact r.1
    · exact r.2
  obtain ⟨s1, s2, s3⟩ := sweepT_spec (U.map fun x => (x.1, sideOf a (x.2.box d))) (h.edge a s).val (sideOf a h.box).1 run.1 run.2 (fun v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      have h1 := hU.whole _ hx; have h2 := hU.inn _ hx
      simp only [within, decide_eq_true_eq] at h2
      cases a <;> simp only [sideOf, Bool.false_eq_true, if_false, if_true] <;> omega)
    (List.pairwise_map.2 (hU.ord.imp fun {x y} h => by cases a; · exact h.1
                                                       · exact h.2))
  rw [List.countP_map] at s2
  have t := s2.trans (line_count (hR.lines h hh) hU a s)
  have t' := s2.trans List.countP_le_length
  rw [List.length_map] at s1
  simp only [lineT, val_bind, val_mapL, cost_bind, cost_mapL]
  exact ⟨⟨t, t'⟩, by omega, fun x hx hn => s3 _ (List.mem_map.2 ⟨x, hx, rfl⟩) hn⟩

/-! ### Parts of the places that meet a term -/

theorem part_len (L : List (Case (Notes ι))) (d : Bool) (z : Box) (p : Case (Notes ι) → Bool) : ((nearL L d z).filter fun x => p x.2).length ≤ L.countP p := by
  rw [nearL, List.filter_filter, enum_count L fun x => p x && meets (x.box d) z]
  exact List.countP_mono_left fun x _ h => (Bool.and_eq_true _ _ ▸ h).1

theorem part_out {L : List (Case (Notes ι))} (o : L.Pairwise Case.Before) (d : Bool) (z : Box) : ((nearL L d z).filter fun x => !within (x.2.box d) z).length ≤ 4 := by
  rw [nearL, List.filter_filter, enum_count L fun x => !within (x.box d) z && meets (x.box d) z]
  refine le_trans (List.countP_mono_left fun x _ h => ?_) (straddle_axes o d z)
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨h.2, h.1⟩

theorem near_mem {L : List (Case (Notes ι))} {d : Bool} {z : Box} {i : ℕ} (h : i < L.length) (g : meets (L[i].box d) z = true) : (i, L[i]) ∈ nearL L d z := List.mem_filter.2 ⟨enum_get h, g⟩

theorem part_in {L : List (Case (Notes ι))} (w : Whole L) (o : L.Pairwise Case.Before) (d : Bool) (z : Box) (p : Case (Notes ι) → Bool) (hp : ∀ x, p x = true → within (x.box d) z = true) : InBox d z ((nearL L d z).filter fun x => p x.2) :=
  ⟨fun x hx => w _ (enum_of (List.mem_filter.1 (List.mem_filter.1 hx).1).1) d, fun x hx => hp _ (List.mem_filter.1 hx).2, (((enum_pair o).filter _).filter _).imp fun h => h d⟩

/-! ### Listed ordinary terms -/

/-- **One listed ordinary term at one date.**  `w`: the number of places contained in it. -/
theorem usualT_spec (hR : R.Good f lay κ q φ P ψ e P') {z : UsualS} (hz : z ∈ R.usual) {L : List (Case (Notes ι))} (w : Whole L) (o : L.Pairwise Case.Before) (d : Bool) :
    ((usualT L.toArray z d).val.length ≤ 4 + φ z ∧ (usualT L.toArray z d).val.length ≤ L.countP (fun x => within (x.box d) z.box) + 4) ∧
      (usualT L.toArray z d).cost ≤ 8 * (Nat.log 2 (L.length + 1) + 2) + (κ + 5) * L.countP (fun x => within (x.box d) z.box) + κ + P z + 27 ∧
        ∀ (i : ℕ) (hi : i < L.length), i ∉ (usualT L.toArray z d).val → meets (L[i].box d) z.box = true → within (L[i].box d) z.box = true ∧ FlatOn f.F f.gain (L[i].box d) := by
  obtain ⟨n1, n2⟩ := near_spec w o d z.box
  have n3 := near_len o d z.box
  have n4 := part_out o d z.box
  have n5 := part_len L d z.box fun x => within (x.box d) z.box
  have IB := part_in w o d z.box (fun x => within (x.box d) z.box) fun _ h => h
  have A := askT_spec (hR.usual z hz) (fun x => x.box d) (Y := (nearL L d z.box).filter fun x => within (x.2.box d) z.box) (fun x hx => by
    have h1 := IB.whole x hx; have h2 := IB.inn x hx
    simp only [within, decide_eq_true_eq] at h2
    exact ⟨h1, fun p j hp => ⟨⟨h2.1.1.trans hp.1.1, by have := hp.1.2; simp only [boxS, full]; omega⟩, h2.2.1.trans hp.2.1, by have := hp.2.2; simp only [boxS, full]; omega⟩⟩) IB.ord
  simp only [usualT, val_bind, cost_bind]
  generalize rangeT L.toArray d z.box = r at n1 n2 ⊢
  generalize segT L.toArray r.val.1 (r.val.2 - r.val.1) = S at n1 n2 ⊢
  simp only [val_filterL, cost_filterL, val_mapL, cost_mapL, val_appendL, cost_appendL, List.length_append, List.length_map, n1]
  generalize askT z.screen (fun x => x.box d) ((nearL L d z.box).filter fun x => within (x.2.box d) z.box) = a at A ⊢
  obtain ⟨⟨a1, a1'⟩, a2, a3⟩ := A
  generalize hw : L.countP (fun x => within (x.box d) z.box) = m at n3 n5 ⊢
  refine ⟨⟨by omega, by omega⟩, ?_, fun i hi hn hm => ?_⟩
  · have h1 : (κ + 2) * (((nearL L d z.box).filter fun x => within (x.2.box d) z.box).length + 1) ≤ (κ + 2) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (κ + 2) * (m + 1) = κ * m + 2 * m + κ + 2 := by ring
    have h3 : (κ + 5) * m = κ * m + 5 * m := by ring
    omega
  · rw [List.mem_append, not_or] at hn
    have hmem := near_mem hi hm
    have inn : within (L[i].box d) z.box = true := by
      by_contra g
      exact hn.1 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hmem, by simpa using g⟩, rfl⟩)
    obtain ⟨c, hc⟩ := a3 _ (List.mem_filter.2 ⟨hmem, inn⟩) hn.2
    exact ⟨inn, c, fun x j hx hF => by have := hc x j hx; rwa [onF, if_pos hF] at this⟩

end RangeLIS.Curve
