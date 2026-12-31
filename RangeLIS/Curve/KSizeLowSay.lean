import RangeLIS.Curve.KSizeLowOpen
import RangeLIS.Curve.KSizeLowReach
import RangeLIS.Curve.DoorSizeKid

/-!
# The size of the stored numbers, low crossings 1: what the groups have been told

**Paper:** `sec:formal`, "The size of the numbers".

The library follows each group of a crossing by a right life (`Inv.kids`), but does not say that the versions told are small.  `RowSaid` is the same fact with `SaidIn`; `row_wait`, `send_said` carry it through one date.  The proofs repeat those of `RowAt.wait` and `send_spec`, without the prices.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Low
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.PaperText.Below (Ev)
open DynLIS.CubeBlock (K3.first)

variable {A : Maker} {P : InnerIn} {MM : ℤ} {Y : Spec A} {W : Truth} {I : Ind.Place} {C : Box} {g g' : ℕ} {cut cut' : ℕ → ℤ} {M' : Ind.Num} {u now V S κ₀ K L H c κ D : ℕ} {x : Low.Cross A} {O : List Low.Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A}

theorem said_snoc {r : Script A} (h : SaidIn P MM r) {q : Lent} {e : ℕ × Cmd A.Cap} {t : ℕ} (h1 : ∀ C V, e.2 = .open_ C V → ∃ m ≤ MM, P.vers m V) (h2 : ∀ L, e.2 ≠ .expose L) : SaidIn P MM (r.snoc q e t) := fun d hd => by
  rcases List.mem_append.1 (show d ∈ r.cs ++ [e] from hd) with hd | hd
  · exact h d hd
  · rw [List.mem_singleton] at hd; subst hd
    exact ⟨h1, fun L e' => absurd e' (h2 L)⟩

/-- **Each group of a row has a right life in which it was told only small numbers.** -/
def RowSaid (P : InnerIn) (MM : ℤ) (Y : Spec A) (W : Truth) (I : Ind.Place) (C : Box) (g g' : ℕ) (cut cut' : ℕ → ℤ) (u S κ₀ D : ℕ) (x : Low.Cross A) (os : List ℕ) (back : Bool) (R : List (Kid A)) : Prop :=
  ∀ k, k < ar g g' back → ∃ d r, R[k]? = some d ∧ d.I = seat W I C cut cut' u back k ∧ Follows Y W S κ₀ r (seat W I C cut cut' u back k) (famOf W I C g g' cut cut' back k) D (x.lent back k) d.st os ∧ SaidIn P MM r

theorem row_wait {back : Bool} {R : List (Kid A)} {os : List ℕ} (h : RowSaid P MM Y W I C g g' cut cut' u S κ₀ D x os back R) (h1 : D + 1 ≤ W.es.length) (h2 : ∀ k < ar g g' back, (seat W I C cut cut' u back k).own W D (D + 1) = []) :
    RowSaid P MM Y W I C g g' cut cut' u S κ₀ (D + 1) x os back R := fun k hk => by
  obtain ⟨d, r, a, b, e, s⟩ := h k hk
  exact ⟨d, _, a, b, e.wait h1 (h2 k hk), s⟩

/-- **The group of the slot gets the event.** -/
theorem send_said (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hD : D + 1 ≤ W.es.length) {nn : ℕ} (hn' : c ≤ nn) (hκ₀ : ap nn + tp nn + κ ≤ κ₀) {back : Bool} (hn : ar g g' back ≤ nn) {w : Ev}
    (hw : ∀ k < ar g g' back, (seat W I C cut cut' u back k).own W D (D + 1) = if Low.cuts cut cut' back k < w.c.1 ∧ w.c.1 ≤ Low.cuts cut cut' back (k + 1) then [w] else [])
    (hm : ∀ {i m : ℕ}, i ≤ m → m ≤ ar g g' back → Low.cuts cut cut' back i ≤ Low.cuts cut cut' back m) (hi : Low.cuts cut cut' back 0 < w.c.1 ∧ w.c.1 ≤ Low.cuts cut cut' back (ar g g' back))
    (s : RowSaid P MM Y W I C g g' cut cut' u S κ₀ D x (O.map Begin.date) back (kl back)) (td : Tidy (x.kids back)) : let y := x.sendT back (D + 1) w
    ∃ R, Rep y.val (ar g g' back) R ∧ RowSaid P MM Y W I C g g' cut cut' u S κ₀ (D + 1) x (O.map Begin.date) back R ∧ Tidy y.val := by
  intro y
  obtain ⟨m, m1, m2, m3⟩ : ∃ m, m < ar g g' back ∧ Low.cuts cut cut' back m < w.c.1 ∧ w.c.1 ≤ Low.cuts cut cut' back (m + 1) := by
    have ex : ∃ m, w.c.1 ≤ Low.cuts cut cut' back m := ⟨_, hi.2⟩
    have a := Nat.find_spec ex
    have b : Nat.find ex ≤ ar g g' back := Nat.find_le hi.2
    have p : Nat.find ex ≠ 0 := fun e => by rw [e] at a; omega
    refine ⟨Nat.find ex - 1, by omega, ?_, by rw [Nat.sub_add_cancel (by omega)]; exact a⟩
    have := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
    omega
  have ln := (h.rows back).2
  have ed : ∀ k (hk : k < (kl back).length), ((kl back)[k]).I.b = Low.cuts cut cut' back (k + 1) := fun k hk => by
    obtain ⟨d, a, b, -⟩ := h.kids back k (by rw [← ln]; exact hk)
    rw [List.getElem?_eq_getElem hk] at a
    rw [Option.some.inj a, b]; cases back <;> rfl
  set p : ℤ → Steps Bool := fun k => do
    let o ← (x.kids back).get k
    return match o with
      | none => true
      | some c => decide (w.c.1 ≤ c.I.b) with hp
  have har : x.arity back = ar g g' back := by cases back; exacts [h.nums.2.2.1, h.nums.2.2.2]
  have ev : ∀ i : ℤ, 0 ≤ i → i ≤ (x.arity back : ℤ) - 1 → (p i).val = decide (w.c.1 ≤ Low.cuts cut cut' back (i.toNat + 1)) := fun i i1 i2 => by
    obtain ⟨a, -⟩ := (h.rows back).1.get hn (k := i.toNat) (by omega)
    have hi : i.toNat < (kl back).length := by omega
    rw [Int.toNat_of_nonneg i1, List.getElem?_eq_getElem hi] at a
    simp only [hp, val_bind, val_pure, a, ed]
  have e : (K3.first 0 ((x.arity back : ℤ) - 1) p).val = m := by
    refine DynLIS.CubeBlock.K3.first_eq (by omega) (by omega) (fun i i1 i2 => ?_) fun i i1 i2 => ?_
    · rw [ev i i1 (by omega), decide_eq_false_iff_not, not_le]
      exact (hm (by omega) (by omega)).trans_lt m2
    · rw [ev i (by omega) i2, decide_eq_true_eq]
      exact m3.trans (hm (by omega) (by omega))
  obtain ⟨d, r, d1, d2, d3, d4⟩ := s m m1
  obtain ⟨g1, -⟩ := (h.rows back).1.get hn (k := m) m1.le
  rw [d1] at g1
  have op : ∀ π ∈ O.map Begin.date, π ≤ D := fun π hπ => by obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hπ; exact (h.past o ho).2
  have rt : ∀ π ∈ O.map Begin.date, (x.lent back m).Right (famOf W I C g g' cut cut' back m) W (seat W I C cut cut' u back m) κ₀ π := fun π hπ => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hπ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
    exact E.lent_right (u := u) h.book hn' hj (h.pages _ (List.getElem_mem hj)) ⟨h.ends.1, h.ends.2.1, h.grid.2⟩ hκ₀ m1
  obtain ⟨f1, -⟩ := d3.event hD (by rw [hw m m1, if_pos ⟨m2, m3⟩]) op rt
  set a := A.act (x.lent back m) d.st (D + 1) (.event w) with ha
  obtain ⟨t1, -⟩ := (h.rows back).1.set hn (k := m) (by rw [ln]; exact m1) (⟨d.I, a.val⟩ : Kid A)
  set G : ℤ → Steps (Table (Kid A)) := fun k => do
    let o ← (x.kids back).get k
    match o with
    | none => return x.kids back
    | some c => do
      let s ← A.act (x.lent back k.toNat) c.st (D + 1) (.event w)
      (x.kids back).put k ⟨c.I, s⟩ with hG
  have ey : y = (K3.first 0 ((x.arity back : ℤ) - 1) p) >>= G := rfl
  have yv : y.val = ((x.kids back).put m (⟨d.I, a.val⟩ : Kid A)).val := by
    rw [ey, val_bind, e]
    simp only [hG, val_bind, g1]; rfl
  refine ⟨(kl back).set m ⟨d.I, a.val⟩, by rw [yv]; exact t1, fun k hk => ?_, by rw [yv]; exact td.at (h.rows back).1 m1.le _⟩
  by_cases hkm : k = m
  · subst hkm
    exact ⟨_, _, List.getElem?_set_self (by rw [ln]; exact hk), d2, f1, said_snoc d4 (fun _ _ e => by cases e) fun _ e => by cases e⟩
  · obtain ⟨d', r', a1, a2, a3, a4⟩ := s k hk
    refine ⟨d', _, by rw [List.getElem?_set_ne (Ne.symm hkm)]; exact a1, a2, a3.wait hD ?_, a4⟩
    rw [hw k hk, if_neg]
    rintro ⟨q1, q2⟩
    rcases Nat.lt_or_gt_of_ne hkm with l | l
    · have := hm (i := k + 1) (m := m) l m1.le; omega
    · have := hm (i := m + 1) (m := k) l hk.le; omega

/-- One command for each group: the table stays tidy, and the members are as `tellT_spec` says. -/
theorem tell_tidy {back : Bool} : ∀ (Fs : List (Kid A)) (Cs : List A.Cap) (Vs : List (Low.Kept Ver)) (k : ℕ) (T : Table (Kid A)) (R : List (Kid A)), Rep T c R → Tidy T → k + Fs.length ≤ R.length → Tidy (x.tellT back D k Fs Cs Vs T).val
  | [], _, _, _, _, _, _, t, _ => by simpa [Low.Cross.tellT] using t
  | _ :: _, [], _, _, _, _, _, t, _ => by simpa [Low.Cross.tellT] using t
  | _ :: _, _ :: _, [], _, _, _, _, t, _ => by simpa [Low.Cross.tellT] using t
  | d :: Fs, Cp :: Cs, p :: Vs, k, T, R, hT, t, hl => by
    rw [List.length_cons] at hl
    have := hT.len
    exact tell_tidy Fs Cs Vs (k + 1) _ (R.set k (told x back D k d Cp p)) (hT.set le_rfl (by omega) _).1 (t.at hT (by omega) _) (by rw [List.length_set]; omega)

end RangeLIS.Curve.Size
