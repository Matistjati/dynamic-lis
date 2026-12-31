import RangeLIS.Curve.OCount

/-!
# The groups between an opening and a later date

**Paper:** `lem:low-step`.

`betw`: a crossing with an opening `π` and two later dates.  `fits_front`, `fits_back`: the group `k` of a row is at its place in the row, with the family that is frozen at `π`, so the induction hypothesis gives its desk (`front_desk`, `back_desk`) and its raw tests (`front_test`).  A turned group speaks of the heights of the grid; `Desk.move` puts it into the local row.
`Loads`: a common bound for the loads of a group at all dates.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Pass (Desk Row move_feas move_shape near_up)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.PaperText.Below (Ev evsAt runEv)

variable {A : Maker} {Y : Spec A} {W : Truth} {I : Ind.Place} {C : Box} {g g' : ℕ} {cut cut' : ℕ → ℤ} {M' : Ind.Num} {u now V S κ₀ K L H c κ D nn : ℕ} {x : Cross A} {O : List Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A}

theorem Near.way {S : Shape} {k : ℕ} {M M' : Mat} (h : Near S k M M') (r : Rising S M') : High.Way S k M M' := by
  obtain ⟨N, p, e⟩ := h
  exact .step [] (High.Way.of_path p) (fun w hw => absurd hw List.not_mem_nil) (fun i x f _ => (e i x f).symm) r

theorem Desk.Good.mono {ν : Type} {Q : Desk ν} {R : Row} {Note : ℤ → ℤ → ν → Prop} {k κ κ' φ D D' c c' P P' : ℕ} (h : Q.Good R Note k κ φ D c P) (h1 : κ ≤ κ') (h2 : D ≤ D') (h3 : c ≤ c') (h4 : P ≤ P') : Q.Good R Note k κ' φ D' c' P' where
  points L ord hL := ⟨(h.points L ord hL).1, (h.points L ord hL).2.trans (Nat.add_le_add (Nat.mul_le_mul h1 (by omega)) h4)⟩
  frozen L ord hL := ⟨(h.frozen L ord hL).1, (h.frozen L ord hL).2.trans (Nat.add_le_add (Nat.mul_le_mul h1 (by omega)) h4)⟩
  before i j f := ⟨(h.before i j f).1, (h.before i j f).2.trans h1⟩
  screen := by
    have q : κ * c + P ≤ κ' * c' + P' := Nat.add_le_add (Nat.mul_le_mul h1 h3) h4
    refine ⟨fun L hL ho => ?_, fun L hL ho => ?_⟩
    · obtain ⟨a, b⟩ := h.screen.points L hL ho
      exact ⟨a, b.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h1) q)⟩
    · obtain ⟨a, b, d⟩ := h.screen.test L hL ho
      exact ⟨a, b.trans (Nat.mul_le_mul_left _ h3), d.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h1) q)⟩

/-! ### Three dates -/

/-- The crossing at the opening `π`, with the dates `s ≤ t`. -/
def betw (W : Truth) (I : Ind.Place) (C : Box) (g : ℕ) (cut : ℕ → ℤ) (π s t : ℕ) : Between := ⟨g, cut, C.r₁, C.c₁, C.c₂, I.file W π, evsAt W.X W.n W.es I.g π s, evsAt W.X W.n W.es I.g s t⟩

theorem betw_since {π s t : ℕ} (h1 : π ≤ s) (h2 : s ≤ t) (d : Bool) : (betw W I C g cut π s t).since d = at_ W I C g cut π (if d then t else s) := by
  cases d
  · rfl
  · show Low.mk _ _ _ _ _ _ (evsAt W.X W.n W.es I.g π s ++ evsAt W.X W.n W.es I.g s t) = _
    rw [← Ind.Place.evs_split h1 h2]; rfl

theorem betw_gap {π s t : ℕ} (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (h1 : π ≤ s) : (betw W I C g cut π s t).gap = at_ W I C g cut s t := by
  show Low.mk _ _ _ _ _ (runEv (I.file W π) (evsAt W.X W.n W.es I.g π s)) _ = _
  rw [← (file_run (I := I) E.one E.run h1).2.2]; rfl

/-! ### The group at its place -/

theorem fits_front (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) {π t k m : ℕ} (hk : k < g) (h : π ≤ t) (h1 : 3 * ((span I C u).own W π t).length ≤ m) (h2 : m ≤ W.n ^ 2 + W.es.length) :
    Ind.Fits (at_ W I C g cut π t).row k W (seat W I C cut cut' u false k) (famOf W I C g g' cut cut' false k) π t m := by
  have hZ : (at_ W I C g cut π t).Ok := E.ok h
  have ct : 3 * (at_ W I C g cut π t).count ≤ m := by rw [at_count (u := u) E.cuts]; exact h1
  have gd := Low.good hZ ct
  refine ⟨gd, ⟨hk, rfl, rfl⟩, ⟨rfl, rfl, fun i _ _ => rfl⟩, fun i x _ => rfl, fun x j _ => ⟨?_, ?_⟩, ?_, fun i x f _ => ?_, h2⟩
  · exact congrFun (congrFun (at_raw (u := u) (d := false) E.one E.run h k) x) j
  · exact congrFun (congrFun (at_raw (u := u) (d := true) E.one E.run h k) x) j
  · exact ((Low.near hZ hk.le).more ct).way (gd.rises k hk.le true)
  · exact (Low.steps true k i f.2.1).2

theorem fits_back (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) {π t k m : ℕ} (hk : k < g') (h : π ≤ t) (h1 : 3 * ((span I C u).own W π t).length ≤ m) (h2 : m ≤ W.n ^ 2 + W.es.length) :
    Ind.Fits (((at_ W I C g cut π t).back g' (local_ W cut')).row.move (W.n - C.c₁)) k W (seat W I C cut cut' u true k) (famOf W I C g g' cut cut' true k) π t m := by
  have hZ : (at_ W I C g cut π t).Ok := E.ok h
  have hT := E.turned π t
  have ct : backCount (at_ W I C g cut π t) g' (local_ W cut') ≤ m := by
    rw [back_count (u := u) E.cuts]
    have := flip_own (W := W) (I := I) (C := C) (u := u) (v := π) (s := t) E.cuts E.order.2 (le_refl (cut' 0)) (le_refl (cut' g'))
    omega
  have hB := backOk _ _ _ hZ hT
  have gd := Src.Ok.good hB ct
  have gm := gd.move (W.n - C.c₁)
  refine ⟨gm, ⟨hk, ?_, ?_⟩, ⟨rfl, rfl, fun i _ _ => ?_⟩, fun i x _ => rfl, fun x j _ => ⟨?_, ?_⟩, ?_, fun i x f f' => ?_, h2⟩
  · show (0 : ℤ) + (W.n - C.c₁) = W.n - C.c₁
    ring
  · show C.c₁ - C.r₁ + (W.n - C.c₁) = W.n - C.r₁
    ring
  · show (0 : ℤ) + (W.n - C.c₁) = W.n - C.c₁
    ring
  · show ((at_ W I C g cut π t).back g' (local_ W cut')).row.M k false (x - (W.n - C.c₁)) (j - (W.n - C.c₁)) = _
    rw [back_raw (u := u) E.one E.run h, sub_add_cancel, sub_add_cancel]; rfl
  · show ((at_ W I C g cut π t).back g' (local_ W cut')).row.M k true (x - (W.n - C.c₁)) (j - (W.n - C.c₁)) = _
    rw [back_raw (u := u) E.one E.run h, sub_add_cancel, sub_add_cancel]; rfl
  · have n1 := (Src.Ok.near hB hk.le).more ((Src.count_mono (Z := (at_ W I C g cut π t).back g' (local_ W cut')) (le_refl (local_ W cut' 0)) (show local_ W cut' k ≤ local_ W cut' g' by have := E.cut_mono' hk.le le_rfl; unfold local_; omega)).trans ct)
    have n2 := near_up (δ := W.n - C.c₁) n1
    rw [← move_shape] at n2
    exact n2.way (gm.rises k hk.le true)
  · have q := move_feas.1 f
    have i0 : i = 0 := by
      have a : (0 : ℤ) ≤ i ∧ i < 0 + 1 := q.1
      omega
    subst i0
    have := (back_steps (Z := at_ W I C g cut π t) (g' := g') (cut' := local_ W cut') k true (x - (W.n - C.c₁))).2
    show ((at_ W I C g cut π t).back g' (local_ W cut')).row.F k true 0 (x + 1 - (W.n - C.c₁)) ≤ _
    rw [show x + 1 - ((W.n : ℤ) - C.c₁) = x - (W.n - C.c₁) + 1 by ring]; exact this

/-! ### What the induction hypothesis then gives -/

/-- The bound for the loads of a group. -/
def ld (W : Truth) (I : Ind.Place) (C : Box) (cut cut' : ℕ → ℤ) (u now : ℕ) (N' : Ind.Num) (K : ℕ) (back : Bool) (k : ℕ) : ℕ := K ^ 3 * max N'.hi N'.lo * (seat W I C cut cut' u back k).cap W now / N'.S ^ 2

theorem Inv.load (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hs : 1 ≤ M'.save ∧ 1 ≤ M'.S) (hD : D ≤ now) {back : Bool} {k : ℕ} (hk : k < ar g g' back) {t : ℕ} (h1 : u ≤ t) (h2 : t ≤ D) :
    (Y.of W (rs back k)).load W (seat W I C cut cut' u back k) t ≤ ld W I C cut cut' u now M' K back k := by
  obtain ⟨d, -, -, f⟩ := h.kids back k hk
  have cl := h.claims E hD hk
  have D0 : (seat W I C cut cut' u back k).D₀ = u := by cases back <;> rfl
  have := (cl.loads hs.1 (t := t) (now := now) (by rw [f.place, D0]; exact h1) (h2.trans hD)).1
  rw [f.place] at this
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos hs.2)).2 this

/-- The end of the period of the opening `j`. -/
def stop (O : List Begin) (D j : ℕ) : ℕ := ((O.map Begin.date)[j + 1]?).getD D

/-- What the state of the group `k` answers. -/
theorem Inv.serves (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hs : 1 ≤ M'.save ∧ 1 ≤ M'.S) (hD : D ≤ now) {back : Bool} {k : ℕ} (hk : k < ar g g' back) {d : Kid A} (hd : (kl back)[k]? = some d) :
    (∀ s t, u ≤ s → s ≤ t → t ≤ D → let c := ((seat W I C cut cut' u back k).own W s t).length
      TestGood (fun _ => (seat W I C cut cut' u back k).raw W s t) (fun _ b => (Y.of W (rs back k)).note (if b then t else s)) 0 (A.test d.st s t) (K * c) K (K * (c + 1) + K * (2 * ld W I C cut cut' u now M' K back k))) ∧
    ∀ j (hj : j < O.length) t, O[j].date ≤ t → t ≤ stop O D j → t ≤ D → ∀ R m, Ind.Fits R k W (seat W I C cut cut' u back k) (famOf W I C g g' cut cut' back k) O[j].date t m →
      (A.desk (x.lent back k) d.st O[j].date t).Good R ((Y.of W (rs back k)).note t) k K K m ((seat W I C cut cut' u back k).own W O[j].date t).length (K * (2 * ld W I C cut cut' u now M' K back k)) := by
  obtain ⟨d', e, -, f⟩ := h.kids back k hk
  obtain rfl : d = d' := by rw [hd] at e; exact Option.some.inj e
  have sv := (h.claims E hD hk).serves _ _ f.upto
  have D0 : (seat W I C cut cut' u back k).D₀ = u := by cases back <;> rfl
  have lo : ∀ {t}, u ≤ t → t ≤ D → (Y.of W (rs back k)).load W (seat W I C cut cut' u back k) t ≤ ld W I C cut cut' u now M' K back k := fun a b => h.load E hs hD hk a b
  constructor
  · intro s t h1 h2 h3 c
    have := sv.test s t (by rw [f.place, D0]; exact h1) h2 h3
    rw [f.place, f.state] at this
    have l1 := lo h1 (h2.trans h3)
    have l2 := lo (h1.trans h2) h3
    intro L a b
    obtain ⟨q1, q2, q3⟩ := this L a b
    refine ⟨q1, q2, q3.trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) _)⟩
  · intro j hj t h1 h2 h3 R m hR
    have per : (rs back k).Period (rs back k).cs.length D O[j].date (stop O D j) := ⟨j, by rw [f.starts, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl, by rw [f.starts]; rfl⟩
    have uj := (h.past _ (List.getElem_mem hj)).1
    have := sv.desk _ _ per t h1 h2 R k m (by rw [f.place, f.fam]; exact hR)
    rw [f.lent _ le_rfl, f.state, f.place] at this
    exact Desk.Good.mono this le_rfl le_rfl le_rfl (Nat.mul_le_mul_left _ (by have := lo uj (h1.trans h3); have := lo (uj.trans h1) h3; omega))

end RangeLIS.Curve.Low
