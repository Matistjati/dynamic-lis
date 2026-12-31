import RangeLIS.Curve.KAdoptSum

/-!
# D4, one adoption of one leg: **`Flank.adopt_spec`**

**Paper:** `lem:high-step`.

All profiles move to the date `D`, every group gets its new family, the changes at the last cut are written in the coordinates of the cell.  The state is right at the new version; what the groups have cost before stays; the price is `adoptC · (names (ℓ + 1) + #roles + 1) (H + 1 + Φ)`, the index not included.

`Moving`: the hypotheses, the same for the parts below.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.BelowHalf.Store (Table tableGood vecGood)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D K κ P Φ nn b : ℕ} {F : Flank A} {T T' : ℕ → ℕ} {N N' : Num}

/-- **An adoption of one leg is due at the date `D`.** -/
structure Moving (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ B fan D K κ P Φ nn b : ℕ) (F : Flank A) (T T' : ℕ → ℕ) (N N' : Num) : Prop where
  good : F.Good Z W p k κ₀ B fan T D
  own : F.Own W N' P T κ
  truth : W.Ok B ∧ W.n = p.n
  kids : Holds B p N k κ₀ K A Z
  bits_ : F.J.e - F.J.d < 2 ^ b ∧ b ≤ lg nn + 1
  small : fan ≤ W.n
  read : scoreC B W.n κ ≤ κ₀ ∧ 1 ≤ κ₀
  mono : StrictMono T'
  old : ∀ m ≤ F.log.size, T' m = T m
  new : T' (F.log.size + 1) = D ∧ T F.log.size < D ∧ F.log.size + 1 ≤ W.n
  exits : F.c₀ ≤ F.c₁
  /-- the price of one group in a passage, (29) -/
  price : ∀ scr, F.Team N K Z W p k κ₀ (tableGood.1.unit (16 * W.n) 0) T D scr → ∀ r ∈ F.net.roles, Pass.legGood.1.unit nn 0 * F.fare Z W scr K (K + tableGood.1.unit (16 * W.n) 0 + κ₀) (F.J.own W (T F.log.size) D).length (T F.log.size) D r ≤ Pass.legGood.1.unit nn 0 * Φ

namespace Moving

/-- The names of the leg. -/
def names (F : Flank A) : List ℤ := (countT (F.n₁ + 1 - F.n₀).toNat F.n₀).val

/-- The changes at all cuts, as `movesT` lists them. -/
def turns (F : Flank A) (b π D : ℕ) (i : ℤ) : List (List Piece) := (F.passT b π D i).val

variable (M : Moving Z W p k κ₀ B fan D K κ P Φ nn b F T T' N N')
include M

theorem mem_names {i : ℤ} : i ∈ names F ↔ F.n₀ ≤ i ∧ i ≤ F.n₁ := by
  have := (countT_spec (F.n₁ + 1 - F.n₀).toNat F.n₀).2.1 i
  have h := M.good.names.1
  unfold names; rw [this]; omega

theorem nodup : (names F).Nodup := (countT_spec (F.n₁ + 1 - F.n₀).toNat F.n₀).1.imp fun h => ne_of_lt h

theorem within : F.Within T D F.log.size D := ⟨le_rfl, M.new.2.1.le, le_rfl, fun h => absurd h (Nat.not_succ_le_self _)⟩

/-- **One passage.** -/
theorem pass {i : ℤ} (hi : i ∈ names F) : (turns F b (T F.log.size) D i).length = (F.cuts i).length ∧
    (∀ j < (F.cuts i).length, Runs (fun x => F.kept W D ((F.cuts i).getD j 0) i x - F.kept W (T F.log.size) ((F.cuts i).getD j 0) i x) (F.at_ i).2 F.J.e ((turns F b (T F.log.size) D i).getD j []) ∧
      ((turns F b (T F.log.size) D i).getD j []).length ≤ 2 * (F.J.own W (T F.log.size) D).length + 1) ∧
    (F.passT b (T F.log.size) D i).cost ≤ Pass.legGood.1.unit nn 0 * ((F.net.width + F.m * fan) * Φ) + (F.net.width + F.m * fan) + 3 := by
  have hi := M.mem_names.1 hi
  obtain ⟨scr, hT⟩ := M.good.team M.truth.1 M.truth.2 M.kids
  obtain ⟨a1, a2, a3⟩ := Flank.pass_spec M.good M.truth.1 hT M.within M.bits_ hi (M.own.ways i hi.1 hi.2).1
  refine ⟨a1, fun j hj => ⟨(a2 j hj).1, (a2 j hj).2.1⟩, a3.trans ?_⟩
  have len := Pass.Nest.route_length F.net M.good.below.1 i
  have net := M.good.net M.truth.1 M.new.2.1.le
  have s : Pass.legGood.1.unit nn 0 * ((F.net.route i).map (F.fare Z W scr K (K + tableGood.1.unit (16 * W.n) 0 + κ₀) (F.J.own W (T F.log.size) D).length (T F.log.size) D)).sum ≤ (F.net.route i).length * (Pass.legGood.1.unit nn 0 * Φ) := by
    have : ∀ L : List Role, (∀ r ∈ L, r ∈ F.net.roles) → Pass.legGood.1.unit nn 0 * (L.map (F.fare Z W scr K (K + tableGood.1.unit (16 * W.n) 0 + κ₀) (F.J.own W (T F.log.size) D).length (T F.log.size) D)).sum ≤ L.length * (Pass.legGood.1.unit nn 0 * Φ) := fun L => by
      induction L with
      | nil => intro _; simp
      | cons r L ih =>
        intro h
        have a := M.price scr hT r (h r List.mem_cons_self)
        have b := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
    exact this _ fun r hr => ((net.whole i hi.1 hi.2 r).1 hr).1
  have s' : (F.net.route i).length * (Pass.legGood.1.unit nn 0 * Φ) ≤ Pass.legGood.1.unit nn 0 * ((F.net.width + F.m * fan) * Φ) := by
    calc _ ≤ (F.net.width + F.m * fan) * (Pass.legGood.1.unit nn 0 * Φ) := Nat.mul_le_mul_right _ len
      _ = _ := by ring
  omega

theorem sent {i : ℤ} (hi : i ∈ names F) : Sent F (fun c i x => F.kept W D c i x - F.kept W (T F.log.size) c i x) (F.J.own W (T F.log.size) D).length (turns F b (T F.log.size) D) i := by
  have hi' := M.mem_names.1 hi
  obtain ⟨a1, a2, -⟩ := M.pass hi
  exact Flank.sent M.good M.truth.1 M.new.2.1.le hi' (M.own.ways i hi'.1 hi'.2).1 ⟨a1, a2⟩

/-- The array of the cuts and the runs at them. -/
theorem runs {i : ℤ} (hi : i ∈ names F) : (turns F b (T F.log.size) D i).length = (F.way i).cuts.size ∧
    ∀ (k : ℕ) (c : ℤ), (F.way i).cuts[k]? = some c → Runs (fun x => F.kept W D c i x - F.kept W (T F.log.size) c i x) (F.at_ i).2 F.J.e ((turns F b (T F.log.size) D i).getD k []) := by
  have hi' := M.mem_names.1 hi
  obtain ⟨a1, a2, -⟩ := M.pass hi
  obtain ⟨c1, -, c3⟩ := cuts_array (C := F.cuts i) (M.own.ways i hi'.1 hi'.2).2
  refine ⟨a1.trans c1.symm, fun k c h => ?_⟩
  obtain ⟨d1, d2⟩ := c3 k c h
  have := (a2 k d1).1
  rw [d2] at this; exact this

/-- The step of one name in `movesT`. -/
theorem move_cost {i : ℤ} (hi : i ∈ names F) : moveC F W.n b (T F.log.size) D i ≤ (F.net.width + F.m * fan + 1) * ((Pass.legGood.1.unit nn 0 + 4 * vecGood.1.unit W.n 0 + 2 * tableGood.1.unit W.n 0 + 13) * ((F.J.own W (T F.log.size) D).length + 1 + Φ)) := by
  obtain ⟨a1, a2, a3⟩ := M.pass hi
  have len := Pass.Nest.route_length F.net M.good.below.1 i
  have cl := F.cuts_length i
  set H := (F.J.own W (T F.log.size) D).length
  have s : ((turns F b (T F.log.size) D i).map fun L => (2 * vecGood.1.unit W.n 0 + 1) * L.length + 2).sum ≤ (turns F b (T F.log.size) D i).length * ((2 * vecGood.1.unit W.n 0 + 1) * (2 * H + 1) + 2) := by
    refine (List.sum_le_card_nsmul _ ((2 * vecGood.1.unit W.n 0 + 1) * (2 * H + 1) + 2) fun x hx => ?_).trans (by rw [List.length_map, smul_eq_mul])
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hL
    have := (a2 j (by omega)).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ this) _
  have l : (turns F b (T F.log.size) D i).length ≤ F.net.width + F.m * fan + 1 := by omega
  refine le_trans ?_ (name_sum (V := vecGood.1.unit W.n 0) (τ := tableGood.1.unit W.n 0) (H := H) a3)
  have s' := s.trans (Nat.mul_le_mul_right _ l)
  have mc : moveC F W.n b (T F.log.size) D i = (F.passT b (T F.log.size) D i).cost + ((turns F b (T F.log.size) D i).map fun L => (2 * vecGood.1.unit W.n 0 + 1) * L.length + 2).sum + (turns F b (T F.log.size) D i).length + 2 * tableGood.1.unit W.n 0 + 3 := rfl
  omega

/-- The step of one name in `sendsT`. -/
theorem toll_cost {i : ℤ} (hi : i ∈ names F) (n : ℕ) : toll n F.J.e i (F.way i).roles (turns F b (T F.log.size) D i) + 1 ≤ (F.net.width + F.m * fan) * (4 * (F.J.own W (T F.log.size) D).length + 2 * tableGood.1.unit n 0 + 5) + 2 := by
  have se := M.sent hi
  have len := Pass.Nest.route_length F.net M.good.below.1 i
  unfold toll
  rw [se.roles.1]
  set H := (F.J.own W (T F.log.size) D).length
  have s : ((List.range (F.net.route i).length).map fun k => (stepsT F.J.e i 0 ((turns F b (T F.log.size) D i).getD k [])).cost + (stepsT F.J.e i 0 ((turns F b (T F.log.size) D i).getD k [])).val.length + (2 * tableGood.1.unit n 0 + 2)).sum ≤ (F.net.route i).length * (4 * H + 2 * tableGood.1.unit n 0 + 5) := by
    refine (List.sum_le_card_nsmul _ (4 * H + 2 * tableGood.1.unit n 0 + 5) fun x hx => ?_).trans (by rw [List.length_map, List.length_range, smul_eq_mul])
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    obtain ⟨r1, r2⟩ := se.runs j _ (List.getElem?_eq_getElem (List.mem_range.1 hj))
    obtain ⟨-, -, -, s1, s2⟩ := steps_name i _ _ 0 r1
    omega
  have := Nat.mul_le_mul_right (4 * H + 2 * tableGood.1.unit n 0 + 5) len
  omega

end Moving

end RangeLIS.Curve.Ind.Tall
