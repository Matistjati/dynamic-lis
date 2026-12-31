import RangeLIS.Curve.ITotal

/-!
# What a low crossing reads off the claims of one group

**Paper:** `lem:low-step`.

All prices of a group at any date in terms of `cap`, the bound for its records until the date `now`: the private capture, the listing of its searches, the loads of its large terms, and a new family.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.Curve.High4 (load_le Priced records_le)

variable {N : Num} {K now k D t : ℕ} {A : Maker} {Y : Spec A} {W : Truth} {r : Script A}

theorem recs_cap {Qs : ℕ} {M : Meaning} {I : Place} (hr : Ruled M.G N.S Qs M.recs) (h0 : M.recs 0 = (I.pop W I.D₀).image Prod.snd) (h1 : I.D₀ ≤ t) (h2 : t ≤ now) : (M.recs (I.loc W t)).card ≤ I.cap W now := by
  have a := records_le hr (I.loc W t)
  have b : (M.recs 0).card ≤ (I.pop W I.D₀).card := by rw [h0]; exact Finset.card_image_le
  have c := Place.loc_mono (W := W) (I := I) h1 h2
  unfold Place.cap; omega

/-- **The two sums of the large terms** at any date. -/
theorem Claims.loads (h : Claims N K A Y W r) (hs : 1 ≤ N.save) (h1 : r.I.D₀ ≤ t) (h2 : t ≤ now) :
    (Y.of W r).load W r.I t * N.S ^ 2 ≤ K ^ 3 * max N.hi N.lo * r.I.cap W now ∧ (Y.of W r).save W r.I t * N.S ≤ K ^ 3 * N.save * r.I.cap W now := by
  obtain ⟨Qs, hr, -, -⟩ := h.life.ruled
  have hS := hr.pos.1
  have c := recs_cap hr h.life.start h1 h2
  have lv := h.life.levels
  have pr : Priced (Y.of W r).G N.S (Y.of W r).recs (Y.of W r).AC K K (N.S * N.save) := by
    refine ⟨fun s g hg hl => (h.life.rows.few s g hg hl).1, fun s g hg hl C hC => ?_⟩
    have e : (Y.of W r).AC C * N.S ≤ K * N.save * held ((Y.of W r).recs g.birth) g.dom := by
      cases e : (Y.of W r).low C
      · refine (h.life.rows.high s g hg hl C hC e).2.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hs))
      · exact (h.life.rows.low s g hg hl C hC e).2
    calc _ = (Y.of W r).AC C * N.S * N.S := by ring
      _ ≤ K * N.save * held ((Y.of W r).recs g.birth) g.dom * N.S := Nat.mul_le_mul_right _ e
      _ = _ := by ring
  constructor
  · calc _ ≤ K * K * max N.hi N.lo * ((Y.of W r).G.levels * ((Y.of W r).recs (r.I.loc W t)).card) := (load_le h.life.good hr h.life.priced _).1
      _ ≤ K * K * max N.hi N.lo * (K * r.I.cap W now) := Nat.mul_le_mul_left _ (Nat.mul_le_mul lv c)
      _ = _ := by ring
  · refine Nat.le_of_mul_le_mul_right ?_ hS
    calc _ = (Y.of W r).save W r.I t * N.S ^ 2 := by ring
      _ ≤ K * K * (N.S * N.save) * ((Y.of W r).G.levels * ((Y.of W r).recs (r.I.loc W t)).card) := (load_le h.life.good hr pr _).1
      _ ≤ K * K * (N.S * N.save) * (K * r.I.cap W now) := Nat.mul_le_mul_left _ (Nat.mul_le_mul lv c)
      _ = _ := by ring

/-- **The private capture of a group and its block**, at any date. -/
theorem Claims.block (h : Claims N K A Y W r) (hK : 1 ≤ K) (hs : 1 ≤ N.save) (hu : r.Upto k D) (h1 : r.I.D₀ ≤ t) (h2 : t ≤ D) (h3 : D ≤ now) : let C := A.capture (r.play W.seed k) t
    C.cost * N.S ≤ 2 * K ^ 4 * (N.S + N.save * r.I.cap W now) ∧
      ∃ cand w, (A.block C.val).Good (Y.means C.val) cand (r.I.score W t) r.I.d r.I.e K K w (2 * W.n) ∧ (A.block C.val).N ≤ W.n ^ 4 ∧ (A.block C.val).weight w * N.S ≤ 2 * K ^ 4 * (N.S + N.save * r.I.cap W now) := by
  intro C
  obtain ⟨Qs, hr, -, -⟩ := h.life.ruled
  have c := recs_cap hr h.life.start h1 (h2.trans h3)
  obtain ⟨a, cand, w, b1, b2, b3⟩ := (h.serves k D hu).capture t h1 h2
  have l := (h.loads hs h1 (h2.trans h3)).2
  have k4 : K ≤ K ^ 4 := Nat.le_self_pow (by norm_num) K
  have e : K * (N.S + ((Y.of W r).recs (r.I.loc W t)).card) ≤ K ^ 4 * (N.S + N.save * r.I.cap W now) :=
    Nat.mul_le_mul k4 (Nat.add_le_add_left (c.trans (Nat.le_mul_of_pos_left _ hs)) _)
  refine ⟨?_, cand, w, b1, b2, b3.trans (e.trans (Nat.mul_le_mul_right _ (by omega)))⟩
  calc _ ≤ _ := a
    _ ≤ K ^ 4 * (N.S + N.save * r.I.cap W now) + K * (K ^ 3 * N.save * r.I.cap W now) := Nat.add_le_add e (by rw [Nat.mul_assoc K, Nat.mul_comm N.S]; exact Nat.mul_le_mul_left _ l)
    _ ≤ K ^ 4 * (N.S + N.save * r.I.cap W now) + K ^ 4 * (N.S + N.save * r.I.cap W now) := Nat.add_le_add_left (by
        calc _ = K ^ 4 * (N.save * r.I.cap W now) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _
    _ = _ := by ring

/-- The price of a new artificial family. -/
theorem Claims.family (h : Claims N K A Y W r) (hK : 1 ≤ K) (hs : 1 ≤ N.save) {D : ℕ} {C : A.Cap} {V : Low.Versions Low.Ver} (e : r.cs[k]? = some (D, .open_ C V)) (h1 : r.I.D₀ ≤ D) (h2 : D ≤ now) :
    r.price W.seed k * N.S ≤ 2 * K ^ 4 * (N.S + N.save * r.I.cap W now) := by
  obtain ⟨Qs, hr, -, -⟩ := h.life.ruled
  have c := recs_cap hr h.life.start h1 h2
  have k4 : K ≤ K ^ 4 := Nat.le_self_pow (by norm_num) K
  exact (h.opened k D C V e).trans (Nat.mul_le_mul (by omega) (Nat.add_le_add_left (c.trans (Nat.le_mul_of_pos_left _ hs)) _))

end RangeLIS.Curve.Ind
