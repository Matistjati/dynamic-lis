import RangeLIS.Short.LeafFresh

/-!
# Leaf units, part 21: the numbers

**Paper (short proof):** `lem:small`; `≲` hides a fixed power of the logarithm.

`rectsOf`: rectangles in an accumulator for one event and one unit of `S`; `exactOf`: the price `κ` of an exact test; **`allOf`**: one number above all prices of a leaf unit (`wide_all`, `nice_all`).  All are `Slight`.  **`slight_site`**: a slight number is `≤ L^a` for the numbers of a leaf unit; `a` depends on the exponent `b` of the sample.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Little hiding Dense
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono six_le lt_L)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap lg_le_of_lt lg_mono)

variable {W : Truth} {r : Life} {E : Env}

theorem lt_lg (n : ℕ) : n + 2 < 2 ^ lg n := Nat.lt_pow_succ_log_self (by decide) _

/-- The rectangles of one event, for one unit of `S`. -/
def rectsOf (P : Little.Parts) (q : Site) : ℕ := cutUnit P.PS P.PM q.n + 8 * (q.M + 1)

/-- The price of an exact test. -/
def exactOf (P : Little.Parts) (q : Site) : ℕ := P.PR.unit (q.n + (q.S + 1) * (rectsOf P q * q.S)) 0

theorem nice_all (P : Little.Parts) (q : Site) : Nice4 P q (exactOf P q) (rectsOf P q * q.S) := ⟨le_of_eq (by unfold rectsOf; ring), le_rfl⟩

theorem slight_rects (P : Little.Parts) : Slight (rectsOf P) := by
  have k := Slight.const
  have s := Slight.price P.PS
  have m := Slight.price P.PM
  have l : Slight fun q => lg (5 * (q.n + 1) * (P.PS.unit q.n 0 + 1)) := ((Slight.log.add s).add (k 4)).le fun q _ => by
    refine lg_le_of_lt ?_
    have a := lt_lg q.n
    have c : P.PS.unit q.n 0 + 1 ≤ 2 ^ P.PS.unit q.n 0 := Nat.lt_two_pow_self
    generalize P.PS.unit q.n 0 = x at *
    calc 5 * (q.n + 1) * (x + 1) + 2 ≤ 16 * ((q.n + 2) * (x + 1)) := by nlinarith
      _ < 16 * (2 ^ lg q.n * 2 ^ x) := by
        have : (q.n + 2) * (x + 1) < 2 ^ lg q.n * 2 ^ x := Nat.mul_lt_mul_of_lt_of_le a c (by positivity)
        omega
      _ = _ := by rw [pow_add, pow_add]; ring
  exact (((((s.add (k 1)).mul ((((k 2).mul m).add (k 20)).add ((k 3).mul (((k 12).mul l).add (k 13))) |>.add ((k 3).mul (m.add (k 1))))).mul (k 5)).add (.price Log.price₂.1)).add ((k 8).mul (Slight.bins.add (k 1)))).le fun q _ => le_of_eq (by unfold rectsOf cutUnit; ring)

theorem slight_exact (P : Little.Parts) : Slight (exactOf P) := by
  have k := Slight.const
  have l : Slight fun q => lg (q.n + (q.S + 1) * (rectsOf P q * q.S)) := ((((k 2).mul .log).add (slight_rects P)).add (k 1)).le fun q hq => by
    refine lg_le_of_lt ?_
    have a := lt_lg q.n
    have c : rectsOf P q + 1 ≤ 2 ^ rectsOf P q := Nat.lt_two_pow_self
    have sn := hq.bins.2.2
    generalize rectsOf P q = x at *
    have sq : (q.S + 1) * q.S ≤ (q.n + 2) * (q.n + 2) := Nat.mul_le_mul (by omega) (by omega)
    calc q.n + (q.S + 1) * (x * q.S) + 2 = (q.n + 2) + (q.S + 1) * q.S * x := by ring
      _ ≤ (q.n + 2) * (q.n + 2) + (q.n + 2) * (q.n + 2) * x := Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) (Nat.mul_le_mul_right _ sq)
      _ = (q.n + 2) * (q.n + 2) * (x + 1) := by ring
      _ ≤ (2 ^ lg q.n * 2 ^ lg q.n) * 2 ^ x := Nat.mul_le_mul (Nat.mul_le_mul a.le a.le) c
      _ < (2 ^ lg q.n * 2 ^ lg q.n) * 2 ^ x * 2 := by have : 0 < (2 ^ lg q.n * 2 ^ lg q.n) * 2 ^ x := by positivity
                                                      omega
      _ = _ := by rw [pow_add, pow_add, two_mul, pow_add, pow_one]
  exact ((k P.PR.c).mul (l.pow P.PR.e)).le fun q _ => le_of_eq (by unfold exactOf Price.unit; ring)

/-- The price of one event of one term, for one unit of `S`. -/
def gapOf (P : Little.Parts) (q : Site) : ℕ := let R := rectsOf P q + 1; let c := exactOf P q + 1
  (Log.price₂.1).unit q.n 0 + (q.ws.length + 1) + (q.ws.length * (2 * R + 2 * (c * R) + 1) + 1) + (R + c * R)

/-- The price of one command, for one unit of `S`. -/
def actOf (P : Little.Parts) (q : Site) : ℕ := P.step q + q.fan * (4 * q.look + gapOf P q + 1) + 2 * q.fan + 4 +
  ((3 * q.look + (q.ws.length + 1) * (2 * (exactOf P q * (rectsOf P q + 1)) + 1) + 2) * q.fan + 1)

/-- The price of the birth with all weights, for one point. -/
def birthOf (P : Little.Parts) (q : Site) : ℕ := (q.ws.length + 1) + P.birth triangleGood.1 q + (4 * q.fan + 1) + (infoUnit q * (5 * q.fan) + 4 * q.fan + 1) + 3 * (4 * q.fan + 1) + q.look + sizeUnit q + q.fan

/-- **One number above all**. -/
def allOf (P : Little.Parts) (q : Site) : ℕ := exactOf P q + sumGood.1.unit q.n (exactOf P q) + (ordPrice₂ P.PS P.PM).1.unit q.n 0 + q.reads P.PL + 2 * q.M + (2 * q.look + q.ws.length + 2) +
  (2 * ((q.many + 2) * lg q.n + 1) + 2 * (q.many * lg q.n + 1) + 2) + (lg q.n + 1 + q.many) + 8 * (q.M + 1) + 2 * actOf P q + birthOf P q + 2 * sizeUnit q

theorem wide_all (P : Little.Parts) (q : Site) {ω : ℕ} (h : allOf P q ≤ ω) : Wide P q (exactOf P q) ω := by
  unfold allOf at h
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem slight_all (P : Little.Parts) : Slight (allOf P) := by
  have k := Slight.const
  have x := slight_exact P
  have R := (slight_rects P).add (k 1)
  have c := x.add (k 1)
  have w := Slight.draws
  have f := Slight.fan
  have l := Slight.look
  have g : Slight (gapOf P) := (((Slight.price Log.price₂.1).add (w.add (k 1))).add ((w.mul ((((k 2).mul R).add ((k 2).mul (c.mul R))).add (k 1))).add (k 1))).add (R.add (c.mul R))
  have a : Slight (actOf P) := (((P.step_slight.add (f.mul ((((k 4).mul l).add g).add (k 1)))).add ((k 2).mul f)).add (k 4)).add ((((((k 3).mul l).add ((w.add (k 1)).mul (((k 2).mul (x.mul R)).add (k 1)))).add (k 2)).mul f).add (k 1))
  have i : Slight infoUnit := (((((k 12).mul .log).add (k 20)).add l).add w).add (k 2)
  have z : Slight sizeUnit := f.mul ((k 1).add (w.mul ((k 4).mul (Slight.bins.add (k 1)))))
  have b : Slight (birthOf P) := (((((((w.add (k 1)).add (P.birth_slight _)).add (((k 4).mul f).add (k 1))).add (((i.mul ((k 5).mul f)).add ((k 4).mul f)).add (k 1))).add ((k 3).mul (((k 4).mul f).add (k 1)))).add l).add z).add f
  have s : Slight fun q => sumGood.1.unit q.n (exactOf P q) := ((Slight.price sumGood.1).mul c).le fun q _ => le_of_eq (by unfold Price.unit; ring)
  have r : Slight fun q => q.reads P.PL := (((Slight.price P.PL).add ((k 2).mul (.price Log.price₂.1))).add w).add (k 2)
  have m := Slight.many
  have t : Slight fun q => 2 * ((q.many + 2) * lg q.n + 1) + 2 * (q.many * lg q.n + 1) + 2 := (((k 2).mul (((m.add (k 2)).mul .log).add (k 1))).add ((k 2).mul ((m.mul .log).add (k 1)))).add (k 2)
  exact (((((((((((x.add s).add (.price (ordPrice₂ P.PS P.PM).1)).add r).add ((k 2).mul .bins)).add ((((k 2).mul l).add w).add (k 2))).add t).add ((Slight.log.add (k 1)).add m)).add ((k 8).mul (Slight.bins.add (k 1)))).add ((k 2).mul a)).add b).add ((k 2).mul z))

/-! ### Powers of the logarithm -/

/-- **Slight numbers of leaf units are powers of `L(n)`**; the exponent depends on `b`. -/
theorem slight_site {f : Site → ℕ} (hf : Slight f) (b : ℕ) : ∃ a, ∀ {W : Truth} {r : Life} {n H : ℕ}, Alive W ⟨b, n, H⟩ r → f (siteOf r.G) ≤ L n ^ a := by
  obtain ⟨P, k, h⟩ := hf
  -- the draws, the bins, the logarithm
  obtain ⟨d, hd⟩ : ∃ d, d = 16 * (3 * b + 20) := ⟨_, rfl⟩
  refine ⟨P.c + (d + 7) * P.e + (262 + (d + 6)) * k, fun {W r n H} al => ?_⟩
  obtain ⟨S, -⟩ := sit_of al
  obtain ⟨n1, -, n3, n4, -⟩ := site_nums al
  have e : W.n = n := al.ok.size
  have hL : L n = PaperText.Below.bits n := by unfold Curve.Text.L PaperText.Below.bits; rfl
  have hQ : W.Q = d * L n ^ 5 := by rw [al.ok.truth.layers, e, hd, hL]; rfl
  have hM : Sample.bins n = 256 * L n ^ 6 := by rw [hL]; rfl
  rw [e] at n1 n3
  have six := six_le n
  have two : ∀ c, c ≤ L n ^ c := fun c => Curve.Text.const_le n c
  have one : ∀ c, 1 ≤ L n ^ c := fun c => Nat.one_le_pow _ _ (by omega)
  have wQ : W.Q ≤ L n ^ (d + 5) := by rw [hQ, pow_add]; exact Nat.mul_le_mul_right _ (two d)
  have wl : lg (siteOf r.G).n ≤ L n ^ (d + 7) := by
    refine (lg_le_of_lt (k := L n + W.Q) ?_).trans ?_
    · rw [n1, pow_add]
      have a := lt_L n
      have c : W.Q + 1 ≤ 2 ^ W.Q := Nat.lt_two_pow_self
      calc 12 * n + W.Q + 2 < 64 * (n + 2) * (W.Q + 1) := by nlinarith
        _ ≤ _ := Nat.mul_le_mul a c
    · have a : L n ≤ L n ^ (d + 6) := Nat.le_self_pow (by omega) _
      have c : L n ^ (d + 5) ≤ L n ^ (d + 6) := pow_mono n (by omega)
      have : L n ^ (d + 7) = L n ^ (d + 6) * L n := pow_succ _ _
      nlinarith
  have wM : (siteOf r.G).M * ((siteOf r.G).ws.length + 1) ≤ L n ^ (262 + (d + 6)) := by
    rw [pow_add]
    refine Nat.mul_le_mul ?_ ?_
    · rw [n3, hM, show 262 = 256 + 6 by rfl, pow_add]; exact Nat.mul_le_mul_right _ (two 256)
    · rw [n4, List.length_ofFn, pow_succ]
      have := one (d + 5); nlinarith
  refine (h _ S.given.site).trans ?_
  unfold Site.unit Price.unit
  rw [pow_add, pow_add, pow_mul, pow_mul, Nat.zero_add, Nat.mul_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul (two _) (Nat.pow_le_pow_left wl _)) (Nat.pow_le_pow_left wM _)

end RangeLIS.Short.Leaf
