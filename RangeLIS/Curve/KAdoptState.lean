import RangeLIS.Curve.KAdoptFinal
import RangeLIS.Curve.PCellHitFlank

/-!
# D4, one adoption: a flank with one more version

**Paper:** `lem:high-step`.

* `Own.score`: the direct profiles of all versions give the scores at all cuts of a way, at the price of one read at the birth, two searches and one stripe.
* `Own.push`: the new version (`movesT`) keeps `Flank.Own`; "all older versions stay readable".
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.BelowHalf.Store (Table tableGood vecGood)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D κ P : ℕ} {F : Flank A} {T T' : ℕ → ℕ} {N : Num}

/-- The cuts of a way. -/
def Flank.cuts (F : Flank A) (i : ℤ) : List ℤ := (F.at_ i).1 :: (F.net.route i).map Role.y

theorem Flank.cuts_length (F : Flank A) (i : ℤ) : (F.cuts i).length = (F.net.route i).length + 1 := by unfold Flank.cuts; rw [List.length_cons, List.length_map]

/-- What `Flank.Own.ways` says of the array. -/
theorem cuts_array {w : Trail} {C : List ℤ} (h : w.cuts.toList = C) : w.cuts.size = C.length ∧ (∀ k, w.cuts.getD k 0 = C.getD k 0) ∧ ∀ (k : ℕ) (c : ℤ), w.cuts[k]? = some c → k < C.length ∧ C.getD k 0 = c := by
  subst h
  refine ⟨by simp, fun k => by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD], fun k c h => ⟨by have := (Array.getElem?_eq_some_iff.1 h).1; simpa using this, ?_⟩⟩
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, h]; rfl

/-- The cuts of a way go to the east, up to the end of the span. -/
theorem Flank.Good.cuts_up (h : F.Good Z W p k κ₀ B fan T D) (hW : W.Ok B) {i : ℤ} (hi : F.n₀ ≤ i ∧ i ≤ F.n₁) : (∀ k k', k ≤ k' → k' < (F.cuts i).length → (F.cuts i).getD k 0 ≤ (F.cuts i).getD k' 0) ∧ (F.cuts i).getD ((F.cuts i).length - 1) 0 = F.J.b := by
  have li : Net.Linked (F.at_ i).1 (F.net.route i) F.J.b := (h.net hW (le_refl D)).route i hi.1 hi.2
  obtain ⟨c1, c2⟩ := linked_cut li
  refine ⟨fun k k' h1 h2 => ?_, by rw [F.cuts_length, Nat.add_sub_cancel]; exact c2⟩
  rw [F.cuts_length] at h2
  induction k', h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    obtain ⟨a, b, c⟩ := c1 j _ (List.getElem?_eq_getElem (by omega))
    refine (ih (by omega)).trans ?_
    show ((F.at_ i).1 :: (F.net.route i).map Role.y).getD j 0 ≤ ((F.at_ i).1 :: (F.net.route i).map Role.y).getD (j + 1) 0
    rw [a, b]; exact c

/-- A bound for the number of cuts, with room for the tables. -/
def roomy (B n : ℕ) : ℕ := (B + 10) * (n + 1)

theorem Flank.Good.cuts_few (h : F.Good Z W p k κ₀ B fan T D) (hf : fan ≤ W.n) (i : ℤ) : (F.cuts i).length ≤ roomy B W.n := by
  have a := Pass.Nest.route_length F.net h.below.1 i
  have b := h.sizes.2
  have c : F.m * fan ≤ (B + 1) * W.n := Nat.mul_le_mul h.sizes.1.2 hf
  have d : roomy B W.n = (B + 1) * W.n + 9 * W.n + B + 10 := by unfold roomy; ring
  rw [F.cuts_length]; omega

theorem le_roomy (B n : ℕ) : n ≤ roomy B n := by unfold roomy; nlinarith [Nat.zero_le (B * n)]

/-- The price of a score. -/
def scoreC (B n κ : ℕ) : ℕ := κ + 2 * Log.price.1.unit n 0 + gainC (roomy B n)

set_option maxHeartbeats 1000000 in
/-- **The direct profiles are the scores**, in every version of a flank `F'` with the ways of `F`. -/
theorem Own.score {F' : Flank A} (h : F.Good Z W p k κ₀ B fan T D) (hW : W.Ok B) (hf : fan ≤ W.n) (same : F'.J = F.J ∧ F'.at_ = F.at_ ∧ (F'.n₀ = F.n₀ ∧ F'.n₁ = F.n₁)) (net : ∀ i, F'.net.route i = F.net.route i) (o : F'.Own W N P T' κ) :
    ∀ m ≤ F'.log.size, ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → ∀ c ∈ F.cuts i, ∀ x, (F.at_ i).2 ≤ x → x ≤ F.J.e → (F'.scoreT (T' m) c i x).val = F'.kept W (T' m) c i x ∧ (F'.scoreT (T' m) c i x).cost ≤ scoreC B W.n κ := by
  intro m hm i i1 i2 c hc x x1 x2
  obtain ⟨sJ, sa, sn₀, sn₁⟩ := same
  obtain ⟨ver, lo, pr⟩ := o.prof
  obtain ⟨G, g1, g2⟩ := pr m hm
  have w := o.ways i (by omega) (by omega)
  have w2 : (F'.way i).cuts.toList = F.cuts i := by rw [w.2, net, sa]; rfl
  obtain ⟨a1, a2, -⟩ := cuts_array w2
  have up := (h.cuts_up hW ⟨i1, i2⟩).1
  have lab := h.labels i i1 i2
  have pl := h.place.1.labels
  have rm := le_roomy B W.n
  have hs := h.cuts_few hf i
  have nm := h.names.2
  have rm' : (W.n : ℤ) ≤ roomy B W.n := by exact_mod_cast rm
  have cm : c ∈ (F'.way i).cuts.toList := by rw [w2]; exact hc
  have y1 : (F'.at_ i).2 ≤ x := by rw [sa]; exact x1
  have y2 : x ≤ F'.J.e := by rw [sJ]; exact x2
  have ba := o.base i (by omega) (by omega) c cm x y1 y2
  have pk : ProfOk F' W (T' m) i (G i) := g2 i (by omega) (by omega)
  have e1 : F'.J.e - F'.J.d ≤ roomy B W.n := by rw [sJ]; omega
  have e2 : F'.n₁ - F'.n₀ ≤ roomy B W.n := by omega
  have e3 : (F'.way i).cuts.size ≤ roomy B W.n := by rw [a1]; exact hs
  have e4 : F'.J.d ≤ (F'.at_ i).2 := by rw [sJ, sa]; exact lab.2.1
  have e5 : ∀ k k', k ≤ k' → k' < (F'.way i).cuts.size → (F'.way i).cuts.getD k 0 ≤ (F'.way i).cuts.getD k' 0 := fun k k' h1 h2 => by
    rw [a2, a2]; exact up k k' h1 (by rw [← a1]; exact h2)
  have ga := gain_spec (v := ver m) e1 e2 g1 ⟨by omega, by omega⟩ pk e3 e5 cm e4 ⟨y1, y2⟩
  obtain ⟨l1, l2⟩ := lo.at_date hm
  unfold scoreC
  simp only [Flank.scoreT, val_bind, cost_bind, l1, val_pure, cost_pure]
  exact ⟨by rw [ba.1, ga.1]; ring, by have := ba.2; have := ga.2; omega⟩

/-- **One more version.** -/
theorem Own.push (o : F.Own W N P T κ) (hs : F.log.size + 1 ≤ W.n) (mono : StrictMono T') (hT : ∀ m ≤ F.log.size, T' m = T m) (hD : T' (F.log.size + 1) = D) {y : Ver} {G : ℤ → Option (Array Stripe)} (hG : Table.Is F.n₀ F.n₁ y.prof G) (hP : ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → ProfOk F W D i (G i))
    (Q : Table (Kid A)) : let F' : Flank A := { F with log := (F.log.push D y).val, kids := Q }
    F'.Own W N P T' κ ∧ F'.log.size = F.log.size + 1 ∧ (∃ ver, F'.log.Is W.n T' ver) ∧ (F.log.push D y).cost ≤ Log.price.1.unit W.n 0 := by
  intro F'
  obtain ⟨ver, lo, pr⟩ := o.prof
  have lo' : F.log.Is W.n T' ver := lo.congr mono hT fun _ _ => rfl
  obtain ⟨ver', p1, p2, p3, p4, p5⟩ := lo'.pushed (by omega) hD y
  refine ⟨⟨o.wide, o.start, o.ways, o.base, ver', p1, fun m hm => ?_⟩, p2, ⟨ver', p1⟩, p5⟩
  have hm : m ≤ F.log.size + 1 := hm.trans p2.le
  by_cases c : m = F.log.size + 1
  · subst c
    refine ⟨G, by rw [p4]; exact hG, fun i i1 i2 => ?_⟩
    obtain ⟨Q, q1, q2, q3⟩ := hP i i1 i2
    refine ⟨Q, q1, q2, ?_⟩
    rw [hD]; exact q3
  · obtain ⟨G', g1, g2⟩ := pr m (by omega)
    refine ⟨G', by rw [p3 m (by omega)]; exact g1, ?_⟩
    rw [hT m (by omega)]; exact g2

end RangeLIS.Curve.Ind.Tall
