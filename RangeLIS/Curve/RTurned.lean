import RangeLIS.Curve.RStripe

/-!
# R4, the temporary transpose is a right start of a live maximum

**Paper:** `lem:renew`.

* `live_solver`: a live maximum of paper 2 is an old optimizer in the sense of R3: "It gives the temporary shifts of R3."
* `turned_good`: "All these initial data are direct from the old optimizer."  Weights `-G`, maxima `-h` with `h = b + e`, slack zero, witness the old least winner.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Sits Up)
open RangeLIS.BelowHalf.Store (Cold Vec VecGood Cold.Reads Cold.Mins)
open RangeLIS.BelowHalf.Dual (Base Roots Is ReadsMat LiveGood ask start)
open DynLIS.CubeOuter (Price lg)

variable {n κ : ℕ} {P₁ P₂ : Price}

/-- **A live maximum is an old optimizer.** -/
theorem live_solver (h₂ : LiveGood P₂) {B : Base} {S : Shape} {M₀ M : Mat} {b₀ G₀ g₀ u₀ : ℤ → ℤ} (hB : B.Good κ S M₀ b₀ G₀ g₀ u₀) (h1 : B.hi - B.lo ≤ n) (h2 : B.x1 - B.x0 ≤ n)
    {m : ℤ → ℤ → Steps ℤ} (hm : ReadsMat m κ S M) : (live B m).Good S M (P₂.unit n κ) fun R w => ∃ G, Is B S b₀ G₀ g₀ u₀ R M w G := by
  have key := (h₂ n κ B S M₀ b₀ G₀ g₀ u₀ hB h1 h2).2
  constructor
  · rintro R w G ⟨G₁, h⟩ hG j hj
    obtain ⟨a1, a2, a3, a4⟩ := (key R M w G₁ m h hm).1 j hj
    have e : G₁ j = G j := by
      obtain ⟨p, f, e⟩ := hG.hit j hj
      obtain ⟨q, f', e'⟩ := h.top.hit j hj
      have := hG.le q j f'
      have := h.top.le p j f
      omega
    have e' : {z | Wins S w M G₁ z j} = {z | Wins S w M G z j} := by ext z; simp only [Set.mem_setOf_eq, Wins, e]
    rw [e'] at a2 a3
    exact ⟨a1.trans e, a2, a3, a4⟩
  · rintro R w ⟨G₁, h⟩ up v v'
    obtain ⟨a1, -, a2⟩ := (key R M w G₁ m h hm).2.1 up v v'
    exact ⟨⟨_, a1⟩, by simpa only [live, cost_bind, cost_pure, Nat.add_zero] using a2⟩

/-- **The start of the temporary transpose.** -/
theorem turned_good (h₁ : VecGood Vec.Is P₁) (h₂ : LiveGood P₂) {B : Base} {M₀ M : Mat} {b₀ G₀ g₀ u₀ b G : ℤ → ℤ} (hB : B.Good κ (full B.lo B.hi B.x0 B.x1) M₀ b₀ G₀ g₀ u₀)
    (h1 : B.hi - B.lo ≤ n) (h2 : B.x1 - B.x0 ≤ n) {R : Roots} (hR : Is B (full B.lo B.hi B.x0 B.x1) b₀ G₀ g₀ u₀ R M b G) {m : ℤ → ℤ → Steps ℤ}
    (hm : ReadsMat m κ (full B.lo B.hi B.x0 B.x1) M) :
    ∃ (h u' : ℤ → ℤ), (turned B m R).Good (2 * P₁.unit n κ + P₂.unit n κ + κ) (full B.x0 B.x1 B.lo B.hi) (flip M) (fun j => -G j) (fun p => -h p) (fun _ => 0) u' ∧
      (∀ p, B.lo ≤ p → p ≤ B.hi → h p = b p + (R.z.get B.z p).val) ∧ ∀ p j, B.lo ≤ p → p ≤ B.hi → Sits (full B.lo B.hi B.x0 B.x1) M G p j → h p = G j - M p j := by
  have hlo : B.lo ≤ B.hi := hB.some
  have hx : B.x0 ≤ B.x1 := by have := hB.good.full B.lo (row_full.2 ⟨le_rfl, hlo⟩); simp only [full] at this; omega
  have reads := (h₂ n κ B _ M₀ b₀ G₀ g₀ u₀ hB h1 h2).2 R M b G m hR hm |>.1
  obtain ⟨u, U1, U2, U3⟩ := hR.rootU
  obtain ⟨g, Z1, Z2⟩ := hR.rootZ
  have hu : ∀ p, B.lo ≤ p → p ≤ B.hi → Sits (full B.lo B.hi B.x0 B.x1) M G p (u p) := fun p a b => U2 p (row_full.2 ⟨a, b⟩)
  have gB : ∀ p, B.lo ≤ p → p ≤ B.hi → (R.b.get B.b p).val = b p ∧ (R.b.get B.b p).cost ≤ P₁.unit n κ :=
    ((h₁ n κ B.lo B.hi B.b b₀ hlo h1 hB.coldB).2 False R.b b (fun h => h.elim) hR.rootB).1
  have gG : ∀ j, B.x0 ≤ j → j ≤ B.x1 → (R.G.get B.G j).val = G j ∧ (R.G.get B.G j).cost ≤ P₁.unit n κ :=
    ((h₁ n κ B.x0 B.x1 B.G G₀ hx h2 hB.coldG).2 False R.G G (fun h => h.elim) hR.rootG).1
  have gZ : ∀ p, B.lo ≤ p → p ≤ B.hi → (R.z.get B.z p).val = g p ∧ (R.z.get B.z p).cost ≤ P₁.unit n κ :=
    ((h₁ n κ B.lo B.hi B.z g₀ hlo h1 hB.coldZ.1).2 True R.z g (fun _ => hB.coldZ.2) Z1).1
  have hval : ∀ p, B.lo ≤ p → p ≤ B.hi → G (u p) - M p (u p) = b p + g p := fun p a c => by have := Z2 p (u p) (hu p a c); omega
  obtain ⟨V1, V2⟩ := second_view hlo hx hR.top hu
  have least : ∀ j, B.x0 ≤ j ∧ j ≤ B.x1 → Extreme false {p | Wins (full B.lo B.hi B.x0 B.x1) b M G p j} (ask B m R j).val.2.1 := fun j hj => (reads j (col_full.2 hj)).2.1
  have sit : ∀ j, B.x0 ≤ j ∧ j ≤ B.x1 → Sits (full B.x0 B.x1 B.lo B.hi) (flip M) (fun p => -(G (u p) - M p (u p))) j (ask B m R j).val.2.1 := fun j hj => V2 _ _ (least j hj).1
  refine ⟨fun p => G (u p) - M p (u p), fun j => (ask B m R j).val.2.1, ?_, fun p a c => ?_, fun p j a c hj => ?_⟩
  · refine ⟨rfl, hx, rfl, full_good hlo, fun z _ => ⟨rfl, Nat.zero_le _⟩, rising_flip hR.rising, V1, ⟨fun j a c => ?_, fun j a c => ?_, fun _ _ _ _ _ => Nat.zero_le _⟩,
      ⟨fun p a c => ?_, fun p a c => ?_, fun _ _ _ _ _ => Nat.zero_le _⟩, ⟨fun j a c => rfl, fun j a c => ?_, fun _ _ _ _ _ => Nat.zero_le _⟩,
      ⟨⟨fun _ _ _ => rfl, fun _ _ _ => Nat.zero_le _, fun _ _ _ _ _ => Nat.zero_le _⟩, zero_mins⟩, fun j p s => ?_, fun j hj => sit j (row_full.1 hj), fun i j hi hj hij => ?_⟩
    · have := (gG j a c).1
      show -(R.G.get B.G j).val = _
      rw [this]
    · have := (gG j a c).2
      show (R.G.get B.G j).cost + 0 ≤ _
      omega
    · show -((R.b.get B.b p).val + (R.z.get B.z p).val) = _
      rw [(gB p a c).1, (gZ p a c).1]; exact congrArg Neg.neg (hval p a c).symm
    · have := (gB p a c).2
      have := (gZ p a c).2
      show (R.b.get B.b p).cost + ((R.z.get B.z p).cost + 0) ≤ _
      omega
    · have := (reads j (col_full.2 ⟨a, c⟩)).2.2.2
      show (ask B m R j).cost + 0 ≤ _
      omega
    · -- the slack is zero
      have hj := (feas_full.1 s.1).1
      have a1 := s.2 _ (sit j hj).1
      have a2 := (sit j hj).2 p s.1
      have w := (least j hj).1
      have f := (feas_full.1 w.1).1
      have a3 := hval _ f.1 f.2
      have a4 := hR.top.le (ask B m R j).val.2.1 (u (ask B m R j).val.2.1) (hu _ f.1 f.2).1
      have a5 := (hu _ f.1 f.2).2 j w.1
      have a6 := w.2
      simp only [flip] at a1 a2 ⊢
      omega
    · have hi := row_full.1 hi
      have hj := row_full.1 hj
      exact extreme_up hx hR.rising hR.top hij (least i hi) (least j hj)
  · simp only [(gZ p a c).1]; exact hval p a c
  · have a1 := hj.2 (u p) (hu p a c).1
    have a2 := (hu p a c).2 j hj.1
    simp only; omega

end RangeLIS.Curve
