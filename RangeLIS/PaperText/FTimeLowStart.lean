import RangeLIS.PaperText.FTimeLowStep
import RangeLIS.PaperText.FTimeReal

/-!
# The start of an epoch for a low rectangle, and every sequence of events
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame Start turnS turnS_spec)
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν σ : Type} {n κ W Q : ℕ} {χ : Fin Q → ℕ} {P : Finset Pt} {V : KitInv ρ γ τ ν} {K : Kit ρ γ τ ν} {cov : Frame → List Pt → List Pt → Prop} {D : LowData}

/-- With one source, every piece is on its path. -/
def always (_ : ℕ) (_ : ℤ × ℤ) : Steps Bool := return true

/-- **The start of the epoch**: both routes are built, and `Save`.  `Z` are the points with heights in `(x₁,z₂]`, by slots; those with heights in `(x₁,μ]` are turned for the backward route. -/
def startT (K : Kit ρ γ τ ν) (S : Start σ ρ) (D : LowData) (Z : List Pt) : Steps (TLow ρ γ τ ν) := do
  let f ← buildT K S always D.x₁ D.z₂ D.X D.pathF [(0, (0, D.x₁))] Z
  let Z₁ ← filterL (fun z => decide (z.2 ≤ D.μ)) Z
  let Z₂ ← turnS D.X D.n Z₁
  let b ← buildT K S always (D.n - D.μ) (D.n - D.x₁) D.X D.pathB [(0, turnV D.X D.n (D.X, D.μ))] Z₂
  let none ← toArrayL []
  saveT K D ⟨f, b, none, [], 0⟩

/-- The list for the backward route. -/
theorem turned_points (hD : D.Ok) (hP : OneEach P) : BelowHalf.turn D.X D.n ((D.fwd.points P).filter fun z => decide (z.2 ≤ D.μ)) = D.bwd.points (turn D.X D.n P) := by
  have hends := hD.ends
  have s1 := (points_sorted (D := D.fwd) hP).sublist (List.filter_sublist (p := fun z : Pt => decide (z.2 ≤ D.μ)))
  refine sorted_ext (BelowHalf.sorted_turn _ _ s1) (points_sorted (turn_one hP)) fun c => ?_
  obtain ⟨d, rfl⟩ : ∃ d, turnPt D.X D.n d = c := ⟨turnPt D.X D.n c, by unfold turnPt; ext <;> simp⟩
  have ml : ∀ l : List Pt, turnPt D.X D.n d ∈ BelowHalf.turn D.X D.n l ↔ d ∈ l := fun l => by
    rw [BelowHalf.turn, List.mem_reverse, List.mem_map]
    exact ⟨fun ⟨w, h, e⟩ => by rwa [← turnPt_inj (show turnPt D.X D.n w = turnPt D.X D.n d from e)], fun h => ⟨d, h, rfl⟩⟩
  rw [ml]
  unfold RouteData.points
  rw [List.mem_filter, mem_pl, mem_pl, mem_filter, mem_filter, mem_turn, decide_eq_true_eq]
  change (d ∈ P ∧ D.x₁ < d.2 ∧ d.2 ≤ D.z₂) ∧ d.2 ≤ D.μ ↔ d ∈ P ∧ D.n - D.μ < D.n + 1 - d.2 ∧ D.n + 1 - d.2 ≤ D.n - D.x₁
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, by omega, by omega⟩
  · rintro ⟨a, b, c⟩; exact ⟨⟨a, by omega, by omega⟩, by omega⟩

/-- The price of the start: `Õ(m + (g+1)S)` for the routes, and one `Save`. -/
def startPrice (D : LowData) (κ n W m : ℕ) : ℕ :=
  birthPrice κ 1 D.pathF.length m D.S + birthPrice κ 1 D.pathB.length m D.S + 3 * m + 4 + savePrice κ n D.pathF.length W

theorem startT_spec (H : LowPlan D n) (G : K.Good V cov n D.S κ) (hκ : 2 * lg n + 3 ≤ κ) (hcF : Covers D.fwd χ D.pathF cov) (hcB : Covers D.bwd χ D.pathB cov) (hP : OneEach P)
    (g : D.AllGood χ (D.start χ P) []) (hW : tr P 0 D.X D.x₁ D.μ ≤ W) {S : Start σ ρ} (wF : Static S D.fwd V P κ) (wB : Static S D.bwd V (turn D.X D.n P) κ) :
    let q := startT K S D (D.fwd.points P)
    LowSim D χ V n (D.start χ P) q.val ∧ credit D κ n W (D.start χ P) = 0 ∧ q.cost ≤ startPrice D κ n W (D.fwd.points P).length := by
  have hD := H.ok
  have hS : 1 ≤ D.S := H.fwd.ok.size
  obtain ⟨g1, g2⟩ := g
  have ord : ∀ {R : RouteData 1}, R.Ok → (R.path 0).Pairwise fun L L' => L.2 ≤ L'.2 := fun h => (path_sorted (h.paths 0)).imp le_of_lt
  have kn : ∀ {R : RouteData 1}, Knows R (R.path 0) κ always := fun i L hL => ⟨by rw [Subsingleton.elim i 0]; simp [always, hL], Nat.zero_le _⟩
  have gF : D.fwd.GoodAt χ (D.fwd.start P) P := fun i L hL => by
    have := g1 i L hL
    unfold RouteData.piece at this ⊢
    rwa [show (D.start χ P).f.birth L = P from ite_self _] at this
  obtain ⟨⟨vs, a1, a2⟩, a3⟩ := buildT_spec H.fwd (ord H.fwd.ok) G hκ hcF hP gF wF kn
  obtain ⟨b1, b3⟩ := buildT_spec H.bwd (ord H.bwd.ok) G hκ hcB (turn_one hP) g2 wB kn
  change List.Forall₂ _ _ (buildT K S always D.x₁ D.z₂ D.X D.pathF [(0, (0, D.x₁))] (D.fwd.points P)).val.pieces at a1
  change List.Forall₂ _ _ (buildT K S always D.x₁ D.z₂ D.X D.pathF [(0, (0, D.x₁))] (D.fwd.points P)).val.lines at a2
  change (buildT K S always D.x₁ D.z₂ D.X D.pathF [(0, (0, D.x₁))] (D.fwd.points P)).cost ≤ birthPrice κ 1 _ _ D.S at a3
  change RouteSim _ _ _ _ _ (buildT K S always (D.n - D.μ) (D.n - D.x₁) D.X D.pathB [(0, turnV D.X D.n (D.X, D.μ))] (D.bwd.points (turn D.X D.n P))).val at b1
  change (buildT K S always (D.n - D.μ) (D.n - D.x₁) D.X D.pathB [(0, turnV D.X D.n (D.X, D.μ))] (D.bwd.points (turn D.X D.n P))).cost ≤ birthPrice κ 1 _ _ D.S at b3
  set f := buildT K S always D.x₁ D.z₂ D.X D.pathF [(0, (0, D.x₁))] (D.fwd.points P) with hf
  set b := buildT K S always (D.n - D.μ) (D.n - D.x₁) D.X D.pathB [(0, turnV D.X D.n (D.X, D.μ))] (D.bwd.points (turn D.X D.n P)) with hb
  set st0 : LowSt := ⟨P, D.fwd.start P, D.bwd.start (turn D.X D.n P), [], []⟩ with hst0
  set L0 : TLow ρ γ τ ν := ⟨f.val, b.val, #[], [], 0⟩ with hL0
  obtain ⟨s1, s2⟩ := saveT_spec (st := st0) (L := L0) (W := W) (vs := vs) (χ := χ) H G hκ hcF hP rfl (fun L => Nat.zero_le _) g1 hW b1 a1 a2
  have tp := turned_points hD hP
  obtain ⟨t1, t2⟩ := turnS_spec D.X D.n ((D.fwd.points P).filter fun z => decide (z.2 ≤ D.μ))
  rw [tp] at t1
  have len : ((D.fwd.points P).filter fun z => decide (z.2 ≤ D.μ)).length ≤ (D.fwd.points P).length := List.length_filter_le _ _
  have t2' : (turnS D.X D.n ((D.fwd.points P).filter fun z => decide (z.2 ≤ D.μ))).cost ≤ 2 * (D.fwd.points P).length + 2 :=
    t2.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 len) 2)
  have len2 : (D.bwd.points (turn D.X D.n P)).length ≤ (D.fwd.points P).length := by
    rw [← tp, BelowHalf.turn, List.length_reverse, List.length_map]; exact len
  intro q
  have ev : q.val = (saveT K D L0).val := by simp only [q, startT, val_bind, val_filterL, val_toArrayL, t1, ← hf, ← hb, ← hL0]
  have ec : q.cost = f.cost + (((D.fwd.points P).length + 1) + ((turnS D.X D.n ((D.fwd.points P).filter fun z => decide (z.2 ≤ D.μ))).cost + (b.cost + (1 + (saveT K D L0).cost)))) := by
    simp only [q, startT, cost_bind, val_filterL, cost_filterL, val_toArrayL, cost_toArrayL, List.length_nil, Nat.zero_add, t1, ← hf, ← hb, ← hL0]
  obtain ⟨vs₁, w1, w2, w3⟩ := s1.now
  rw [ev, ec]
  refine ⟨⟨⟨P, LowData.start_inv hD hP g1⟩, s1.bwd, ⟨P, vs₁, vs₁, w1, w2, w3, by rw [s1.log]; exact .nil⟩, s1.first, s1.size, by rw [s1.count, s1.log]; exact ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · have e1 : ages D.pathF (D.start χ P).f.age = 0 := by
      have : (D.start χ P).f.age = fun _ => 0 := funext fun L => ite_self _
      rw [this]; simp [ages]
    have e2 : ages D.pathB (D.start χ P).b.age = 0 := by
      have : (D.start χ P).b.age = fun _ => 0 := rfl
      rw [this]; simp [ages]
    have e3 : (D.start χ P).log = [] := rfl
    unfold credit; rw [e1, e2, e3]; rfl
  · have e0 : ages D.pathF st0.f.age = 0 := by
      have : st0.f.age = fun _ => 0 := rfl
      rw [this]; simp [ages]
    rw [e0, Nat.mul_zero, Nat.zero_add] at s2
    have s3 := (Nat.le_add_right _ _).trans s2
    have mono : birthPrice κ 1 D.pathB.length (D.bwd.points (turn D.X D.n P)).length D.S ≤ birthPrice κ 1 D.pathB.length (D.fwd.points P).length D.S := by
      unfold birthPrice; exact Nat.mul_le_mul_left _ (by omega)
    have b3' : b.cost ≤ birthPrice κ 1 D.pathB.length (D.bwd.points (turn D.X D.n P)).length D.S := b3
    have a3' : f.cost ≤ birthPrice κ 1 D.pathF.length (D.fwd.points P).length D.S := a3
    unfold startPrice
    omega

/-- **Every sequence of events since the start of the epoch.** -/
theorem runL_spec (H : LowPlan D n) (G : K.Good V cov n D.S κ) (hκ : 2 * lg n + 3 ≤ κ) (hcF : Covers D.fwd χ D.pathF cov) (hcB : Covers D.bwd χ D.pathB cov) :
    ∀ {es : List Ev} {st : LowSt} {L : TLow ρ γ τ ν}, LowSim D χ V n st L → OkRun st.P es → D.AllGood χ st es → (∀ e ∈ es, 0 < e.c.1 ∧ e.c.1 ≤ D.X) → tr st.P 0 D.X D.x₁ D.μ + es.length ≤ W →
    let q := runL K D L es
    LowSim D χ V n (D.run χ st es) q.val ∧ q.cost + credit D κ n W (D.run χ st es) ≤ credit D κ n W st + 1 + (es.map fun e => (if D.fwd.inRange e then lowPrice D κ n W else 0) + 1).sum
  | [], st, L, h, _, _, _, _ => ⟨h, by simp [runL, LowData.run]; omega⟩
  | e :: es, st, L, h, ok, good, hs, hW => by
    rw [List.length_cons] at hW
    have h1 : tr (e.app st.P) 0 D.X D.x₁ D.μ ≤ tr st.P 0 D.X D.x₁ D.μ + 1 := ch_app_le e st.P (0, D.x₁) (D.X, D.μ)
    obtain ⟨a1, a2⟩ := eventL_spec (W := W) H G hκ hcF hcB h ok.1 (hs e List.mem_cons_self) good (by omega)
    have P' := LowData.step_P (D := D) (χ := χ) st e
    obtain ⟨b1, b2⟩ := runL_spec H G hκ hcF hcB (es := es) a1 (by rw [P']; exact ok.2) good.2.2.2.2 (fun e he => hs e (List.mem_cons_of_mem _ he)) (by rw [P']; omega)
    intro q
    have ev : q.val = (runL K D (eventL K D L e).val es).val := by simp only [q, runL, val_bind]
    have ec : q.cost = 1 + ((eventL K D L e).cost + (runL K D (eventL K D L e).val es).cost) := by simp only [q, runL, cost_bind, cost_tick]
    rw [ev, ec, List.map_cons, List.sum_cons]
    refine ⟨b1, ?_⟩
    change _ + credit D κ n W (D.run χ (D.step χ st e) es) ≤ _
    omega

end RangeLIS.PaperText.Below
