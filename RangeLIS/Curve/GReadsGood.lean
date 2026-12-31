import RangeLIS.Curve.GOther

/-!
# One group: **the reads of H are right** (`readsGood`)

**Paper:** `thm:ordered-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Splits VecGood Vec vecGood)
open RangeLIS.Curve.High (mx First Legs low sumL Ask InOrder)
open RangeLIS.Curve.Pass (Probe)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σ τ α : Type} {N : Nums} {V : View σ τ} {G : Stand σ τ} {Φ : Family} {M : Mat} {n k r q miss κ B : ℕ} {L : List Probe} {C : Call σ τ} {t : ℕ} {Ds : List (CellS σ τ)}

theorem layerF_mono {u l d d' κ : ℕ} (h : d ≤ d') : layerF u l d κ ≤ layerF u l d' κ := by
  have a := runsF_mono (κ := κ) (Nat.succ_le_succ h)
  have b := runsF_mono (κ := κ + 3 * u + 2) (Nat.succ_le_succ h)
  have c : linesF d κ ≤ linesF d' κ := by unfold linesF; gcongr
  simp only [Nat.succ_eq_add_one] at a b
  unfold layerF oneF; omega

theorem pointF_mono {l d d' κ : ℕ} (h : d ≤ d') : pointF l d κ ≤ pointF l d' κ := by
  have a := pointsF_mono (κ := κ) (Nat.succ_le_succ h)
  simp only [Nat.succ_eq_add_one] at a
  unfold pointF; omega

/-- A program sees at most so many numbers of terms: the depth of `byT`. -/
theorem depth_le (hc : Called N G Φ n r L C t Ds) (hl : L.length ≤ 2 * n + 1) : C.g ≤ 2 * (r + 1) + lg n + 2 := by
  obtain ⟨a, b⟩ := hc.short
  refine hc.wide.2.2.trans (Nat.succ_le_succ (DynLIS.CubeBlock.K3.lg_le_of_lt ?_))
  have m : max C.A.size C.O.size ≤ (r + 1) ^ 2 * (2 * n + 1) := by
    refine max_le (a.trans (Nat.mul_le_mul (by nlinarith) hl)) (b.trans (Nat.mul_le_mul (by nlinarith) hl))
  have p : r + 1 < 2 ^ (r + 1) := Nat.lt_two_pow_self
  have s := DynLIS.CubeBlock.K3.lt_two_pow_lg n
  have e : 2 ^ (2 * (r + 1) + lg n + 1) = (2 ^ (r + 1)) ^ 2 * (2 * 2 ^ lg n) := by rw [← pow_mul]; ring
  rw [e]
  calc _ ≤ (r + 1) ^ 2 * (2 * n + 1) + 2 := by omega
    _ ≤ (r + 1) ^ 2 * (2 * n + 3) := by have : 1 ≤ (r + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
    _ < (2 ^ (r + 1)) ^ 2 * (2 * 2 ^ lg n) := by
      refine Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left p.le 2) (by omega) (by positivity)

/-- The fixed part of the price of one unit. -/
def readF (u l κ : ℕ) : ℕ := layerF u l (l + 1) κ + pointF l (l + 1) κ + κ + 9 * l + 60

theorem need_le (hB : Base N V G Φ M n k r q miss κ B) (hc : Called N G Φ n r L C t Ds) (hl : L.length ≤ 2 * n + 1) {u : ℕ} : needF u (lg n) C.d C.g r κ ≤ readF u (lg n) κ * (r + 1) ^ 2 := by
  have a := depth_le hc hl
  have b := layerF_mono (u := u) (l := lg n) (κ := κ) (show C.d ≤ lg n + 1 by rw [hc.d]; exact hB.nums.axis.2)
  have c := pointF_mono (l := lg n) (κ := κ) (show C.d ≤ lg n + 1 by rw [hc.d]; exact hB.nums.axis.2)
  unfold needF readF
  rw [pow_two, ← Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  generalize layerF u (lg n) (lg n + 1) κ = x at *
  generalize pointF (lg n) (lg n + 1) κ = y at *
  have : x + y + κ + 9 * lg n ≤ (x + y + κ + 9 * lg n) * (r + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have e : (x + y + κ + 9 * lg n + 60) * (r + 1) = (x + y + κ + 9 * lg n) * (r + 1) + 60 * r + 60 := by ring
  omega

/-- The number of depths is at least two, so the power of a logarithm pays for small factors. -/
theorem three_le (hB : Base N V G Φ M n k r q miss κ B) : 3 ≤ r + 1 := by
  have a := hB.nums.requests
  have b := hB.nums.small.1
  have : 2 ≤ N.D := by
    by_contra c
    have : N.D ≤ 1 := by omega
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) this
    omega
  omega

theorem room_le (h3 : 3 ≤ r + 1) {H k : ℕ} : roomF r κ B H ≤ (r + 1) ^ 5 * (κ + 1) * (H + k + 1) + (r + 1) ^ 5 * B := by
  have a : 8 ≤ (r + 1) ^ 2 := by nlinarith
  have b : 8 * (r + 1) ^ 3 ≤ (r + 1) ^ 5 := by
    calc _ ≤ (r + 1) ^ 2 * (r + 1) ^ 3 := Nat.mul_le_mul_right _ a
      _ = _ := by ring
  have c : 4 ≤ (r + 1) ^ 5 := by
    have : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  unfold roomF
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right _ b) (by omega)) (Nat.mul_le_mul_right _ c)

/-- The reads with a price `pr` that is large enough. -/
theorem reads_good [Inhabited σ] {P₁ : Price} (h₁ : VecGood Vec.Is P₁) (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {pr : ℕ} (hp : needF (P₁.unit n 0) (lg n) C.d C.g r κ ≤ pr) :
    ∃ I : ℕ → σ → (ℤ → ℤ) → Prop, C.reads.Good (groupOf Φ G M V C) I (roomF r κ B (L.length + (L.map Φ.weight).sum)) pr := by
  have pκ : κ + 1 ≤ pr := by
    refine le_trans ?_ hp
    unfold needF
    exact (by omega : κ + 1 ≤ layerF (P₁.unit n 0) (lg n) C.d κ + pointF (lg n) C.d κ + κ + 9 * C.g + 20).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have rng := (group_ok hB hL hc).range
  have names : ∀ c ∈ (groupOf Φ G M V C).vis, ∀ i, ((groupOf Φ G M V C).box c).a ≤ i → i < ((groupOf Φ G M V C).box c).e → Φ.Name (C.req i).i := fun c h i h1 h2 => by
    obtain ⟨r1, -, r2, -⟩ := rng c h
    exact (ask_at hL hc (V := V) (r1.trans h1) (h2.trans_le r2)).2.1.name
  have key : ∀ c, ∃ I : σ → (ℤ → ℤ) → Prop, c ∈ (groupOf Φ G M V C).vis → (C.reads.old c).Good ((groupOf Φ G M V C).box c).ends ((groupOf Φ G M V C).leg c).C0 pr I ∧
      ∀ i, ((groupOf Φ G M V C).box c).a ≤ i → i < ((groupOf Φ G M V C).box c).e → I (C.reads.start c i).val ((groupOf Φ G M V C).W c i) ∧ (C.reads.start c i).cost ≤ pr := fun c => by
    by_cases h : c ∈ (groupOf Φ G M V C).vis
    · obtain ⟨Y, D, a⟩ := vis_at hc h
      obtain ⟨I, i1, i2⟩ := (hB.view.good D a.mem Y.lay a.lay).old
      refine ⟨I, fun _ => ⟨?_, fun i h1 h2 => ?_⟩⟩
      · rw [a.box, a.leg]
        have : C.reads.old c = Y.lay.old := by simp only [Call.reads, a.at_]
        rw [this]; exact i1.mono (by omega)
      · obtain ⟨j1, j2⟩ := i2 _ (names c h i h1 h2)
        have : C.reads.start c i = (do tick; Y.lay.live (C.req i).i) := by simp only [Call.reads, a.at_]
        rw [this]
        refine ⟨?_, by simp only [cost_bind, cost_tick]; omega⟩
        unfold High.Group.W
        rw [a.box, a.leg]
        rw [val_bind]
        exact j1
    · exact ⟨fun _ _ => True, fun h' => absurd h' h⟩
  choose I hI using key
  -- a read of the first leg
  have ask : ∀ c ∈ (groupOf Φ G M V C).vis, ∀ i, ((groupOf Φ G M V C).box c).a ≤ i → i < ((groupOf Φ G M V C).box c).e → ∀ s0 s1, ((groupOf Φ G M V C).box c).x0 ≤ s0 → s0 ≤ s1 → s1 ≤ ((groupOf Φ G M V C).box c).x1 →
      ∀ p, ((groupOf Φ G M V C).box c).p0 ≤ p → p ≤ ((groupOf Φ G M V C).box c).p1 → (C.firstT c i s0 s1 p).val.1 = (groupOf Φ G M V C).R c i s0 s1 p ∧
        First s0 s1 (fun x => (groupOf Φ G M V C).fh i x + ((groupOf Φ G M V C).leg c).A0 x p) (C.firstT c i s0 s1 p).val.2.1 ∧ (C.firstT c i s0 s1 p).cost ≤ pr := fun c h i h1 h2 s0 s1 x0 s x1 p p0 p1 => by
    obtain ⟨Y, D, a⟩ := vis_at hc h
    have n0 := names c h i h1 h2
    unfold High.Group.R
    rw [a.box] at x0 x1 p0 p1
    rw [a.leg]
    obtain ⟨j1, j2, j3⟩ := (hB.view.good D a.mem Y.lay a.lay).first.ask (C.req i).i p s0 s1 n0 (box_full.2 ⟨⟨s, le_rfl⟩, ⟨x0, x1⟩, p0, p1⟩)
    have : C.firstT c i s0 s1 p = (do tick; Y.lay.first.ask (C.req i).i p s0 s1) := by simp only [Call.firstT, a.at_]
    rw [this]
    simp only [val_bind, cost_bind, cost_tick]
    exact ⟨j1, j2, by omega⟩
  have cx := (group_ok hB hL hc).cellX
  refine ⟨I, ⟨fun c h => (hI c h).1, fun c h => (hI c h).2, fun c h i h1 h2 p p0 p1 => ?_, fun c h i h1 h2 p p0 p1 => ?_, fun c h i h1 h2 s0 s1 x0 s x1 p p0 p1 => ?_, fun qs h => reads_runs h₁ hB hL hc hp h, fun qs h he => reads_sites hB hL hc hp h he, fun qs hs ho => reads_other hB hL hc hp hs ho⟩⟩
  · obtain ⟨j1, -, j3⟩ := ask c h i h1 h2 _ _ le_rfl (cx c h).2.1 le_rfl p p0 p1
    have : C.reads.W c i p = (do let r ← C.firstT c i (C.box c).x0 (C.box c).x1 p; return r.1) := rfl
    rw [this]
    simp only [val_bind, cost_bind, val_pure, cost_pure, Nat.add_zero]
    exact ⟨j1, j3⟩
  · obtain ⟨-, j2, j3⟩ := ask c h i h1 h2 _ _ le_rfl (cx c h).2.1 le_rfl p p0 p1
    have : C.reads.site c i p = (do let r ← C.firstT c i (C.box c).x0 (C.box c).x1 p; return r.2.1) := rfl
    rw [this]
    simp only [val_bind, cost_bind, val_pure, cost_pure, Nat.add_zero]
    exact ⟨j2, j3⟩
  · obtain ⟨j1, -, j3⟩ := ask c h i h1 h2 s0 s1 x0 s x1 p p0 p1
    have : C.reads.R c i s0 s1 p = (do let r ← C.firstT c i s0 s1 p; return r.1) := rfl
    rw [this]
    simp only [val_bind, cost_bind, val_pure, cost_pure, Nat.add_zero]
    exact ⟨j1, j3⟩

/-- **The reads of H are right** (`ReadsGood`). -/
theorem readsGood : ∃ (P : Price) (E : ℕ), ReadsGood P E := by
  obtain ⟨P₁, h₁⟩ := vecGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => readF (P₁.unit n 0) (lg n) κ := by
    unfold readF layerF oneF pointF runsF runF pointsF turnF linesF; cheap
  refine ⟨P, 5, fun σ τ _ N V G Φ M n k r q miss κ B L hB hL hne => ?_⟩
  have hc := called hB hL
  have hl := list_short hB.family hL hne
  have h3 := three_le hB
  have hp : needF (P₁.unit n 0) (lg n) (callT N V L).val.1.d (callT N V L).val.1.g r κ ≤ P.unit n κ * (r + 1) ^ 5 :=
    (need_le hB hc hl).trans (Nat.mul_le_mul (hP n κ) (Nat.pow_le_pow_right (by omega) (by norm_num)))
  obtain ⟨I, hI⟩ := reads_good h₁ hB hL hc hp
  exact ⟨I, _, hI, room_le h3⟩

end RangeLIS.Curve.One
