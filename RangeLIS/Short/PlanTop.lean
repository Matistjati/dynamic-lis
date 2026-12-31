import RangeLIS.Short.ClaimsRoot

/-!
# Short proof, composition 1: from the outermost program to limits that are never reached

**Paper:** `sec:epochs`, `sec:limits`, `lem:assignments`.

The frame of the finished proof (file, epochs, tape, limits, adversary: `Curve/ETop*.lean`, `Curve/KAboveTime.lean`) works for every `Maker`.  `Outer.maker` makes one from an `Outer`: the door has a single term with direct reads.
**`outer_ready`**: `Outer.Good` gives `Ready`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open DynLIS.CubeOuter (lg)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Top
open RangeLIS.Curve.Above (aboveR aboveQ)
open RangeLIS.BelowHalf.Guard (stopS_enough)

/-- An outermost program as a `Maker` of the frame.  Only `birth`, events and the door are ever used. -/
def Outer.maker (A : Outer) : Maker where
  State := A.State
  Cap := Unit
  birth := A.birth
  act _ s D c := match c with
    | .event v => A.event s D v
    | _ => return s
  test _ _ _ _ := return []
  desk q _ π t := noMaker.desk q () π t
  capture _ _ := return ()
  block _ := noMaker.block ()
  door s _ := ⟨fun _ _ => return (⟨0, ⟨0, 0, 0, 0⟩⟩, .direct), fun _ x z => A.ask s x z, fun _ _ => return [], fun _ => return [], fun _ _ _ _ => return none, fun _ _ _ _ => return [], fun _ _ _ => return [], fun _ _ _ => return []⟩

variable (A : Outer) {W : Truth} {E k : ℕ}

theorem script_at (hk : (k + 1) * E ≤ W.es.length) {i : ℕ} (hi : i < E) : ∃ v, W.es[k * E + i]? = some v ∧ (rootScript A.maker W E k).cs[i]? = some (k * E + i + 1, .event v) := by
  rw [Nat.succ_mul] at hk
  have h : k * E + i < W.es.length := by omega
  refine ⟨W.es[k * E + i], List.getElem?_eq_getElem h, ?_⟩
  have := script_cmd A.maker (W := W) (E := E) (D := k * E + i) (by omega) (List.getElem?_eq_getElem h)
  have e1 : (k * E + i) / E = k := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi]; rfl
  have e2 : (k * E + i) % E = i := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  rwa [e1, e2] at this

theorem play_run (hk : (k + 1) * E ≤ W.es.length) : ∀ i ≤ E, (rootScript A.maker W E k).play W.seed i = A.run W E k i
  | 0, _ => rfl
  | i + 1, hi => by
    obtain ⟨v, h1, h2⟩ := script_at A hk (show i < E by omega)
    have ih := play_run hk i (by omega)
    simp only [Script.play, Outer.run, h1, h2, ih]
    rfl

theorem price_run (hk : (k + 1) * E ≤ W.es.length) {i : ℕ} (hi : i < E) : (rootScript A.maker W E k).price W.seed i = A.price W E k i := by
  obtain ⟨v, h1, h2⟩ := script_at A hk hi
  simp only [Script.price, Outer.price, h1, h2, play_run A hk i hi.le]
  rfl

theorem build_run : buildC A.maker W E k = W.X + 1 + (A.birth W.seed (rootPlace W (k * E)) (ptsOf W (rootPlace W (k * E)) (k * E))).cost := rfl

variable {A} {b n S T Q N : ℕ}

theorem R_pos (hS : 1 ≤ S) (hn : 1 ≤ n) : 1 ≤ aboveR n S :=
  Nat.one_le_ceil_iff.2 (div_pos (by exact_mod_cast hn) (by have : (0 : ℝ) < S := by exact_mod_cast hS
                                                            positivity))

theorem R_grid (hS : 1 ≤ S) : n ≤ S * (S * aboveR n S) := by
  have s0 : (0 : ℝ) < (S : ℝ) ^ 2 := by have : (0 : ℝ) < S := by exact_mod_cast hS
                                        positivity
  have h := (div_le_iff₀ s0).1 (Nat.le_ceil ((n : ℝ) / (S : ℝ) ^ 2))
  have : (n : ℝ) ≤ ((S * (S * aboveR n S) : ℕ) : ℝ) := by push_cast; unfold aboveR; nlinarith
  exact_mod_cast this

/-- All events of `D` events: complete epochs and a part. -/
theorem events_sum (hE : 1 ≤ E) (f : ℕ → ℕ → ℕ) (c : ℕ) : ∀ q r, r ≤ E → (∀ k ≤ q, ∀ N ≤ E, (k < q ∨ N ≤ r) → ∑ i ∈ Finset.range N, f k i ≤ c * N) →
    ∑ t ∈ Finset.range (q * E + r), f (t / E) (t % E) ≤ c * (q * E + r) := by
  have one : ∀ q r, r ≤ E → ∑ i ∈ Finset.range r, f ((q * E + i) / E) ((q * E + i) % E) = ∑ i ∈ Finset.range r, f q i := fun q r hr =>
    Finset.sum_congr rfl fun i hi => by
      have hi := Finset.mem_range.1 hi
      rw [Nat.mul_comm q E, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; rfl
  intro q
  induction q with
  | zero =>
    intro r hr h
    have := one 0 r hr
    simp only [Nat.zero_mul, Nat.zero_add] at this ⊢
    rw [this]; exact h 0 le_rfl r hr (Or.inr le_rfl)
  | succ q ih =>
    intro r hr h
    rw [Finset.sum_range_add, one (q + 1) r hr]
    have h1 := ih E le_rfl fun k hk N hN _ => h k (by omega) N hN (Or.inl (by omega))
    have h2 := h (q + 1) le_rfl r hr (Or.inr le_rfl)
    rw [Nat.succ_mul]
    calc _ ≤ c * (q * E + E) + c * r := Nat.add_le_add h1 h2
      _ = _ := by ring

/-- **The limits are never reached** if the outermost program keeps its contract. -/
theorem outer_ready (H : A.Good b n S T Q) (hS : 1 ≤ S) (hn : 1 ≤ n) (hW : W.Ok b) (hWn : W.n = n) (hN : (N + 1) * (S * aboveR n S) ≤ W.es.length)
    {cap : Caps} (hE : cap.E = S * aboveR n S) (hV : (3 * T + 260 * lg n ^ 2) * n ≤ cap.V) (hU : (40 * T + 260) * lg n ^ 2 * S ≤ cap.U) (hQ : Q ≤ cap.Q) (hSn : S * aboveR n S * S ≤ 2 * n) :
    Ready A.maker cap W b N (20 * lg n ^ 2) := by
  have l1 : 1 ≤ lg n ^ 2 := Nat.pow_pos (Nat.succ_pos _)
  have nE := R_grid (n := n) hS
  have E1 : 1 ≤ S * aboveR n S := Nat.mul_pos hS (R_pos hS hn)
  obtain ⟨E, qE⟩ : ∃ E, E = S * aboveR n S := ⟨_, rfl⟩
  have X1 : W.X + 1 ≤ 13 * n := by have := hW.pos.2; rw [hWn] at this; omega
  have ln : n ≤ lg n ^ 2 * n := Nat.le_mul_of_pos_left _ l1
  obtain ⟨h1, h2, h3⟩ := H
  rw [← qE] at h1 h2 h3 hE nE E1 hN hSn
  have full : ∀ k ≤ N, (k + 1) * E ≤ W.es.length := fun k hk => (Nat.mul_le_mul_right _ (by omega)).trans hN
  have bd : ∀ k ≤ N, buildC A.maker W E k ≤ (T + 13) * n := fun k hk => by
    rw [build_run]; have := h1 W hW hWn k (full k hk); rw [Nat.add_mul]; omega
  have pr : ∀ k ≤ N, ∀ M ≤ E, ∑ i ∈ Finset.range M, (rootScript A.maker W E k).price W.seed i ≤ T * S * M := fun k hk M hM => by
    rw [Finset.sum_congr rfl fun i hi => price_run A (full k hk) ((Finset.mem_range.1 hi).trans_le hM)]
    exact (h2 W hW hWn k (full k hk) M hM).trans_eq (by ring)
  refine ⟨⟨hW, by omega, by rw [hE]; exact hN, fun k hk => ?_⟩, fun D m hD hDM => ?_, fun D m hDM F hF x j x0 xj jn => ?_⟩
  · rw [hE]
    have a := bd k hk
    have c := pr k hk E le_rfl
    have e : T * S * E ≤ 2 * (T * n) := by
      calc T * S * E = T * (E * S) := by ring
        _ ≤ T * (2 * n) := Nat.mul_le_mul_left _ hSn
        _ = _ := by ring
    rw [Nat.add_mul] at a hV
    have e1 : 3 * T * n = 3 * (T * n) := by ring
    have e2 : 260 * lg n ^ 2 * n = 260 * (lg n ^ 2 * n) := by ring
    omega
  · rw [hE] at hDM ⊢
    obtain ⟨q, hq⟩ : ∃ q, q = D / E := ⟨_, rfl⟩
    have b1 : ∑ k ∈ Finset.range (D / E + 1), buildC A.maker W E k ≤ (D / E + 1) * ((T + 13) * n) :=
      (Finset.sum_le_card_nsmul _ _ _ fun k hk => bd k (by have := Finset.mem_range.1 hk; omega)).trans_eq (by rw [Finset.card_range, smul_eq_mul])
    have b2 : ∑ t ∈ Finset.range D, eventC A.maker W E t ≤ T * S * D := by
      have := events_sum E1 (fun k i => (rootScript A.maker W E k).price W.seed i) (T * S) (D / E) (D % E) (Nat.mod_lt _ E1).le fun k hk M hM _ => pr k (hk.trans hDM) M hM
      rwa [Nat.div_add_mod'] at this
    have d1 : D / E * n ≤ D * S := by
      calc _ ≤ D / E * (S * E) := Nat.mul_le_mul_left _ nE
        _ = D / E * E * S := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have d2 : D * S ≤ m * (20 * lg n ^ 2) * S := Nat.mul_le_mul_right _ hD
    have u := Nat.mul_le_mul_left m hU
    have e1 : (D / E + 1) * ((T + 13) * n) = (T + 13) * (D / E * n) + (T + 13) * n := by ring
    have e2 := Nat.mul_le_mul_left (T + 13) d1
    have e3 : (T + 13) * (D * S) + T * S * D = (2 * T + 13) * (D * S) := by ring
    have e4 := Nat.mul_le_mul_left (2 * T + 13) d2
    have e5 : (2 * T + 13) * (m * (20 * lg n ^ 2) * S) = m * ((40 * T + 260) * lg n ^ 2 * S) := by ring
    have e6 : (T + 13) * n ≤ (3 * T + 260 * lg n ^ 2) * n := Nat.mul_le_mul_right _ (by omega)
    unfold totalC
    omega
  · rw [hE] at hDM
    rw [hWn] at jn
    have hi := Nat.mod_lt D E1
    obtain ⟨v, co⟩ := h3 W hW hWn (D / E) (full _ hDM) (D % E) hi x j x0 xj jn
    rw [Nat.div_add_mod'] at v
    obtain ⟨e, u, w, q⟩ := cap
    dsimp only at hE hQ hU hV
    subst hE
    have live := hF.live
    dsimp only at live
    rw [play_run A (full _ hDM) _ hi.le] at live
    have ask : (Curve.Rates.askT (A.maker.door (A.run W e (D / e) (D % e)) F.date) x j).cost = (A.ask (A.run W e (D / e) (D % e)) x j).cost := Nat.zero_add _
    simp only [readT, val_bind, live, hF.caps]
    erw [(stopS_enough (ask.trans_le (co.trans hQ))).1]
    show ((A.ask (A.run W e (D / e) (D % e)) x j).val.toNat : ℤ) = _
    rw [v]
    unfold Place.score
    simp only [Int.toNat_natCast]

end RangeLIS.Short
