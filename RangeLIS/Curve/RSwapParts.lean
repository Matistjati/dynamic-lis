import RangeLIS.Curve.RRenewGood

/-!
# R4, the parts of the replacement

**Paper:** `lem:renew`.

* `Holds`: a program ends with a value for which `p` holds, at a price of at most `c`; `Holds.bind` puts two programs together.
* `addRuns_spec`: "Now use range additions to install `b', G', e' = e + (h' - h) - (b' - b)`."
* `setAll_covers`: "Perform the resulting constant overwrites".
* `top_vary`: `k` steps change the maximum with a variation of at most `2 k`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Store (Cold Vec VecGood Cold.Reads Cold.Mins setAll)
open DynLIS.CubeOuter (Price lg)

/-! ### Programs one after the other -/

def Holds {α : Type} (m : Steps α) (c : ℕ) (p : α → Prop) : Prop := p m.val ∧ m.cost ≤ c

theorem Holds.bind {α β : Type} {m : Steps α} {f : α → Steps β} {c c' : ℕ} {p : α → Prop} {q : β → Prop} (h : Holds m c p) (h' : ∀ a, p a → Holds (f a) c' q) :
    Holds (m >>= f) (c + c') q := ⟨(h' _ h.1).1, Nat.add_le_add h.2 (h' _ h.1).2⟩

theorem Holds.pure {α : Type} {a : α} {p : α → Prop} (h : p a) : Holds (Pure.pure a) 0 p := ⟨h, le_rfl⟩

theorem Holds.le {α : Type} {m : Steps α} {c c' : ℕ} {p : α → Prop} (h : Holds m c p) (h' : c ≤ c') : Holds m c' p := ⟨h.1, h.2.trans h'⟩

/-! ### Larger prices -/

theorem Screen.Good.mono {S : Shape} {D : Mat} {Q : Screen} {κ κ' φ φ' ρ : ℕ} (h : Q.Good S D κ φ ρ) (h1 : κ ≤ κ') (h2 : φ ≤ φ') : Q.Good S D κ' φ' ρ :=
  ⟨fun L hL ho => ⟨(h.points L hL ho).1, (h.points L hL ho).2.trans (by gcongr)⟩,
    fun L hL ho => ⟨(h.test L hL ho).1, (h.test L hL ho).2.1.trans h2, (h.test L hL ho).2.2.trans (by gcongr)⟩⟩

theorem Solver.Good.mono {σ : Type} {O : Solver σ} {S : Shape} {M : Mat} {κ κ' : ℕ} {I : σ → (ℤ → ℤ) → Prop} (h : O.Good S M κ I) (h1 : κ ≤ κ') : O.Good S M κ' I :=
  ⟨fun s w G hs hG j hj => by obtain ⟨a, b, c, d⟩ := h.ask s w G hs hG j hj; exact ⟨a, b, c, d.trans h1⟩,
    fun s w hs up v v' => ⟨(h.shift s w hs up v v').1, (h.shift s w hs up v v').2.trans h1⟩⟩

/-! ### Stores -/

theorem addRuns_spec {P₁ : Price} (h₁ : VecGood Vec.Is P₁) {n κ : ℕ} {lo hi : ℤ} {C : Cold} {f : ℤ → ℤ} (hlo : lo ≤ hi) (hn : hi - lo ≤ n) (hC : C.Reads κ lo hi f) {mins : Prop}
    (hM : mins → C.Mins lo hi f) (c : ℤ) : ∀ (P : List Piece) (v : Vec) (F : ℤ → ℤ), Vec.Is mins f lo hi v F →
      Holds (addRunsT C c v P) ((P₁.unit n κ + 1) * P.length + 1) fun v' => Vec.Is mins f lo hi v' fun i => F i + rSumOf c P i
  | [], v, F, H => ⟨by simpa [addRunsT, rSumOf] using H, by simp [addRunsT]⟩
  | r :: P, v, F, H => by
    obtain ⟨a, b⟩ := ((h₁ n κ lo hi C f hlo hn hC).2 mins v F hM H).2.1 r.1 r.2.1 (c * r.2.2)
    obtain ⟨d, e⟩ := addRuns_spec h₁ hlo hn hC hM c P _ _ a
    refine ⟨?_, ?_⟩
    · simp only [addRunsT, val_bind]
      refine d.congr fun i _ _ => ?_
      rw [sumOf_cons]; split_ifs <;> ring
    · simp only [addRunsT, cost_bind, cost_tick, List.length_cons]
      have : (P₁.unit n κ + 1) * (P.length + 1) = (P₁.unit n κ + 1) * P.length + (P₁.unit n κ + 1) := by ring
      omega

/-- **Overwriting the pieces gives the new witness.** -/
theorem setAll_covers {P₁ : Price} (h₁ : VecGood Vec.Is P₁) {n κ : ℕ} {lo hi : ℤ} {C : Cold} {f u v : ℤ → ℤ} (hlo : lo ≤ hi) (hn : hi - lo ≤ n) (hC : C.Reads κ lo hi f)
    {L : List Piece} (hL : Covers u v (lo, hi) L) {U : Vec} (hU : Vec.Is False f lo hi U u) :
    Holds (setAll C U L) ((P₁.unit n κ + 1) * L.length + 1) fun U' => Vec.Is False f lo hi U' v := by
  classical
  have key : ∀ (L : List Piece) (U : Vec) (F : ℤ → ℤ), (∀ r ∈ L, ∀ i, r.1 ≤ i → i ≤ r.2.1 → v i = r.2.2) → Vec.Is False f lo hi U F →
      Holds (setAll C U L) ((P₁.unit n κ + 1) * L.length + 1) fun U' => Vec.Is False f lo hi U' fun i => if ∃ r ∈ L, r.1 ≤ i ∧ i ≤ r.2.1 then v i else F i := by
    intro L
    induction L with
    | nil => intro U F _ H; exact ⟨by simpa [setAll] using H, by simp [setAll]⟩
    | cons r L ih =>
      intro U F h H
      obtain ⟨a, b⟩ := ((h₁ n κ lo hi C f hlo hn hC).2 False U F (fun h => h.elim) H).2.2.1 r.1 r.2.1 r.2.2
      obtain ⟨d, e⟩ := ih _ _ (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')) a
      refine ⟨?_, ?_⟩
      · simp only [setAll, val_bind]
        refine d.congr fun i _ _ => ?_
        by_cases c1 : ∃ r' ∈ L, r'.1 ≤ i ∧ i ≤ r'.2.1
        · obtain ⟨r', hr', c⟩ := c1
          rw [ite_eq_left ⟨r', hr', c⟩, ite_eq_left ⟨r', List.mem_cons_of_mem _ hr', c⟩]
        · rw [ite_eq_right c1]
          by_cases c2 : r.1 ≤ i ∧ i ≤ r.2.1
          · rw [ite_eq_left c2, ite_eq_left ⟨r, List.mem_cons_self, c2⟩, h r List.mem_cons_self i c2.1 c2.2]
          · rw [ite_eq_right c2, ite_eq_right]
            rintro ⟨r', hr', c⟩
            rcases List.mem_cons.1 hr' with rfl | hr'
            · exact c2 c
            · exact c1 ⟨r', hr', c⟩
      · simp only [setAll, cost_bind, cost_tick, List.length_cons]
        have : (P₁.unit n κ + 1) * (L.length + 1) = (P₁.unit n κ + 1) * L.length + (P₁.unit n κ + 1) := by ring
        omega
  obtain ⟨a, b⟩ := key L U u hL.1 hU
  refine ⟨a.congr fun i i1 i2 => ?_, b⟩
  split_ifs with c
  · rfl
  · exact ((hL.2 i i1 i2).resolve_left c).symm

/-! ### The same with a bound for the number of pieces -/

section
variable {P₁ : Price} (h₁ : VecGood Vec.Is P₁) {n κ N : ℕ} {lo hi : ℤ} (hlo : lo ≤ hi) (hn : hi - lo ≤ n)
include h₁ hlo hn

theorem zero_holds : Holds (Stripe.zeroT lo hi) (2 * P₁.unit n 0) fun W => W.IsFor lo hi fun _ => 0 := zeroT_spec h₁ hlo hn

theorem addAll_holds (c : ℤ) {P : List Piece} {W : Stripe} {w : ℤ → ℤ} (H : W.IsFor lo hi w) (hN : P.length ≤ N) :
    Holds (W.addAllT c P) ((2 * P₁.unit n 0 + 1) * N + 1) fun W' => W'.IsFor lo hi fun i => w i + rSumOf c P i :=
  Holds.le (addAll_spec h₁ hlo hn c P W w H) (by gcongr)

theorem addRuns_holds {C : Cold} {f : ℤ → ℤ} (hC : C.Reads κ lo hi f) {mins : Prop} (hM : mins → C.Mins lo hi f) (c : ℤ) {P : List Piece} {v : Vec} {F : ℤ → ℤ}
    (H : Vec.Is mins f lo hi v F) (hN : P.length ≤ N) : Holds (addRunsT C c v P) ((P₁.unit n κ + 1) * N + 1) fun v' => Vec.Is mins f lo hi v' fun i => F i + rSumOf c P i :=
  Holds.le (addRuns_spec h₁ hlo hn hC hM c P v F H) (by gcongr)

theorem setAll_holds {C : Cold} {f u v : ℤ → ℤ} (hC : C.Reads κ lo hi f) {L : List Piece} (hL : Covers u v (lo, hi) L) {U : Vec} (hU : Vec.Is False f lo hi U u) (hN : L.length ≤ N) :
    Holds (setAll C U L) ((P₁.unit n κ + 1) * N + 1) fun U' => Vec.Is False f lo hi U' v := Holds.le (setAll_covers h₁ hlo hn hC hL hU) (by gcongr)

end

/-! ### Variations -/

theorem vary_total (l h : ℤ) : ∀ ws : List (Bool × ℤ × ℤ), vary (total ws) l h ≤ 2 * ws.length
  | [] => by have : vary (total []) l h = 0 := vary_const (c := 0) fun p _ _ => rfl; omega
  | w :: ws => by
    have ih := vary_total l h ws
    have a := vary_add_le (fun p => if w.2.1 ≤ p ∧ p ≤ w.2.2 then BelowHalf.Dual.sign w.1 else 0) (total ws) l h
    have e : (fun p => (if w.2.1 ≤ p ∧ p ≤ w.2.2 then BelowHalf.Dual.sign w.1 else 0) + total ws p) = total (w :: ws) := by funext p; rw [total_cons]
    have b := vary_indicator (P := fun p => w.2.1 ≤ p ∧ p ≤ w.2.2) (BelowHalf.Dual.sign w.1) (by cases w.1 <;> decide) (fun x y z h1 h2 h3 h4 => by omega) l h
    rw [e] at a
    simp only [List.length_cons]; omega

/-- **The change of the maximum under `k` steps of the weighted entries** has variation at most `2 k`. -/
theorem top_vary {r₀ r₁ c₀ c₁ : ℤ} (hr : r₀ ≤ r₁) (hc : c₀ ≤ c₁) {k : ℕ} {M M' : Mat} {b b' G G' : ℤ → ℤ} (h : Path (full r₀ r₁ c₀ c₁) k (weighted b M) (weighted b' M'))
    (hG : Top (full r₀ r₁ c₀ c₁) b M G) (hG' : Top (full r₀ r₁ c₀ c₁) b' M' G') : vary (fun j => G' j - G j) c₀ c₁ ≤ 2 * k := by
  let J : Job Unit := ⟨0, ⟨fun _ _ => return (0, 0, 0), fun s _ _ _ => return s⟩, (), r₀, r₁, c₀, c₁⟩
  have zero : ∀ {b G : ℤ → ℤ} {M : Mat}, Top (full r₀ r₁ c₀ c₁) b M G → Top J.shape (fun _ => 0) (weighted b M) G := fun h =>
    ⟨fun p j f => by have := h.le p j f; simp only [weighted]; omega, fun j hj => by obtain ⟨p, f, e⟩ := h.hit j hj; exact ⟨p, f, by simp only [weighted]; omega⟩⟩
  have := jobs_vary (js := [J]) (b := fun _ _ => 0) (G := fun _ => G) (G' := fun _ => G') h (List.pairwise_singleton _ _)
    (fun J' hJ => by rw [List.mem_singleton.1 hJ]; exact box_full.2 ⟨⟨hr, hc⟩, ⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩)
    (fun J' hJ => by rw [List.mem_singleton.1 hJ]; exact zero hG) (fun J' hJ => by rw [List.mem_singleton.1 hJ]; exact zero hG')
  have m : min 2 [J].length = 1 := rfl
  rw [m] at this
  simp only [jobSum, List.map_cons, List.map_nil, List.sum_singleton] at this
  exact this.trans (by omega)

end RangeLIS.Curve
