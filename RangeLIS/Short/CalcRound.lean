import RangeLIS.Short.CalcBack

/-!
# Short proof, thm:calc: one depth

**Paper:** `sec:calc-helper`, "*Points*": "In this way the new paths are solved. … At each depth, group `f` costs `≲ 1 + ℓ + k + Σ P_c` with its own helpers."

`round_spec`: all middle pairs of one depth get a right path (`Solved`), the number `ΔF^t_i(z)`, and between a new pair and its old neighbours still few layers are lost.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul

open RangeLIS.Steps
open RangeLIS.Curve (Piece Screen)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Store (Splits)
open Grp (zipT optT there Opt zipT_ofFn zipT_spec)

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {T : Trio τ} {dep : ℕ}

local notation "EE" => envOf T n C W K X u D dep

variable (C W X u D) in
/-- **A middle pair is solved.** -/
structure Solved (ψ : ℕ) (m : Mid) (a : Way × ℤ) : Prop where
  same : a.1.i = m.i ∧ a.1.z = m.z
  way : WayOk C W X D a.1
  val : a.2 = C.F D C.t m.i m.z - C.F u C.t m.i m.z
  low : Loss C W X D (ψ + 1) m.lo (some a.1)
  high : Loss C W X D (ψ + 1) (some a.1) m.up

/-- The time of one depth with `N` pairs, for all cuts together. -/
def allLoad (κ cφ cρ : ℕ) (C : Calc) (W : Truth) (u D N : ℕ) : ℕ := ∑ g ∈ Finset.range (C.t + 1), load κ cφ cρ C W u D N g

variable {N ψ : ℕ} {m : Fin N → Mid} {M : ℕ}

/-- A path that is known everywhere is right. -/
theorem way_of (A : At b n ω κ cφ cρ C W K X u D src) {m : Mid} (h : MidOk C W X D ψ m) {x : Tail} (B : BackOk n C W K X u D T dep m 0 x) {a : Way} (ha : a = ⟨m.i, m.z, x.2.toArray⟩) :
    WayOk C W X D a ∧ Loss C W X D (ψ + 1) m.lo (some a) ∧ Loss C W X D (ψ + 1) (some a) m.up := by
  have at_ : ∀ g, a.at_ g = x.2.getD g none := fun g => by
    rw [ha]; unfold Way.at_; dsimp only
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]
  have out : ∀ g, a.out C.t g = endOf C.t m x.2 0 g := fun g => by
    unfold Way.out endOf; rw [at_, Nat.sub_zero, ha]
  have wo : WayOk C W X D a := by
    refine ⟨by rw [ha]; exact h.name, by rw [ha]; exact h.fin, fun g hg i => ?_, fun g hg i => ?_⟩
    · obtain ⟨r, r1, r2, r3, r4, -⟩ := B.on g (Nat.zero_le _) hg (by rw [ha] at i; exact i)
      exact ⟨r, by rw [at_]; exact r1, r2, by rw [ha]; exact r3, by rw [out]; exact r4⟩
    · rw [at_]; exact B.off g (Nat.zero_le _) hg (by rw [ha] at i; exact i)
  refine ⟨wo, ?_⟩
  have both : ∀ c < C.t, Lost C W X D (c + 1) (ψ + 1) (m.loAt c) (a.at_ c) ∧ Lost C W X D (c + 1) (ψ + 1) (a.at_ c) (m.upAt c) := fun c hc => by
    have hl := h.loss c hc
    by_cases i : C.fst c ≤ m.i
    · obtain ⟨r, r1, r2, r3, r4, r5⟩ := B.on c (Nat.zero_le _) hc i
      have e : a.at_ c = some r := by rw [at_]; exact r1
      have hs : c + 1 ≤ C.t := hc
      have i1 := (A.calc_.suffix.1 c hc).trans i
      have ez : r.z = a.out C.t (c + 1) := by rw [out]; exact r4
      rw [e]
      refine lost_mid A ⟨by omega, hs⟩ hl (q := ⟨m.i, m.z, m.z, m.loAt c, m.upAt c, []⟩) rfl rfl r2 r5 (fun s hs' => ?_) fun s hs' => ?_
      · obtain ⟨w, hw, a', -, k1, k2, k3, -⟩ := lo_rep h hc hs'
        obtain ⟨w1, w2, w3⟩ := h.lo w hw
        rw [k3, ez]
        exact way_mono A w1 wo (by rw [ha]; exact w2) (by rw [ha]; exact w3) hs ((A.calc_.suffix.1 c hc).trans a')
      · obtain ⟨w, hw, a', -, k1, k2, k3, -⟩ := up_rep h hc hs'
        obtain ⟨w1, w2, w3⟩ := h.up w hw
        rw [k3, ez]
        exact way_mono A wo w1 (by rw [ha]; exact w2) (by rw [ha]; exact w3) hs (by rw [ha]; exact i1)
    · have e : a.at_ c = none := by rw [at_]; exact B.off c (Nat.zero_le _) hc i
      have weak : ∀ lo' up' : Option Rep, (∀ r ∈ lo', r ∈ m.loAt c) → (∀ r ∈ up', r ∈ m.upAt c) → Lost C W X D (c + 1) (ψ + 1) lo' up' := fun lo' up' h1 h2 j σ ls e1 e2 => by
        classical
        refine le_trans (Nat.mul_le_mul_left _ (List.countP_mono_left fun x _ hx => ?_)) ((hl j σ ls e1 e2).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
        exact decide_eq_true fun g => of_decide_eq_true hx ⟨fun r hr => g.1 r (h1 r hr), fun r hr => g.2 r (h2 r hr)⟩
      rw [e]
      exact ⟨weak _ _ (fun _ h => h) (fun _ h => by cases h), weak _ _ (fun _ h => by cases h) fun _ h => h⟩
  exact ⟨fun c hc => (both c hc).1, fun c hc => (both c hc).2⟩

theorem value_ok {g : ℤ → ℤ} {z : ℤ} {P : List Piece} (h : Splits g z z P) : valueOf (some P) = g z := by
  cases P with
  | nil => exact absurd h (by unfold Splits; omega)
  | cons p P => obtain ⟨⟨h1, h2, h3⟩, h4, -⟩ := h; exact (h4 z le_rfl h2).symm

/-- A pass that turns lists into arrays. -/
theorem arrays_spec : ∀ (l : List Tail) (B : ℕ), (∀ x ∈ l, x.2.length ≤ B) → (traverseL (fun x : Tail => toArrayL x.2) l).val = l.map (fun x => x.2.toArray) ∧ (traverseL (fun x : Tail => toArrayL x.2) l).cost ≤ l.length * (B + 2) + 1
  | [], _, _ => by simp [traverseL]
  | x :: l, B, h => by
    obtain ⟨h1, h2⟩ := arrays_spec l B fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    simp only [traverseL, val_bind, cost_bind, cost_tick, val_pure, cost_pure, val_toArrayL, cost_toArrayL, h1, List.map_cons, List.length_cons]
    refine ⟨trivial, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem mul_load (hκ : 1 ≤ κ) : (C.t + 1) * (N + 1) ≤ allLoad κ cφ cρ C W u D N := by
  calc (C.t + 1) * (N + 1) = ∑ _g ∈ Finset.range (C.t + 1), (N + 1) := by simp
    _ ≤ _ := Finset.sum_le_sum fun g _ => le_trans (by unfold bulk; omega) (bulk_load (cφ := cφ) (cρ := cρ) hκ)

/-- **One depth.** -/
theorem round_spec (A : At b n ω κ cφ cρ C W K X u D src) (hT : TrioOk n κ cφ cρ C W K X u D T M) (H : Depth n C W X D ψ m) (hd : 4 * n + 4 ≤ 2 ^ dep) (d1 : 1 ≤ dep) (hM : 1 ≤ M) :
    ∃ a : Fin N → Way × ℤ, (roundT EE (List.ofFn m)).val = List.ofFn a ∧ (∀ i, Solved C W X u D ψ (m i) (a i)) ∧ (roundT EE (List.ofFn m)).cost ≤ 118 * M * dep ^ 2 * allLoad κ cφ cρ C W u D N := by
  obtain ⟨s, s1, s2, -⟩ := states_ok A hT H hd d1 C.t le_rfl
  have c1 := fwd_cost A hT H hd d1 hM C.t le_rfl
  obtain ⟨y, y1, y2, y3⟩ := backW_spec (T := T) A hT H hd d1 hM C.t le_rfl (fun i => ((m i).z, [])) fun i => by
    refine ⟨fun _ => ⟨by unfold endOf; rw [if_pos rfl], by rw [low_end], by rw [high_end]⟩, by simp, fun g h1 h2 => by omega, fun g h1 h2 => by omega⟩
  have yl : ∀ x ∈ List.ofFn y, x.2.length ≤ C.t := fun x hx => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' y x).1 hx; rw [(y2 i).len]; omega
  obtain ⟨t1, t2⟩ := arrays_spec (List.ofFn y) C.t yl
  rw [List.map_ofFn] at t1
  obtain ⟨z1, z1'⟩ := zipT_spec (fun (m : Mid) A => (⟨m.i, m.z, A⟩ : Way)) (List.ofFn m) (List.ofFn ((fun x : Tail => x.2.toArray) ∘ y))
  rw [Grp.zipWith_ofFn] at z1
  obtain ⟨z2, z2'⟩ := zipT_spec (fun (w : Way) o => (w, valueOf o)) (List.ofFn fun i => (⟨(m i).i, (m i).z, ((fun x : Tail => x.2.toArray) ∘ y) i⟩ : Way)) (List.ofFn s)
  rw [Grp.zipWith_ofFn] at z2
  rw [List.length_ofFn] at t2 z1' z2'
  have e0 : (List.ofFn m).map (fun m : Mid => ((m.z, []) : Tail)) = List.ofFn fun i => ((m i).z, []) := by rw [List.map_ofFn]; rfl
  refine ⟨fun i => (⟨(m i).i, (m i).z, (y i).2.toArray⟩, valueOf (s i)), ?_, fun i => ?_, ?_⟩
  · unfold roundT
    simp only [val_bind, val_mapL, fwd_val, e0]
    change (zipT _ (zipT _ _ (traverseL _ (backW EE (List.ofFn m) C.t (stack EE (List.ofFn m) C.t).tail _).val).val).val ((stack EE (List.ofFn m) C.t).headD [])).val = _
    rw [y1, t1, z1, stack_head, s1]; exact z2
  · obtain ⟨w1, w2, w3⟩ := way_of (T := T) (dep := dep) A (H.ok i) (y2 i) rfl
    refine ⟨⟨rfl, rfl⟩, w1, ?_, w2, w3⟩
    obtain ⟨P, e, hP⟩ := (s2 i).1 (H.ok i).name.1
    rw [low_end, high_end] at hP
    show valueOf (s i) = _
    rw [e]; exact (value_ok hP :)
  · unfold roundT
    simp only [cost_bind, val_bind, val_mapL, cost_mapL, fwd_val, e0, List.length_ofFn]
    change (fwdT EE (List.ofFn m) C.t).cost + (N + 1 + ((backW EE (List.ofFn m) C.t (stack EE (List.ofFn m) C.t).tail _).cost + ((traverseL _ (backW EE (List.ofFn m) C.t (stack EE (List.ofFn m) C.t).tail _).val).cost +
      ((zipT _ _ (traverseL _ (backW EE (List.ofFn m) C.t (stack EE (List.ofFn m) C.t).tail _).val).val).cost + (zipT _ (zipT _ _ (traverseL _ (backW EE (List.ofFn m) C.t (stack EE (List.ofFn m) C.t).tail _).val).val).val ((stack EE (List.ofFn m) C.t).headD [])).cost)))) ≤ _
    rw [y1, t1, z1, stack_head, s1]
    have q := mul_load (κ := κ) (cφ := cφ) (cρ := cρ) (C := C) (W := W) (u := u) (D := D) (N := N) A.size.2.2
    have q' : N * (C.t + 2) + 3 * N + 5 ≤ 5 * ((C.t + 1) * (N + 1)) := by nlinarith [Nat.zero_le (C.t * N)]
    set S := allLoad κ cφ cρ C W u D N with hS
    have c1 : (fwdT EE (List.ofFn m) C.t).cost + _ ≤ 82 * M * dep ^ 2 * S := c1
    have y3 : (backW EE (List.ofFn m) C.t (stack EE (List.ofFn m) C.t).tail (List.ofFn fun i => ((m i).z, []))).cost + _ ≤ 1 + 28 * M * dep * S := y3
    have e2 : 1 ≤ M * dep ^ 2 := Nat.mul_pos hM (Nat.one_le_pow _ _ d1)
    have r1 : 28 * M * dep * S ≤ 28 * M * dep ^ 2 * S := by have : dep ≤ dep ^ 2 := Nat.le_self_pow (by omega) _; gcongr
    have r2 : S ≤ M * dep ^ 2 * S := Nat.le_mul_of_pos_left _ e2
    have r3 : 118 * M * dep ^ 2 * S = 82 * M * dep ^ 2 * S + 28 * M * dep ^ 2 * S + 8 * (M * dep ^ 2 * S) := by ring
    omega

end

end RangeLIS.Short.Calcul
