import RangeLIS.Short.AdvanceNew

/-!
# Short proof: the cold start keeps the invariant

**Paper:** `lem:cold-desk`, line 6 of *Save*: "prepare the new terms in the desks".  The record is put under its key; the keys of all other terms are different.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place wide
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

/-- **Clause `cold`.** -/
theorem inv_cold (β a : ℕ) : ∃ e, ∀ {b K : ℕ} {C : Calc} {W : Truth} {u : ℕ} {G : ℕ → GView} {T : ℕ → ℕ → Prop} {s : ASt} {f j : ℕ} {τ : TermView}, e ≤ K → AInv b β K C W u G T s → ReadsAt C W G u W.n (L W.n ^ a) →
    1 ≤ f → f ≤ C.t → ((G f).term j).val = some τ → Fresh W (C.slab C.I f) u τ →
    let r := aCold s f τ
    AInv b β K C W u G (fun f' j' => T f' j' ∨ f' = f ∧ j' = j) r.val ∧ r.cost ≤ L W.n ^ e * (1 + τ.size + τ.points) := by
  obtain ⟨γ, h₁⟩ := prof_cheap β
  obtain ⟨e, h₂⟩ := rec_cold a (γ + 1)
  refine ⟨e + 3, fun {b K C W u G T s f j τ} hK i hG f1 f2 ej hf => ?_⟩
  have L6 := Text.six_le W.n
  have N1 : 1 ≤ 1 + τ.size + τ.points := by omega
  have E1 : 1 ≤ L W.n ^ (e + 3) := Nat.one_le_pow _ _ (by omega)
  have sC := i.size.same.1
  intro r
  by_cases w : s.C.i₁ < s.C.fst (f - 1)
  · have er : r = (do tick; return s) := by simp only [r, aCold, if_pos w]
    rw [er]
    simp only [val_bind, val_pure, cost_bind, cost_pure, cost_tick]
    refine ⟨{ i with terms := ⟨i.terms.1, fun f' g1 g2 g3 j' a τ' e' => ?_⟩ }, le_trans (by omega) (Nat.mul_pos E1 N1)⟩
    rcases a with a | ⟨rfl, rfl⟩
    · exact i.terms.2 f' g1 g2 g3 j' a τ' e'
    · rw [sC] at w; exact absurd g3 (not_le.2 w)
  · have er : r = (do let r ← coldRecT s f τ
                      let T ← s.terms.putT r (3 * s.d) (s.termKey f τ.box)
                      return { s with terms := T }) := by simp only [r, aCold, if_neg w]
    obtain ⟨now, ok, n1, n2⟩ := i.ok
    have hf0 : f - 1 ≤ C.t := by omega
    obtain ⟨D, κ, cφ, cρ, fin, src, g, -⟩ := hG f f1 f2
    have tg := (g.term j).2.2 τ ej
    have bx := tg.box.1
    have b1 : C.I.d ≤ τ.box.X₀ := bx.x₀
    have b2 : τ.box.X₁ ≤ C.I.e := bx.x₁
    have b3 := bx.x
    have slab : (C.slab C.I f).Ok W := by
      obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' f1
      exact slab_ok ok.place.1 ok.cuts (by omega)
    have fl := first_le ok hf0 le_rfl
    have nm := i.names
    have sn := i.size.names
    rw [i.size.p] at sn
    have rs := ok.rise u n1 n2 (f - 1) hf0
    set F : Mat := C.norm (fun _ _ => u) f τ.box with eF
    have Fv : ∀ i x, F i x = C.F u (f - 1) i x - C.F u (f - 1) i τ.box.X₀ := fun _ _ => rfl
    have P : Profiles (C.fst (f - 1)) C.i₁ τ.box.X₀ τ.box.X₁ (Om W.n) F := by
      refine ⟨rising_full.2 fun s t j k k1 k2 k3 k4 k5 k6 => ?_, fun i x i1 i2 x1 x2 => ?_⟩
      · have := rising_full.1 rs s t j k k1 k2 k3 (by omega) k5 (by omega)
        simp only [Fv]; omega
      · have := ok.grow u n1 n2 (f - 1) hf0 i x i1 i2 (by omega) (by omega)
        simp only [Fv]; omega
    have rd : (s.norm (f - 1) τ.box.X₀).Reads (full (C.fst (f - 1)) C.i₁ τ.box.X₀ τ.box.X₁) F (L W.n ^ (γ + 1)) := fun p z fe => by
      obtain ⟨p1, z1, z2⟩ := feas_full.1 fe
      obtain ⟨a1, a2⟩ := h₁ i (f - 1) hf0 p z (feas_full.2 ⟨p1, by omega, by omega⟩)
      obtain ⟨c1, c2⟩ := h₁ i (f - 1) hf0 p τ.box.X₀ (feas_full.2 ⟨p1, by omega, by omega⟩)
      simp only [ASt.norm, val_bind, cost_bind, val_pure, cost_pure, a1, c1, Fv, true_and]
      rw [pow_succ]; nlinarith
    obtain ⟨k1, k2⟩ := h₂ b W (C.slab C.I f) s f u D κ cφ cρ K (clk W.n u) fin τ F i.truth.1 slab tg hf (by rw [sC]; omega) (by rw [sC]; exact_mod_cast lt_of_le_of_lt (by omega) sn) i.digits (by rw [sC]; exact P) (by rw [sC]; exact rd) (by omega)
      (by have := i.truth.2; omega) (fun i => by rw [Fv, sub_self]) (not_lt.1 w) (clk_cold (by have := i.truth.2; omega) (L_le i.truth.2))
    rw [sC] at k1
    have J0 : (C.slab C.I f).d = C.I.d ∧ (C.slab C.I f).e = C.I.e := ⟨rfl, rfl⟩
    have ky := i.size.term J0 g f2 ej
    have pc := Dic.putT_cost (coldRecT s f τ).val (3 * s.d) (s.termKey f τ.box) s.terms
    rw [er]
    simp only [val_bind, val_pure, cost_bind, cost_pure, add_zero]
    constructor
    · refine { i with size := ⟨i.size.same, i.size.p, i.size.groups, i.size.names, i.size.heights⟩, terms := ⟨Dic.All.put k1.fits.sz _ _ _ i.terms.1, fun f' g1 g2 g3 j' a τ' e' => ?_⟩ }
      obtain ⟨D', κ', cφ', cρ', fin', src', g', -⟩ := hG f' g1 g2
      have J1 : (C.slab C.I f').d = C.I.d ∧ (C.slab C.I f').e = C.I.e := ⟨rfl, rfl⟩
      have ky' := i.size.term J1 g' g2 e'
      have look := Dic.getT_putT (coldRecT s f τ).val (3 * s.d) (s.termKey f τ.box) (s.termKey f' τ'.box) s.terms ky ky'
      by_cases q : s.termKey f' τ'.box = s.termKey f τ.box
      · rw [if_pos q] at look
        have ff : f' = f := by
          by_contra ne
          exact i.size.apart ne (box_corner J1 g' e').1 (box_corner J0 g ej).1 q
        subst ff
        obtain rfl := (i.size.keys J0 g f2).inj j' j τ' τ e' ej q
        obtain rfl : τ = τ' := by rw [ej] at e'; exact Option.some.inj e'
        exact ⟨_, look, k1.fits, k1.now, k1.cols⟩
      · rw [if_neg q] at look
        rcases a with a | ⟨rfl, rfl⟩
        · obtain ⟨r', r1, r2⟩ := i.terms.2 f' g1 g2 g3 j' a τ' e'
          exact ⟨r', look.trans r1, r2⟩
        · rw [ej] at e'; cases e'; exact absurd rfl q
    · have d := i.digits
      have E0 : 1 ≤ L W.n ^ e := Nat.one_le_pow _ _ (by omega)
      set N := 1 + τ.size + τ.points
      have M1 : 1 ≤ L W.n ^ e * N := Nat.mul_pos E0 N1
      have eL : L W.n ^ (e + 3) * N = L W.n ^ e * N * (L W.n * L W.n * L W.n) := by rw [pow_add]; ring
      rw [eL]
      have LL : 36 * L W.n ≤ L W.n * L W.n * L W.n := by nlinarith
      set M := L W.n ^ e * N
      calc _ ≤ M + (6 * L W.n + 1) := by omega
        _ ≤ M * (36 * L W.n) := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ LL

end RangeLIS.Short
