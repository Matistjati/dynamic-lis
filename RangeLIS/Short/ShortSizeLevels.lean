import RangeLIS.Short.ShortSizeFixed

/-!
# Short proof, sizes 19: the levels of the structure for a fixed date

**Paper:** `lem:fixed`, "recursion on the points".  **`many_in`**: the groups of one level.  **`levels_num`**: all levels with the same bound.  **`fixed_num`**: the program of the contract.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Curve.Ind (Truth Place)

variable {b : ℕ} {W : Truth} {E : Env} {r : Life} {leg : Bool} {k h e M C c : ℕ}

section
variable (hc : ∀ (E : Env) W r, E.b = b → r.Ok W E → Drawn W → Tame W r.G → ∀ C, base W E r ^ c ≤ C →
    (givenIn C r.G ∧ 12 * W.n + 5 ≤ C ∧ r.now ≤ C) ∧ (Curve.Size.siteIn (C : ℤ) (Leaf.siteOf r.G) ∧ r.G.sd.χ.size ≤ C))
include hc

/-- **Many points**, before the save. -/
theorem many_calm {T G : SMaker} {NT : ℕ → T.State → Prop} {NG : ℕ → G.State → Prop} (eb : E.b = b) {D : CalcData} {Zs : List (List PaperText.Below.Pt)} (H : Setup leg W E h r D Zs)
    (cut : (cutT r.G.N.g r.G.I r.G.Z leg r.G.src (r₀Of leg r.G) (r₁Of leg r.G)).val = (D, Zs)) (nT : SNum T E (Lv h false) e NT) (nG : SNum G E (Lv h true) e NG) (ce : c ≤ e) (c4 : 4 ≤ c) (dr : Drawn W) (tm : Tame W r.G)
    (hM : base W E r ^ e ≤ M) (hk : k ≤ r.cs.length) (nf : ¬ r.fin k) : manyN NT NG M (bst leg (many solvers leg T G) r k) := by
  have R := H.ok.right
  have lab := R.place.labels
  obtain ⟨⟨g, g5, gn⟩, -⟩ := hc E W r eb H.ok dr tm M (base_up ce hM)
  have z := sizes_plain H.ok.nums.2
  have en := H.ok.size
  have g16 := H.g16
  have tn : D.t ≤ W.n := H.cut.few.trans (by omega)
  have t1 := tm.first; have t2 := tm.last
  -- the names
  have fs : (∀ f ≤ D.t, 0 ≤ D.fst f ∧ D.fst f ≤ (W.n : ℤ) + 2) ∧ (leg = true → ∀ f < D.t, Tame W (partG W r D true f)) := by
    have cu := H.cut
    cases leg with
    | true => obtain ⟨a, b⟩ := firsts_in R tm cu; exact ⟨a, fun _ => b⟩
    | false =>
      refine ⟨fun f hf => ?_, fun q => by cases q⟩
      have q : D.fst f = r.G.I.d := cu.all rfl f hf
      rw [q]; omega
  have i1 : |D.i₁| ≤ (W.n : ℤ) + 2 := by
    rw [H.cut.last]
    have sl := src_small R
    unfold r₁Of
    cases leg
    · simp only [Bool.false_eq_true, if_false]; rw [abs_le]; omega
    · simp only [if_true]; rw [abs_le]; omega
  have cn : ∀ {A : SMaker} {N : ℕ → A.State → Prop} (l : Bool), SNum A E (Lv h l) e N → (l = true → leg = true) → ∀ f < D.t, chairIn N M (chairAt A W r (partG W r D l f) k) := fun {A N} l nA hl f hf => by
    refine chair_in hc eb nA ce c4 (grp_sits H hl hf) dr ?_ hM hk
    cases l with
    | true => exact fs.2 (hl rfl) f hf
    | false =>
      have a := fs.1 (f + 1) hf
      rw [partG_eq]
      exact ⟨a.1, by show D.fst (f + 1) + ((0 : ℕ) : ℤ) ≤ _; omega, Nat.zero_le _, le_rfl, Int.natCast_nonneg _⟩
  rw [many_state H cut k hk nf]
  refine ⟨calc_in R.place H.ok.truth.pos.2 H.cut.cuts fs.1 i1 tn g5, ?_, fun x hx => ?_⟩
  · show ((List.range D.t).map _).toArray.size ≤ M
    rw [List.size_toArray, List.length_map, List.length_range]; omega
  · have hx : x ∈ ((List.range D.t).map (grpAt T G leg W r D k)).toArray := hx
    rw [List.mem_toArray] at hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    have hf := List.mem_range.1 hf
    refine ⟨cn false nT (fun q => by cases q) f hf, fun l hl => ?_, ?_⟩
    · have hl : (if leg then some (chairAt G W r (partG W r D true f) k) else none) = some l := hl
      split_ifs at hl with q
      obtain rfl := Option.some.inj hl
      exact cn true nG (fun _ => q) f hf
    · show (ptsOf W (D.slab r.G.I (f + 1)) r.G.I.D₀).length ≤ M
      have p := pts_le H.ok.truth (grp_fits H (l := false) (fun q => by cases q) hf).place r.G.I.D₀
      rw [partG_eq] at p
      have p : (ptsOf W (D.slab r.G.I (f + 1)) r.G.I.D₀).length ≤ W.n := p
      omega

/-- The same at every time: a save changes nothing here. -/
theorem many_in {T G : SMaker} {NT : ℕ → T.State → Prop} {NG : ℕ → G.State → Prop} (eb : E.b = b) (ok : r.Ok W E) (lv : Lv (h + 1) leg W r) (g : Right leg W r.G) (big : r.G.N.S < r.G.Z.length)
    (nT : SNum T E (Lv h false) e NT) (nG : SNum G E (Lv h true) e NG) (ce : c ≤ e) (c4 : 4 ≤ c) (dr : Drawn W) (tm : Tame W r.G)
    (hM : base W E r ^ e ≤ M) (hk : k ≤ r.cs.length) : manyN NT NG M (bst leg (many solvers leg T G) r k) := by
  obtain ⟨H, -⟩ := setup_ok ok lv g big
  by_cases f : r.fin k
  · obtain ⟨j, D, q⟩ := fin_cmd f
    obtain ⟨rfl, q'⟩ := q hk
    rw [bst_finish (X := many solvers leg T G) q']
    exact many_calm hc eb H rfl nT nG ce c4 dr tm hM (by omega) (fin_last ok.right lv.1 q')
  · exact many_calm hc eb H rfl nT nG ce c4 dr tm hM hk f

/-- **All levels**, with one bound. -/
theorem levels_num (eb : E.b = b) (c4 : 4 ≤ c) (he : 3 * c + 11 ≤ e) : ∀ h leg, SNum (fixS solvers h leg) E (Lv h leg) e (fixN h leg) := by
  -- the common part of the two bodies
  have com : ∀ {W r leg} {X : Body} {StN : ℕ → X.St → Prop} {M k : ℕ}, r.Ok W E → Drawn W → Tame W r.G → Once r → Right leg W r.G → base W E r ^ e ≤ M → k ≤ r.cs.length →
      ((StN M (bst leg X r k)) → datedNum StN M (r.splay (dated leg X) k)) ∧ fewN M (bst leg (few leg) r k) := fun {W r leg X StN M k} ok dr tm o g hM hk => by
    obtain ⟨⟨g1, g2, g3⟩, -⟩ := hc E W r eb ok dr tm _ le_rfl
    have y2 := two_base (W := W) (E := E) (r := r)
    have t := twenty_pow (c := c) y2 (base_up he hM) (by omega)
    have t : 20 * (base W E r ^ c) ^ 3 ≤ M := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)).trans t
    exact ⟨dated_in ok.truth ok.right g g1 g2 o t (g3.trans (base_up (by omega) hM)) hk, few_in ok.truth ok.right g g1 g2 o t hk⟩
  intro h
  induction h with
  | zero =>
    intro leg W r ok dr lv tm M hM k hk
    show eitherN _ _ M (r.splay (choose (noSourceT leg) idleS (dated leg (few leg))) k)
    cases p : (noSourceT leg r.G).val with
    | true => rw [choose_left p]; trivial
    | false =>
      rw [choose_right p]
      have g : Right leg W r.G := right_of ok fun l s => by rw [(no_source leg r.G).1.2 ⟨l, s⟩] at p; cases p
      have := com (X := few leg) (StN := fewN) ok dr tm lv.1 g hM hk
      exact this.1 this.2
  | succ h ih =>
    intro leg W r ok dr lv tm M hM k hk
    show eitherN _ _ M (r.splay (choose (noSourceT leg) idleS (choose fewT (dated leg (few leg)) (dated leg (many solvers leg (fixS solvers h false) (fixS solvers h true))))) k)
    cases p : (noSourceT leg r.G).val with
    | true => rw [choose_left p]; trivial
    | false =>
      rw [choose_right p]
      have g : Right leg W r.G := right_of ok fun l s => by rw [(no_source leg r.G).1.2 ⟨l, s⟩] at p; cases p
      show eitherN _ _ M (r.splay (choose fewT (dated leg (few leg)) (dated leg (many solvers leg (fixS solvers h false) (fixS solvers h true)))) k)
      cases p' : (fewT r.G).val with
      | true =>
        rw [choose_left p']
        have := com (X := few leg) (StN := fewN) ok dr tm lv.1 g hM hk
        exact this.1 this.2
      | false =>
        rw [choose_right p']
        have big : r.G.N.S < r.G.Z.length := by
          by_contra q
          rw [(few_test r.G).1.2 (by omega)] at p'; cases p'
        exact (com (X := many solvers leg (fixS solvers h false) (fixS solvers h true)) (StN := manyN (fixN h false) (fixN h true)) ok dr tm lv.1 g hM hk).1
          (many_in hc eb ok lv g big (ih false) (ih true) (by omega) c4 dr tm hM hk)
end

/-- **lem:fixed, the size of its numbers.** -/
theorem fixed_num (b : ℕ) : ∃ e₀, ∀ n H e leg, e₀ ≤ e → SNum (fixed solvers leg) ⟨b, n, H⟩ (fun _ r => Once r ∧ (leg = false → r.G.src = [])) e (fixedNum leg) := by
  obtain ⟨c, c4, hc⟩ := given_poly b
  refine ⟨3 * c + 11, fun n H e leg he W r ok dr p tm M hM k hk => ?_⟩
  rw [fixed_play]
  have x := pts_le ok.truth ok.right.place r.G.I.D₀
  rw [← ok.right.list, ok.size] at x
  have lv : Lv r.G.N.h leg W r := ⟨p.1, p.2, by rw [ok.nums.1]; exact x.trans ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans ok.nums.2.deep)⟩
  exact ⟨(hc _ W r rfl ok dr tm M (base_up (by omega) hM)).1.1.1.2.2, levels_num hc rfl c4 he _ leg W r ok dr lv tm M hM k hk⟩

end RangeLIS.Short.Fixed
