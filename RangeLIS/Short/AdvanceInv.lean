import RangeLIS.Short.AdvanceDesk
import RangeLIS.Short.AdvanceStatic

/-!
# Short proof: the invariant of the state, and three clauses of the kit

`Inv`: what is true between two saves.  `prof_cheap`: a profile is read for `≲ 1`, with an exponent that belongs to the birth only.  `inv_desk`: the desk is right for all terms that are prepared.  `inv_last`: the last profiles are read with the small exponent.  `inv_follows`: units have been suspended or replaced; the terms that stay keep their records, because these depend on a view only through rectangle and pivots.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeOuter (Price lg)
open Pass (mx)

/-- **The invariant**, at the save `u`, with the exponents `β` for the static scores and `K` for the records; `T f j`: the term is prepared. -/
structure AInv (b β K : ℕ) (C : Calc) (W : Truth) (u : ℕ) (G : ℕ → GView) (T : ℕ → ℕ → Prop) (s : ASt) : Prop where
  truth : W.Ok b ∧ 2 ^ 64 ≤ W.n
  ok : ∃ now, C.Ok W now ∧ C.I.D₀ ≤ u ∧ u ≤ now
  size : s.Size C
  digits : s.d ≤ 2 * L W.n
  names : C.i₁ - C.fst C.t ≤ W.n
  born : Born s C (L W.n ^ β)
  gains : GainsAt s (clk W.n u) s.gain C fun _ _ => u
  terms : Terms W.n (L W.n ^ K) (clk W.n u) s s.terms C W G T (fun _ => u) fun _ _ => u

section
variable {b β K : ℕ} {C : Calc} {W : Truth} {u : ℕ} {G G' : ℕ → GView} {T T' : ℕ → ℕ → Prop} {s : ASt}

theorem AInv.range (h : AInv b β K C W u G T s) : C.I.e - C.I.d ≤ W.n := by
  obtain ⟨now, ok, -⟩ := h.ok
  exact (place_long h.truth.1 ok.place.1).2.2

/-- **Other views.** -/
theorem inv_follows (h : AInv b β K C W u G T s) (F : Follows C G G' T') (sub : ∀ f j, T' f j → T f j) : AInv b β K C W u G' T' s :=
  { h with
    terms := ⟨h.terms.1, fun f f1 f2 f3 j a τ' e' => by
      obtain ⟨τ, e, st⟩ := F f f1 f2 j a τ' e'
      obtain ⟨r, r1, r2⟩ := h.terms.2 f f1 f2 f3 j (sub f j a) τ e
      have eb := st.1
      refine ⟨r, by rw [eb]; exact r1, ⟨r2.fits.stays st, fun i a b => ?_, r2.cols.stays st⟩⟩
      rw [eb]; exact (r2.now i a b).stays st⟩ }
end

/-- **Profiles**: the exponent `γ` depends on the birth only. -/
theorem prof_cheap (β : ℕ) : ∃ γ, ∀ {b K : ℕ} {C : Calc} {W : Truth} {u : ℕ} {G : ℕ → GView} {T : ℕ → ℕ → Prop} {s : ASt}, AInv b β K C W u G T s → ∀ f ≤ C.t, (s.prof f).Reads (C.shape C.I f) (C.F u f) (L W.n ^ γ) := by
  obtain ⟨P, h⟩ := prof_spec
  refine ⟨β + (P.c + P.e + 0 + 1) + 3, fun {b K C W u G T s} i f hf x z fe => ?_⟩
  obtain ⟨now, ok, -⟩ := i.ok
  obtain ⟨a1, a2⟩ := h W.n _ (L W.n ^ β) s C W now u ok i.size i.range i.born i.gains f hf x z fe
  refine ⟨a1, a2.trans ?_⟩
  have L6 := Text.six_le W.n
  have u1 : P.unit W.n 0 ≤ L W.n ^ (P.c + P.e + 0 + 1) := Text.unit_le (a := 0) P (Text.lg_le_L W.n) (Nat.zero_le _)
  have d := i.digits
  set A := L W.n ^ β
  set B := L W.n ^ (P.c + P.e + 0 + 1)
  have A1 : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have B1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  calc A + 2 * s.d + 1 + P.unit W.n 0 ≤ A + 4 * L W.n + 1 + B := by omega
    _ ≤ A * B * (L W.n * L W.n * L W.n) := by
      have h1 : A ≤ A * B := Nat.le_mul_of_pos_right _ B1
      have h2 : B ≤ A * B := Nat.le_mul_of_pos_left _ A1
      have h3 : 36 * L W.n ≤ L W.n * L W.n * L W.n := by nlinarith
      nlinarith
    _ = _ := by rw [pow_add, pow_add]; ring

/-- (D3) through the search for the layer. -/
theorem edge_late {s : ASt} {G : ℕ → GView} {f j q c κ : ℕ} {t : Pass.Term} {l : LayerView} {R : LRec} (hv : (s.layT (G f) f j q).val = some (t, l, R)) (hc : (s.layT (G f) f j q).cost ≤ c) (last : Bool) {x W : ℤ} {g : ℤ → ℤ}
    (h : Picks (if last then R.hi x else R.lo x) g κ 1 W) : Picks ((s.desk G).edge f j q last x) g (c + κ) 1 W := fun u v a1 a2 a3 => by
  have := h u v a1 a2 a3
  simp only [ASt.desk, val_bind, cost_bind, hv]
  cases last
  · exact ⟨this.1, Nat.add_le_add hc this.2⟩
  · exact ⟨this.1, Nat.add_le_add hc this.2⟩

set_option maxHeartbeats 800000 in
/-- **The desk.**  `a`: the exponent of the reads of the views. -/
theorem inv_desk (β K a : ℕ) : ∃ a', ∀ {b : ℕ} {C : Calc} {W : Truth} {u : ℕ} {G : ℕ → GView} {T : ℕ → ℕ → Prop} {s : ASt}, AInv b β K C W u G T s → ReadsAt C W G u W.n (L W.n ^ a) →
    (∀ f j, 1 ≤ f → f ≤ C.t → ((G f).term j).val ≠ none → T f j) → (s.desk G).Good C W u (L W.n ^ a') G := by
  obtain ⟨γ, h₁⟩ := prof_cheap β
  obtain ⟨P₁, h₂⟩ := layer_desk
  obtain ⟨P₂, h₃⟩ := cel_old
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₁.unit n κ + P₂.unit n κ := by cheap
  set e := K + γ + a with ee
  set x := P.c + P.e + e + 1 with ex
  refine ⟨x + e + 3, fun {b C W u G T s} i hG hT => ⟨fun f hf => ?_, fun f f1 f2 f3 j τ ej => ?_⟩⟩
  · exact fun p z fe => (h₁ i f hf p z fe).imp id fun q => q.trans (Text.pow_mono _ (by omega))
  obtain ⟨D, κ₀, cφ, cρ, fin, src, g, -⟩ := hG f f1 f2
  have L6 := Text.six_le W.n
  set y := L W.n ^ e with ey
  have pr := (hP W.n y).trans (Text.unit_le (a := e) P (Text.lg_le_L W.n) (le_of_eq ey))
  beta_reduce at pr
  have rd : ∀ {A : Mat} {S : BelowHalf.Meet.Shape} {m : Entry} {c : ℕ}, m.Reads S A (L W.n ^ c) → c ≤ e → m.Reads S A y := fun h c p z fe => (h p z fe).imp id fun q => q.trans (Text.pow_mono _ c)
  have pf : (s.prof (f - 1)).Reads (full (C.fst (f - 1)) C.i₁ τ.box.X₀ τ.box.X₁) (C.F u (f - 1)) y := fun p z fe => by
    obtain ⟨p1, z1, z2⟩ := feas_full.1 fe
    have bx := ((g.term j).2.2 τ ej).box.1
    have b1 : C.I.d ≤ τ.box.X₀ := bx.x₀
    have b2 : τ.box.X₁ ≤ C.I.e := bx.x₁
    exact rd (h₁ i (f - 1) (by omega)) (by omega) p z (feas_full.2 ⟨p1, b1.trans z1, z2.trans b2⟩)
  obtain ⟨r, r1, r2⟩ := i.terms.2 f f1 f2 f3 j (hT f j f1 f2 (by rw [ej]; simp)) τ ej
  have tg := (g.term j).2.2 τ ej
  have bx := tg.box
  have rg := i.range
  have b1 : C.I.d ≤ τ.box.X₀ := bx.1.x₀
  have b2 : τ.box.X₁ ≤ C.I.e := bx.1.x₁
  have b3 : C.I.d ≤ τ.box.C₀ := bx.1.c₀
  have b4 : τ.box.C₁ ≤ C.I.e := bx.1.c₁
  have cost : ∀ {c : ℕ}, c ≤ 3 * L W.n ^ a + 3 * s.d + 1 + (P₁.unit W.n y + P₂.unit W.n y) → c ≤ L W.n ^ (x + e + 3) := fun {c} hc => by
    have d := i.digits
    have h1 : L W.n ^ a ≤ y := Text.pow_mono _ (by omega)
    set A := L W.n ^ x
    have A1 : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
    have B1 : 1 ≤ y := Nat.one_le_pow _ _ (by omega)
    calc c ≤ 3 * y + 6 * L W.n + 1 + A := by omega
      _ ≤ A * y * (L W.n * L W.n * L W.n) := by
        have h1 : A ≤ A * y := Nat.le_mul_of_pos_right _ B1
        have h2 : y ≤ A * y := Nat.le_mul_of_pos_left _ A1
        have h3 : 36 * L W.n ≤ L W.n * L W.n * L W.n := by nlinarith
        nlinarith
      _ = _ := by rw [pow_add, pow_add]; ring
  have fits := r2.fits
  have now := r2.now
  have cols := r2.cols
  unfold TRec.Fits at fits
  unfold TRec.At at now
  unfold TRec.Cols at cols
  unfold Desk.TermOk
  cases b : τ.body with
  | ord m =>
    rw [b] at fits now
    cases r with
    | high => exact fits.elim
    | ord Ke =>
      obtain ⟨c1, c2⟩ := find_spec (g.term j).1 ej r1
      obtain ⟨I, hI⟩ := h₃ W.n y _ Ke τ.box.X₀ τ.box.X₁ τ.box.C₀ τ.box.C₁ (C.fst (f - 1)) C.i₁ τ.box.X₀ (fun i x => C.F u (f - 1) i x - C.F u (f - 1) i τ.box.X₀) (C.F u (f - 1)) (transAt W (C.slab C.I f) u) (fun i => C.F u (f - 1) i τ.box.X₀)
        (s.prof (f - 1)) (s.prof (f - 1)) m.old (by omega) (by omega) (fun i a b => (now i a b).mono (Text.pow_mono _ (by omega))) (fun _ _ _ _ _ _ => by ring) (fun i a b => pf i _ (feas_full.2 ⟨⟨a, b⟩, le_rfl, bx.1.x⟩)) pf (rd (tg.ord m b).old (by omega))
      refine ⟨I, OldRow.Old.Good.mono (late_good (c := L W.n ^ a + 3 * s.d + 1) ?_ ?_ hI) (cost (by omega))⟩
      · simp only [val_bind, c1, b, val_pure]
      · simp only [val_bind, cost_bind, c1, b, cost_pure]; omega
  | high ls =>
    rw [b] at fits now cols
    cases r with
    | ord => exact fits.elim
    | high Rs =>
      intro q l hq w1
      obtain ⟨-, -, few, lg, -⟩ := tg.high ls b
      have ql := (List.getElem?_eq_some_iff.1 hq).1
      have mem : l ∈ ls := List.mem_of_getElem? hq
      have qR : q < Rs.length := by rw [← fits.length_eq]; exact ql
      have eq : ls.get ⟨q, ql⟩ = l := (List.getElem?_eq_some_iff.1 hq).2
      have hR : Rs[q]? = some (Rs.get ⟨q, qR⟩) := List.getElem?_eq_getElem qR
      obtain ⟨c1, c2⟩ := lay_spec (g.term j).1 ej b r1 hq hR few
      have now' : ∀ i, C.fst (f - 1) ≤ i → i ≤ C.i₁ → (Rs.get ⟨q, qR⟩).At y (clk W.n u) τ.box l.W i (fun x => C.F u (f - 1) i x - C.F u (f - 1) i τ.box.X₀) (l.at_ W (C.slab C.I f) u).fl (l.at_ W (C.slab C.I f) u).sl := fun i a b => by
        have := (List.forall₂_iff_get.1 (now i a b)).2 q ql qR
        rw [eq] at this
        exact ⟨(this w1).1.mono (Text.pow_mono _ (by omega)), (this w1).2.mono (Text.pow_mono _ (by omega))⟩
      have col := (List.forall₂_iff_get.1 cols).2 q ql qR
      rw [eq] at col
      have lg := lg l mem
      have fp := few_pivots lg (by have k := tg.kind; have := bx.1.x; split_ifs at k <;> omega)
      have W1 : l.W = l.ps.size := rfl
      obtain ⟨⟨I, hI⟩, I', hI'⟩ := h₂ W.n y _ (Rs.get ⟨q, qR⟩) l τ.box (C.fst (f - 1)) C.i₁ (C.F u (f - 1)) _ _ (s.prof (f - 1)) bx.1.x (by omega) (by omega) (by omega) (by omega) now' pf (rd lg.fst.old (by omega)) (rd lg.snd.old (by omega))
      refine ⟨⟨I, OldRow.Old.Good.mono (late_good (c := 3 * L W.n ^ a + 3 * s.d + 1) ?_ ?_ hI) (cost (by omega))⟩, ⟨I', OldRow.Old.Good.mono (late_good (c := 3 * L W.n ^ a + 3 * s.d + 1) ?_ ?_ hI') (cost (by omega))⟩, fun z hz => ?_⟩
      · simp only [val_bind, c1, val_pure]
      · simp only [val_bind, cost_bind, c1, cost_pure]; omega
      · simp only [val_bind, c1, val_pure]
      · simp only [val_bind, cost_bind, c1, cost_pure]; omega
      · have big : L W.n ^ K + (3 * L W.n ^ a + 3 * s.d + 1) ≤ L W.n ^ (x + e + 3) := by
          have h1 : L W.n ^ a ≤ y := Text.pow_mono _ (by omega)
          have h2 : L W.n ^ K ≤ y := Text.pow_mono _ (by omega)
          have d := i.digits
          have h4 : L W.n ^ (e + 3) ≤ L W.n ^ (x + e + 3) := Text.pow_mono _ (by omega)
          have h3 : 36 * L W.n ≤ L W.n * L W.n * L W.n := by nlinarith
          have h5 : L W.n ^ (e + 3) = y * (L W.n * L W.n * L W.n) := by rw [pow_add]; ring
          have B1 : 1 ≤ y := Nat.one_le_pow _ _ (by omega)
          nlinarith
        obtain ⟨p1, p2⟩ := col w1 z hz
        exact ⟨(edge_late c1 c2 false p1).dear (by omega), (edge_late c1 c2 true p2).dear (by omega)⟩

end RangeLIS.Short
