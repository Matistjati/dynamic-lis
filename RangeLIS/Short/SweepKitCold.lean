import RangeLIS.Short.SweepKitDefs

/-!
# Short proof: the desk of a low calculation, views that follow, and the cold start

**Paper:** `lem:cold-desk` (a) "also in a low calculation".  The three clauses of `LowKit.Ok` on `desk` and `cold`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (famReadT)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono)
open Pass (Term)

/-- **From the state to the desk of the contract.** -/
theorem kit_desk {π ω e κ' : ℕ} {C : Calc} {W : Truth} {u : ℕ} {G : ℕ → GView} {T : ℕ → ℕ → Prop} {S : KitSt} (h : KitInv π ω C W u G T S) (hG : ReadsAt C W G u W.n e) (hT : ∀ f j, 1 ≤ f → f ≤ C.t → ((G f).term j).val ≠ none → T f j)
    (hκ : e + (7 * L W.n + 3) + ω + π ≤ κ') : (lowDesk S G).Good C W u κ' G := by
  refine ⟨fun f hf => (h.prof f hf).mono (by omega), fun f h1 h2 _ j τ hj => ?_⟩
  obtain ⟨D, κ, cφ, cρ, fin, src, g, -⟩ := hG f h1 h2
  obtain ⟨E, e1, e2⟩ := h.term f h1 h2 j τ (hT f j h1 h2 (by rw [hj]; simp)) hj
  have c1 : (S.term G f j).val = some E := by unfold KitSt.term; simp only [val_bind, hj, e1]
  have c2 : (S.term G f j).cost ≤ e + (7 * L W.n + 3) := by
    have a := (g.term j).1
    have b := S.find_cost f τ.box
    rw [h.nums.1] at b
    unfold KitSt.term; simp only [cost_bind, hj]; omega
  have lk : ∀ {υ : Type} (p : TermDesk → υ), (do let E ← S.term G f j; return E.map p : Steps (Option υ)).val = some (p E) ∧ (do let E ← S.term G f j; return E.map p : Steps (Option υ)).cost ≤ e + (7 * L W.n + 3) := fun p =>
    ⟨by rw [val_bind, c1]; rfl, by rw [cost_bind, cost_pure]; omega⟩
  unfold TermDesk.Good at e2
  unfold Desk.TermOk
  cases eb : τ.body with
  | ord s =>
    simp only [eb] at e2 ⊢
    obtain ⟨I, g'⟩ := e2
    exact ⟨I, (late_good (lk _).1 (lk _).2 g').mono (by omega)⟩
  | high ls =>
    simp only [eb] at e2 ⊢
    intro q l hq hs
    obtain ⟨⟨I₁, g₁⟩, ⟨I₂, g₂⟩, g₃⟩ := e2 q l hq hs
    refine ⟨⟨I₁, (late_good (lk fun E => E.site q).1 (lk fun E => E.site q).2 g₁).mono (by omega)⟩, ⟨I₂, (late_good (lk fun E => E.pivot q).1 (lk fun E => E.pivot q).2 g₂).mono (by omega)⟩, fun x hx => ?_⟩
    have ed : ∀ b p p', ((lowDesk S G).edge f j q b x p p').val = (E.edge q b x p p').val ∧ ((lowDesk S G).edge f j q b x p p').cost = (S.term G f j).cost + (E.edge q b x p p').cost := fun b p p' => by
      simp only [lowDesk, val_bind, cost_bind, c1, and_self]
    constructor <;> intro p p' h1 h2 h3
    · obtain ⟨a, b⟩ := (g₃ x hx).1 p p' h1 h2 h3
      rw [(ed _ _ _).1, (ed _ _ _).2]; exact ⟨a, by omega⟩
    · obtain ⟨a, b⟩ := (g₃ x hx).2 p p' h1 h2 h3
      rw [(ed _ _ _).1, (ed _ _ _).2]; exact ⟨a, by omega⟩

/-- **Later views.** -/
theorem kit_follows {π ω : ℕ} {C : Calc} {W : Truth} {u : ℕ} {G G' : ℕ → GView} {T T' : ℕ → ℕ → Prop} {S : KitSt} (h : KitInv π ω C W u G T S) (hF : Follows C G G' T') (hT : ∀ f j, T' f j → T f j) : KitInv π ω C W u G' T' S :=
  { h with
    term := fun f h1 h2 j τ' t e => by
      obtain ⟨τ, e', s⟩ := hF f h1 h2 j t τ' e
      obtain ⟨E, a, b⟩ := h.term f h1 h2 j τ (hT f j t) e'
      exact ⟨E, by rw [s.1]; exact a, b.stays s⟩ }

/-- **One more term**, after a cold start. -/
theorem kit_cold (a c : ℕ) : ∃ e, ∀ (b π ω : ℕ) (C : Calc) (W : Truth) (u : ℕ) (G : ℕ → GView) (T : ℕ → ℕ → Prop) (S : KitSt) (f j : ℕ) (τ : TermView), W.Ok b → KitInv π ω C W u G T S → π ≤ L W.n ^ c → L W.n ^ e ≤ ω → ReadsAt C W G u W.n (L W.n ^ a) →
    1 ≤ f → f ≤ C.t → ((G f).term j).val = some τ → Fresh W (C.slab C.I f) u τ →
    let r := coldLowT W.n S C.toCalcData f τ
    KitInv π ω C W u G (fun f' j' => T f' j' ∨ f' = f ∧ j' = j) r.val ∧ (r.val.low.last = S.low.last ∧ r.val.low.rects = S.low.rects) ∧ r.cost ≤ L W.n ^ e * (1 + τ.size + τ.points) + 3 * L W.n + 1 := by
  obtain ⟨e, he⟩ := cold_term a c
  refine ⟨e, fun b π ω C W u G T S f j τ hW h hω hω' hG h1 h2 hj hf => ?_⟩
  have hI := h.calc'.place
  obtain ⟨D, κ, cφ, cρ, fin, src, g, -⟩ := hG f h1 h2
  have good := (g.term j).2.2 τ hj
  have bx := good.box.1
  have slab : (C.slab C.I f).Ok W := by
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' h1
    exact slab_ok hI.1 h.calc'.cuts (by omega)
  have f₀ : f - 1 ≤ C.t := by omega
  have pf := h.prof (f - 1) f₀
  have rs := h.calc'.rise u hI.2.1 le_rfl (f - 1) f₀
  have bd : C.I.d ≤ τ.box.X₀ ∧ τ.box.X₁ ≤ C.I.e := ⟨bx.x₀, bx.x₁⟩
  have sub : ∀ {i s}, (full (C.fst (f - 1)) C.i₁ τ.box.X₀ τ.box.X₁).Feas i s → (C.shape C.I (f - 1)).Feas i s := fun k => by
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := feas_full.1 k
    exact feas_full.2 ⟨⟨k1, k2⟩, by omega, by omega⟩
  have P : Profiles (C.fst (f - 1)) C.i₁ τ.box.X₀ τ.box.X₁ (Om W.n) (C.F u (f - 1)) := by
    refine ⟨?_, fun i x i1 i2 x1 x2 => h.calc'.grow u hI.2.1 le_rfl (f - 1) f₀ i x i1 i2 (by omega) (by omega)⟩
    exact rising_full.2 fun s t j k k1 k2 k3 k4 k5 k6 => rising_full.1 rs s t j k k1 k2 k3 (by omega) k5 (by omega)
  obtain ⟨k1, k2⟩ := he b W (C.slab C.I f) u D κ cφ cρ fin τ (C.fst (f - 1)) C.i₁ (C.F u (f - 1)) (S.prof (f - 1)) hW slab good hf (h.names _ f₀) P fun i s k => ⟨(pf i s (sub k)).1, (pf i s (sub k)).2.trans hω⟩
  have corners : ∀ f, 1 ≤ f → f ≤ C.t → Corners W.n (2 * L W.n) (G f) := fun f h1 h2 => by
    obtain ⟨D, κ, cφ, cρ, fin, src, g, -⟩ := hG f h1 h2
    exact view_corners (by
      obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' h1
      exact slab_ok hI.1 h.calc'.cuts (by omega)) g
  have key := (corners f h1 h2).1 j τ hj
  have t := h.nums.2.2
  have pc := Dic.putT_cost (coldTermT W.n (C.fst (f - 1)) C.i₁ (S.prof (f - 1)) τ).val (3 * L S.n) (coldKey S.n f τ.box) S.low.cold
  intro r
  have look : ∀ (f' : ℕ) (τ' : TermView), f' ≤ C.t → corner W.n τ'.box < 2 ^ (2 * L W.n) → (r.val.find f' τ'.box).val = if coldKey W.n f' τ'.box = coldKey W.n f τ.box then some (coldTermT W.n (C.fst (f - 1)) C.i₁ (S.prof (f - 1)) τ).val else (S.find f' τ'.box).val := fun f' τ' hf' hc => by
    have q := Dic.getT_putT (coldTermT W.n (C.fst (f - 1)) C.i₁ (S.prof (f - 1)) τ).val (3 * L W.n) (coldKey W.n f τ.box) (coldKey W.n f' τ'.box) S.low.cold (key_lt (by omega) key) (key_lt (by omega) hc)
    simp only [r, coldLowT, KitSt.find, val_bind, val_pure, h.nums.1, q]
    split_ifs with s
    · rfl
    · rfl
  refine ⟨⟨h.nums, h.calc', h.names, h.prof, fun f' h1' h2' j' τ' hT hj' => ?_⟩, ⟨rfl, rfl⟩, ?_⟩
  · have key' := (corners f' h1' h2').1 j' τ' hj'
    rw [look f' τ' h2' key']
    by_cases s : coldKey W.n f' τ'.box = coldKey W.n f τ.box
    · obtain ⟨rfl, same⟩ := key_inj key' key s
      obtain rfl := (corners f' h1 h2).2 j' j τ' τ hj' hj same
      rw [hj] at hj'; cases hj'
      exact ⟨_, if_pos rfl, k1.congr hω' fun _ _ _ _ _ _ => rfl⟩
    · rw [if_neg s]
      rcases hT with hT | ⟨rfl, rfl⟩
      · exact h.term f' h1' h2' j' τ' hT hj'
      · rw [hj] at hj'; cases hj'; exact absurd rfl s
  · simp only [r, coldLowT, cost_bind, cost_pure]
    rw [h.nums.1] at pc ⊢
    omega

end RangeLIS.Short
