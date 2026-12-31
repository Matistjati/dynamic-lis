import RangeLIS.Short.CalcBoxes
import RangeLIS.Short.GroupSum

/-!
# Short proof, thm:calc: the slower helper

**Paper:** `sec:calc-helper`: "This is a helper with `C ≲ t k + Σ C_c` and with the price `t` for each member of a list."

`evts_sum`: "each event is in one slab" (and once more in the events of the whole calculation); `slow_good`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul

open RangeLIS.Steps
open RangeLIS.Curve (Screen Box Ordered OrderedPts Pack packT unpackT full full_feas pack_spec pack_length unpack_spec copies)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open Grp (zipT zipT_spec)

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {T : Trio τ} {dep : ℕ}

local notation "EE" => envOf T n C W K X u D dep

theorem count_add {α : Type} (p q r : α → Bool) (h1 : ∀ v, p v = true → r v = true) (h2 : ∀ v, q v = true → r v = true) (h3 : ∀ v, p v = true → q v = true → False) : ∀ l : List α, l.countP p + l.countP q ≤ l.countP r
  | [] => by simp
  | v :: l => by
    have ih := count_add p q r h1 h2 h3 l
    have a := h1 v; have b := h2 v; have c := h3 v
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    cases e1 : p v <;> cases e2 : q v <;> cases e3 : r v <;> simp_all <;> omega

/-- "A point is never flagged": the answers of the boxes, with the values at the points. -/
theorem fix_points {G : ℤ → ℤ → ℤ} {P : List Pack} {R : List (Option ℤ)} (h : List.Forall₂ (fun (x : Pack) o => ∀ c ∈ o, ∀ i z, x.1.Has i z → G i z = c) P R) :
    let F := List.zipWith (fun (x : Pack) (o : Option ℤ) => (x, if x.1.isPoint then some (G x.1.r₁ x.1.c₁) else o)) P R
    F.map Prod.fst = P ∧ F.countP (fun x => x.2.isNone) ≤ R.countP Option.isNone ∧ ∀ x ∈ F, x.1 ∈ P ∧ (x.1.1.isPoint = true → x.2 ≠ none) ∧ ∀ c ∈ x.2, ∀ i z, x.1.1.Has i z → G i z = c := by
  induction h with
  | nil => simp
  | @cons x o P R h _ ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    rw [List.zipWith_cons_cons]
    refine ⟨by rw [List.map_cons, i1], ?_, fun y hy => ?_⟩
    · rw [List.countP_cons, List.countP_cons]
      refine Nat.add_le_add i2 ?_
      by_cases p : x.1.isPoint = true
      · simp [p]
      · simp [p]
    · rcases List.mem_cons.1 hy with rfl | hy
      · refine ⟨List.mem_cons_self, fun p => by simp [p], fun c hc i z hz => ?_⟩
        by_cases p : x.1.isPoint = true
        · simp only [p, if_true, Option.mem_def, Option.some.injEq] at hc
          have p' : x.1.r₁ = x.1.r₂ ∧ x.1.c₁ = x.1.c₂ := of_decide_eq_true p
          obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
          dsimp only at a1 a2 a3 a4
          obtain rfl : i = x.1.r₁ := by omega
          obtain rfl : z = x.1.c₁ := by omega
          exact hc
        · simp only [p] at hc; exact h c hc i z hz
      · obtain ⟨j1, j2⟩ := i3 y hy; exact ⟨List.mem_cons_of_mem _ j1, j2⟩

/-- The events of the groups `1 … c` are different events. -/
theorem evts_upto (A : At b n ω κ cφ cρ C W K X u D src) : ∀ c ≤ C.t, ∑ g ∈ Finset.range c, C.evts W u D (g + 1) ≤ ((⟨C.I.g, C.I.a, C.cut c, C.I.d, C.I.e, C.I.D₀⟩ : Place).own W u D).length := by
  intro c
  induction c with
  | zero => intro _; simp
  | succ c ih =>
    intro hc
    rw [Finset.sum_range_succ]
    refine le_trans (Nat.add_le_add_right (ih (by omega)) _) ?_
    show _ + ((C.slab C.I (c + 1)).own W u D).length ≤ _
    unfold Place.own
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    have c1 := Grp.cuts_mono A c (c + 1) (by omega) hc
    have c0 := Grp.cuts_mono A 0 c (by omega) (by omega)
    have e := A.calc_.cuts.2.1.1
    refine count_add _ _ _ (fun v h => ?_) (fun v h => ?_) (fun v h h' => ?_) _
    · have h := of_decide_eq_true h; refine decide_eq_true ?_; unfold PaperText.Below.Ev.InBox at h ⊢; dsimp only at h ⊢; omega
    · have h : v.InBox (C.cut (c + 1 - 1)) (C.cut (c + 1)) C.I.d C.I.e := of_decide_eq_true h
      rw [Nat.add_sub_cancel] at h
      refine decide_eq_true ?_; unfold PaperText.Below.Ev.InBox at h ⊢; dsimp only at h ⊢; omega
    · have h := of_decide_eq_true h
      have h' : v.InBox (C.cut (c + 1 - 1)) (C.cut (c + 1)) C.I.d C.I.e := of_decide_eq_true h'
      rw [Nat.add_sub_cancel] at h'
      unfold PaperText.Below.Ev.InBox at h h'; dsimp only at h h'; omega

/-- **Each event is counted at most twice.** -/
theorem evts_sum (A : At b n ω κ cφ cρ C W K X u D src) : ∑ g ∈ Finset.range (C.t + 1), C.evts W u D g ≤ 2 * (C.I.own W u D).length := by
  rw [Finset.sum_range_succ']
  have h := evts_upto A C.t le_rfl
  rw [A.calc_.cuts.2.1.2] at h
  have : C.evts W u D 0 = (C.I.own W u D).length := rfl
  have e : (⟨C.I.g, C.I.a, C.I.b, C.I.d, C.I.e, C.I.D₀⟩ : Place) = C.I := rfl
  rw [e] at h
  omega

variable (κ cφ cρ C W u D) in
/-- The part of the time that does not depend on the list. -/
def fixedLoad : ℕ := (κ * (C.t + 1) + 2 * (κ * cφ + cρ)) * (C.I.own W u D).length

theorem load_split (A : At b n ω κ cφ cρ C W K X u D src) (N : ℕ) : allLoad κ cφ cρ C W u D N ≤ κ * (C.t + 1) * (N + 1) + fixedLoad κ cφ cρ C W u D := by
  have h := evts_sum A
  have e : allLoad κ cφ cρ C W u D N = κ * (C.t + 1) * (N + 1) + κ * (C.t + 1) * (C.I.own W u D).length + (κ * cφ + cρ) * ∑ g ∈ Finset.range (C.t + 1), C.evts W u D g := by
    unfold allLoad load bulk
    rw [Finset.mul_sum]
    have : ∀ g ∈ Finset.range (C.t + 1), κ * (N + (C.I.own W u D).length + 1 + cφ * C.evts W u D g) + cρ * C.evts W u D g = κ * (N + 1 + (C.I.own W u D).length) + (κ * cφ + cρ) * C.evts W u D g := fun g _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  rw [e]; unfold fixedLoad
  have := Nat.mul_le_mul_left (κ * cφ + cρ) h
  nlinarith

/-- What all calls have in common. -/
structure Sized (n : ℕ) (C : Calc) (dep : ℕ) : Prop where
  deep : 4 * n + 4 ≤ 2 ^ dep
  one : 1 ≤ dep
  few : 4 * (dep + 3) ≤ L n ^ 3
  small : 2 ^ (dep + 1) ≤ n ^ 2
  shape : 2 * (C.i₁ - C.fst C.t) + 2 * (C.I.e - C.I.d) + 1 ≤ 2 ^ dep

theorem final_time {F S ℓ N κ' ρ₀ t : ℕ} (hN : N ≤ ℓ) (hF : 1 ≤ F) (hκ : 1 ≤ κ') (hS : S ≤ κ' * (t + 1) * (2 * N + 1) + ρ₀) : 2 * (F * S) + 8 * ℓ + 10 * N + 12 ≤ 24 * F * (κ' * (t + 1)) * (ℓ + 1) + 2 * F * ρ₀ := by
  have a : 1 ≤ F * (κ' * (t + 1)) := Nat.mul_pos hF (Nat.mul_pos hκ (Nat.succ_pos _))
  have b1 : ℓ + 1 ≤ F * (κ' * (t + 1)) * (ℓ + 1) := Nat.le_mul_of_pos_left _ a
  have c : F * S ≤ F * (κ' * (t + 1) * (2 * (ℓ + 1)) + ρ₀) := Nat.mul_le_mul_left _ (hS.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _))
  have e : F * (κ' * (t + 1) * (2 * (ℓ + 1)) + ρ₀) = 2 * (F * (κ' * (t + 1)) * (ℓ + 1)) + F * ρ₀ := by ring
  have e2 : 24 * F * (κ' * (t + 1)) * (ℓ + 1) + 2 * F * ρ₀ = 24 * (F * (κ' * (t + 1)) * (ℓ + 1)) + 2 * (F * ρ₀) := by ring
  rw [e2]; omega

/-- **The slower helper is good.** -/
theorem slow_good {M : ℕ} (A : At b n ω κ cφ cρ C W K X u D src) (hT : TrioOk n κ cφ cρ C W K X u D T M) (Z : Sized n C dep) (hM : 1 ≤ M) :
    (slowScreen EE).Good (C.shape C.I C.t) (fun i z => C.F D C.t i z - C.F u C.t i z) (24 * factor M dep * (κ * (C.t + 1))) (allFlags cφ M C W u D) (2 * factor M dep * fixedLoad κ cφ cρ C W u D) := by
  obtain ⟨hd, d1, few, small, shape⟩ := Z
  have few' : 4 * (dep + 3) ≤ L W.n ^ 3 := by rw [A.truth.2.1]; exact few
  have hκ := A.size.2.2
  have F1 : 1 ≤ factor M dep := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos d1)) (by omega)
  have p2 : 2 ^ (dep + 1) = 2 * 2 ^ dep := by ring
  have p3 : 2 ^ (dep + 2) = 4 * 2 ^ dep := by ring
  -- the paths of the first corners of the packed list
  have firsts : ∀ P : List Pack, (∀ x ∈ P, x.1.In (C.shape C.I C.t)) → P.Pairwise (fun x y => x.1.r₂ ≤ y.1.r₁ ∧ x.1.c₂ ≤ y.1.c₁) → P.length ≤ 2 ^ dep →
      (waysT EE (P.map fun x : Pack => (x.1.r₁, x.1.c₁))).val.map (fun a => a.2) = P.map (fun x => C.F D C.t x.1.r₁ x.1.c₁ - C.F u C.t x.1.r₁ x.1.c₁) ∧
        (waysT EE (P.map fun x : Pack => (x.1.r₁, x.1.c₁))).cost ≤ factor M dep * allLoad κ cφ cρ C W u D (2 * P.length) := fun P h1 h2 h3 => by
    have ok : PairsOk C (P.map fun x : Pack => (x.1.r₁, x.1.c₁)) := by
      refine ⟨fun p hp => ?_, List.pairwise_map.2 (h2.imp_of_mem fun {x y} hx _ h => ⟨(h1 x hx).1.1.trans h.1, (h1 x hx).1.2.trans h.2⟩)⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact full_feas.1 ((h1 x hx).2 _ _ ⟨⟨le_rfl, (h1 x hx).1.1⟩, le_rfl, (h1 x hx).1.2⟩)
    obtain ⟨w1, w2⟩ := ways_spec (T := T) (dep := dep) A hT hd d1 hM few' ok (by rw [List.length_map]; omega) (by rw [List.length_map]; have := Nat.one_le_two_pow (n := dep); omega)
    rw [List.length_map] at w2
    refine ⟨?_, w2.trans ((ways_time hκ d1 hM).trans ?_)⟩
    · have e := congrArg (List.map fun p : ℤ × ℤ => C.F D C.t p.1 p.2 - C.F u C.t p.1 p.2) w1.same
      rw [List.map_map, List.map_map] at e
      refine Eq.trans (List.map_congr_left fun a ha => ?_) e
      exact (w1.right a ha).2
    · refine Nat.mul_le_mul ?_ (allLoad_mono (by omega))
      unfold factor
      gcongr <;> omega
  constructor
  · intro L hL o
    set B := L.map (fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box)) with hB
    have inB : ∀ b ∈ B, b.In (C.shape C.I C.t) := fun b hb => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      refine ⟨⟨le_rfl, le_rfl⟩, fun p j ⟨⟨h1, h2⟩, h3, h4⟩ => ?_⟩
      obtain rfl : p = x.1 := le_antisymm h2 h1
      obtain rfl : j = x.2 := le_antisymm h4 h3
      exact hL x hx
    have oB : Ordered B := List.pairwise_map.2 o
    obtain ⟨p1, p2', p3', p4⟩ := pack_spec B (fun b hb => (inB b hb).1) oB
    obtain ⟨p5, p6⟩ := pack_length inB oB shape
    have lB : B.length = L.length := List.length_map _
    obtain ⟨f1, f2⟩ := firsts _ (fun x hx => inB _ (p2' x hx).1) (p3'.imp fun h => h.1) p6
    set P := (packT B).val with hP
    set V := (waysT EE (P.map fun x : Pack => (x.1.r₁, x.1.c₁))).val with hV
    obtain ⟨z1, z2⟩ := zipT_spec (fun (x : Pack) (w : Way × ℤ) => (x, some w.2)) P V
    have ez : List.zipWith (fun (x : Pack) (w : Way × ℤ) => (x, some w.2)) P V = P.map fun x => (x, some (C.F D C.t x.1.r₁ x.1.c₁ - C.F u C.t x.1.r₁ x.1.c₁)) := by
      have : List.zipWith (fun (x : Pack) (w : Way × ℤ) => (x, some w.2)) P V = List.zipWith (fun x v => (x, some v)) P (V.map fun a => a.2) := by rw [List.zipWith_map_right]
      rw [this, f1, List.zipWith_map_right, List.zipWith_self]
    rw [ez] at z1
    obtain ⟨u1, -, u3⟩ := unpack_spec (A := fun b o => o = some (C.F D C.t b.r₁ b.c₁ - C.F u C.t b.r₁ b.c₁)) (P.map fun x => (x, some (C.F D C.t x.1.r₁ x.1.c₁ - C.F u C.t x.1.r₁ x.1.c₁)))
      (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; rfl) (fun x hx e => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; cases e)
    have ec : copies ((P.map fun x => (x, some (C.F D C.t x.1.r₁ x.1.c₁ - C.F u C.t x.1.r₁ x.1.c₁))).map Prod.fst) = B := by rw [List.map_map]; exact (congrArg copies (List.map_id P)).trans p1
    rw [ec] at u1 u3
    rw [lB] at u3
    rw [List.length_map] at u3
    have ul := u1.length_eq
    unfold slowScreen
    simp only [val_bind, cost_bind, val_mapL, cost_mapL]
    rw [← hB, ← hP, ← hV, z1]
    constructor
    · rw [hB, List.forall₂_map_left_iff] at u1
      refine List.ext_getElem (by rw [List.length_map, List.length_map, ← ul, lB]) fun i h1 h2 => ?_
      rw [List.getElem_map, List.getElem_map]
      have := u1.get (i := i) (by simpa using h2) (by simpa using h1)
      simp only [List.get_eq_getElem] at this
      rw [this]; rfl
    · refine le_trans ?_ (final_time (p5.trans_eq lB) F1 hκ (load_split A (2 * P.length)))
      rw [lB] at p4 ul
      omega
  · intro B inB oB
    obtain ⟨p1, p2', p3', p4⟩ := pack_spec B (fun b hb => (inB b hb).1) oB
    obtain ⟨p5, p6⟩ := pack_length inB oB shape
    obtain ⟨f1, f2⟩ := firsts _ (fun x hx => inB _ (p2' x hx).1) (p3'.imp fun h => h.1) p6
    set P := (packT B).val with hP
    set V := (waysT EE (P.map fun x : Pack => (x.1.r₁, x.1.c₁))).val with hV
    obtain ⟨b1, b2, b3⟩ := boxes_spec (T := T) (dep := dep) A hT hd d1 hM few' (bs := P.map Prod.fst) (fun b hb => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb; exact inB _ (p2' x hx).1)
      (List.pairwise_map.2 (p3'.imp fun h => h.1)) (by rw [List.length_map]; omega) (by rw [List.length_map]; have := Nat.one_le_two_pow (n := dep); omega)
    rw [List.length_map] at b3
    set R := (boxesT EE (P.map Prod.fst)).val with hR
    obtain ⟨z1, z2⟩ := zipT_spec (fun (x : Pack) (w : Way × ℤ) => (x, w.2)) P V
    have ez : List.zipWith (fun (x : Pack) (w : Way × ℤ) => (x, w.2)) P V = P.map fun x => (x, C.F D C.t x.1.r₁ x.1.c₁ - C.F u C.t x.1.r₁ x.1.c₁) := by
      have : List.zipWith (fun (x : Pack) (w : Way × ℤ) => (x, w.2)) P V = List.zipWith Prod.mk P (V.map fun a => a.2) := by rw [List.zipWith_map_right]
      rw [this, f1, List.zipWith_map_right, List.zipWith_self]
    rw [ez] at z1
    obtain ⟨y1, y2⟩ := zipT_spec (fun (x : Pack × ℤ) (o : Option ℤ) => (x.1, if x.1.1.isPoint then some x.2 else o)) (P.map fun x => (x, C.F D C.t x.1.r₁ x.1.c₁ - C.F u C.t x.1.r₁ x.1.c₁)) R
    rw [List.zipWith_map_left] at y1
    rw [List.length_map] at y2
    set F := List.zipWith (fun (x : Pack) (o : Option ℤ) => (x, if x.1.isPoint then some (C.F D C.t x.1.r₁ x.1.c₁ - C.F u C.t x.1.r₁ x.1.c₁) else o)) P R with hF
    rw [List.forall₂_map_left_iff] at b1
    have F2 := fix_points (G := fun i z => C.F D C.t i z - C.F u C.t i z) b1
    obtain ⟨g1, g2, g3⟩ := F2
    obtain ⟨u1, u2, u3⟩ := unpack_spec (A := fun b o => ∀ c ∈ o, ∀ i z, b.Has i z → C.F D C.t i z - C.F u C.t i z = c) F (fun x hx => (g3 x hx).2.2)
      (fun x hx e => (p2' x.1 (g3 x hx).1).2.2.resolve_right fun p => (g3 x hx).2.1 p e)
    have Fl : F.length = P.length := by rw [← g1, List.length_map]
    rw [g1, p1] at u1 u3
    rw [Fl] at u3
    unfold slowScreen
    simp only [val_bind, cost_bind, val_mapL, cost_mapL]
    rw [← hP, ← hV, ← hR, z1, y1]
    refine ⟨u1, u2.trans (g2.trans b2), ?_⟩
    refine le_trans ?_ (final_time p5 F1 hκ (load_split A (2 * P.length)))
    omega

end

end RangeLIS.Short.Calcul
