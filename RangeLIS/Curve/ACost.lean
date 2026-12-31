import RangeLIS.Curve.AKitDates

/-!
# D6 for the logs: what new regions cost

**Paper:** `lem:setup`.

`renew_sum`: "A replacement or a first split, including its whole new vertical subtree, costs `≲ S²`": all regions that replace one with `h` records have together `≲ h` records, and there are `≲ 1 + h / S²` of them.  `enters_cost`: their logs.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.PaperText.Below (Ev)
open DynLIS.CubeOuter (lg)

variable {n N S Qs K m : ℕ} {fx : Fix} {Q : ℕ → List Point} {v : ℕ → ℕ × Ev} {st : LogSt}

/-- `Λ` bounds everything that is a power of the logarithm. -/
structure Rate (n : ℕ) (fx : Fix) (Λ : ℕ) : Prop where
  eight : 8 ≤ Λ
  log : lg n ≤ Λ
  b : fx.b ≤ Λ
  levels : Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat + 1 ≤ Λ
  tri : triangleGood.1.unit n 0 ≤ Λ
  change : changeGood.1.unit n 0 ≤ Λ

theorem parts_sum {l h : ℤ} {X : List Plan} {R : Finset ℤ} {Λ : ℕ} (hS : 1 ≤ S) (P : RangeLIS.Curve.Parts l h (X.map Plan.dom)) (hr : ∀ P ∈ X, P.p = held R P.dom ∧ (¬ P.dom.Small → S ^ 2 < P.p))
    (hΛ : Nat.clog 2 (h - l + 1).toNat + 1 ≤ Λ) : X.length ≤ 1 + 2 * Λ * held R (tri l h) ∧ (X.map fun P => S + P.p).sum ≤ S + 3 * Λ * held R (tri l h) := by
  have a := regions_le (S := S) P R hS fun b hb ns => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
    rw [← (hr p hp).1]; exact (hr p hp).2 ns
  have b := held_sum_le P R
  rw [List.length_map] at a
  rw [List.map_map] at b
  have e : X.map (held R ∘ Plan.dom) = X.map Plan.p := List.map_congr_left fun p hp => (hr p hp).1.symm
  rw [e] at b
  have c : (X.map fun P => S + P.p).sum = X.length * S + (X.map Plan.p).sum := by
    clear a b e hr P
    induction X with
    | nil => simp
    | cons p X ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
  rw [c]
  generalize held R (tri l h) = x at *
  have g : (Nat.clog 2 (h - l + 1).toNat + 1) * x ≤ Λ * x := Nat.mul_le_mul_right _ hΛ
  have k1 : S * (X.length * S) ≤ S * (S + 2 * (Λ * x)) := by
    have : S * (2 * (Λ * x)) ≥ 2 * (Λ * x) := Nat.le_mul_of_pos_left _ hS
    calc S * (X.length * S) = X.length * S ^ 2 := by ring
      _ ≤ S ^ 2 + 2 * (Λ * x) := by omega
      _ ≤ S * S + S * (2 * (Λ * x)) := by rw [← pow_two]; omega
      _ = _ := by ring
  have k2 := Nat.le_of_mul_le_mul_left k1 hS
  have k3 : S * X.length ≤ S * (1 + 2 * (Λ * x)) := by
    have : S * (2 * (Λ * x)) ≥ 2 * (Λ * x) := Nat.le_mul_of_pos_left _ hS
    calc S * X.length = X.length * S := Nat.mul_comm _ _
      _ ≤ S * 1 + S * (2 * (Λ * x)) := by omega
      _ = _ := by ring
  have k4 := Nat.le_of_mul_le_mul_left k3 hS
  have e1 : 2 * Λ * x = 2 * (Λ * x) := by ring
  have e2 : 3 * Λ * x = 3 * (Λ * x) := by ring
  rw [e1, e2]
  exact ⟨k4, by omega⟩

theorem renew_sum {c : Box} {X : List Plan} {R : Finset ℤ} {Λ : ℕ} (hS : 1 ≤ S) (hc : c.r₁ ≤ c.c₂) (q : Renew c (X.map Plan.dom)) (hr : ∀ P ∈ X, P.p = held R P.dom ∧ (¬ P.dom.Small → S ^ 2 < P.p))
    (hΛ : Nat.clog 2 (c.c₂ - c.r₁ + 1).toNat + 1 ≤ Λ) : X.length ≤ 1 + 2 * Λ * held R c ∧ (X.map fun P => S + P.p).sum ≤ S + 3 * Λ * held R c := by
  generalize hx : X.map Plan.dom = Y at q
  cases q with
  | same =>
    match X, hx with
    | [p], hx =>
      have e : p.dom = c := by simpa using hx
      have := (hr p List.mem_cons_self).1
      rw [e] at this
      have g : held R c ≤ 3 * Λ * held R c := Nat.le_mul_of_pos_left _ (by omega)
      simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_singleton, this]
      omega
  | split q => rw [← hx] at q; exact parts_sum hS q hr hΛ

/-- The log of one new generation. -/
theorem enter_cost (L : Live n N fx Q v) (hm : m ≤ N) {Λ : ℕ} (r : Rate n fx Λ) (hS : 1 ≤ S) (hK : 1 ≤ K) {P : Plan} (F : Fresh S fx Q v m P) {g : Gen} (hg : g.dom = P.dom) (ht : g.terms.length * S ≤ K * (S + P.p)) :
    (enterT fx Qs P g).cost + 2 ≤ 40 * (Λ * K) * (S + P.p) := by
  have lp : P.pts.length ≤ P.p := by rw [F.pts, F.p]; exact L.few hm _
  have ln : P.pts.length ≤ n := by rw [F.pts]; exact (List.length_filter_le _ _).trans (L.pts m hm).2
  have so : Pts P.pts fx.I.a fx.I.b P.dom.r₁ P.dom.c₂ := by rw [F.pts]; exact L.span hm _
  have w := F.dom
  have lb := L.labels
  have de : P.dom.r₁ ≤ P.dom.c₂ := by have := w.1.1; have := w.1.2; omega
  have df : P.dom.c₂ - P.dom.r₁ ≤ n := by have := w.2; unfold Box.Within tri at this; dsimp only at this; omega
  obtain ⟨_, a⟩ := Shelf.fill_spec L.slab.1 L.slab.2 so.sorted fun z hz => (so.inside z hz).1
  have b := (triangleGood.2 n P.pts fx.I.a fx.I.b P.dom.r₁ P.dom.c₂ so L.slab.1 de df ln).2.2.2.2
  have c1 := Stab.fill_cost hitsOf fx.b g.terms 0 .nil
  have c2 := Stab.fill_cost exitsOf fx.b g.terms 0 .nil
  have t : g.terms.length ≤ K * (S + P.p) := (Nat.le_mul_of_pos_right _ hS).trans ht
  have ev : (enterT fx Qs P g).cost = 1 + ((Shelf.fill fx.I.a fx.I.b P.pts).cost + ((triangleT P.pts fx.I.b g.dom.r₁ g.dom.c₂).cost + ((g.terms.length + 1) + ((Stab.fillT fx.b hitsOf g.terms 0 .nil).cost + (Stab.fillT fx.b exitsOf g.terms 0 .nil).cost)))) := rfl
  rw [ev, hg]
  have h8 := r.eight
  set x := S + P.p
  have x1 : P.pts.length + 1 ≤ x := by omega
  have a' : (lg n + 3) * (P.pts.length + 1) ≤ 2 * Λ * x := Nat.mul_le_mul (by have := r.log; omega) x1
  have b' : triangleGood.1.unit n 0 * (P.pts.length + 1) ≤ Λ * x := Nat.mul_le_mul r.tri x1
  have c' : (4 * fx.b + 2) * g.terms.length ≤ 5 * Λ * (K * x) := Nat.mul_le_mul (by have := r.b; omega) t
  have e1 : 5 * Λ * (K * x) = 5 * (Λ * K * x) := by ring
  have e2 : 40 * (Λ * K) * x = 40 * (Λ * K * x) := by ring
  have g1 : Λ * x ≤ Λ * K * x := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hK)
  have g2 : K * x ≤ Λ * K * x := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
  have g3 : x ≤ Λ * x := Nat.le_mul_of_pos_left _ (by omega)
  have g4 : 2 * Λ * x = 2 * (Λ * x) := by ring
  have g5 : 8 ≤ Λ * x := h8.trans (Nat.le_mul_of_pos_right _ (by omega))
  omega

theorem zip_sum {α β : Type} (f : α × β → ℕ) (c : α → ℕ) : ∀ {L : List α} {E : List β}, List.Forall₂ (fun a b => f (a, b) ≤ c a) L E → ((L.zip E).map f).sum ≤ (L.map c).sum
  | [], [], _ => le_rfl
  | a :: L, b :: E, h => by
    cases h with
    | cons h1 h2 =>
      rw [List.zip_cons_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      exact Nat.add_le_add h1 (zip_sum f c h2)

/-- **The logs of all new generations of a date.** -/
theorem enters_cost (L : Live n N fx Q v) (hm : m ≤ N) {Λ : ℕ} (r : Rate n fx Λ) (hS : 1 ≤ S) (hK : 1 ≤ K) {X : List Plan} (F : ∀ P ∈ X, Fresh S fx Q v m P) {E : List Gen}
    (hE : List.Forall₂ (fun P g => g.dom = P.dom ∧ g.terms.length * S ≤ K * (S + P.p)) X E) (G : Array GenLog) : (entersT fx Qs X E G).cost ≤ 40 * (Λ * K) * (X.map fun P => S + P.p).sum + 1 := by
  rw [(enters_spec fx Qs X E G hE.length_eq).2.2.2]
  refine Nat.succ_le_succ ?_
  have key : List.Forall₂ (fun P g => (enterT fx Qs P g).cost + 2 ≤ 40 * (Λ * K) * (S + P.p)) X E := by
    have : ∀ {X : List Plan} {E : List Gen}, List.Forall₂ (fun P g => g.dom = P.dom ∧ g.terms.length * S ≤ K * (S + P.p)) X E → (∀ P ∈ X, Fresh S fx Q v m P) → List.Forall₂ (fun P g => (enterT fx Qs P g).cost + 2 ≤ 40 * (Λ * K) * (S + P.p)) X E := fun {X E} h => by
      induction h with
      | nil => exact fun _ => .nil
      | cons h _ ih => exact fun q => .cons (enter_cost L hm r hS hK (q _ List.mem_cons_self) h.1 h.2) (ih fun P hP => q P (List.mem_cons_of_mem _ hP))
    exact this hE F
  refine (zip_sum (fun x : Plan × Gen => (enterT fx Qs x.1 x.2).cost + 2) (fun P => 40 * (Λ * K) * (S + P.p)) key).trans (le_of_eq ?_)
  exact List.sum_map_mul_left X (fun P => S + P.p) (40 * (Λ * K))

end RangeLIS.Curve.Ind.Logs
