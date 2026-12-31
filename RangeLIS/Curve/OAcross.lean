import RangeLIS.Curve.OState

/-!
# Any two dates of the life of a low cell (O4)

**Paper:** `lem:low-life`.

`Screen.Good.late`: a screen that is built on demand.  `diffs_spec`: the stored differences of the complete periods, each with `3 H ≥ 1` masks.
`Stand.across_full`: the first partial period, the complete ones and the last partial one.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Boxed)

theorem Masks.inside {S : Shape} {r₀ r₁ c₀ c₁ : ℤ} (sub : ∀ p j, (full r₀ r₁ c₀ c₁).Feas p j → S.Feas p j) {k : ℕ} {D : Mat} (h : Masks S k D) : Masks (full r₀ r₁ c₀ c₁) k D := by
  induction h with
  | zero e => exact .zero fun p j f => e p j (sub p j f)
  | step _ o ih =>
    refine .step ih ?_
    obtain ⟨A, hA, e, he, h⟩ := o.cases
    have b : Boxed fun p j => (full r₀ r₁ c₀ c₁).Feas p j ∧ A p j := fun s t j k z x h1 h2 h3 h4 h5 h6 => by
      have a1 := feas_full.1 h1.1
      have a2 := feas_full.1 h2.1
      exact ⟨feas_full.2 (by omega), hA s t j k z x h1.2 h2.2 h3 h4 h5 h6⟩
    refine OneStep.of b (fun p j a => a.1) (decide (e = 1)) fun p j f => ⟨fun a => ?_, fun a => (h p j (sub p j f)).2 fun a' => a ⟨f, a'⟩⟩
    have := (h p j (sub p j f)).1 a.2
    rcases he with rfl | rfl
    · simpa [BelowHalf.Dual.sign] using this
    · simpa [BelowHalf.Dual.sign] using this

theorem Screen.Good.inside {Q : Screen} {S S' : Shape} {D : Mat} {κ φ ρ : ℕ} (h : Q.Good S D κ φ ρ) (sub : ∀ p j, S'.Feas p j → S.Feas p j) : Q.Good S' D κ φ ρ :=
  ⟨fun L hL => h.points L fun x hx => sub _ _ (hL x hx), fun L hL => h.test L fun b hb => ⟨(hL b hb).1, fun p j q => sub p j ((hL b hb).2 p j q)⟩⟩

theorem Screen.Good.up {Q : Screen} {S : Shape} {D : Mat} {κ κ' φ φ' ρ ρ' : ℕ} (h : Q.Good S D κ φ ρ) (h1 : κ ≤ κ') (h2 : φ ≤ φ') (h3 : ρ ≤ ρ') : Q.Good S D κ' φ' ρ' :=
  ⟨fun L hL ho => ⟨(h.points L hL ho).1, (h.points L hL ho).2.trans (by gcongr)⟩, fun L hL ho => ⟨(h.test L hL ho).1, (h.test L hL ho).2.1.trans h2, (h.test L hL ho).2.2.trans (by gcongr)⟩⟩

theorem Screen.Good.late {p : Steps Screen} {S : Shape} {D : Mat} {κ φ ρ : ℕ} (h : p.val.Good S D κ φ ρ) : (Low.lateScreen p).Good S D κ φ (ρ + p.cost) :=
  ⟨fun L hL ho => ⟨(h.points L hL ho).1, by show p.cost + (p.val.points L).cost ≤ _; have := (h.points L hL ho).2; omega⟩, fun L hL ho => ⟨(h.test L hL ho).1, (h.test L hL ho).2.1, by show p.cost + (p.val.test L).cost ≤ _; have := (h.test L hL ho).2.2; omega⟩⟩

namespace Low

open RangeLIS.Curve.Ind
open RangeLIS.PaperText.Below (bits)

variable {A : Maker} {Y : Spec A} {W : Truth} {I : Ind.Place} {N : Ind.Num} {C : Box} {p u now : ℕ} {Z : List PaperText.Below.Pt} {M' : Ind.Num} {κ₀ K κ nn : ℕ} {D : ℕ} {x : Cross A} {O : List Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A}

theorem Stand.masks (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) {s t : ℕ} (h2 : s ≤ t) : Masks (full C.r₁ C.c₁ C.c₁ C.c₂) (3 * ((span I C u).own W s t).length) (fun i k => I.score W t i k - I.score W s i k) := by
  have E := h.env
  set Zg := at_ W I C (rowG W I N C p Z false) (rowC W I N C p Z false) s t with eZ
  have ok : Zg.Ok := E.ok h2
  have m := (Low.near ok (le_refl Zg.g)).masks
  rw [show Zg.count = _ from at_count (u := u) E.cuts] at m
  have od := E.order
  refine (Masks.inside (fun a b f => ?_) m).congr fun a b f => ?_
  · have q := feas_full.1 f
    exact feas_full'.2 (show (C.r₁ ≤ a ∧ a ≤ C.c₁) ∧ C.r₁ ≤ b ∧ b ≤ C.c₂ by omega)
  · have q := feas_full.1 f
    show _ = Zg.row.F Zg.g true a b - Zg.row.F Zg.g false a b
    rw [Low.exact ok true q.1 q.2.1, Low.exact ok false q.1 q.2.1, at_T (d := true) E.one E.run h2 E.cuts, at_T (d := false) E.one E.run h2 E.cuts]; rfl

theorem Stand.date (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) {j : ℕ} (hj : j < O.length) : (x.dateT j).val = O[j].date ∧ (x.dateT j).cost ≤ tp nn := by
  obtain ⟨q1, q2⟩ := h.live.inv.book.rep.get h.big.2.2.1 (k := j) (by have := h.live.inv.book.rep.len; omega)
  rw [List.getElem?_eq_getElem hj] at q1
  have e : x.dateT j = (do let o ← x.opens.get j; return match o with | none => 0 | some o => o.date) := rfl
  exact ⟨by rw [e]; simp only [val_bind, val_pure, q1], by rw [e]; simp only [cost_bind, cost_pure]; exact q2⟩

/-- **The complete periods** from the opening `q` to the opening `q + c`. -/
theorem Stand.diffs (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) : ∀ (c q : ℕ) (hq : q + c < O.length), ∃ Ds : List (Mat × ℕ),
    List.Forall₂ (fun J D => Exact J.testT (full C.r₁ C.c₁ C.c₁ C.c₂) D.1 (periodGood.1.unit nn 0) ∧ Masks (full C.r₁ C.c₁ C.c₁ C.c₂) D.2 D.1 ∧ 1 ≤ D.2) (diffsT x.opens (q + 1) c).val Ds ∧
      (∀ i k, matSum Ds i k = I.score W O[q + c].date i k - I.score W (O[q]'(by omega)).date i k) ∧ countSum Ds = 3 * ((span I C u).own W (O[q]'(by omega)).date O[q + c].date).length ∧
      (diffsT x.opens (q + 1) c).cost ≤ (tp nn + 1) * c + 1 ∧ c ≤ ((span I C u).own W (O[q]'(by omega)).date O[q + c].date).length
  | 0, q, hq => ⟨[], .nil, fun i k => (sub_self _).symm, by
      show 0 = 3 * ((span I C u).own W O[q].date O[q].date).length
      have := Ind.Place.own_split (W := W) (I := span I C u) (le_refl O[q].date) (le_refl O[q].date)
      have := congrArg List.length this
      rw [List.length_append] at this; omega, by show 1 + 0 ≤ _; omega, Nat.zero_le _⟩
  | c + 1, q, hq => by
    have q1 : q + 1 < O.length := by omega
    obtain ⟨Ds, d1, d2, d3, d4, d5⟩ := h.diffs c (q + 1) (by omega)
    have ix : ∀ {a b : ℕ} (e : a = b) (ha : a < O.length), O[a] = O[b]'(e ▸ ha) := fun e _ => by subst e; rfl
    have e1 : O[q + 1 + c]'(by omega) = O[q + (c + 1)] := ix (by omega) (by omega)
    rw [e1] at d2 d3 d5
    obtain ⟨o1, o2⟩ := h.live.inv.book.rep.get h.big.2.2.1 (k := q + 1) (by have := h.live.inv.book.rep.len; omega)
    rw [List.getElem?_eq_getElem q1] at o1
    have dv : (diffsT x.opens (q + 1) (c + 1)).val = O[q + 1].diff :: (diffsT x.opens (q + 1 + 1) c).val := by
      show (match (x.opens.get ((q + 1 : ℕ) : ℤ)).val with | none => _ | some o => _) = _
      rw [o1]
    have dc : (diffsT x.opens (q + 1) (c + 1)).cost = 1 + ((x.opens.get ((q + 1 : ℕ) : ℤ)).cost + ((diffsT x.opens (q + 1 + 1) c).cost + 0)) := rfl
    obtain ⟨g1, g2⟩ := h.live.gaps q q1
    have lt : O[q].date < O[q + 1].date := h.live.inv.book.lt _ _ (by omega)
    have le' : O[q + 1].date ≤ O[q + (c + 1)].date := by
      rcases Nat.eq_zero_or_pos c with e | e
      · subst e; exact le_rfl
      · exact (h.live.inv.book.lt _ _ (by omega)).le
    have pp := h.period_up.1
    have sp : ((span I C u).own W O[q].date O[q + (c + 1)].date).length = period N p + ((span I C u).own W O[q + 1].date O[q + (c + 1)].date).length := by
      rw [Ind.Place.own_split lt.le le', List.length_append, g1]
    have mk := h.masks lt.le
    rw [g1] at mk
    refine ⟨(fun i k => I.score W O[q + 1].date i k - I.score W O[q].date i k, 3 * period N p) :: Ds, by rw [dv]; exact .cons ⟨g2, mk, by omega⟩ d1, fun i k => ?_, ?_, ?_, by omega⟩
    · have := d2 i k
      unfold matSum at this ⊢
      rw [List.map_cons, List.sum_cons, this]; ring
    · unfold countSum at d3 ⊢
      rw [List.map_cons, List.sum_cons, d3, sp]; ring
    · rw [dc]
      have : (tp nn + 1) * (c + 1) = (tp nn + 1) * c + (tp nn + 1) := by ring
      omega

end Low
end RangeLIS.Curve
