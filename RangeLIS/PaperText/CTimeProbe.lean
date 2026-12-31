import RangeLIS.PaperText.CTimeCopy

/-! # Time, 13: `Probe` on the stored trees: its result and its steps (`lem:probe`)

"`Probe(z)` asks every window with `α ≤ z ≤ β`. … In addition we take the row `x = z` with the value `f(z)`. The probe returns the largest value, the least and the
greatest row that belong to it, and a best pivot." `probeS_spec`: if the stored trees are right (`IsCopy`), then the program returns a result that the description
`IsProbe` of `CAlg.lean` allows, in `O((Q+1) log M (λ+τ))` steps. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q τ b1 : ℕ} {b2 : ℕ → ℕ → ℕ}

/-! ## The best of a list of answers -/

/-- The better of two answers; if the values are equal: the least and the greatest row, and one of the best pivots. -/
def comb (a b : Ans Q) : Ans Q :=
  if a.val < b.val then b else if b.val < a.val then a
  else ⟨a.val, min a.lo b.lo, max a.hi b.hi, match a.piv with | some p => some p | none => b.piv⟩

/-- `r` is the best of the answers in `S`, as in the description of a probe. -/
structure IsP (S : Ans Q → Prop) (r : Ans Q) : Prop where
  val : ∃ a, S a ∧ a.val = r.val
  max : ∀ a, S a → a.val ≤ r.val
  lo : ∃ a, S a ∧ a.val = r.val ∧ a.lo = r.lo
  lo_le : ∀ a, S a → a.val = r.val → r.lo ≤ a.lo
  hi : ∃ a, S a ∧ a.val = r.val ∧ a.hi = r.hi
  le_hi : ∀ a, S a → a.val = r.val → a.hi ≤ r.hi
  piv : ∀ v, r.piv = some v → ∃ a, S a ∧ a.val = r.val ∧ a.piv = some v
  nopiv : r.piv = none → ∀ a, S a → a.val = r.val → a.piv = none

theorem IsP.comb {S : Ans Q → Prop} {r x : Ans Q} (h : IsP S r) : IsP (fun a => S a ∨ a = x) (comb r x) := by
  unfold Cube.comb
  split_ifs with h1 h2
  · have old : ∀ a, S a → a.val ≠ x.val := fun a ha e => by have := h.max a ha; omega
    refine ⟨⟨x, Or.inr rfl, rfl⟩, ?_, ⟨x, Or.inr rfl, rfl, rfl⟩, ?_, ⟨x, Or.inr rfl, rfl, rfl⟩, ?_, fun v hv => ⟨x, Or.inr rfl, rfl, hv⟩, ?_⟩
    · rintro a (ha | rfl)
      · exact (h.max a ha).trans h1.le
      · exact le_rfl
    · rintro a (ha | rfl) e
      · exact absurd e (old a ha)
      · exact le_rfl
    · rintro a (ha | rfl) e
      · exact absurd e (old a ha)
      · exact le_rfl
    · rintro hn a (ha | rfl) e
      · exact absurd e (old a ha)
      · exact hn
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun v hv => ?_, ?_⟩
    · obtain ⟨a, ha, e⟩ := h.val; exact ⟨a, Or.inl ha, e⟩
    · rintro a (ha | rfl)
      · exact h.max a ha
      · exact h2.le
    · obtain ⟨a, ha, e⟩ := h.lo; exact ⟨a, Or.inl ha, e⟩
    · rintro a (ha | rfl) e
      · exact h.lo_le a ha e
      · omega
    · obtain ⟨a, ha, e⟩ := h.hi; exact ⟨a, Or.inl ha, e⟩
    · rintro a (ha | rfl) e
      · exact h.le_hi a ha e
      · omega
    · obtain ⟨a, ha, e⟩ := h.piv v hv; exact ⟨a, Or.inl ha, e⟩
    · rintro hn a (ha | rfl) e
      · exact h.nopiv hn a ha e
      · omega
  · have ev : r.val = x.val := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun v hv => ?_, ?_⟩ <;> dsimp only at *
    · obtain ⟨a, ha, e⟩ := h.val; exact ⟨a, Or.inl ha, e⟩
    · rintro a (ha | rfl)
      · exact h.max a ha
      · omega
    · rcases le_total r.lo x.lo with c | c
      · obtain ⟨a, ha, e, e'⟩ := h.lo; exact ⟨a, Or.inl ha, e, by rw [e', min_eq_left c]⟩
      · exact ⟨x, Or.inr rfl, ev.symm, by rw [min_eq_right c]⟩
    · rintro a (ha | rfl) e
      · exact (min_le_left _ _).trans (h.lo_le a ha e)
      · exact min_le_right _ _
    · rcases le_total r.hi x.hi with c | c
      · exact ⟨x, Or.inr rfl, ev.symm, by rw [max_eq_right c]⟩
      · obtain ⟨a, ha, e, e'⟩ := h.hi; exact ⟨a, Or.inl ha, e, by rw [e', max_eq_left c]⟩
    · rintro a (ha | rfl) e
      · exact (h.le_hi a ha e).trans (le_max_left _ _)
      · exact le_max_right _ _
    · rcases hp : r.piv with _ | p
      · rw [hp] at hv; exact ⟨x, Or.inr rfl, ev.symm, hv⟩
      · rw [hp] at hv; obtain ⟨a, ha, e⟩ := h.piv p hp; exact ⟨a, Or.inl ha, by rw [e.1], by rw [e.2]; exact hv⟩
    · rcases hp : r.piv with _ | p
      · intro hn; rintro a (ha | rfl) e
        · exact h.nopiv hp a ha e
        · exact hn
      · intro hn; simp at hn

/-- Goes through a list of answers. -/
def combL (a0 : Ans Q) : List (Option (Ans Q)) → Steps (Ans Q)
  | [] => do tick; return a0
  | none :: l => do tick; combL a0 l
  | some a :: l => do tick; combL (comb a0 a) l

theorem combL_spec : ∀ (l : List (Option (Ans Q))) {S : Ans Q → Prop} {a0 : Ans Q}, IsP S a0 → IsP (fun a => S a ∨ some a ∈ l) (combL a0 l).val ∧ (combL a0 l).cost = l.length + 1 := by
  intro l; induction l with
  | nil => intro S a0 h; exact ⟨by simpa [combL] using h, by simp [combL]⟩
  | cons x l ih =>
    intro S a0 h
    rcases x with _ | x
    · obtain ⟨h1, h2⟩ := ih h
      simp only [combL, val_bind, cost_bind, cost_tick, List.length_cons, List.mem_cons, reduceCtorEq, false_or]
      exact ⟨h1, by omega⟩
    · obtain ⟨h1, h2⟩ := ih (h.comb (x := x))
      simp only [combL, val_bind, cost_bind, cost_tick, List.length_cons, List.mem_cons, Option.some.injEq]
      refine ⟨?_, by omega⟩
      have e : (fun a => S a ∨ a = x ∨ some a ∈ l) = fun a => (S a ∨ a = x) ∨ some a ∈ l := by funext a; rw [or_assoc]
      rw [e]; exact h1

/-- One list from a list of lists. -/
def joinL {α : Type} : List (List α) → Steps (List α)
  | [] => do tick; return []
  | x :: l => do
    tick
    let r ← joinL l
    appendL x r

theorem joinL_spec {α : Type} {m : ℕ} : ∀ l : List (List α), (∀ x ∈ l, x.length ≤ m) → (joinL l).val = l.flatten ∧ l.flatten.length ≤ m * l.length ∧
    (joinL l).cost ≤ (m + 2) * l.length + 1 := by
  intro l; induction l with
  | nil => intro _; simp [joinL]
  | cons x l ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := ih fun y hy => h y (by simp [hy])
    have h4 := h x (by simp)
    simp only [joinL, val_bind, cost_bind, cost_tick, val_appendL, cost_appendL, h1, List.flatten_cons, List.length_cons, List.length_append, true_and]
    constructor
    · rw [mul_add]; omega
    · rw [mul_add]; omega

/-! ## The probe -/

/-- **`Probe(z)`** on the stored trees. -/
def probeS {σ1 σ2 : Type} (rt : σ1 → ℕ → ℕ → Steps ℤ) (ra rb : σ2 → ℕ → ℕ → Steps ℤ) (rf : ℕ → Steps ℤ) (G : List (Array (Win Q σ1 σ2))) (z : ℕ) : Steps (Ans Q) := do
  let f ← rf z
  let A ← traverseL (fun a => near Win.W (fun w => decide (w.W.1 ≤ z ∧ z ≤ w.W.2)) (askWin rt ra rb rf z) a z) G
  let B ← joinL A
  let E ← mapL (fun o => o.getD []) B
  let F ← joinL E
  combL ⟨f, z, z, none⟩ F

variable {C : View Q} {Sc : Scores C.S C.M C.Y τ b1 b2}

/-- **`lem:probe`, on the stored trees**: "`Probe(z)` returns …" (what `IsProbe` says; with `lem_probe` this is `f̂(z)`, `λ(z)`, `ρ(z)`), and "a probe takes `Õ(1)` time". -/
theorem probeS_spec (hC : IsView C) {ag : ℕ} {K0 : Finset ℕ} {lam : ℕ} {G : List (Array (Win Q Sc.σ1 Sc.σ2))} (h : IsCopy C Sc ag K0 lam G) {rf : ℕ → Steps ℤ} (hrf : RdF C rf τ)
    (hl : 1 ≤ lam) {z : ℕ} (hz : z ≤ C.Y) :
    IsProbe C z (probeS Sc.rt Sc.ra Sc.rb rf G z).val ∧
    (probeS Sc.rt Sc.ra Sc.rb rf G z).cost ≤ 400 * ((Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1)) := by
  set t : Win Q Sc.σ1 Sc.σ2 → Bool := fun w => decide (w.W.1 ≤ z ∧ z ≤ w.W.2) with ht
  set g : Win Q Sc.σ1 Sc.σ2 → Steps (List (Option (Ans Q))) := askWin Sc.rt Sc.ra Sc.rb rf z with hg
  have near' : ∀ a ∈ G, (∀ b, some b ∈ (near Win.W t g a z).val ↔ ∃ i < a.size, t a[i]! = true ∧ b = (g a[i]!).val) ∧ (near Win.W t g a z).val.length = 3 ∧
      (near Win.W t g a z).cost ≤ 2 * lam + 3 * (101 * ((Q + 1) * (lam + 2 * τ))) + 6 := fun a ha => by
    obtain ⟨D, hD, hr⟩ := h.sound a ha
    exact near_spec (t := t) (g := g) hr.arr (z := z) (fun i _ h1 => by simpa [ht] using h1) (c := 101 * ((Q + 1) * (lam + 2 * τ))) (fun i hi h1 => by
      have h1 : a[i]!.W.1 ≤ z ∧ z ≤ a[i]!.W.2 := by simpa [ht] using h1
      exact (askWin_spec hC hD (hr.body i hi).1 ((hr.set _).2 ⟨i, hi, rfl⟩) (hr.body i hi).2 hrf hl h1.1 h1.2).2.2.2.2) hr.size
  have hf := hrf z hz
  simp only [probeS, val_bind, cost_bind, val_traverseL, val_mapL, cost_mapL]
  set A := G.map fun a => (near Win.W t g a z).val with hA
  have lA : ∀ x ∈ A, x.length ≤ 3 := fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact (near' a ha).2.1.le
  obtain ⟨j1, j2, j3⟩ := joinL_spec A lA
  rw [j1]
  set E := A.flatten.map fun o => o.getD [] with hE
  -- what is in the lists
  have memE : ∀ e ∈ E, e = [] ∨ ∃ a ∈ G, ∃ i < a.size, t a[i]! = true ∧ e = (g a[i]!).val := fun e he => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 he
    rcases o with _ | b
    · exact Or.inl rfl
    · obtain ⟨x, hx, hb⟩ := List.mem_flatten.1 ho
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i, hi, h1, h2⟩ := ((near' a ha).1 b).1 hb
      exact Or.inr ⟨a, ha, i, hi, h1, h2⟩
  have facts : ∀ a ∈ G, ∀ i < a.size, t a[i]! = true → ∃ D, IsScale C.S C.M D ∧ IsRow C Sc ag K0 lam D a ∧ a[i]!.W.1 ≤ z ∧ z ≤ a[i]!.W.2 := fun a ha i hi h1 => by
    obtain ⟨D, hD, hr⟩ := h.sound a ha
    have h1 : a[i]!.W.1 ≤ z ∧ z ≤ a[i]!.W.2 := by simpa [ht] using h1
    exact ⟨D, hD, hr, h1.1, h1.2⟩
  have lE : ∀ x ∈ E, x.length ≤ Q + 1 := fun x hx => by
    rcases memE x hx with rfl | ⟨a, ha, i, hi, h1, rfl⟩
    · simp
    · obtain ⟨D, hD, hr, h2, h3⟩ := facts a ha i hi h1
      exact (askWin_spec hC hD (hr.body i hi).1 ((hr.set _).2 ⟨i, hi, rfl⟩) (hr.body i hi).2 hrf hl h2 h3).2.2.2.1
  obtain ⟨k1, k2, k3⟩ := joinL_spec E lE
  rw [k1, hf.1]
  have P0 : IsP (fun a : Ans Q => a = ⟨C.f z, z, z, none⟩) ⟨C.f z, z, z, none⟩ :=
    ⟨⟨_, rfl, rfl⟩, by rintro a rfl; exact le_rfl, ⟨_, rfl, rfl, rfl⟩, by rintro a rfl _; exact le_rfl, ⟨_, rfl, rfl, rfl⟩, by rintro a rfl _; exact le_rfl,
      fun v hv => by simp at hv, by rintro - a rfl _; rfl⟩
  obtain ⟨c1, c2⟩ := combL_spec E.flatten P0
  constructor
  · -- the answers in the list are those of the description
    have s1 : ∀ a : Ans Q, a = ⟨C.f z, z, z, none⟩ ∨ some a ∈ E.flatten → Answer C z a := by
      rintro a (rfl | ha)
      · exact .row
      · obtain ⟨e, he, ha⟩ := List.mem_flatten.1 ha
        rcases memE e he with rfl | ⟨arr, harr, i, hi, h1, rfl⟩
        · simp at ha
        · obtain ⟨D, hD, hr, h2, h3⟩ := facts arr harr i hi h1
          exact (askWin_spec hC hD (hr.body i hi).1 ((hr.set _).2 ⟨i, hi, rfl⟩) (hr.body i hi).2 hrf hl h2 h3).1 a ha
    have back : ∀ D W, IsScale C.S C.M D → W ∈ windows C.M C.Y C.P0 D → W.1 ≤ z → z ≤ W.2 → ∃ a ∈ G, ∃ i < a.size, a[i]!.W = W ∧ IsRow C Sc ag K0 lam D a ∧
        ∀ b, some b ∈ (g a[i]!).val → some b ∈ E.flatten := fun D W hD hW h1 h2 => by
      obtain ⟨a, ha, hr⟩ := h.full D hD
      obtain ⟨i, hi, rfl⟩ := (hr.set W).1 hW
      refine ⟨a, ha, i, hi, rfl, hr, fun b hb => List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨some (g a[i]!).val, List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, ?_⟩, rfl⟩, hb⟩⟩
      exact ((near' a ha).1 _).2 ⟨i, hi, by simp [ht, h1, h2], rfl⟩
    have s2 : ∀ a, Answer C z a → ∃ b : Ans Q, (b = ⟨C.f z, z, z, none⟩ ∨ some b ∈ E.flatten) ∧ Same a b := by
      intro a ha
      cases ha with
      | row => exact ⟨_, Or.inl rfl, rfl, rfl, rfl, Iff.rfl⟩
      | short W lo hi hW h1 h2 hlo hhi =>
        obtain ⟨arr, _, i, hi', rfl, hr, h3⟩ := back C.S W ⟨0, by simp, hC.hSM⟩ hW h1 h2
        obtain ⟨b, hb, hb'⟩ := (askWin_spec hC ⟨0, by simp, hC.hSM⟩ (hr.body i hi').1 hW (hr.body i hi').2 hrf hl h1 h2).2.1 lo hi rfl hlo hhi
        exact ⟨b, Or.inr (h3 b hb), hb'⟩
      | layer D W q p p' pb lo hi hD hD2 hW h1 h2 hp hpl hp' hpg hpb hlo hhi =>
        obtain ⟨arr, _, i, hi', rfl, hr, h3⟩ := back D W hD hW h1 h2
        obtain ⟨b, hb, hb'⟩ := (askWin_spec hC hD (hr.body i hi').1 hW (hr.body i hi').2 hrf hl h1 h2).2.2.1 _ q pb hD2
          (.layer D _ q p p' pb lo hi hD hD2 hW h1 h2 hp hpl hp' hpg hpb hlo hhi) rfl
        exact ⟨b, Or.inr (h3 b hb), hb'⟩
    generalize (combL ⟨(C.f z : ℤ), z, z, none⟩ E.flatten).val = r at *
    refine ⟨?_, fun a ha => ?_, ?_, fun a ha e => ?_, ?_, fun a ha e => ?_, fun v hv => ?_, fun hn a ha e => ?_⟩
    · obtain ⟨a, ha, e⟩ := c1.val; exact ⟨a, s1 a ha, e⟩
    · obtain ⟨b, hb, h1, -⟩ := s2 a ha; rw [← h1]; exact c1.max b hb
    · obtain ⟨a, ha, e⟩ := c1.lo; exact ⟨a, s1 a ha, e⟩
    · obtain ⟨b, hb, h1, h2, -⟩ := s2 a ha; rw [← h2]; exact c1.lo_le b hb (h1.trans e)
    · obtain ⟨a, ha, e⟩ := c1.hi; exact ⟨a, s1 a ha, e⟩
    · obtain ⟨b, hb, h1, -, h2, -⟩ := s2 a ha; rw [← h2]; exact c1.le_hi b hb (h1.trans e)
    · obtain ⟨a, ha, e⟩ := c1.piv v hv; exact ⟨a, s1 a ha, e⟩
    · obtain ⟨b, hb, h1, -, -, h2⟩ := s2 a ha; exact h2.1 (c1.nopiv hn b hb (h1.trans e))
  · -- the steps
    have b0 := cost_traverseL_le (fun a => near Win.W t g a z) G (2 * lam + 3 * (101 * ((Q + 1) * (lam + 2 * τ))) + 6) fun a ha => (near' a ha).2.2
    have hG := h.len
    have lA' : A.length = G.length := by simp [hA]
    have lE' : E.length = A.flatten.length := by rw [hE, List.length_map]
    rw [lA'] at j2 j3; rw [lE'] at k2 k3
    rw [c2]
    change (rf z).cost + ((traverseL (fun a => near Win.W t g a z) G).cost + _) ≤ _
    have hN : 1 ≤ Nat.log 2 C.M + 1 := by omega
    generalize A.flatten.length = u at *
    generalize E.flatten.length = v at *
    generalize G.length = n at *
    generalize Nat.log 2 C.M + 1 = N at *
    have pV : lam + 2 * τ ≤ (Q + 1) * (lam + 2 * τ) := Nat.le_mul_of_pos_left _ (by omega)
    have pQ : (Q + 1) * 1 ≤ (Q + 1) * (lam + 2 * τ) := Nat.mul_le_mul_left _ (by omega)
    have hf2 := hf.2
    generalize (Q + 1) * (lam + 2 * τ) = V at *
    have m0 : (2 * lam + 3 * (101 * V) + 6 + 1) * n ≤ 315 * (V * N) := by
      calc _ ≤ (315 * V) * N := Nat.mul_le_mul (by omega) hG
        _ = _ := by ring
    have n1 : n ≤ V * N := hG.trans (Nat.le_mul_of_pos_left _ (by omega))
    have m1 : (Q + 1) * u ≤ 3 * (V * N) := by
      calc _ ≤ V * (3 * N) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
    have m2 : (Q + 1 + 2) * u = (Q + 1) * u + 2 * u := by ring
    have n3 : V ≤ V * N := Nat.le_mul_of_pos_right _ hN
    omega

end RangeLIS.PaperText.Cube
