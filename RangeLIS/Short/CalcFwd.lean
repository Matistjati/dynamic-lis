import RangeLIS.Short.CalcMid

/-!
# Short proof, thm:calc: from west to east

**Paper:** `sec:calc-helper`, "*Points*": "We begin at the first cut of each name. … Then we go through the groups from west to east.  … So lem:group-intervals gives `ΔF^f_i` on the interval at cut `f` from that at cut `f-1`. … there are at most `ℓ + 6k` runs at each cut, however many groups lie before it."

`TrioOk M`: the three group lemmas in the situation `At`, with the factor `M`.  `Cut c s`: the state at the cut `c` is right.  `enter_spec`, `pass_spec`: one cut, with the number of runs and the time.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul

open RangeLIS.Steps
open RangeLIS.Curve (Piece Screen Line linesT linesC linesT_spec turn_good full full_feas Ordered)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Store (Splits)
open Grp (zipT optT there Opt zipT_ofFn zipT_spec optT_spec forall_ofFn reduce_pairwise reduce_mem reduce_length someT_spec)

/-! ### Lists of answers -/

/-- The sum over the answers that are there. -/
def sumO {β : Type} {N : ℕ} (w : β → ℕ) (v : Fin N → Option β) : ℕ := ∑ i, (v i).elim 0 w

theorem sumO_there {β : Type} (w : β → ℕ) : ∀ {N : ℕ} (v : Fin N → Option β), ((there (List.ofFn v)).map w).sum = sumO w v
  | 0, v => by simp [sumO]
  | N + 1, v => by
    have ih := sumO_there w fun i : Fin N => v i.succ
    rw [List.ofFn_succ]
    unfold sumO at ih ⊢
    rw [Fin.sum_univ_succ, ← ih]
    cases v 0 <;> simp [there]

theorem back_there {α β : Type} : ∀ (U : List (Option α)) (B : List β), (there U).length = B.length → there (Grp.backT U B).val = B
  | [], B, h => by have : B = [] := List.length_eq_zero_iff.1 (by simpa using h.symm); subst this; rfl
  | none :: U, B, h => by
    simp only [Grp.backT, val_bind, val_pure, Grp.there_none] at h ⊢; exact back_there U B h
  | some a :: U, [], h => by simp at h
  | some a :: U, b :: B, h => by
    simp only [Grp.backT, val_bind, val_pure, Grp.there_some, List.length_cons, Nat.add_right_cancel_iff] at h ⊢
    rw [back_there U B h]

/-- **`optT` for places `0 … N-1`**, with a bound for a sum over the answers. -/
theorem opt_fn {α β : Type} {R : α → β → Prop} {f : List α → Steps (List β)} {N : ℕ} {U : Fin N → Option α} {c p : ℕ} (w : β → ℕ) (h : List.Forall₂ R (there (List.ofFn U)) (f (there (List.ofFn U))).val ∧ (f (there (List.ofFn U))).cost ≤ c ∧ ((f (there (List.ofFn U))).val.map w).sum ≤ p) :
    ∃ v : Fin N → Option β, (optT f (List.ofFn U)).val = List.ofFn v ∧ (∀ i, Opt R (U i) (v i)) ∧ (optT f (List.ofFn U)).cost ≤ c + 2 * N + 2 ∧ sumO w v ≤ p := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨o1, o2⟩ := optT_spec (R := R) (U := List.ofFn U) (c := c) fun _ => ⟨h1, h2⟩
  obtain ⟨v, e, hv⟩ := forall_ofFn o1
  refine ⟨v, e, hv, by rwa [List.length_ofFn] at o2, ?_⟩
  rw [← sumO_there, ← e]
  unfold optT
  simp only [val_bind, (someT_spec _).1]
  cases e' : there (List.ofFn U) with
  | nil =>
    have : there (List.map (fun _ => (none : Option β)) (List.ofFn U)) = [] := by unfold there; simp
    simp only [val_mapL, this]; simp
  | cons a A =>
    simp only [val_bind]
    rw [e'] at h1 h3
    rw [back_there _ _ (by rw [e']; exact h1.length_eq)]
    exact h3

theorem sumO_or {β : Type} {N : ℕ} (w : β → ℕ) (v v' : Fin N → Option β) : sumO w (fun i => v i <|> v' i) ≤ sumO w v + sumO w v' := by
  unfold sumO
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    show (v i <|> v' i).elim 0 w ≤ _
    generalize v i = a; generalize v' i = b
    cases a <;> cases b <;> simp

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {T : Trio τ} {dep : ℕ}

variable (n κ cφ cρ C W K X u D T) in
/-- **The three group lemmas** in one situation, with the factor `M`. -/
structure TrioOk (M : ℕ) : Prop where
  points : ∀ f, 1 ≤ f → f ≤ C.t → ∀ qs : List Quest, (∀ q ∈ qs, q.Ok C W (X.group f) D f u ∧ q.z₁ = q.z₂) → qs.Pairwise Quest.Before → qs.length ≤ n ^ 2 →
    let r := T.points (stationOf n C W K X u D f) qs
    List.Forall₂ (fun q x => (x.i = q.i ∧ x.z = q.z₁) ∧ RepOk C W (X.group f) D f x ∧ Told C W (X.group f) D f q x) qs r.val ∧
      r.cost ≤ M * groupN κ cφ cρ (qs.length + (qs.map fun q => q.runs.length).sum) (C.I.own W u D).length (C.evts W u D f)
  boxes : ∀ f, 1 ≤ f → f ≤ C.t → ∀ qs : List Block, (∀ q ∈ qs, q.Ok C W (X.group f) D f u) → Ordered (qs.map Block.B) → qs.length ≤ n ^ 2 →
    let r := T.boxes (stationOf n C W K X u D f) qs
    List.Forall₂ (fun q o => ∀ c ∈ o, ∀ i z, q.B.Has i z → C.F D f i z - C.F u f i z = c) qs r.val ∧
      r.val.countP Option.isNone ≤ M * ((C.I.own W u D).length + cφ * C.evts W u D f) ∧ r.cost ≤ M * groupN κ cφ cρ qs.length (C.I.own W u D).length (C.evts W u D f)
  intervals : ∀ f, 1 ≤ f → f ≤ C.t → ∀ qs : List Quest, (∀ q ∈ qs, q.Ok C W (X.group f) D f u) → qs.Pairwise Quest.Before → qs.length ≤ n ^ 2 →
    let r := T.intervals (stationOf n C W K X u D f) qs
    List.Forall₂ (fun q P => Curve.Runs (fun z => C.F D f q.i z - C.F u f q.i z) q.z₁ q.z₂ P) qs r.val ∧ (r.val.map List.length).sum ≤ qs.length + 6 * (C.I.own W u D).length ∧
      r.cost ≤ M * groupN κ cφ cρ (qs.length + (qs.map fun q => q.runs.length).sum) (C.I.own W u D).length (C.evts W u D f)

local notation "EE" => envOf T n C W K X u D dep

variable (n C W X D) in
/-- **The pairs of one depth.** -/
structure Depth {N : ℕ} (ψ : ℕ) (m : Fin N → Mid) : Prop where
  ok : ∀ i, MidOk C W X D ψ (m i)
  ord : ∀ i j, i < j → (m i).Before (m j)
  small : N ≤ n ^ 2
  few : 4 * ψ ≤ L W.n ^ 3

variable (T n C W K X u D dep) in
/-- **The state at the cut `c` is right**: the names that have a profile there have its change on the interval, by runs. -/
def Cut {N : ℕ} (m : Fin N → Mid) (c : ℕ) (s : Fin N → Option (List Piece)) : Prop := ∀ i,
  (C.fst c ≤ (m i).i → ∃ P, s i = some P ∧ Splits (fun x => C.F D c (m i).i x - C.F u c (m i).i x) ((m i).high (envOf T n C W K X u D dep) c) ((m i).low (envOf T n C W K X u D dep) c) P) ∧ (¬ C.fst c ≤ (m i).i → s i = none)

variable {N ψ : ℕ} {m : Fin N → Mid} {M : ℕ}

theorem enters_iff {c : ℕ} {i : ℤ} : (envOf T n C W K X u D dep).enters c i = true ↔ C.fst c ≤ i ∧ (c = 0 ∨ i < C.fst (c - 1)) := by
  unfold Env.enters envOf; simp

/-- The helper of the profiles at the first cut `c`, with the name first. -/
theorem enter_side (A : At b n ω κ cφ cρ C W K X u D src) {c : ℕ} (hc : c ≤ C.t) : ∃ r₁, (X.enter c).diff.Good (full (C.fst c) r₁ C.I.d C.I.e) (fun i z => C.F D c i z - C.F u c i z) κ (cφ * C.evts W u D c) (cρ * C.evts W u D c) ∧
    ∀ i, i ≤ C.i₁ → (C.fst c ≤ i ∧ (c = 0 ∨ i < C.fst (c - 1)) → C.fst c ≤ i ∧ i ≤ r₁) := by
  have h := (A.parts.enter c hc).diff
  cases c with
  | zero => exact ⟨C.i₁, h, fun i hi h => ⟨h.1, hi⟩⟩
  | succ c => exact ⟨C.fst c - 1, h, fun i _ h => ⟨h.1, by have := h.2.resolve_left (by omega); simp only [Nat.add_sub_cancel] at this; omega⟩⟩

/-- **The names that begin at the cut `c`.** -/
theorem enter_spec (A : At b n ω κ cφ cρ C W K X u D src) (H : Depth n C W X D ψ m) (hd : 4 * n + 4 ≤ 2 ^ dep) {c : ℕ} (hc : c ≤ C.t) :
    ∃ v : Fin N → Option (List Piece), (enterT EE c (List.ofFn m)).val = List.ofFn v ∧
      (∀ i, ((C.fst c ≤ (m i).i ∧ (c = 0 ∨ (m i).i < C.fst (c - 1))) → ∃ P, v i = some P ∧ Splits (fun x => C.F D c (m i).i x - C.F u c (m i).i x) ((m i).high EE c) ((m i).low EE c) P) ∧ (¬ (C.fst c ≤ (m i).i ∧ (c = 0 ∨ (m i).i < C.fst (c - 1))) → v i = none)) ∧
      (enterT EE c (List.ofFn m)).cost ≤ linesC dep N (κ + 1) (cφ * C.evts W u D c) (cρ * C.evts W u D c) + 3 * N + 3 ∧ sumO List.length v ≤ dep * (N + 2 * (cφ * C.evts W u D c)) := by
  obtain ⟨r₁, g, hr⟩ := enter_side A hc
  have g := turn_good g
  set U : Fin N → Option Line := fun i => if (envOf T n C W K X u D dep).enters c (m i).i then some ⟨(m i).low EE c, (m i).high EE c, (m i).i⟩ else none with hU
  have Us : ∀ i x, U i = some x → (C.fst c ≤ (m i).i ∧ (c = 0 ∨ (m i).i < C.fst (c - 1))) ∧ x = ⟨(m i).low EE c, (m i).high EE c, (m i).i⟩ := fun i x h => by
    simp only [hU] at h
    split_ifs at h with q
    exact ⟨enters_iff.1 q, (Option.some.inj h).symm⟩
  have R := Grp.range_ok A
  have mem : ∀ s ∈ there (List.ofFn U), s.box.In (full C.I.d C.I.e (C.fst c) r₁) ∧ 2 * (s.r - s.l) + 2 ≤ 2 ^ dep := fun s hs => by
    obtain ⟨i, hi⟩ := reduce_mem hs
    obtain ⟨a, rfl⟩ := Us i s hi
    have B := low_high (T := T) (dep := dep) A (H.ok i) hc
    have q := hr _ (H.ok i).name.2 a
    have : (4 * (n : ℤ) + 4) ≤ 2 ^ dep := by exact_mod_cast hd
    refine ⟨⟨⟨B.2.1, le_rfl⟩, fun p j h => full_feas.2 ?_⟩, by dsimp only; omega⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    simp only [Line.box] at h1 h2 h3 h4
    omega
  have ord : Ordered ((there (List.ofFn U)).map Line.box) := List.pairwise_map.2 (reduce_pairwise fun i j ij x hx y hy => by
    obtain ⟨a, rfl⟩ := Us i x hx
    obtain ⟨a', rfl⟩ := Us j y hy
    exact ⟨mid_step A (H.ok i) (H.ok j) (H.ord i j ij) hc a.1, (H.ord i j ij).1.1⟩)
  obtain ⟨l1, l2, l3⟩ := linesT_spec (d := dep) g (fun s hs => (mem s hs).1) (fun s hs => (mem s hs).2) ord
  have len := reduce_length U
  obtain ⟨v, v1, v2, v3, v4⟩ := opt_fn (f := linesT (X.enter c).diff.turn dep) (U := U) (c := linesC dep N (κ + 1) (cφ * C.evts W u D c) (cρ * C.evts W u D c)) (p := dep * (N + 2 * (cφ * C.evts W u D c))) List.length
    ⟨l1, l3.trans (by unfold linesC; gcongr), l2.trans (by gcongr)⟩
  have e : ((List.ofFn m).map fun x : Mid => if (envOf T n C W K X u D dep).enters c x.i then some (⟨x.low EE c, x.high EE c, x.i⟩ : Line) else none) = List.ofFn U := by rw [List.map_ofFn]; rfl
  refine ⟨v, ?_, fun i => ⟨fun a => ?_, fun a => ?_⟩, ?_, v4⟩
  · unfold enterT; simp only [val_bind, val_mapL, e]; exact v1
  · have hi : U i = some ⟨(m i).low EE c, (m i).high EE c, (m i).i⟩ := by simp only [hU]; rw [if_pos (enters_iff.2 a)]
    rcases v2 i with ⟨-, h⟩ | ⟨x, y, h1, h2, h3⟩
    · rw [hi] at h; cases h
    · rw [hi] at h1; cases h1; exact ⟨y, h2, h3⟩
  · have hi : U i = none := by simp only [hU]; rw [if_neg (fun q => a (enters_iff.1 q))]
    rcases v2 i with ⟨h, -⟩ | ⟨x, y, h1, h2, h3⟩
    · exact h
    · rw [hi] at h1; cases h1
  · unfold enterT
    simp only [cost_bind, val_mapL, cost_mapL, e, List.length_ofFn]
    have : (optT (linesT (X.enter c).diff.turn dep) (List.ofFn U)).cost ≤ _ := v3
    show N + 1 + (optT (linesT (X.enter c).diff.turn dep) (List.ofFn U)).cost ≤ _
    omega

end

end RangeLIS.Short.Calcul
