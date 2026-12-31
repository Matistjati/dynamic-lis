import RangeLIS.PaperText.EEight

/-!
# `E*.lean`, part 12: `lem:live` (a section of an earlier version of the text), mathematical part: what is stored, the question, the change

The three stores of a version are `g`, the slack `e` and a witness `u`. A change needs one operation on `g`, at most five on `e` (`eq:drops`: at most two intervals each, and the change of the
weights) and at most eight on `u` (`lem:eight`). The start is in `EStart.lean`, the time in `ELiveTime.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

/-- "We keep three stores: `g`, the slack `e` with minima, and a *witness* `u(s) ∈ I(s)` for each row, such that `u` does not decrease with `s`." -/
structure Live (F : Frame) (ω : ℤ → ℤ) (σ : ℤ → ℤ → ℤ) (gs es us : ℤ → ℤ) : Prop where
  g_ok : ∀ z, F.Col z → gs z = F.g ω σ z
  e_ok : ∀ s, F.Row s → es s = e F ω σ s
  u_ok : Wit F ω σ us

/-- `f'` arises from `f` on `[lo,hi]` by at most `k` operations "changes by a constant on an interval" of `sec:stores`. -/
inductive AddOps (lo hi : ℤ) : ℕ → (ℤ → ℤ) → (ℤ → ℤ) → Prop
  | nil (k : ℕ) (f f' : ℤ → ℤ) : (∀ x, lo ≤ x → x ≤ hi → f' x = f x) → AddOps lo hi k f f'
  | cons (k : ℕ) (f f' : ℤ → ℤ) (x y δ : ℤ) : AddOps lo hi k (fun t => if x ≤ t ∧ t ≤ y then f t + δ else f t) f' → AddOps lo hi (k + 1) f f'

/-- `f'` arises from `f` on `[lo,hi]` by at most `k` operations "is set to a constant" on an interval. -/
inductive SetOps (lo hi : ℤ) : ℕ → (ℤ → ℤ) → (ℤ → ℤ) → Prop
  | nil (k : ℕ) (f f' : ℤ → ℤ) : (∀ x, lo ≤ x → x ≤ hi → f' x = f x) → SetOps lo hi k f f'
  | cons (k : ℕ) (f f' : ℤ → ℤ) (x y δ : ℤ) : SetOps lo hi k (fun t => if x ≤ t ∧ t ≤ y then δ else f t) f' → SetOps lo hi (k + 1) f f'

open Classical in
/-- constants on sets that are intervals of `[lo,hi]` are additions on intervals -/
theorem addOps_of {lo hi : ℤ} : ∀ (L : List (Set ℤ × ℤ)) (f f' : ℤ → ℤ), (∀ S ∈ L, S.1.OrdConnected ∧ ∀ x ∈ S.1, lo ≤ x ∧ x ≤ hi) →
    (∀ x, lo ≤ x → x ≤ hi → f' x = f x + (L.map fun S => if x ∈ S.1 then S.2 else 0).sum) → AddOps lo hi L.length f f'
  | [], f, f', _, h => .nil _ _ _ fun x h1 h2 => by rw [h x h1 h2]; simp
  | S :: L, f, f', hL, h => by
    obtain ⟨x, y, e⟩ := convex_icc (hL S List.mem_cons_self).1 (hL S List.mem_cons_self).2
    refine .cons _ f f' x y S.2 (addOps_of L _ f' (fun S' h' => hL S' (List.mem_cons_of_mem S h')) fun t t1 t2 => ?_)
    rw [h t t1 t2, List.map_cons, List.sum_cons, e]
    by_cases c : x ≤ t ∧ t ≤ y
    · rw [ite_eq_left (Set.mem_Icc.2 c), ite_eq_left c]; ring
    · rw [ite_eq_right (fun q => c (Set.mem_Icc.1 q)), ite_eq_right c]; ring

/-- writing the right values on some intervals, on each of which `f'` is constant, is enough if they contain every place where `f'` differs from `f` -/
theorem setOps_of {lo hi : ℤ} : ∀ (L : List (Set ℤ)) (f f' : ℤ → ℤ), (∀ S ∈ L, (S.OrdConnected ∧ ∀ x ∈ S, lo ≤ x ∧ x ≤ hi) ∧ ∀ x ∈ S, ∀ y ∈ S, f' x = f' y) →
    (∀ x, lo ≤ x → x ≤ hi → (∀ S ∈ L, x ∉ S) → f' x = f x) → SetOps lo hi L.length f f'
  | [], f, f', _, h => .nil _ _ _ fun x h1 h2 => h x h1 h2 fun S hS => absurd hS List.not_mem_nil
  | S :: L, f, f', hL, h => by
    obtain ⟨x, y, e⟩ := convex_icc (hL S List.mem_cons_self).1.1 (hL S List.mem_cons_self).1.2
    have c := (hL S List.mem_cons_self).2
    refine .cons _ f f' x y (f' x) (setOps_of L _ f' (fun S' h' => hL S' (List.mem_cons_of_mem S h')) fun t t1 t2 n => ?_)
    by_cases d : x ≤ t ∧ t ≤ y
    · rw [ite_eq_left d]
      exact c t (e ▸ d) x (e ▸ ⟨le_rfl, d.1.trans d.2⟩)
    · rw [ite_eq_right d]
      refine h t t1 t2 fun S' h' => ?_
      rcases List.mem_cons.1 h' with rfl | h'
      · rw [e]; exact d
      · exact n S' h'

variable {F : Frame} {τ : ℤ} {ω ω' : ℤ → ℤ} {σ σ' : ℤ → ℤ → ℤ} {κ₀ κ₁ : ℤ → ℤ} {gs es us : ℤ → ℤ}

/-- **The question** (a section of an earlier version of the text, "What is stored"): "For a column `z` the rows with `z ∈ I(s)` are those with `i₀(s) ≤ z` and `z ≤ i₁(s)`. … these are a prefix and a suffix, so they form an
interval … By `eq:contact` its first and its last row with slack `0` are the least and the greatest best row at `z`." And "`h(s) = f_s(u(s))`". Difference: none. -/
theorem _root_.RangeLIS.PaperText.lem_live_ask (hF : F.Mono) (hfull : F.Full) (hσ : F.Crossing σ) (hl : Live F ω σ gs es us) {z : ℤ} (hz : F.Col z) :
    gs z = F.g ω σ z ∧ {s | F.Row s ∧ z ∈ I F ω σ s}.OrdConnected ∧
    IsLeast {s | F.Row s ∧ z ∈ I F ω σ s ∧ es s = 0} (F.lo ω σ z) ∧ IsGreatest {s | F.Row s ∧ z ∈ I F ω σ s ∧ es s = 0} (F.hi ω σ z) ∧
    ∀ s, F.Row s → E.h F ω σ s = f F ω σ s (us s) := by
  have set : {s | F.Row s ∧ z ∈ I F ω σ s ∧ es s = 0} = {s | F.Best ω σ s z} := Set.ext fun s =>
    ⟨fun ⟨a, b, c⟩ => (eq_contact hfull a z).2.2 ⟨(hl.e_ok s a) ▸ c, b⟩, fun b => ⟨b.1.1, ((eq_contact hfull b.1.1 z).2.1 b).2, (hl.e_ok s b.1.1).trans ((eq_contact hfull b.1.1 z).2.1 b).1⟩⟩
  rw [set]
  refine ⟨hl.g_ok z hz, ⟨?_⟩, Frame.lo_least (hfull.has hz), Frame.hi_greatest (hfull.has hz), fun s hs => (hl.u_ok.mem s hs).2.symm⟩
  rintro s₁ ⟨r1, m1⟩ s₂ ⟨r2, m2⟩ s ⟨l1, l2⟩
  have hs : F.Row s := ⟨r1.1.trans l1, l2.trans r2.2⟩
  have a := (mem_I hF hσ hfull r1).1 m1
  have b := (mem_I hF hσ hfull r2).1 m2
  exact ⟨hs, (mem_I hF hσ hfull hs).2 ⟨(lem_contact_c hfull hσ hs r2 l2).1.trans b.1, a.2.trans (lem_contact_c hfull hσ r1 hs l1).2⟩⟩

/-- **An increase** ("The interval `J`"): "`J` is not empty if and only if some row `s` is best at a column `y` and gains there. By `eq:contact` this means that `e(s) = 0` and that `y ∈ I(s)` is a
column at which `s` gains." For the lower state, `[ρ₀ z, ρ₁ z]` being the rows that gain at `z`. Difference: none. -/
theorem J_low {ωd ωu : ℤ → ℤ} {σd σu : ℤ → ℤ → ℤ} {ρ₀ ρ₁ : ℤ → ℤ} (hfull : F.Full) (h : Raise F ωd σd ωu σu ρ₀ ρ₁) (z : ℤ) :
    z ∈ J F ωd σd ωu σu ↔ ∃ s, F.Row s ∧ e F ωd σd s = 0 ∧ z ∈ I F ωd σd s ∧ ρ₀ z ≤ s ∧ s ≤ ρ₁ z := by
  constructor
  · intro m
    obtain ⟨s, b, r⟩ := ((lem_change h).1 z m.1).2.1.1 m
    have c := (eq_contact hfull b.1.1 z).2.1 b
    exact ⟨s, b.1.1, c.1, c.2, r⟩
  · rintro ⟨s, a, b, c, r⟩
    exact ((lem_change h).1 z ⟨s, c.1⟩).2.1.2 ⟨s, (eq_contact hfull a z).2.2 ⟨b, c⟩, r⟩

private theorem split_sum {A D₁ D₂ : Set ℤ} (hd : Disjoint D₁ D₂) (e : A = D₁ ∪ D₂) (δ x : ℤ) [Decidable (x ∈ A)] [Decidable (x ∈ D₁)] [Decidable (x ∈ D₂)] :
    (if x ∈ A then δ else 0) = (if x ∈ D₁ then δ else 0) + if x ∈ D₂ then δ else 0 := by
  by_cases a : x ∈ D₁
  · have b : x ∉ D₂ := Set.disjoint_left.1 hd a
    rw [ite_eq_left (e ▸ Or.inl a), ite_eq_left a, ite_eq_right b, add_zero]
  · by_cases b : x ∈ D₂
    · rw [ite_eq_left (e ▸ Or.inr b), ite_eq_right a, ite_eq_left b, zero_add]
    · rw [ite_eq_right (fun q => by rw [e] at q; exact q.elim a b), ite_eq_right a, ite_eq_right b, add_zero]

/-- the slack: `h` changes by `-1` on `Dn` and by `+1` on `Up`, from the lower to the higher state -/
theorem h_step {ωd ωu : ℤ → ℤ} {σd σu : ℤ → ℤ → ℤ} (h : RaiseC F ωd σd ωu σu κ₀ κ₁) (hF : F.Mono) (hfull : F.Full) (δ : ℤ) (hδ : δ = 1 ∨ δ = -1) :
    ∃ L : List (Set ℤ × ℤ), L.length = 4 ∧ (∀ S ∈ L, S.1.OrdConnected ∧ ∀ x ∈ S.1, F.r₀ ≤ x ∧ x ≤ F.r₁) ∧ open Classical in
      ∀ s, F.Row s → δ * (E.h F ωu σu s - E.h F ωd σd s) = (L.map fun S => if s ∈ S.1 then S.2 else 0).sum := by
  classical
  obtain ⟨A, B, a1, a2, a3, a4⟩ := dn_split h hF hfull
  obtain ⟨C, D, c1, c2, c3, c4⟩ := up_split h hF hfull
  have sub1 : ∀ x ∈ A ∪ B, F.r₀ ≤ x ∧ x ≤ F.r₁ := fun x hx => by rw [← a4] at hx; exact hx.1
  have sub2 : ∀ x ∈ C ∪ D, F.r₀ ≤ x ∧ x ≤ F.r₁ := fun x hx => by rw [← c4] at hx; exact hx.1
  refine ⟨[(A, -δ), (B, -δ), (C, δ), (D, δ)], rfl, ?_, fun s hs => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨a1, fun x hx => sub1 x (Or.inl hx)⟩, ⟨a2, fun x hx => sub1 x (Or.inr hx)⟩, ⟨c1, fun x hx => sub2 x (Or.inl hx)⟩, ⟨c2, fun x hx => sub2 x (Or.inr hx)⟩⟩
  · obtain ⟨u, d, p⟩ := eq_drops h hfull hs
    have e1 := split_sum a3 a4 (-δ) s
    have e2 := split_sum c3 c4 δ s
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have key : δ * (E.h F ωu σu s - E.h F ωd σd s) = (if s ∈ Dn F ωd σd ωu σu κ₀ κ₁ then -δ else 0) + if s ∈ Up F ωd σd ωu σu κ₀ κ₁ then δ else 0 := by
      rcases hδ with rfl | rfl <;> split_ifs with q1 q2 q2 <;> first
        | (have := d.2 q1; have := p.2 q2; omega) | (have := d.2 q1; omega) | (have := p.2 q2; omega)
        | (have n1 : ¬ E.h F ωu σu s = E.h F ωd σd s - 1 := fun q => q1 (d.1 q)
           have n2 : ¬ E.h F ωu σu s = E.h F ωd σd s + 1 := fun q => q2 (p.1 q)
           omega)
    rw [key, e1, e2]; ring

/-- **`lem:live`**, one change (a section of an earlier version of the text, "A change"): from right stores of the old state arise right stores of the new state, by one operation on `g`, at most five on `e` and at most eight on `u`,
and `J`, the set of the columns at which `g` changes, is an interval. The patch comes with any ends of its rows that have the properties of `lem:ends` (`RaiseC.scores`): exact or clipped. Difference: the text finds the operations by `O(1)` nested binary searches; here only that these operations are the right ones and
how many there are. -/
theorem _root_.RangeLIS.PaperText.lem_live_change (hF : F.Mono) (hfull : F.Full) (hc : Change F τ ω σ ω' σ' κ₀ κ₁) (hl : Live F ω σ gs es us) :
    ∃ gs' es' us', Live F ω' σ' gs' es' us' ∧ AddOps F.c₀ F.c₁ 1 gs gs' ∧ AddOps F.r₀ F.r₁ 5 es es' ∧ SetOps F.r₀ F.r₁ 8 us us' ∧ (J F ω σ ω' σ').OrdConnected := by
  classical
  have hτ : τ = 1 ∨ τ = -1 := by rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hJ : (J F ω σ ω' σ').OrdConnected := by
    rcases hc.J_cases with e | ⟨_, _, _, e⟩ <;> rw [e]
    exacts [Set.ordConnected_empty, Set.ordConnected_Icc]
  refine ⟨F.g ω' σ', e F ω' σ', near F ω' σ' us, ⟨fun _ _ => rfl, fun _ _ => rfl, near_wit hc hF hfull hl.u_ok⟩, ?_, ?_, ?_, hJ⟩
  · refine addOps_of [(J F ω σ ω' σ', τ)] _ _ (fun S hS => ?_) fun z z1 z2 => ?_
    · rw [List.mem_singleton.1 hS]; exact ⟨hJ, fun x hx => J_col hx⟩
    · rw [hl.g_ok z ⟨z1, z2⟩]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rcases hc with ⟨e, h⟩ | ⟨e, h⟩
      · have := h.g_eq hfull ⟨z1, z2⟩
        rw [e]; exact this
      · have := h.g_eq hfull ⟨z1, z2⟩
        rw [e, J_symm]; split_ifs at this ⊢ <;> omega
  · -- the weights
    obtain ⟨W, hW1, hW2⟩ : ∃ W : Set ℤ, (W.OrdConnected ∧ ∀ x ∈ W, F.r₀ ≤ x ∧ x ≤ F.r₁) ∧ ∀ s, F.Row s → ω' s = ω s + if s ∈ W then τ else 0 := by
      have int : ∀ x y : ℤ, (Set.Icc x y ∩ Set.Icc F.r₀ F.r₁).OrdConnected := fun x y => Set.ordConnected_Icc.inter Set.ordConnected_Icc
      have mem : ∀ {x y s : ℤ}, F.Row s → (s ∈ Set.Icc x y ∩ Set.Icc F.r₀ F.r₁ ↔ x ≤ s ∧ s ≤ y) := fun hs => ⟨fun q => q.1, fun q => ⟨q, hs⟩⟩
      rcases hc with ⟨e, h⟩ | ⟨e, h⟩
      · cases h with
        | scores _ q _ => exact ⟨∅, ⟨Set.ordConnected_empty, fun _ h => h.elim⟩, fun s _ => by simp [q]⟩
        | weights x y _ _ q _ _ => exact ⟨_, ⟨int x y, fun _ h => h.2⟩, fun s hs => by rw [q s, e]; simp only [mem hs]⟩
      · cases h with
        | scores _ q _ => exact ⟨∅, ⟨Set.ordConnected_empty, fun _ h => h.elim⟩, fun s _ => by simp [q]⟩
        | weights x y _ _ q _ _ => exact ⟨_, ⟨int x y, fun _ h => h.2⟩, fun s hs => by rw [q s, e]; simp only [mem hs]; split_ifs <;> omega⟩
    obtain ⟨L, l1, l2, l3⟩ : ∃ L : List (Set ℤ × ℤ), L.length = 4 ∧ (∀ S ∈ L, S.1.OrdConnected ∧ ∀ x ∈ S.1, F.r₀ ≤ x ∧ x ≤ F.r₁) ∧
        ∀ s, F.Row s → E.h F ω' σ' s - E.h F ω σ s = (L.map fun S => if s ∈ S.1 then S.2 else 0).sum := by
      rcases hc with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨L, l1, l2, l3⟩ := h_step h hF hfull 1 (Or.inl rfl)
        exact ⟨L, l1, l2, fun s hs => by rw [← l3 s hs, one_mul]⟩
      · obtain ⟨L, l1, l2, l3⟩ := h_step h hF hfull (-1) (Or.inr rfl)
        exact ⟨L, l1, l2, fun s hs => by rw [← l3 s hs]; ring⟩
    have := addOps_of ((W, -τ) :: L) es (e F ω' σ') (fun S hS => by
      rcases List.mem_cons.1 hS with rfl | hS
      exacts [hW1, l2 S hS]) fun s s1 s2 => by
        have hs : F.Row s := ⟨s1, s2⟩
        rw [hl.e_ok s hs, List.map_cons, List.sum_cons, ← l3 s hs]
        have := hW2 s hs
        unfold e
        split_ifs at this ⊢ <;> omega
    rw [List.length_cons, l1] at this
    exact this
  · have hsub : ∀ φ : ℤ → ℤ, ∀ x ∈ {s | F.Row s ∧ near F ω' σ' us s = φ s}, F.r₀ ≤ x ∧ x ≤ F.r₁ := fun _ x hx => hx.1
    have piece : ∀ φ : ℤ → ℤ, ((∃ c, φ = fun _ => c) ∨ φ = (fun s => κ₀ s - 1) ∨ φ = κ₀ ∨ φ = κ₁ ∨ φ = fun s => κ₁ s + 1) →
        ({s | F.Row s ∧ near F ω' σ' us s = φ s}.OrdConnected ∧ ∀ x ∈ {s | F.Row s ∧ near F ω' σ' us s = φ s}, F.r₀ ≤ x ∧ x ≤ F.r₁) ∧
        ∀ x ∈ {s | F.Row s ∧ near F ω' σ' us s = φ s}, ∀ y ∈ {s | F.Row s ∧ near F ω' σ' us s = φ s}, near F ω' σ' us x = near F ω' σ' us y := fun φ hφ => by
      obtain ⟨a, b⟩ := lem_eight_b hc hF hfull hl.u_ok hφ
      exact ⟨⟨a, hsub φ⟩, fun x hx y hy => by rw [hx.2, hy.2, b x y hx.1 hy.1 hx.2 hy.2]⟩
    have emp : ((∅ : Set ℤ).OrdConnected ∧ ∀ x ∈ (∅ : Set ℤ), F.r₀ ≤ x ∧ x ≤ F.r₁) ∧ ∀ x ∈ (∅ : Set ℤ), ∀ y ∈ (∅ : Set ℤ), near F ω' σ' us x = near F ω' σ' us y :=
      ⟨⟨Set.ordConnected_empty, fun _ h => h.elim⟩, fun _ h => h.elim⟩
    -- the first four sets are empty if `J` is
    obtain ⟨A, B, C, D, p, cov⟩ : ∃ A B C D : Set ℤ, (∀ S ∈ [A, B, C, D], (S.OrdConnected ∧ ∀ x ∈ S, F.r₀ ≤ x ∧ x ≤ F.r₁) ∧ ∀ x ∈ S, ∀ y ∈ S, near F ω' σ' us x = near F ω' σ' us y) ∧
        ∀ s, F.Row s → near F ω' σ' us s ≠ us s → (s ∈ A ∨ s ∈ B ∨ s ∈ C ∨ s ∈ D) ∨
          near F ω' σ' us s = κ₀ s - 1 ∨ near F ω' σ' us s = κ₀ s ∨ near F ω' σ' us s = κ₁ s ∨ near F ω' σ' us s = κ₁ s + 1 := by
      rcases hc.J_cases with e | ⟨j₀, j₁, l, e⟩
      · refine ⟨∅, ∅, ∅, ∅, fun S hS => ?_, fun s hs ne => Or.inr ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hS
          exact hS ▸ emp
        · have := (lem_eight_a hc hF hfull hl.u_ok hs ne).2 e
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
      · refine ⟨{s | F.Row s ∧ near F ω' σ' us s = (fun _ => j₀ - 1) s}, {s | F.Row s ∧ near F ω' σ' us s = (fun _ => j₀) s},
          {s | F.Row s ∧ near F ω' σ' us s = (fun _ => j₁) s}, {s | F.Row s ∧ near F ω' σ' us s = (fun _ => j₁ + 1) s}, ?_, fun s hs ne => ?_⟩
        rotate_left
        · have := (lem_eight_a hc hF hfull hl.u_ok hs ne).1 j₀ j₁ l e
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
          rcases this with q | q | q | q | q
          · exact Or.inl (Or.inl ⟨hs, q⟩)
          · exact Or.inl (Or.inr (Or.inl ⟨hs, q⟩))
          · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hs, q⟩)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hs, q⟩)))
          · exact Or.inr q
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨piece _ (Or.inl ⟨_, rfl⟩), piece _ (Or.inl ⟨_, rfl⟩), piece _ (Or.inl ⟨_, rfl⟩), piece _ (Or.inl ⟨_, rfl⟩)⟩
    refine setOps_of [A, B, C, D, {s | F.Row s ∧ near F ω' σ' us s = (fun s => κ₀ s - 1) s}, {s | F.Row s ∧ near F ω' σ' us s = κ₀ s}, {s | F.Row s ∧ near F ω' σ' us s = κ₁ s},
      {s | F.Row s ∧ near F ω' σ' us s = (fun s => κ₁ s + 1) s}] us _ ?_ fun s s1 s2 n => ?_
    · intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with q | q | q | q | rfl | rfl | rfl | rfl
      · exact p S (by simp [q])
      · exact p S (by simp [q])
      · exact p S (by simp [q])
      · exact p S (by simp [q])
      · exact piece _ (Or.inr (Or.inl rfl))
      · exact piece _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact piece _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact piece _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · by_contra ne
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at n
      obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := n
      rcases cov s ⟨s1, s2⟩ ne with (q | q | q | q) | q | q | q | q
      exacts [n1 q, n2 q, n3 q, n4 q, n5 ⟨⟨s1, s2⟩, q⟩, n6 ⟨⟨s1, s2⟩, q⟩, n7 ⟨⟨s1, s2⟩, q⟩, n8 ⟨⟨s1, s2⟩, q⟩]

end E
end RangeLIS.PaperText
