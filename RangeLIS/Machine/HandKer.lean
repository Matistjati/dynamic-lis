import RangeLIS.Machine.HandAnt

/-!
# Hand-counted functions, 3: the kernel of an array

`sPts`, `kern`, `sKernel` of `StaticDefs.lean`. `kern` charges one step for a list of any length when it has no fuel left; so it has a program only if
the fuel is at least the length of the list (`kernE_eq`), which is so in `sKernel`. The conditions of `sKernel` follow from its count.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

namespace RangeLIS.Machine

open Steps Hand

def P.RangeLIS.sPts (a : RangeLIS.Arr) : Steps (List Pt) := ofPair (_root_.RangeLIS.sPts a)
def P.RangeLIS.kern (fuel d : ℕ) (E : List ℕ) : Steps (View × View) := ofPair (_root_.RangeLIS.kern fuel d E)
def P.RangeLIS.sKernel (a : RangeLIS.Arr) : Steps (View × View) := ofPair (_root_.RangeLIS.sKernel a)

@[cert_eqn] theorem sPts_eqn (a : RangeLIS.Arr) : P.RangeLIS.sPts a = (do
    tick
    let z ← zipE a 0
    fmapE (fun x => x.1.map fun v => (x.2, v)) z) := by
  unfold P.RangeLIS.sPts
  exact ext (by simp [sPts]) (by simp [sPts]; omega)

namespace Hand

/-- `kern d`, for lists that are not longer than the fuel. -/
def kernE (d : ℕ) : ℕ → List ℕ → Steps (View × View)
  | 0, _ => do tick; return ([], [])
  | fuel + 1, E => do
    tick
    match E with
    | [] => return ([], [])
    | [s] => return ([(s, none)], [(s, none)])
    | _ =>
      let n ← lenE E
      let H ← splitE (n / 2) E
      let c ← kernE d fuel H.1
      let u ← kernE d fuel H.2
      let du ← mapE (fun e => (e.1, some e.1)) u.1
      let dc ← mapE (fun e => (e.1, some e.1)) c.2
      let A ← mergeE (fun a b => decide (a.1 ≤ b.1)) c.1 du
      let B ← mergeE (fun a b => decide (a.1 ≤ b.1)) u.2 dc
      P.RangeLIS.ant d 0 A B

theorem kernE_eq (d : ℕ) : ∀ (fuel : ℕ) (E : List ℕ), E.length ≤ fuel → kernE d fuel E = P.RangeLIS.kern fuel d E := by
  intro fuel
  induction fuel with
  | zero => intro E h; obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h); rfl
  | succ fuel ih =>
    intro E h
    match E, h with
    | [], _ => rfl
    | [s], _ => rfl
    | s :: s' :: E', h =>
      have h1 := ih ((s :: s' :: E').take ((s :: s' :: E').length / 2)) (by simp only [List.length_take, List.length_cons] at *; omega)
      have h2 := ih ((s :: s' :: E').drop ((s :: s' :: E').length / 2)) (by simp only [List.length_drop, List.length_cons] at *; omega)
      have big : ¬(s :: s' :: E').length ≤ 1 := by simp
      simp only [kernE]
      generalize s :: s' :: E' = E at *
      obtain ⟨l1, l2⟩ := kern_length fuel d (E.take (E.length / 2))
      obtain ⟨l3, l4⟩ := kern_length fuel d (E.drop (E.length / 2))
      rw [List.length_take] at l1 l2
      rw [List.length_drop] at l3 l4
      unfold P.RangeLIS.kern P.RangeLIS.ant at *
      refine ext ?_ ?_
      · simp only [_root_.RangeLIS.kern, big, ite_false, val_bind, val_ofPair, lenE_val, splitE_val, h1, h2, mapE_val, mergeE_val, mergeL, diagV]
      · simp only [_root_.RangeLIS.kern, big, ite_false, val_bind, cost_bind, val_ofPair, cost_ofPair, lenE_val, lenE_cost, splitE_val, splitE_cost, h1, h2,
          mapE_val, mapE_cost, mergeE_val, mergeE_cost, mergeL, diagV, cost_tick, List.length_map]
        omega

theorem diag_all {p : ℕ → Prop} {U V : View} (hU : ∀ e ∈ U, p e.1) (hV : ∀ e ∈ V, p e.1) :
    ∀ e ∈ List.merge U (V.map fun e => (e.1, some e.1)) fun a b => decide (a.1 ≤ b.1), p e.1 := by
  intro e he
  simp only [List.mem_merge, List.mem_map] at he
  rcases he with he | ⟨a, ha, rfl⟩
  · exact hU e he
  · exact hV a ha

/-- The labels of a kernel are elements of the list. -/
theorem kernE_all {p : ℕ → Prop} (d fuel : ℕ) (E : List ℕ) (h : ∀ e ∈ E, p e) :
    (∀ e ∈ (kernE d fuel E).val.1, p e.1) ∧ ∀ e ∈ (kernE d fuel E).val.2, p e.1 := by
  induction fuel generalizing E with
  | zero => simp [kernE]
  | succ fuel ih =>
    match E, h with
    | [], _ => simp [kernE]
    | [s], h => simpa [kernE] using h
    | s :: s' :: E', h =>
      simp only [kernE]
      generalize s :: s' :: E' = E at *
      obtain ⟨c1, c2⟩ := ih (E.take (E.length / 2)) fun e he => h e (List.mem_of_mem_take he)
      obtain ⟨u1, u2⟩ := ih (E.drop (E.length / 2)) fun e he => h e (List.mem_of_mem_drop he)
      simp only [val_bind, lenE_val, splitE_val, mapE_val, mergeE_val, P.RangeLIS.ant, val_ofPair]
      exact ⟨(ant_all (p := p) _ _ _ _).1 (diag_all c1 u1), (ant_all (p := p) _ _ _ _).2 (diag_all u2 c2)⟩

end Hand

/-- The count of `sKernel`: passes over `a` and over its points. -/
@[cert_eqn] theorem sKernel_eqn (a : RangeLIS.Arr) : P.RangeLIS.sKernel a = (do
    let n ← lenE a
    let pts ← P.RangeLIS.sPts a
    let m ← lenE pts
    let S ← P.RangeLIS.msort keyLe m pts
    let E ← mapE (fun p => p.1 + 1) S
    let k ← kernE (Nat.log 2 n + 1) m E
    padE (3 * n - 2 * m)
    return k) := by
  have h1 : (_root_.RangeLIS.sPts a).1.length ≤ a.length := Charges.sPts_len a
  have h2 := msort_length keyLe (_root_.RangeLIS.sPts a).1.length (_root_.RangeLIS.sPts a).1
  have h3 := kernE_eq (Nat.log 2 a.length + 1) (_root_.RangeLIS.sPts a).1.length
    ((_root_.RangeLIS.msort keyLe (_root_.RangeLIS.sPts a).1.length (_root_.RangeLIS.sPts a).1).1.map fun p => p.1 + 1) (by simp [h2])
  unfold P.RangeLIS.sKernel P.RangeLIS.sPts P.RangeLIS.msort
  unfold P.RangeLIS.kern at h3
  refine ext ?_ ?_
  · simp only [_root_.RangeLIS.sKernel, val_bind, val_ofPair, lenE_val, mapE_val, h3, val_pure, List.length_map, h2]
  · simp only [_root_.RangeLIS.sKernel, val_bind, cost_bind, val_ofPair, cost_ofPair, lenE_val, lenE_cost, mapE_val, mapE_cost, h3, cost_pure, padE_cost,
      List.length_map, h2]
    omega

end RangeLIS.Machine

translate RangeLIS.Machine.P.RangeLIS.sPts RangeLIS.Machine.Hand.kernE RangeLIS.Machine.P.RangeLIS.sKernel

namespace RangeLIS.Machine

open Steps Hand C.RangeLIS.Machine.P.RangeLIS C.RangeLIS.Machine.Hand

variable {σ : Setting}

/-! ### Which numbers are made -/

theorem sPts_safe {a : RangeLIS.Arr} (h : Small σ a.length) : sPts.Safe σ a :=
  ⟨zipE_safe σ (h.mono (by omega)), by rintro _ rfl; exact fmapE_safe σ fun _ _ => fun _ _ => trivial⟩

/-- What is asked of a kernel: the range `2 ^ d` of the labels, the length of the list and `label + 1` fit. -/
def KernOk (σ : Setting) (d : ℕ) (E : List ℕ) : Prop := Tiny σ (2 ^ d) ∧ Small σ E.length ∧ ∀ e ∈ E, Small σ (e + 1)

theorem kernE_safe {d fuel : ℕ} {E : List ℕ} (h : KernOk σ d E) : kernE.Safe σ d fuel E := by
  refine ⟨fun d _ E => KernOk σ d E, h, ?_⟩
  clear h
  rintro d fuel E ⟨h, hl, hE⟩
  let q : ℕ → Prop := fun a => Small σ (a + 1)
  have hT : ∀ {k : ℕ}, ∀ e ∈ E.take k, q e := fun e he => hE e (List.mem_of_mem_take he)
  have hD : ∀ {k : ℕ}, ∀ e ∈ E.drop k, q e := fun e he => hE e (List.mem_of_mem_drop he)
  repeat' apply And.intro
  all_goals rintro x rfl x₁ xs e x₂ xs₁ e'
  · exact lenE_safe σ hl
  all_goals clear e e'
  all_goals intros; subst_vars
  all_goals try simp only [lenE_val, splitE_val, mapE_val, mergeE_val]
  all_goals first
    | exact mapE_safe σ fun _ _ => trivial
    | exact mergeE_safe σ fun _ _ _ _ => trivial
    | exact ⟨h, hl.mono (by simp), hT⟩
    | exact ⟨h, hl.mono (by simp), hD⟩
    | exact ⟨by rwa [Nat.zero_add], diag_all (p := q) (kernE_all (p := q) _ _ _ hT).1 (kernE_all (p := q) _ _ _ hD).1,
        diag_all (p := q) (kernE_all (p := q) _ _ _ hD).2 (kernE_all (p := q) _ _ _ hT).2⟩

theorem sPts_pos {a : RangeLIS.Arr} : ∀ p ∈ (_root_.RangeLIS.sPts a).1, p.1 < a.length := by
  intro p hp
  simp only [_root_.RangeLIS.sPts, List.mem_filterMap, Option.map_eq_some_iff] at hp
  obtain ⟨⟨x, i⟩, hx, v, _, rfl⟩ := hp
  exact (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hx)).1

theorem sKernel_safe {a : RangeLIS.Arr} (h : 6 * a.length + 3 ≤ σ.lim) : sKernel.Safe σ a := by
  have hs : Small σ (6 * a.length + 3) := .of_lim h
  have hp : (_root_.RangeLIS.sPts a).1.length ≤ a.length := Charges.sPts_len a
  have hS : ∀ {k}, ∀ p ∈ (_root_.RangeLIS.msort keyLe k (_root_.RangeLIS.sPts a).1).1, p.1 < a.length :=
    fun p hp => sPts_pos p ((msort_perm keyLe _ _).subset hp)
  have hl : Nat.log 2 a.length ≤ a.length := Charges.log_le_self _
  unfold C.RangeLIS.Machine.P.RangeLIS.sKernel.Safe
  simp only [lenE_val, mapE_val, P.RangeLIS.sPts, P.RangeLIS.msort, val_ofPair]
  refine ⟨lenE_safe σ (hs.mono (by omega)), sPts_safe (hs.mono (by omega)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl; exact lenE_safe σ (hs.mono (by omega))
  · rintro _ rfl _ rfl _ rfl; exact mapE_safe σ fun p hp => hs.fits' (by have := hS p hp; omega)
  · rintro _ rfl; omega
  · rintro _ rfl; exact hs.fits' (by omega)
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl
    refine kernE_safe ⟨(Tiny.of_lim h).mono ?_, hs.mono ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos a.length with e | e
      · simp [e]
      · have := Nat.pow_log_le_self 2 e.ne'
        rw [pow_succ]; omega
    · rw [List.length_map, msort_length]; omega
    · intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      exact hs.mono (by have := hS p hp; omega)
  · rintro _ rfl; exact hs.fits' (by omega)
  · rintro _ rfl _ rfl; exact hs.fits' (by omega)

/-- So the size conditions of `sKernel` follow from its count, which is at most the budget. -/
theorem sKernel_count (a : RangeLIS.Arr) : 6 * a.length + 3 ≤ (_root_.RangeLIS.sKernel a).2 := by
  have h1 := Charges.msort_pos keyLe (_root_.RangeLIS.sPts a).1.length (_root_.RangeLIS.sPts a).1
  have h2 := fun f d E => Charges.kern_pos f d E
  simp only [_root_.RangeLIS.sKernel]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h1 _) (h2 _ _ _)) _)
  simp only [_root_.RangeLIS.sPts]
  omega

/-! ### The rules -/

variable {n K : ℕ} {ρ c₁ c₂ c₃ : V} {κ₁ κ₂ κ₃ : ℕ}

/-- How a view is stored. -/
abbrev Ty.view (σ : Setting) : Ty View := Ty.list (Ty.prod (Ty.nat σ) (Ty.opt (Ty.nat σ)))

/-- **`sPts`**, without conditions. -/
@[cert] theorem sPtsRule {a : RangeLIS.Arr} (h₁ : Cert σ n K ρ a c₁ (Ty.list (Ty.opt (Ty.int σ))) κ₁) (hK : sPts.req ≤ K) :
    Cert σ n K ρ (P.RangeLIS.sPts a) (seq c₁ sPts.code) (Ty.steps (Ty.list (Ty.prod (Ty.nat σ) (Ty.int σ)))) (κ₁ + sPts.k + 2) := fun hn hc =>
  have hc' : 2 * a.length + 1 ≤ n := hc
  sPts.cert a h₁ hK (sPts_safe (.of_lim (by omega))) hn hc

/-- The fuel is at least the length of the list. -/
def Enough {α : Type} (fuel : ℕ) (l : List α) : Prop := l.length ≤ fuel

/-- **`kern`**, if the fuel is at least the length of the list. -/
@[cert] theorem kernRule (slow : σ.Slow 1) {fuel d : ℕ} {E : List ℕ} (h₁ : Cert σ n K ρ fuel c₁ (Ty.nat σ) κ₁) (h₂ : Cert σ n K ρ d c₂ (Ty.nat σ) κ₂)
    (h₃ : Cert σ n K ρ E c₃ (Ty.list (Ty.nat σ)) κ₃) (hK : kernE.req ≤ K) (hf : Enough fuel E) (ok : KernOk σ d E) :
    Cert σ n K ρ (P.RangeLIS.kern fuel d E) (seq (both c₂ (both c₁ c₃)) kernE.code) (Ty.steps (Ty.prod (Ty.view σ) (Ty.view σ)))
      (κ₂ + (κ₁ + κ₃ + 3) + 3 + kernE.k + 2) :=
  (kernE.cert slow d fuel E h₂ h₁ h₃ hK (kernE_safe ok)).eq (kernE_eq d fuel E hf).symm

/-- **`sKernel`**, without conditions. -/
@[cert] theorem sKernelRule (slow : σ.Slow 1) {a : RangeLIS.Arr} (h₁ : Cert σ n K ρ a c₁ (Ty.list (Ty.opt (Ty.int σ))) κ₁) (hK : sKernel.req ≤ K) :
    Cert σ n K ρ (P.RangeLIS.sKernel a) (seq c₁ sKernel.code) (Ty.steps (Ty.prod (Ty.view σ) (Ty.view σ))) (κ₁ + sKernel.k + 2) := fun hn hc =>
  sKernel.cert slow a h₁ hK (sKernel_safe ((sKernel_count a).trans (le_trans hc hn))) hn hc

end RangeLIS.Machine
