import RangeLIS.Machine.HandPass

/-!
# Hand-counted functions, 2: the product of two sub-permutations

`adv`, `rowGo`, `rowPass`, `colGo`, `colPass`, `ant` of `StaticDefs.lean`. For each an exact equation (value and count), which `translate` takes in
place of the definition; `P.f` is the name under which the translator looks for the program of `ofPair (f …)`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

namespace RangeLIS.Machine

open Steps Hand

def P.RangeLIS.adv (act : ℕ → ℕ × Bool × Option ℕ → Bool) (t : ℕ) (ys : TView) (need : ℕ) : Steps TView := ofPair (_root_.RangeLIS.adv act t ys need)
def P.RangeLIS.rowGo (xs ys : TView) : Steps View := ofPair (_root_.RangeLIS.rowGo xs ys)
def P.RangeLIS.rowPass (X Y : TView) : Steps View := ofPair (_root_.RangeLIS.rowPass X Y)
def P.RangeLIS.colGo (ys xs : TView) : Steps View := ofPair (_root_.RangeLIS.colGo ys xs)
def P.RangeLIS.colPass (X Y : TView) : Steps View := ofPair (_root_.RangeLIS.colPass X Y)
def P.RangeLIS.ant (d lo : ℕ) (A B : View) : Steps (View × View) := ofPair (_root_.RangeLIS.ant d lo A B)

@[cert_eqn] theorem adv_eqn (act : ℕ → ℕ × Bool × Option ℕ → Bool) (t : ℕ) (ys : TView) (need : ℕ) : P.RangeLIS.adv act t ys need = (match ys with
    | [] => do tick; return []
    | e :: ys => do
      tick
      if act t e then
        match need with
        | 0 => return e :: ys
        | need + 1 => P.RangeLIS.adv act t ys need
      else P.RangeLIS.adv act t ys need) := by
  unfold P.RangeLIS.adv
  cases ys with
  | nil => rfl
  | cons e ys => cases h : act t e <;> cases need <;> exact ext (by simp [adv, h]) (by simp [adv, h]; try omega)

@[cert_eqn] theorem rowGo_eqn (xs ys : TView) : P.RangeLIS.rowGo xs ys = (match xs with
    | [] => return []
    | (r, hi, c) :: xs => do
      tick
      let moved := (passedLt c ys == hi)
      let a ← P.RangeLIS.adv colAct r ys (if moved then 1 else 0)
      let rest ← P.RangeLIS.rowGo xs a
      return (r, if moved then headL ys else c) :: rest) := by
  unfold P.RangeLIS.rowGo P.RangeLIS.adv
  cases xs with
  | nil => rfl
  | cons e xs => obtain ⟨r, hi, c⟩ := e; exact ext (by simp [rowGo]) (by simp [rowGo]; omega)

@[cert_eqn] theorem colGo_eqn (ys xs : TView) : P.RangeLIS.colGo ys xs = (match ys with
    | [] => return []
    | (c, hi, ρ) :: ys => do
      tick
      let moved := (passedGt ρ xs != hi)
      let a ← P.RangeLIS.adv rowAct (c + 1) xs (if moved then 1 else 0)
      let rest ← P.RangeLIS.colGo ys a
      return (c, if moved then headL xs else ρ) :: rest) := by
  unfold P.RangeLIS.colGo P.RangeLIS.adv
  cases ys with
  | nil => rfl
  | cons e ys => obtain ⟨r, hi, c⟩ := e; exact ext (by simp [colGo]) (by simp [colGo]; omega)

theorem rowGo_length (xs ys : TView) : (_root_.RangeLIS.rowGo xs ys).1.length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons e xs ih => obtain ⟨r, hi, c⟩ := e; simp [rowGo, ih]

@[cert_eqn] theorem rowPass_eqn (X Y : TView) : P.RangeLIS.rowPass X Y = (do
    let xs ← revE X []
    let a ← P.RangeLIS.adv colAct (match xs with | [] => 0 | e :: _ => e.1 + 1) Y 0
    let g ← P.RangeLIS.rowGo xs a
    revE g []) := by
  unfold P.RangeLIS.rowPass P.RangeLIS.rowGo P.RangeLIS.adv
  have hl : X.reverse.length = X.length := by simp
  refine ext ?_ ?_
  · simp only [rowPass, val_bind, val_ofPair, revE_val, List.append_nil]; cases X.reverse <;> rfl
  · simp only [rowPass, val_bind, cost_bind, val_ofPair, cost_ofPair, revE_val, revE_cost, List.append_nil, rowGo_length]
    revert hl; cases X.reverse <;> intro hl <;> simp only [List.length_nil, List.length_cons] at hl ⊢ <;> omega

@[cert_eqn] theorem colPass_eqn (X Y : TView) : P.RangeLIS.colPass X Y = (do
    let xs ← revE X []
    let a ← P.RangeLIS.adv rowAct 0 xs 0
    P.RangeLIS.colGo Y a) := by
  unfold P.RangeLIS.colPass P.RangeLIS.colGo P.RangeLIS.adv
  exact ext (by simp [colPass]) (by simp [colPass]; omega)

@[cert_eqn] theorem ant_eqn (d lo : ℕ) (A B : View) : P.RangeLIS.ant d lo A B = (match d with
    | 0 => do
      tick
      if A.isEmpty || B.isEmpty then
        let a ← mapE (fun e => (e.1, none)) A
        let b ← mapE (fun e => (e.1, none)) B
        return (a, b)
      else
        let fA ← findE (fun e => e.2.isSome) A
        let fB ← findE (fun e => e.2.isSome) B
        let a ← mapE (fun e => (e.1, e.2.bind fun _ => fB.map Prod.fst)) A
        let b ← mapE (fun e => (e.1, e.2.bind fun _ => fA.map Prod.fst)) B
        return (a, b)
    | d + 1 => do
      tick
      if A.isEmpty || B.isEmpty then
        let a ← mapE (fun e => (e.1, none)) A
        let b ← mapE (fun e => (e.1, none)) B
        return (a, b)
      else
        let h := lo + pow2 d
        let A' ← partE (fun e => oLt e.2 h) A
        let B' ← partE (fun e => oGe e.2 h) B
        let pl ← P.RangeLIS.ant d lo A'.1 B'.2
        let ph ← P.RangeLIS.ant d h A'.2 B'.1
        let x ← mapE (fun e => (e.1, false, e.2)) pl.1
        let x' ← mapE (fun e => (e.1, true, e.2)) ph.1
        let y ← mapE (fun e => (e.1, false, e.2)) pl.2
        let y' ← mapE (fun e => (e.1, true, e.2)) ph.2
        let X ← mergeE (fun a b => decide (a.1 ≤ b.1)) x x'
        let Y ← mergeE (fun a b => decide (a.1 ≤ b.1)) y y'
        let R ← P.RangeLIS.rowPass X Y
        let C ← P.RangeLIS.colPass X Y
        walkE A
        walkE B
        return (R, C)) := by
  unfold P.RangeLIS.ant P.RangeLIS.rowPass P.RangeLIS.colPass
  cases d with
  | zero =>
    by_cases h : (A.isEmpty || B.isEmpty) = true
    · exact ext (by simp [ant, h, blank]) (by simp [ant, h]; omega)
    · exact ext (by simp [ant, h, firstSome]) (by simp [ant, h]; omega)
  | succ d =>
    by_cases h : (A.isEmpty || B.isEmpty) = true
    · exact ext (by simp [ant, h, blank]) (by simp [ant, h]; omega)
    · have sA := List.length_eq_length_filter_add (l := A) fun e => oLt e.2 (lo + 2 ^ d)
      have sB := List.length_eq_length_filter_add (l := B) fun e => oGe e.2 (lo + 2 ^ d)
      obtain ⟨l1, l2⟩ := ant_length d lo (A.filter fun e => oLt e.2 (lo + 2 ^ d)) (B.filter fun e => !oGe e.2 (lo + 2 ^ d))
      obtain ⟨l3, l4⟩ := ant_length d (lo + 2 ^ d) (A.filter fun e => !oLt e.2 (lo + 2 ^ d)) (B.filter fun e => oGe e.2 (lo + 2 ^ d))
      refine ext ?_ ?_
      · simp only [ant, h, ite_false, val_bind, val_ofPair, val_ite, val_pure, partE_val, mapE_val, mergeE_val, pow2, mergeL, tagV, Bool.false_eq_true]
      · simp only [ant, h, ite_false, val_bind, val_ofPair, cost_bind, cost_ofPair, cost_ite, cost_pure, cost_tick, partE_val, partE_cost, mapE_val, mapE_cost,
          mergeE_val, mergeE_cost, walkE_cost, List.length_map, pow2, mergeL, tagV, Bool.false_eq_true]
        omega

end RangeLIS.Machine

translate RangeLIS.Machine.P.RangeLIS.adv RangeLIS.Machine.P.RangeLIS.rowGo RangeLIS.Machine.P.RangeLIS.colGo RangeLIS.Machine.P.RangeLIS.rowPass
  RangeLIS.Machine.P.RangeLIS.colPass
translate RangeLIS.Machine.P.RangeLIS.ant

namespace RangeLIS.Machine

open Steps Hand C.RangeLIS.Machine.P.RangeLIS

variable {σ : Setting}

/-! ### Which numbers are made: `label + 1` and the middle index -/

theorem adv_safe {act : ℕ → ℕ × Bool × Option ℕ → Bool} {t : ℕ} {ys : TView} {need : ℕ} : adv.Safe σ act t ys need fun _ _ => True :=
  ⟨fun _ _ _ => True, trivial, by intros; refine ⟨?_, ?_, ?_⟩ <;> intros <;> trivial⟩

theorem headL_safe {ys : TView} : C.RangeLIS.headL.Safe σ ys := by
  unfold C.RangeLIS.headL.Safe C.Option.map.Safe; intros; trivial

theorem rowGo_safe {xs ys : TView} : rowGo.Safe σ xs ys :=
  ⟨fun _ _ => True, trivial, by intros; refine ⟨?_, ?_, ?_⟩ <;> intros <;> first | trivial | exact adv_safe | exact headL_safe⟩

theorem colGo_safe {ys xs : TView} (h : ∀ e ∈ ys, Small σ (e.1 + 1)) : colGo.Safe σ ys xs := by
  refine ⟨fun ys _ => ∀ e ∈ ys, Small σ (e.1 + 1), h, fun ys xs h => ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro _ _ rfl _ _ rfl _ _ rfl; exact (h _ List.mem_cons_self).fits
  · intros; exact adv_safe
  · rintro _ _ rfl _ _ rfl _ _ rfl _ rfl _ rfl; exact fun e he => h e (List.mem_cons_of_mem _ he)
  · intros; exact headL_safe

theorem rowPass_safe {X Y : TView} (h : ∀ e ∈ X, Small σ (e.1 + 1)) : rowPass.Safe σ X Y := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ rfl x xs e; exact (h x (by have : x ∈ (revE X []).val := e ▸ List.mem_cons_self; simpa using this)).fits
  · intros; exact adv_safe
  · intros; exact rowGo_safe

theorem colPass_safe {X Y : TView} (h : ∀ e ∈ Y, Small σ (e.1 + 1)) : colPass.Safe σ X Y :=
  ⟨by intros; exact adv_safe, by intros; exact colGo_safe h⟩

/-! ### The labels of the product are labels of the factors -/

theorem rowGo_all {p : ℕ → Prop} (xs ys : TView) (h : ∀ e ∈ xs, p e.1) : ∀ e ∈ (_root_.RangeLIS.rowGo xs ys).1, p e.1 := by
  induction xs generalizing ys with
  | nil => simp [rowGo]
  | cons e xs ih =>
    obtain ⟨r, hi, c⟩ := e
    simp only [rowGo, List.mem_cons, forall_eq_or_imp]
    exact ⟨h _ List.mem_cons_self, ih _ fun e he => h e (List.mem_cons_of_mem _ he)⟩

theorem colGo_all {p : ℕ → Prop} (ys xs : TView) (h : ∀ e ∈ ys, p e.1) : ∀ e ∈ (_root_.RangeLIS.colGo ys xs).1, p e.1 := by
  induction ys generalizing xs with
  | nil => simp [colGo]
  | cons e ys ih =>
    obtain ⟨r, hi, c⟩ := e
    simp only [colGo, List.mem_cons, forall_eq_or_imp]
    exact ⟨h _ List.mem_cons_self, ih _ fun e he => h e (List.mem_cons_of_mem _ he)⟩

theorem merge_all {p : ℕ → Prop} {b b' : Bool} {U V : View} (hU : ∀ e ∈ U, p e.1) (hV : ∀ e ∈ V, p e.1) :
    ∀ e ∈ mergeL (tagV b U) (tagV b' V), p e.1 := by
  intro e he
  simp only [mergeL, tagV, List.mem_merge, List.mem_map] at he
  rcases he with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact hU a ha
  · exact hV a ha

theorem ant_all {p : ℕ → Prop} (d lo : ℕ) (A B : View) :
    ((∀ e ∈ A, p e.1) → ∀ e ∈ (_root_.RangeLIS.ant d lo A B).1.1, p e.1) ∧ ((∀ e ∈ B, p e.1) → ∀ e ∈ (_root_.RangeLIS.ant d lo A B).1.2, p e.1) := by
  induction d generalizing lo A B with
  | zero =>
    by_cases h : (A.isEmpty || B.isEmpty) = true <;> simp only [ant, h, ite_true, ite_false, blank, List.mem_map, Bool.false_eq_true] <;>
      exact ⟨by rintro h _ ⟨a, ha, rfl⟩; exact h a ha, by rintro h _ ⟨a, ha, rfl⟩; exact h a ha⟩
  | succ d ih =>
    by_cases h : (A.isEmpty || B.isEmpty) = true
    · simp only [ant, h, ite_true, blank, List.mem_map]
      exact ⟨by rintro h _ ⟨a, ha, rfl⟩; exact h a ha, by rintro h _ ⟨a, ha, rfl⟩; exact h a ha⟩
    · simp only [ant, h, ite_false, rowPass, colPass, List.mem_reverse, Bool.false_eq_true]
      refine ⟨fun h => rowGo_all _ _ fun e he => merge_all ?_ ?_ e (List.mem_reverse.1 he), fun h => colGo_all _ _ (merge_all ?_ ?_)⟩
      · exact (ih _ _ _).1 fun e he => h e (List.mem_of_mem_filter he)
      · exact (ih _ _ _).1 fun e he => h e (List.mem_of_mem_filter he)
      · exact (ih _ _ _).2 fun e he => h e (List.mem_of_mem_filter he)
      · exact (ih _ _ _).2 fun e he => h e (List.mem_of_mem_filter he)

/-! ### The product -/

/-- What is asked of a product: the middle range ends at a number that fits, and `label + 1` fits. -/
def AntOk (σ : Setting) (d lo : ℕ) (A B : View) : Prop := Tiny σ (lo + 2 ^ d) ∧ (∀ e ∈ A, Small σ (e.1 + 1)) ∧ ∀ e ∈ B, Small σ (e.1 + 1)

theorem ant_safe {d lo : ℕ} {A B : View} (h : AntOk σ d lo A B) : ant.Safe σ d lo A B := by
  refine ⟨AntOk σ, h, ?_⟩
  clear h
  rintro d lo A B ⟨h, hA, hB⟩
  have low : ∀ {x}, d = x + 1 → Tiny σ (lo + 2 ^ x) := by rintro x rfl; exact h.mono (by rw [pow_succ]; omega)
  have hA' : ∀ {q : ℕ × Option ℕ → Bool}, ∀ e ∈ A.filter q, Small σ (e.1 + 1) := fun e he => hA e (List.mem_of_mem_filter he)
  have hB' : ∀ {q : ℕ × Option ℕ → Bool}, ∀ e ∈ B.filter q, Small σ (e.1 + 1) := fun e he => hB e (List.mem_of_mem_filter he)
  let q : ℕ → Prop := fun a => Small σ (a + 1)
  repeat' apply And.intro
  all_goals intros; subst_vars
  all_goals try simp only [partE_val, mapE_val, mergeE_val, P.RangeLIS.ant, val_ofPair, pow2]
  all_goals first
    | exact mapE_safe σ fun _ _ => trivial
    | exact findE_safe σ fun _ _ => trivial
    | exact partE_safe σ fun _ _ => trivial
    | exact mergeE_safe σ fun _ _ _ _ => trivial
    | exact mapE_safe σ fun _ _ => fun _ _ => fun _ _ => trivial
    | exact (low rfl).mono (by omega)
    | exact (low rfl).fits
    | exact ⟨low rfl, hA', hB'⟩
    | exact ⟨h.mono (by rw [pow_succ]; omega), hA', hB'⟩
    | exact rowPass_safe (merge_all (p := q) ((ant_all (p := q) _ _ _ _).1 hA') ((ant_all (p := q) _ _ _ _).1 hA'))
    | exact colPass_safe (merge_all (p := q) ((ant_all (p := q) _ _ _ _).2 hB') ((ant_all (p := q) _ _ _ _).2 hB'))

/-! ### The rules -/

variable {n K : ℕ} {ρ c₁ c₂ c₃ c₄ : V} {κ₁ κ₂ κ₃ κ₄ : ℕ}

/-- **`ant`**, for all factors with small labels. -/
@[cert] theorem antRule (slow : σ.Slow 1) {d lo : ℕ} {A B : View} (h₁ : Cert σ n K ρ d c₁ (Ty.nat σ) κ₁) (h₂ : Cert σ n K ρ lo c₂ (Ty.nat σ) κ₂)
    (h₃ : Cert σ n K ρ A c₃ (Ty.list (Ty.prod (Ty.nat σ) (Ty.opt (Ty.nat σ)))) κ₃)
    (h₄ : Cert σ n K ρ B c₄ (Ty.list (Ty.prod (Ty.nat σ) (Ty.opt (Ty.nat σ)))) κ₄) (hK : ant.req ≤ K) (ok : AntOk σ d lo A B) :
    Cert σ n K ρ (P.RangeLIS.ant d lo A B) (seq (both c₁ (both c₂ (both c₃ c₄))) ant.code)
      (Ty.steps (Ty.prod (Ty.list (Ty.prod (Ty.nat σ) (Ty.opt (Ty.nat σ)))) (Ty.list (Ty.prod (Ty.nat σ) (Ty.opt (Ty.nat σ))))))
      (κ₁ + (κ₂ + (κ₃ + κ₄ + 3) + 3) + 3 + ant.k + 2) := ant.cert slow d lo A B h₁ h₂ h₃ h₄ hK (ant_safe ok)

end RangeLIS.Machine
