import RangeLIS.Machine.Body

/-!
# Families of functions by recursion on a number: one program for all members

`x 0 = base v` and `x (j + 1) = step v (x j)`, where the type of `x j` depends on `j` and `x j` is a function, or a record of functions. The translator
cannot do this. On the machine each function of `x j` is a closure that keeps `(codes, (v, j))`: the programs of all functions of the record, the
parameters `v`, and the height `j`. When it is called it makes the record of the height below in O(1) steps, makes the record of its own height from
it (the program of `step`; also O(1), since making closures is not counted), takes its own field and calls it. So `x j` is ready in O(1) steps,
whatever `j` is, and all heights have the same two constants, if the constants that `step` gives do not grow with those that it is given.

Used for `ops` (`TypeRec.lean`), `put` and `level` (`RecPut.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Rec

open V

variable {σ : Setting}

/-- The environment `((the closure, (codes, (v, j))), argument)` of a call. -/
abbrev env (fc codes v : V) (j : ℕ) (u : V) : V := pair (pair fc (pair codes (pair v (int j)))) u

/-- `(v, j - 1)`. -/
def pred : V := both (path [false, true, true, false]) (seq (both (path [false, true, true, true]) (quote (int 1))) (prim 4))

/-- The function of the height below whose program is at `q` in `codes`. -/
def closure (q : List Bool) : V := both (path (false :: true :: false :: q)) (both (path [false, true, false]) pred)

/-- `below`: the record of the height below; `step`: the program of the step; `p`: the place of the function in the record. -/
def nodeCode (step below : V) (p : List Bool) : V :=
  seq (both (seq (seq (both (path [false, true, true, false]) below) step) (path p)) (path [true])) call

def leafCode (base : V) (p : List Bool) : V := seq (both (seq (seq (path [false, true, true, false]) base) (path p)) (path [true])) call

/-- The program of the function at the place `p`. -/
def fieldCode (base step below : V) (p : List Bool) : V :=
  seq (both (path [false, true, true, true]) ident) (branch (nodeCode step below p) (leafCode base p))

theorem pred_ev {fc codes v u : V} {j : ℕ} (f : σ.fits ((j + 1 : ℕ) : ℤ)) : Ev σ pred (env fc codes v (j + 1) u) (pair v (int j)) 40 := by
  refine ((Ev.path _ _ rfl).both (((Ev.path _ _ rfl).both (Ev.quote _ _)).seq (Ev.prim (v := int j) ?_))).mono (by decide)
  change σ.put ((j + 1 : ℕ) - 1 : ℤ) = _
  have e : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by push_cast; ring
  rw [e, Setting.put_fits (σ.down _ _ (by omega) f)]

theorem closure_ev {fc codes v u : V} {j : ℕ} (f : σ.fits ((j + 1 : ℕ) : ℤ)) (q : List Bool) (hq : codes.has q = true) :
    Ev σ (closure q) (env fc codes v (j + 1) u) (pair (codes.at q) (pair codes (pair v (int j)))) (3 * q.length + 80) :=
  ((Ev.path (false :: true :: false :: q) (env fc codes v (j + 1) u) hq).both ((Ev.path [false, true, false] _ rfl).both (pred_ev f))).mono (by
    change 3 * (q.length + 1 + 1 + 1) + 1 + (3 * 3 + 1 + 40 + 3) + 3 ≤ _; omega)

variable {A B : Type} {TA : Ty A} {D : A → Prop} {E : A → Ty B} {g : A → B} {codes v base step below : V} {p : List Bool} {j k K : ℕ}

/-- One function `g` of the record of height `j`: its closure is right, if the two programs are. -/
theorem field_ok (hk : 100 ≤ k)
    (leaf : j = 0 → ∀ N b u, TA.R N b u → D b → Cert σ N K (env (fieldCode base step below p) codes v 0 u) (g b) (leafCode base p) (E b) (k - 100))
    (node : ∀ i, j = i + 1 → ∀ N b u, TA.R N b u → D b →
      Cert σ N K (env (fieldCode base step below p) codes v (i + 1) u) (g b) (nodeCode step below p) (E b) (k - 100)) (N : ℕ) :
    (Ty.fn σ k K TA D E).R N g (pair (fieldCode base step below p) (pair codes (pair v (int j)))) := by
  intro m _ b u hu hd hn hc
  have w := σ.one
  have go {v' : V} {t : ℕ} (hb : Ev σ (branch (nodeCode step below p) (leafCode base p))
      (pair (int j) (env (fieldCode base step below p) codes v j u)) v' t) : Ev σ call (env (fieldCode base step below p) codes v j u) v' (t + 30) :=
    ((((Ev.path [false, true, true, true] _ rfl).both Ev.ident).seq hb).call).mono (by simp only [List.length_cons, List.length_nil]; omega)
  have e (c : ℕ) : σ.W * (k - 100 + K * c) + 1 + 30 ≤ σ.W * (k + K * c) := by
    have h1 := Nat.mul_add σ.W (k - 100 + K * c) 100
    have h2 := Nat.mul_le_mul_right 100 w
    rw [show k + K * c = (k - 100 + K * c) + 100 by omega, h1]; omega
  cases j with
  | zero =>
    obtain ⟨v, h1, h2⟩ := leaf rfl m b u hu hd hn hc
    exact ⟨v, h1, (go (Ev.branch_false h2)).mono (e _)⟩
  | succ j =>
    obtain ⟨v, h1, h2⟩ := node j rfl m b u hu hd hn hc
    exact ⟨v, h1, (go (Ev.branch_true (by rintro ⟨⟩) h2)).mono (e _)⟩

/-- The parameters `v`, as an argument of the two programs. -/
theorem param {P : Type} {TP : Ty P} [Free TP] {x : P} {fc u : V} {n : ℕ} (h : TP.R n x v) :
    Cert σ n K (env fc codes v j u) x (path [false, true, true, false]) TP 13 := Cert.var h _ rfl rfl rfl

/-- The argument of the call. -/
theorem arg [Free TA] {b : A} {fc u : V} {n : ℕ} (h : TA.R n b u) : Cert σ n K (env fc codes v j u) b (path [true]) TA 4 := Cert.var h _ rfl rfl rfl

/-! ### Tactics for the uses -/

open Lean Meta Elab Tactic in
/-- The constants of the translator (`C.f.k`, `C.f.req`, …) are unfolded in the goal. -/
elab "consts" : tactic => liftMetaTactic fun g => do
  let pre (e : Expr) : MetaM TransformStep := do
    if let .lit (.natVal n) := e then return .done (mkNatLit n)
    if e.isAppOfArity ``OfNat.ofNat 3 then return .done e
    let some c := e.getAppFn.constName? | return .continue
    let s := c.getString!
    unless (`RangeLIS.Machine.C).isPrefixOf c && (s == "k" || s == "room" || s.startsWith "req" || s.startsWith "o_") do return .continue
    let some e' := (← getConstInfo c).value? | return .continue
    return .visit (e'.beta e.getAppArgs)
  return [← g.replaceTargetDefEq (← Meta.transform (← instantiateMVars (← g.getType)) (pre := pre))]

/-- `a ≤ b` between constants of programs: by evaluation, or, if constants without a value occur, by linear arithmetic. -/
syntax "rec_le" : tactic
macro_rules | `(tactic| rec_le) => `(tactic| (consts; simp only [Nat.reduceAdd, Nat.reduceMul]; omega))
macro_rules | `(tactic| rec_le) => `(tactic| decide +kernel)

/-- A condition from `h`, the same condition in the form in which it is written in the definition of the domains. -/
macro "from_dom" h:term:max : tactic => `(tactic| first
  | trivial
  | (intros; exact $h)
  | exact ⟨fun _ _ => $h.1, fun _ _ => $h.2⟩
  | exact ⟨$h.1, fun _ e => e ▸ $h.2.1, fun _ e _ e' _ e'' => by subst e e' e''; exact $h.2.2⟩)

/-- One step of the comparison of two types of functions: they may differ in the constants, and in the domains, which are weaker on the left. -/
macro "weaker1" : tactic => `(tactic| (
  refine Ty.Le.fn (Ty.Le.refl _) ?_ (fun _ => ?_) (by rec_le) (by rec_le)
  · intro _ h
    from_dom h))
macro "weaker" : tactic => `(tactic| repeat (first | exact Ty.Le.refl _ | weaker1))

/-- `R` is the rule of one field, `l` and `d` are the certificates of the two records. -/
macro "one_field" R:term:max l:term:max d:term:max : tactic => `(tactic| (
  refine Rec.field_ok (by rec_le) (fun e N b u hu hd => ?_) (fun i e N b u hu hd => ?_) _
  · subst e
    exact ((($R ($l _ u N)).app (Rec.arg hu) (by from_dom hd) (by rec_le)).up (by weaker)).mono (by rec_le) le_rfl
  · subst e
    exact ((($R ($d _ u N i rfl)).app (Rec.arg hu) (by from_dom hd) (by rec_le)).up (by weaker)).mono (by rec_le) le_rfl))

end RangeLIS.Machine.Rec

/-- How a block of height `j` of the corridor is stored. -/
abbrev RangeLIS.Machine.blkTy (σ : RangeLIS.Machine.Setting) (j : ℕ) : RangeLIS.Machine.Ty (RangeLIS.Corridor.Alg.Blk j) :=
  RangeLIS.Machine.C.RangeLIS.Corridor.Alg.Block.ty σ (RangeLIS.Machine.Ty.body σ j)
