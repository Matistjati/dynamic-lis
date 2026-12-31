import RangeLIS.Machine.CubeMachine

/-!
# One program of preprocessing for all `q`

`startCode q` (`CubeMachine.lean`) contains the number `q`. Programs are data, so a program can make this program from `q` and call it. `initU` does this: on `(array, (B, q))` it returns what `initV q` returns on
`(array, B)`, after at most `99` steps more (`init_ev`). `initV q` is `startCode q` without the count of steps.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.CubeRoom

open V

/-- `startCode q`, without the count of steps that it returns. -/
noncomputable def initV (q : ℕ) : V := seq (startCode q) fst

/-- The two large parts of `initV q`. They do not contain `q`. -/
noncomputable def partA : V := (initV 0).at [true, false, true, false, true, false, true, true]
noncomputable def partB : V := (initV 0).at [true, false, true, true]

theorem init_form (q : ℕ) : initV q = seq (seq (both (seq (both (quote (int q)) (path [false])) partA) ident) partB) fst := rfl

/-- The program that returns the pair of `t` and the pair of what `a` and `b` return. -/
def make (t : ℤ) (a b : V) : V := both (quote (int t)) (both a b)

/-- It returns the program `initV q`; `q` is at the place `[true, true]` of its argument. -/
noncomputable def makeInit : V :=
  make 1 (make 1 (make 2 (make 1 (make 2 (both (quote (int 0)) (path [true, true])) (quote (path [false]))) (quote partA)) (quote ident)) (quote partB)) (quote fst)

/-- On `(array, (B, q))`: preprocessing. -/
noncomputable def initU : V := seq (both (both (make 1 (quote snd) makeInit) (quote (int 0))) (both (path [false]) (path [true, false]))) call

variable {σ : Setting} {a b x u v ua w : V} {s t t₁ t₂ B q : ℕ}

theorem Ev.make (z : ℤ) (h : Ev σ a x u t₁) (h' : Ev σ b x v t₂) : Ev σ (make z a b) x (pair (int z) (pair u v)) (t₁ + t₂ + 7) :=
  ((Ev.quote _ _).both (h.both h')).mono (by omega)

theorem makeInit_ev (y : V) : Ev σ makeInit (pair ua (pair y (int q))) (initV q) 60 := by
  have p : Ev σ (path [true, true]) (pair ua (pair y (int q))) (int q) 7 := Ev.path [true, true] _ rfl
  have h1 := Ev.make 2 ((Ev.quote (int 0) _).both p) (Ev.quote (path [false]) _)
  have h2 := Ev.make 2 (Ev.make 1 h1 (Ev.quote partA _)) (Ev.quote ident _)
  exact (Ev.make 1 (Ev.make 1 h2 (Ev.quote partB _)) (Ev.quote fst _)).mono (by omega)

/-- **One program for all `q`.** -/
theorem init_ev (h : Ev σ (initV q) (pair ua (int B)) w t) : Ev σ initU (pair ua (pair (int B) (int q))) w (t + 99) := by
  have e1 := Ev.make 1 (Ev.quote (σ := σ) snd _) (makeInit_ev (ua := ua) (q := q) (int B))
  have e2 : Ev σ (both (path [false]) (path [true, false])) (pair ua (pair (int B) (int q))) (pair ua (int B)) 14 :=
    ((Ev.path [false] _ rfl).both (Ev.path [true, false] _ rfl)).mono (by simp)
  have e3 := (e1.both (Ev.quote (int 0) _)).both e2
  have e4 : Ev σ (seq snd (initV q)) (pair (pair (seq snd (initV q)) (int 0)) (pair ua (int B))) w (1 + t + 2) := Ev.snd.seq h
  exact (e3.seq (Ev.call e4)).mono (by omega)

end RangeLIS.Machine.CubeRoom
