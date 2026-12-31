import RangeLIS.Machine.RcFill

/-!
# How a table is made (meta code)

`TableMake.run ns init prog`, for two constants `init prog : V`: finds the different pairs in them, gives each an address, and makes in the namespace `ns`

* `tab`: the table, a constant of type `Tab`, and `initAt`, `progAt`: the addresses of `init` and `prog`;
* `tab_ok`, `tab_good : tab.good initAt progAt = true`, which the kernel computes;
* `init_rep`, `prog_rep`: the two words stand for `init` and `prog`. The proof has one step for each pair of the table.

`TableMake.runWith ns init prog`, for `init prog : ℕ → ℕ → ℕ → ℕ → V`: the same with four numbers `K e a c` that are not known. In `tab` they are marks (`RcFill.lean`), and `init_rep`, `prog_rep` say for all `K e a c`: the two
words of `tab.fill (mark K e a c)` stand for `init K e a c` and `prog K e a c`.

This code need not be trusted: the kernel checks these four theorems.
-/

set_option autoImplicit false

namespace RangeLIS.TableMake

open Lean Meta Elab Command
open RangeLIS.Machine (V)
open RangeLIS.Final (Word)
open RangeLIS.Ram

inductive W where
  | num (z : Int)
  | ptr (k : Nat)
  deriving BEq, Hashable, Inhabited

/-- The pairs found so far, and where they are; `memo`: the words of terms that were seen. -/
structure S where
  nodes : Array (W × W) := #[]
  idx : Std.HashMap (W × W) Nat := {}
  memo : Std.HashMap Expr W := {}
  pars : Array Expr := #[]

abbrev M := StateRefT S MetaM

def kw (e : Expr) : M Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)

/-- The first mark, as in `Rc.mark`. -/
def firstMark : Nat := 1000000001

partial def natOf (e : Expr) : M Nat := do
  match ← kw e with
  | .lit (.natVal n) => return n
  | .const ``Nat.zero _ => return 0
  | .app (.const ``Nat.succ _) a => return (← natOf a) + 1
  | e =>
    if let some k := (← getThe S).pars.idxOf? e then return firstMark + k
    throwError "not a number: {e}"

def intOf (e : Expr) : M Int := do
  match ← kw e with
  | .app (.const ``Int.ofNat _) a => return (← natOf a : Nat)
  | .app (.const ``Int.negSucc _) a => return Int.negSucc (← natOf a)
  | e => throwError "not an integer: {e}"

partial def word (e : Expr) : M W := do
  if let some w := (← getThe S).memo[e]? then return w
  let w ← match ← kw e with
    | .app (.const ``V.int _) z => return .num (← intOf z)
    | .app (.app (.const ``V.pair _) a) b => do
      let p := (← word a, ← word b)
      let s ← getThe S
      match s.idx[p]? with
      | some i => pure (W.ptr i)
      | none =>
        set { s with nodes := s.nodes.push p, idx := s.idx.insert p s.nodes.size }
        pure (W.ptr s.nodes.size)
    | v => throwError "no value: {v}"
  modify fun s => { s with memo := s.memo.insert e w }
  return w

/-! Terms -/

def intE : Int → Expr
  | .ofNat k => mkApp (mkConst ``Int.ofNat) (mkRawNatLit k)
  | .negSucc k => mkApp (mkConst ``Int.negSucc) (mkRawNatLit k)

def wordE : W → Expr
  | .num z => mkApp (mkConst ``Word.num) (intE z)
  | .ptr k => mkApp (mkConst ``Word.ptr) (mkRawNatLit k)

/-- For each pair a pair that refers to it. -/
def ups (ns : Array (W × W)) : Array Nat := Id.run do
  let mut a := Array.replicate ns.size 0
  for i in [0:ns.size] do
    let (u, v) := ns[i]!
    if let .ptr k := u then a := a.set! k i
    if let .ptr k := v then a := a.set! k i
  return a

partial def tabE (ns : Array (W × W)) (up : Array Nat) (lo hi : Nat) : Expr :=
  if hi ≤ lo + 1 then mkApp3 (mkConst ``Rc.Tab.leaf) (wordE ns[lo]!.1) (wordE ns[lo]!.2) (mkRawNatLit up[lo]!)
  else
    let m := (lo + hi) / 2
    mkApp3 (mkConst ``Rc.Tab.node) (mkRawNatLit (m - lo)) (tabE ns up lo m) (tabE ns up m hi)

/-- For each pair its value and the proof that its address stands for the value. -/
def proofs (ns : Array (W × W)) (t ok : Expr) : Array (Expr × Expr) := Id.run do
  let ww := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Word) (mkConst ``Word)
  let mut a : Array (Expr × Expr) := #[]
  for i in [0:ns.size] do
    let (u, v) := ns[i]!
    let part : W → Expr × Expr := fun
      | .num z => (mkApp (mkConst ``V.int) (intE z), mkApp2 (mkConst ``Rc.Tab.rep_num) t (intE z))
      | .ptr k => a[k]!
    let (x, p) := part u
    let (y, q) := part v
    let uE := wordE u
    let vE := wordE v
    let e := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) ww) (mkApp2 (mkConst ``Option.some [0]) ww (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Word) (mkConst ``Word) uE vE))
    a := a.push (mkApp2 (mkConst ``V.pair) x y, mkAppN (mkConst ``Rc.Tab.rep_pair) #[t, ok, mkRawNatLit i, uE, vE, x, y, e, p, q])
  return a

def thm (n : Name) (type value : Expr) : MetaM Unit := do
  addDecl (.thmDecl { name := n, levelParams := [], type, value })
  unless ((← getEnv).checked.get.find? n).isSome do throwError "the kernel did not take {n}"

def run (ns init prog : Name) : MetaM Unit := do
  let ((wi, wp), s) ← (do return (← word (mkConst init), ← word (mkConst prog)) : M (W × W)).run {}
  let (.ptr i, .ptr j) := (wi, wp) | throwError "a program is a number"
  let nodes := s.nodes
  let nm := fun s => ns ++ s
  let nat := mkConst ``Nat
  let defn := fun n type value => addDecl (.defnDecl { name := nm n, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  defn `tab (mkConst ``Rc.Tab) (tabE nodes (ups nodes) 0 nodes.size)
  defn `initAt nat (mkRawNatLit i)
  defn `progAt nat (mkRawNatLit j)
  let t := mkConst (nm `tab)
  let isTrue := fun e => mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``Bool.true)
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  thm (nm `tab_good) (isTrue (mkApp3 (mkConst ``Rc.Tab.good) t (mkConst (nm `initAt)) (mkConst (nm `progAt)))) yes
  thm (nm `tab_ok) (isTrue (mkApp (mkConst ``Rc.Tab.ok) t)) yes
  let ps := proofs nodes t (mkConst (nm `tab_ok))
  let rep := fun k v => mkApp3 (mkConst ``Machine.Sim.Rep) (mkApp (mkConst ``Rc.Tab.heap) t) (mkApp (mkConst ``Word.ptr) (mkConst (nm k))) (mkConst v)
  thm (nm `init_rep) (rep `initAt init) ps[i]!.2
  thm (nm `prog_rep) (rep `progAt prog) ps[j]!.2
  logInfo m!"{nodes.size} pairs, init at {i}, prog at {j}"

/-! With four numbers that are not known -/

/-- `proofs` for the table `t.fill f`, `f = mark K e a c`. -/
def proofsWith (ns : Array (W × W)) (t f ok : Expr) (pars : Array Expr) : Array (Expr × Expr) := Id.run do
  let ww := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Word) (mkConst ``Word)
  let int := mkConst ``Int
  let mut a : Array (Expr × Expr) := #[]
  for i in [0:ns.size] do
    let (u, v) := ns[i]!
    let part : W → Expr × Expr := fun
      | .num z =>
        let z' := match z with
          | .ofNat k => if firstMark ≤ k ∧ k < firstMark + pars.size then mkApp (mkConst ``Int.ofNat) pars[k - firstMark]! else intE z
          | _ => intE z
        (mkApp (mkConst ``V.int) z', mkAppN (mkConst ``Rc.Tab.fill_num) #[t, f, intE z, z', mkApp2 (mkConst ``Eq.refl [1]) int z'])
      | .ptr k => (a[k]!.1, mkAppN (mkConst ``Rc.Tab.fill_ptr) #[t, f, mkRawNatLit k, a[k]!.1, a[k]!.2])
    let (x, p) := part u
    let (y, q) := part v
    let uE := wordE u
    let vE := wordE v
    let e := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) ww) (mkApp2 (mkConst ``Option.some [0]) ww (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Word) (mkConst ``Word) uE vE))
    a := a.push (mkApp2 (mkConst ``V.pair) x y, mkAppN (mkConst ``Rc.Tab.fill_pair) #[t, f, ok, mkRawNatLit i, uE, vE, x, y, e, p, q])
  return a

def runWith (ns init prog : Name) : MetaM Unit := do
  let nat := mkConst ``Nat
  withLocalDeclsDND #[(`K, nat), (`e, nat), (`a, nat), (`c, nat)] fun pars => do
  let ((wi, wp), s) ← (do return (← word (mkAppN (mkConst init) pars), ← word (mkAppN (mkConst prog) pars)) : M (W × W)).run { pars }
  let (.ptr i, .ptr j) := (wi, wp) | throwError "a program is a number"
  let nodes := s.nodes
  let nm := fun s => ns ++ s
  let defn := fun n type value => addDecl (.defnDecl { name := nm n, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  defn `tab (mkConst ``Rc.Tab) (tabE nodes (ups nodes) 0 nodes.size)
  defn `initAt nat (mkRawNatLit i)
  defn `progAt nat (mkRawNatLit j)
  let t := mkConst (nm `tab)
  let isTrue := fun e => mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``Bool.true)
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  thm (nm `tab_good) (isTrue (mkApp3 (mkConst ``Rc.Tab.good) t (mkConst (nm `initAt)) (mkConst (nm `progAt)))) yes
  thm (nm `tab_ok) (isTrue (mkApp (mkConst ``Rc.Tab.ok) t)) yes
  let f := mkAppN (mkConst ``Rc.mark) pars
  let ps := proofsWith nodes t f (mkConst (nm `tab_ok)) pars
  let rep := fun k v => mkApp3 (mkConst ``Machine.Sim.Rep) (mkApp (mkConst ``Rc.Tab.heap) (mkApp2 (mkConst ``Rc.Tab.fill) f t)) (mkApp (mkConst ``Word.ptr) (mkConst (nm k))) (mkAppN (mkConst v) pars)
  thm (nm `init_rep) (← mkForallFVars pars (rep `initAt init)) (← mkLambdaFVars pars ps[i]!.2)
  thm (nm `prog_rep) (← mkForallFVars pars (rep `progAt prog)) (← mkLambdaFVars pars ps[j]!.2)
  let places := (List.range 4).map fun k => nodes.foldl (fun n (u, v) => n + (if u == .num (firstMark + k : Nat) then 1 else 0) + (if v == .num (firstMark + k : Nat) then 1 else 0)) 0
  logInfo m!"{nodes.size} pairs, init at {i}, prog at {j}; places of the four numbers: {places}"

end RangeLIS.TableMake
