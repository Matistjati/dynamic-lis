import RangeLIS.Machine.HandKer
import RangeLIS.Machine.Rec

/-!
# The operations of all heights (`Corridor.Alg.ops`): one program, one pair of constants

The blocks of the corridor have a type `Body j` by recursion on their height `j`, and the record `ops n j` of the four operations of height `j + 1` is made
from that of height `j`. `Rec.lean` gives one program for all heights. `opsDoms σ n j` are the domains: for each operation of height `j` the
conditions "this number fits into a word" of everything that it calls, down to the leaves, so again a recursion on `j`.

`ops_rule` is the rule for the translator. It assumes nothing but that the numbers `n` and `j` are given (so they fit); the conditions are
asked where an operation is called.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
set_option compiler.extract_closed false

auto RangeLIS.Corridor.Alg.opsLeaf RangeLIS.Corridor.Alg.opsNode

namespace RangeLIS.Machine

open V RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS.Corridor.Alg C.RangeLIS.Corridor

variable {σ : Setting}

/-- For which arguments the four operations may be called. -/
structure Doms (B : Type) where
  join : B → Bool → ℕ → ℕ → ℕ → ℕ → Prop
  screen : B → Bool → List Box → Prop
  points : B → Bool → List (Req × ℕ) → Prop
  profiles : B → Bool → List Req → Prop

/-! The conditions of a leaf. -/
section leaf
variable (σ) (n : ℕ)
abbrev leafSweepD : Leaf → Bool → List Mid → Prop := fun b r l => True → True → leafSweep.Safe σ n b r l
abbrev leafOldD : Leaf → Bool → Ask → Prop := fun b r a => True → True → leafOld.Safe σ b r a
abbrev leafCertsD : Leaf → Bool → List (List ℕ × List ℕ) → Prop := fun b r l => True → True → leafCerts.Safe σ b r l
abbrev leafScreenD : Leaf → Bool → List Box → Prop := fun b r l => True → True → leafScreen.Safe σ b r l

def leafDoms : Doms Leaf where
  join b r x y lo hi := splitBest.Safe σ (b.selD r) x y lo hi
  screen b r l := leafScreen.Safe σ b r l
  points b r l := pointsWith.Safe σ LeafBody (lvlLeaf n) Alg.leafScreen b r l (leafSweepD σ n) (leafOldD σ) (leafCertsD σ) (leafScreenD σ)
  profiles b r l := profilesWith.Safe σ LeafBody (lvlLeaf n) Alg.leafScreen n b r l (leafSweepD σ n) (leafOldD σ) (leafCertsD σ) (leafScreenD σ)
end leaf

/-! The conditions of a node, from those `D` of its children. -/
section node
variable (σ) (n : ℕ) {B : Type} (O : Ops B) (D : Doms B)
abbrev nodeSweepD : Node B → Bool → List Mid → Prop :=
  fun b r l => True → True → nodeSweep.Safe σ B O n b r l D.join D.screen D.points D.profiles
abbrev nodeOldD : Node B → Bool → Ask → Prop := fun b r a => True → True → nodeOld.Safe σ B O n b r a D.join D.screen D.points D.profiles
abbrev nodeCertsD : Node B → Bool → List (List ℕ × List ℕ) → Prop :=
  fun b r l => True → True → nodeCerts.Safe σ B O b r l D.join D.screen D.points D.profiles
abbrev nodeScreenD : Node B → Bool → List Box → Prop :=
  fun b r l => True → True → nodeScreen.Safe σ B (lvlNode O n) b r l (nodeSweepD σ n O D) (nodeOldD σ n O D) (nodeCertsD σ O D)

def nodeDoms : Doms (Node B) where
  join b r x y lo hi := splitBest.Safe σ (b.selD r) x y lo hi
  screen b r l := nodeScreen.Safe σ B (lvlNode O n) b r l (nodeSweepD σ n O D) (nodeOldD σ n O D) (nodeCertsD σ O D)
  points b r l := pointsWith.Safe σ (List B) (lvlNode O n) (Alg.nodeScreen (lvlNode O n)) b r l
    (nodeSweepD σ n O D) (nodeOldD σ n O D) (nodeCertsD σ O D) (nodeScreenD σ n O D)
  profiles b r l := profilesWith.Safe σ (List B) (lvlNode O n) (Alg.nodeScreen (lvlNode O n)) n b r l
    (nodeSweepD σ n O D) (nodeOldD σ n O D) (nodeCertsD σ O D) (nodeScreenD σ n O D)
end node

/-- **The conditions of the operations of height `j`.** -/
def opsDoms (σ : Setting) (n : ℕ) : (j : ℕ) → Doms (Blk j)
  | 0 => leafDoms σ n
  | j + 1 => nodeDoms σ n (ops n j) (opsDoms σ n j)

/-- How a record of operations is stored. -/
abbrev recTy (σ : Setting) {B : Type} (A : Ty B) (k K : ℕ) (D : Doms B) : Ty (Ops B) :=
  C.RangeLIS.Corridor.Alg.Ops.ty σ A k K D.join D.screen D.points D.profiles

/-- The record of the height below. -/
def opsBelow : V := both (Rec.closure [false]) (both (Rec.closure [true, false]) (both (Rec.closure [true, true, false]) (Rec.closure [true, true, true])))

noncomputable def opsField (p : List Bool) : V := Rec.fieldCode opsLeaf.code opsNode.code opsBelow p
noncomputable def opsCodes : V := pair (opsField [false]) (pair (opsField [true, false]) (pair (opsField [true, true, false]) (opsField [true, true, true])))

/-- The value of `ops n j`. -/
noncomputable def opsV (n j : ℕ) : V :=
  let e : V := pair opsCodes (pair (int n) (int j))
  pair (pair (opsField [false]) e) (pair (pair (opsField [true, false]) e) (pair (pair (opsField [true, true, false]) e) (pair (opsField [true, true, true]) e)))

/-- The constants of all heights. -/
def opsk : ℕ := 10 ^ 10
def opsK : ℕ := 10 ^ 30

/-- The record of the height below is made from the environment. -/
theorem opsBelow_ev {fc : V} {n j : ℕ} {u : V} (f : σ.fits ((j + 1 : ℕ) : ℤ)) :
    Ev σ opsBelow (Rec.env fc opsCodes (int n) (j + 1) u) (opsV n j) 400 := by
  have h (q : List Bool) (hq : opsCodes.has q = true) := Rec.closure_ev (fc := fc) (v := int n) (u := u) f q hq
  exact ((h [false] rfl).both ((h [true, false] rfl).both ((h [true, true, false] rfl).both (h [true, true, true] rfl)))).mono (by decide)

unseal C.RangeLIS.Corridor.Alg.Ops.ty C.RangeLIS.Corridor.Alg.Ops.R

theorem ops_all (slow : σ.Slow 1) {n j : ℕ} (fn : σ.fits (n : ℤ)) (fj : σ.fits (j : ℤ))
    (ih : ∀ i, j = i + 1 → ∀ m, (recTy σ (blkTy σ i) opsk opsK (opsDoms σ n i)).R m (ops n i) (opsV n i)) (N : ℕ) :
    (recTy σ (blkTy σ j) opsk opsK (opsDoms σ n j)).R N (ops n j) (opsV n j) := by
  have leaf := fun (fc u : V) (N : ℕ) => opsLeaf.cert slow n (Rec.param (codes := opsCodes) (fc := fc) (u := u) (n := N) (j := 0) (K := opsK)
    (TP := Ty.nat σ) ⟨rfl, fn⟩) (by decide +kernel)
  have node := fun (fc u : V) (N i : ℕ) (e : j = i + 1) => opsNode.cert slow n (ops n i)
    (Rec.param (codes := opsCodes) (fc := fc) (u := u) (n := N) (j := i + 1) (K := opsK) (TP := Ty.nat σ) ⟨rfl, fn⟩)
    (Cert.of_free (ka := 400) fun _ => ⟨_, ih i e N, (opsBelow_ev (e ▸ fj)).mono (tm0 σ.one le_rfl)⟩) (by decide +kernel)
  refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_⟩
  · one_field C.RangeLIS.Corridor.Alg.Ops.join_rule leaf node
  · one_field C.RangeLIS.Corridor.Alg.Ops.screen_rule leaf node
  · one_field C.RangeLIS.Corridor.Alg.Ops.points_rule leaf node
  · one_field C.RangeLIS.Corridor.Alg.Ops.profiles_rule leaf node

/-- **The operations of every height**, with the same constants. -/
theorem ops_ok (slow : σ.Slow 1) {n : ℕ} (fn : σ.fits (n : ℤ)) (j : ℕ) (fj : σ.fits (j : ℤ)) :
    ∀ N, (recTy σ (blkTy σ j) opsk opsK (opsDoms σ n j)).R N (ops n j) (opsV n j) := by
  induction j with
  | zero => exact ops_all slow fn fj fun i h => absurd h (by omega)
  | succ j ih => exact ops_all slow fn fj fun i h => (Nat.succ.inj h) ▸ ih (σ.down _ _ (by omega) fj)

/-! ### The rule for the translator -/

/-- From `(n, j)` to the record. -/
noncomputable def opsMk : V :=
  let c (p : List Bool) : V := both (quote (opsField p)) (both (quote opsCodes) ident)
  both (c [false]) (both (c [true, false]) (both (c [true, true, false]) (c [true, true, true])))

theorem opsMk_ev {n j : ℕ} : Ev σ opsMk (pair (int n) (int j)) (opsV n j) 100 := by
  have h (p : List Bool) : Ev σ (both (quote (opsField p)) (both (quote opsCodes) ident)) (pair (int n) (int j))
    (pair (opsField p) (pair opsCodes (pair (int n) (int j)))) 9 := (Ev.quote _ _).both ((Ev.quote _ _).both Ev.ident)
  exact ((h _).both ((h _).both ((h _).both (h _)))).mono (by decide)

@[cert] theorem ops_rule (slow : σ.Slow 1) {n j N K ka kb : ℕ} {ρ ca cb : V} (h1 : Cert σ N K ρ n ca (Ty.nat σ) ka) (h2 : Cert σ N K ρ j cb (Ty.nat σ) kb) :
    Cert σ N K ρ (ops n j) (seq (both ca cb) opsMk) (recTy σ (blkTy σ j) opsk opsK (opsDoms σ n j)) (ka + kb + 105) := Cert.of_free fun hN => by
  obtain ⟨_, ⟨rfl, f1⟩, e1⟩ := h1.free hN
  obtain ⟨_, ⟨rfl, f2⟩, e2⟩ := h2.free hN
  exact ⟨_, ops_ok slow f1 j f2 N, ((e1.both e2).seq opsMk_ev).mono (by tb σ)⟩

end RangeLIS.Machine
