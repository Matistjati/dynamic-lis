import RangeLIS.Machine.TypeRec
import RangeLIS.Corridor.AlgDefsAsk

/-!
# `put` and `level`: the two other recursions on the height of a block
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
set_option compiler.extract_closed false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg

/-- A key is a pair of integers; its type has another name. -/
instance freeKey {σ : Setting} : Free (α := RangeLIS.Key) (Ty.prod (Ty.int σ) (Ty.int σ)) := ⟨fun _ => rfl⟩

/-- `put` at one height. -/
structure PutOp (B : Type) where
  f : B → ℕ → List Chg → Steps B

def putLeafOp (n : ℕ) : PutOp Leaf where
  f b _ cs := do tick; putLeaf n b cs

/-- `put` at a node from `O`, `put` at its children. The parameter is there to make this a case of `Rec.lean`. -/
def putNodeOp {C : Type} (_n : ℕ) (O : PutOp (Block C)) : PutOp (Block (List (Block C))) where
  f b o cs := do
    tick
    let d ← lenL cs
    let ks ← putKids O.f b.body o cs
    return ⟨b.cnt, d, b.ker, b.kerR, b.sel, b.selR, ks⟩

def putOps (n : ℕ) : (j : ℕ) → PutOp (Blk j)
  | 0 => putLeafOp n
  | j + 1 => putNodeOp n (putOps n j)

theorem putOps_eq (n : ℕ) : ∀ j, (putOps n j).f = put n j
  | 0 => rfl
  | j + 1 => by
    have h := putOps_eq n j
    funext b o cs
    change (putNodeOp n (putOps n j)).f b o cs = _
    unfold putNodeOp
    rw [h]
    rfl

/-- `level` at one height. -/
structure LevelOp (B : Type) where
  f : List (Alg.Pre LeafBody) → Steps (List B)

/-- The parameters are `(n, K)`. -/
def levelZeroOp (_p : ℕ × ℕ) : LevelOp (Alg.Pre LeafBody) where
  f l := do tick; return l

def levelNodeOp {C : Type} (p : ℕ × ℕ) (O : LevelOp (Alg.Pre C)) : LevelOp (Alg.Pre (List (Block C))) where
  f l := do
    tick
    let r ← O.f l
    let m ← lenL r
    let cs ← chunks p.2 m r
    traverseL (nodePre p.1) cs

def levelOps (p : ℕ × ℕ) : (j : ℕ) → LevelOp (Alg.Pre (Body j))
  | 0 => levelZeroOp p
  | j + 1 => levelNodeOp p (levelOps p j)

theorem levelOps_eq (n K : ℕ) : ∀ j, (levelOps (n, K) j).f = level n K j
  | 0 => rfl
  | j + 1 => by
    have h := levelOps_eq n K j
    funext l
    change (levelNodeOp (n, K) (levelOps (n, K) j)).f l = _
    unfold levelNodeOp
    rw [h]
    rfl

end RangeLIS.Machine

auto RangeLIS.Machine.putLeafOp RangeLIS.Machine.putNodeOp
auto RangeLIS.Machine.levelZeroOp RangeLIS.Machine.levelNodeOp
namespace RangeLIS.Machine

open Steps V RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS.Machine C.RangeLIS.Corridor.Alg C.RangeLIS.Steps

variable {σ : Setting}

/-! ### `put` -/

/-- **The conditions of `put n j`**: those of `lenL` and `putKids` at each node on the way, and of `putLeaf` at the leaves with edits. -/
def putDom (σ : Setting) (n : ℕ) : (j : ℕ) → Blk j → ℕ → List Chg → Prop
  | 0 => fun b _ cs => putLeaf.Safe σ n b cs
  | j + 1 => fun b o cs => lenL.Safe σ Chg cs ∧ putKids.Safe σ (Body j) (put n j) b.body o cs (putDom σ n j)

def putk : ℕ := 1000
noncomputable def putK : ℕ := max 10000 putLeaf.req

macro_rules | `(tactic| rec_le) => `(tactic| (delta putk putK; consts; simp only [Nat.reduceAdd, Nat.reduceMul]; omega))

noncomputable def putCode : V := Rec.fieldCode putLeafOp.code putNodeOp.code (Rec.closure []) []

/-- The value of `put n j`. -/
noncomputable def putV (n j : ℕ) : V := pair putCode (pair putCode (pair (int n) (int j)))

unseal PutOp.ty PutOp.R in
theorem put_all (slow : σ.Slow 1) {n j : ℕ} (fn : σ.fits (n : ℤ)) (fj : σ.fits (j : ℤ))
    (ih : ∀ i, j = i + 1 → ∀ m, (PutOp.ty σ (blkTy σ i) putk putK (putDom σ n i)).R m (putOps n i) (putV n i)) (N : ℕ) :
    (PutOp.ty σ (blkTy σ j) putk putK (putDom σ n j)).R N (putOps n j) (putV n j) := by
  have leaf := fun (fc u : V) (N : ℕ) => putLeafOp.cert slow n (Rec.param (codes := putCode) (fc := fc) (u := u) (n := N) (j := 0) (K := putK)
    (TP := Ty.nat σ) ⟨rfl, fn⟩) (by rec_le)
  have node := fun (fc u : V) (N i : ℕ) (e : j = i + 1) => putNodeOp.cert n (putOps n i)
    (Rec.param (codes := putCode) (fc := fc) (u := u) (n := N) (j := i + 1) (K := putK) (TP := Ty.nat σ) ⟨rfl, fn⟩)
    (Cert.of_free (ka := 80) fun _ => ⟨_, ih i e N, (Rec.closure_ev (e ▸ fj) [] rfl).mono (tm0 σ.one le_rfl)⟩) (by rec_le)
  simp only [putOps_eq] at node
  refine ⟨_, rfl, ?_⟩
  one_field PutOp.f_rule leaf node

theorem put_ok (slow : σ.Slow 1) {n : ℕ} (fn : σ.fits (n : ℤ)) (j : ℕ) (fj : σ.fits (j : ℤ)) :
    ∀ N, (PutOp.ty σ (blkTy σ j) putk putK (putDom σ n j)).R N (putOps n j) (putV n j) := by
  induction j with
  | zero => exact put_all slow fn fj fun i h => absurd h (by omega)
  | succ j ih => exact put_all slow fn fj fun i h => (Nat.succ.inj h) ▸ ih (σ.down _ _ (by omega) fj)

/-- From `(n, j)` to the closure. -/
noncomputable def putMk : V := both (quote putCode) (both (quote putCode) ident)

theorem put_fn (slow : σ.Slow 1) {n j N K ka kb : ℕ} {ρ ca cb : V} (h1 : Cert σ N K ρ n ca (Ty.nat σ) ka) (h2 : Cert σ N K ρ j cb (Ty.nat σ) kb) :
    Cert σ N K ρ (putOps n j) (seq (both ca cb) putMk) (PutOp.ty σ (blkTy σ j) putk putK (putDom σ n j)) (ka + kb + 20) := Cert.of_free fun hN => by
  obtain ⟨_, ⟨rfl, f1⟩, e1⟩ := h1.free hN
  obtain ⟨_, ⟨rfl, f2⟩, e2⟩ := h2.free hN
  exact ⟨_, put_ok slow f1 j f2 N, ((e1.both e2).seq ((Ev.quote _ _).both ((Ev.quote _ _).both Ev.ident))).mono (by tb σ)⟩

@[cert] theorem put_rule (slow : σ.Slow 1) {n j o N K ka kb kc kd ke : ℕ} {b : Blk j} {cs : List Chg} {ρ ca cb cc cd ce : V}
    (h1 : Cert σ N K ρ n ca (Ty.nat σ) ka) (h2 : Cert σ N K ρ j cb (Ty.nat σ) kb) (h3 : Cert σ N K ρ b cc (blkTy σ j) kc)
    (h4 : Cert σ N K ρ o cd (Ty.nat σ) kd) (h5 : Cert σ N K ρ cs ce (Ty.list (Chg.ty σ)) ke) (hD : putDom σ n j b o cs) (hK : putK ≤ K) :
    Cert σ N K ρ (put n j b o cs) (seq (both (seq (both (seq (both (seq (seq (both ca cb) putMk) (path [])) cc) call) cd) call) ce) call) (Ty.steps (blkTy σ j)) (ka + kb + 20 + 6 + kc + putk + 5 + kd + putk + 5 + ke + putk + 5) := by
  have h := PutOp.f_rule (put_fn slow h1 h2)
  rw [putOps_eq] at h
  exact ((h.app h3 trivial hK).app h4 trivial hK).app h5 hD hK

/-! ### `level` -/

/-- **The conditions of `level n K j`**: at each height those of `lenL` and of `traverseL (nodePre n)`; `r` are the blocks of the height below. -/
def levelDom (σ : Setting) (n K : ℕ) : ℕ → List (Alg.Pre LeafBody) → Prop
  | 0 => fun _ => True
  | j + 1 => fun l => levelDom σ n K j l ∧
      lenL.Safe σ (Alg.Pre (Body j)) (level n K j l).val ∧
      traverseL.Safe σ (List (Alg.Pre (Body j))) (Alg.Pre (List (Block (Body j)))) (nodePre n)
        (Alg.chunks K (Steps.lenL (level n K j l).val).val (level n K j l).val).val fun x => nodePre.Safe σ (Body j) n x

def levelk : ℕ := 1000
noncomputable def levelK : ℕ := max 10000 (traverseL.req (f_fk := 38) (f_fK := max 0 nodePre.req))

macro_rules | `(tactic| rec_le) => `(tactic| (delta levelk levelK; consts; simp only [Nat.reduceAdd, Nat.reduceMul]; omega))

noncomputable def levelCode : V := Rec.fieldCode levelZeroOp.code levelNodeOp.code (Rec.closure []) []

/-- The value of `level n K j`. -/
noncomputable def levelV (n K j : ℕ) : V := pair levelCode (pair levelCode (pair (pair (int n) (int K)) (int j)))

unseal LevelOp.ty LevelOp.R in
theorem level_all (slow : σ.Slow 1) {n K j : ℕ} (fn : σ.fits (n : ℤ)) (fK : σ.fits (K : ℤ)) (fj : σ.fits (j : ℤ))
    (ih : ∀ i, j = i + 1 → ∀ m, (LevelOp.ty σ (Pre.ty σ (Ty.body σ i)) levelk levelK (levelDom σ n K i)).R m (levelOps (n, K) i) (levelV n K i)) (N : ℕ) :
    (LevelOp.ty σ (Pre.ty σ (Ty.body σ j)) levelk levelK (levelDom σ n K j)).R N (levelOps (n, K) j) (levelV n K j) := by
  have par (fc u : V) (j N : ℕ) := Rec.param (σ := σ) (codes := levelCode) (fc := fc) (u := u) (n := N) (j := j) (K := levelK) (x := (n, K))
    (TP := Ty.prod (Ty.nat σ) (Ty.nat σ)) ⟨_, _, rfl, ⟨rfl, fn⟩, ⟨rfl, fK⟩⟩
  have leaf := fun (fc u : V) (N : ℕ) => levelZeroOp.cert (n, K) (par fc u 0 N) (by rec_le)
  have node := fun (fc u : V) (N i : ℕ) (e : j = i + 1) => levelNodeOp.cert slow (n, K) (levelOps (n, K) i) (par fc u (i + 1) N)
    (Cert.of_free (ka := 80) fun _ => ⟨_, ih i e N, (Rec.closure_ev (e ▸ fj) [] rfl).mono (tm0 σ.one le_rfl)⟩) (by rec_le)
  simp only [levelOps_eq] at node
  refine ⟨_, rfl, ?_⟩
  one_field LevelOp.f_rule leaf node

theorem level_ok (slow : σ.Slow 1) {n K : ℕ} (fn : σ.fits (n : ℤ)) (fK : σ.fits (K : ℤ)) (j : ℕ) (fj : σ.fits (j : ℤ)) :
    ∀ N, (LevelOp.ty σ (Pre.ty σ (Ty.body σ j)) levelk levelK (levelDom σ n K j)).R N (levelOps (n, K) j) (levelV n K j) := by
  induction j with
  | zero => exact level_all slow fn fK fj fun i h => absurd h (by omega)
  | succ j ih => exact level_all slow fn fK fj fun i h => (Nat.succ.inj h) ▸ ih (σ.down _ _ (by omega) fj)

/-- From `((n, K), j)` to the closure. -/
noncomputable def levelMk : V := both (quote levelCode) (both (quote levelCode) ident)

@[cert] theorem level_rule (slow : σ.Slow 1) {n k j N K ka kb kc kd : ℕ} {l : List (Alg.Pre LeafBody)} {ρ ca cb cc cd : V}
    (h1 : Cert σ N K ρ n ca (Ty.nat σ) ka) (h2 : Cert σ N K ρ k cb (Ty.nat σ) kb) (h3 : Cert σ N K ρ j cc (Ty.nat σ) kc)
    (h4 : Cert σ N K ρ l cd (Ty.list (Pre.ty σ (LeafBody.ty σ))) kd) (hD : levelDom σ n k j l) (hK : levelK ≤ K) :
    Cert σ N K ρ (level n k j l) (seq (both (seq (seq (both (both ca cb) cc) levelMk) (path [])) cd) call) (Ty.steps (Ty.list (Pre.ty σ (Ty.body σ j))))
      (ka + kb + kc + 30 + 6 + kd + levelk + 5) := by
  have h0 : Cert σ N K ρ (levelOps (n, k) j) (seq (both (both ca cb) cc) levelMk) (LevelOp.ty σ (Pre.ty σ (Ty.body σ j)) levelk levelK (levelDom σ n k j))
      (ka + kb + kc + 30) := Cert.of_free fun hN => by
    obtain ⟨_, ⟨rfl, f1⟩, e1⟩ := h1.free hN
    obtain ⟨_, ⟨rfl, f2⟩, e2⟩ := h2.free hN
    obtain ⟨_, ⟨rfl, f3⟩, e3⟩ := h3.free hN
    exact ⟨_, level_ok slow f1 f2 j f3 N, (((e1.both e2).both e3).seq ((Ev.quote _ _).both ((Ev.quote _ _).both Ev.ident))).mono (by tb σ)⟩
  have h := LevelOp.f_rule h0
  rw [levelOps_eq] at h
  exact h.app h4 hD hK

end RangeLIS.Machine
