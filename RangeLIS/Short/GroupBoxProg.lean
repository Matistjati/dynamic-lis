import RangeLIS.Short.GroupPoints
import RangeLIS.Short.VoteGroup

/-!
# Short proof: lem:group-boxes, the program

**Paper:** `lem:group-boxes`.

* `oldT`: value and least best site of a corner at the save.  Every term with this end is asked at the desk, with all its layers; the largest value and then the least site are right, because the terms are dense at the save.
* `layB`, `finT`: one layer for a list of boxes: the contacts at both corners, `Δfl` on `W × [p₁,p₂]`, `Δsl` on `[p₁,p₂] × [z₁,z₂]`, the two tests of lem:hull.
* `voteT`: a number that more than `m = ηQ` layers return.
* `boxT`: the boxes in one marked term.
* "Place": for each marked term the boxes that `Ξ × Z` meets are an interval of the list, found by two binary searches (`firstT`); those that are not contained are refused, the others go to `boxT`.
* `groupB`: a box that no marked term meets has `ΔT_f = 0`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Box)
open RangeLIS.Curve.Text (L)
open RangeLIS.Short.Pass
open OldRow (Old)

/-- A box with the old values `v₁, v₂` and the old sites `o₁, o₂` of its corners. -/
structure Pre where
  q : Block
  (v₁ o₁ v₂ o₂ : ℤ)

def Pre.d₁ (p : Pre) : ℤ := p.q.fst.v - p.v₁
def Pre.d₂ (p : Pre) : ℤ := p.q.lst.v - p.v₂

/-- Larger values first, then smaller sites. -/
def bestV (a r : Option (ℤ × ℤ)) : Option (ℤ × ℤ) := match a, r with
  | some a, some r => if r.1 < a.1 ∨ (r.1 = a.1 ∧ a.2 < r.2) then some a else some r
  | some a, none => some a
  | none, r => r

section
variable {τ : Type}

/-! ### The corners at the save -/

/-- Value and least best row at the save. -/
def askOld (E : Old τ) (i z : ℤ) : Steps (ℤ × ℤ) := do
  let r ← (E.live i).ask (← E.start i) z
  return (r.1, r.2.1)

/-- One layer at the save: the value `g°_i(z)`, and the least best site for its least best pivot. -/
def oldLay (K : Desk τ) (f j : ℕ) (i z : ℤ) (l : LayerView × ℕ) : Steps (Option (ℤ × ℤ)) :=
  if l.1.ps.size = 0 then return none else do
    let p ← askOld (K.pivot f j l.2) i z
    let s ← askOld (K.site f j l.2) i p.2
    return some (p.1, s.2)

/-- The numbers of the layers. -/
def numT : ℕ → List LayerView → Steps (List (LayerView × ℕ))
  | _, [] => do tick; return []
  | q, l :: ls => do tick; let r ← numT (q + 1) ls; return (l, q) :: r

def bestT : List (Option (ℤ × ℤ)) → Steps (Option (ℤ × ℤ))
  | [] => do tick; return none
  | a :: A => do tick; let r ← bestT A; return bestV a r

/-- One term at the save. -/
def oldTerm (Y : Station τ) (i z : ℤ) (j : ℕ) : Steps (Option (ℤ × ℤ)) := do
  let t ← Y.G.term j
  match t with
  | none => return none
  | some t => match t.body with
    | .ord _ => do let a ← askOld (Y.K.live Y.f j) i z; return some a
    | .high ls => do
      let N ← numT 0 ls
      let A ← traverseL (oldLay Y.K Y.f j i z) N
      bestT A

/-- **Value and site of a pair at the save.** -/
def oldT (Y : Station τ) (i z : ℤ) : Steps (ℤ × ℤ) := do
  let J ← Y.G.ends z
  let A ← traverseL (oldTerm Y i z) J
  let r ← bestT A
  return r.getD (0, 0)

def preT (Y : Station τ) (q : Block) : Steps Pre := do
  let a ← oldT Y q.B.r₁ q.B.c₁
  let c ← oldT Y q.B.r₂ q.B.c₂
  return ⟨q, a.1, a.2, c.1, c.2⟩

/-! ### One marked term -/

/-- A box with the reports of its corners for the layers of one term. -/
structure Two where
  p : Pre
  (a₁ a₂ : Array (Option ℤ))

def twoT (j : ℕ) (p : Pre) : Steps Two := do
  let a ← repArr (some p.q.fst) j
  let c ← repArr (some p.q.lst) j
  return ⟨p, a, c⟩

/-- The two contacts, if the layer has reported at both corners. -/
def both (q : ℕ) (p : Two) : Option (Pre × ℤ × ℤ) := match p.a₁.getD q none, p.a₂.getD q none with
  | some a, some c => some (p.p, a, c)
  | _, _ => none

/-- **The two tests of one layer for one box**, from the answers `a`, `c` of the helpers. -/
def finT (K : LayDesk τ) (e : (Pre × ℤ × ℤ) × Option ℤ × Option ℤ) : Steps (Job × Option ℤ) := do
  let p := e.1.1
  let s₁ ← askOld K.site p.q.B.r₁ e.1.2.1
  let s₂ ← askOld K.site p.q.B.r₂ e.1.2.2
  let g₁ ← askOld K.pivot p.q.B.r₁ p.q.B.c₁
  let g₂ ← askOld K.pivot p.q.B.r₂ p.q.B.c₂
  let w₁ ← K.site.at p.q.B.r₁ e.1.2.1 p.q.fst.x
  let w₂ ← K.site.at p.q.B.r₂ e.1.2.2 p.q.lst.x
  let j : Job := ⟨e.1.2.1, e.1.2.2, s₁.2, s₂.2, g₁.2, g₂.2, e.2.1, e.2.2⟩
  let a := e.2.1.getD 0
  let i₁ : RangeLIS.Short.Item := ⟨⟨p.q.B.r₁, p.q.B.r₂, e.1.2.1, e.1.2.2⟩, p.q.fst.x, p.q.lst.x, s₁.2, s₂.2, some p.q.ξ₁, e.2.1, w₁ + p.q.ξ₁ + a - s₁.1, w₂ + p.q.ξ₁ + a - s₂.1⟩
  let i₂ : RangeLIS.Short.Item := ⟨p.q.B, e.1.2.1, e.1.2.2, g₁.2, g₂.2, i₁.accept, e.2.2, p.q.fst.v - g₁.1, p.q.lst.v - g₂.1⟩
  return (j, i₂.accept)

/-- The boxes for which one layer has reported at both corners. -/
def coreT (K : LayDesk τ) (P : List (Pre × ℤ × ℤ)) : Steps (List (Job × Option ℤ)) := do
  let bA ← mapL (fun e => (⟨e.1.q.fst.x, e.1.q.lst.x, e.2.1, e.2.2⟩ : Box)) P
  let bC ← mapL (fun e => (⟨e.2.1, e.2.2, e.1.q.B.c₁, e.1.q.B.c₂⟩ : Box)) P
  let A ← K.qa.test bA
  let C ← K.qc.test bC
  let Z ← zipT Prod.mk A C
  let E ← zipT Prod.mk P Z
  traverseL (finT K) E

def layB (P : List Two) (K : LayDesk τ) : Steps (List (Option (Job × Option ℤ))) := do
  let U ← mapL (both K.q) P
  optT (coreT K) U

/-- How many members are `some ξ`. -/
def countT (ξ : ℤ) : List (Option ℤ) → Steps ℕ
  | [] => do tick; return 0
  | a :: A => do tick; let r ← countT ξ A; return (if a = some ξ then r + 1 else r)

/-- Is there a number `ξ'` in `R` that more than `m` members of `V` return, and does (a) or (b) of lem:hull hold with it? -/
def voteT (m : ℕ) (t : Term) (p : Pre) (V : List (Option ℤ)) : List (Option ℤ) → Steps Bool
  | [] => do tick; return false
  | none :: R => do tick; voteT m t p V R
  | some ξ :: R => do
    tick
    let c ← countT ξ V
    if m < c ∧ (p.d₁ = ξ ∨ t.X₁ < p.o₁ ∨ p.o₂ < t.X₀) then return true else voteT m t p V R

/-- The decision for one box in a high term. -/
def decT (m : ℕ) (t : Term) (e : Pre × List (Option ℤ)) : Steps (Option ℤ) := do
  let b ← voteT m t e.1 e.2 e.2
  return (if e.1.d₁ = e.1.d₂ ∧ b = true then some e.1.d₁ else none)

/-- The box as an `Item` for lem:hull with `𝒳 = W`. -/
def Pre.item (p : Pre) (a : Option ℤ) : RangeLIS.Short.Item := ⟨p.q.B, p.q.fst.x, p.q.lst.x, p.o₁, p.o₂, some p.q.ξ₁, a, p.d₁, p.d₂⟩

/-- **The boxes in one term**, at least one. -/
def boxM (Y : Station τ) (j : ℕ) (t : TermView) (P : List Pre) : Steps (List (Option ℤ)) := match t.body with
  | .ord s => do
    let b ← mapL (fun p => (⟨p.q.fst.x, p.q.lst.x, p.q.B.c₁, p.q.B.c₂⟩ : Box)) P
    let A ← s.diff.test b
    zipT (fun p a => (p.item a).accept) P A
  | .high ls => do
    let Ks ← desksT Y.K Y.f j 0 ls
    let T ← traverseL (twoT j) P
    let R ← traverseL (layB T) Ks
    let o ← mapL (fun _ => []) P
    let V ← foldT (fun a r => a.bind Prod.snd :: r) o R
    let m ← lenL ls
    let E ← zipT Prod.mk P V
    traverseL (decT (m / L Y.n ^ 3) t.box) E

/-- The boxes in one term; without a box no helper is called. -/
def boxT (Y : Station τ) (j : ℕ) (t : TermView) (P : List Pre) : Steps (List (Option ℤ)) := if P.isEmpty then return [] else boxM Y j t P

/-! ### Place -/

/-- The first place of `a … b` with `p`, or `b`; `p` stays true. -/
def firstT (p : ℕ → Bool) : ℕ → ℕ → ℕ → Steps ℕ
  | 0, a, _ => do tick; return a
  | d + 1, a, b => do
    tick
    if b ≤ a then return a else if p ((a + b) / 2) then firstT p d a ((a + b) / 2) else firstT p d ((a + b) / 2 + 1) b

/-- `a, a+1, …, a+n-1`. -/
def upT : ℕ → ℕ → Steps (List ℕ)
  | 0, _ => do tick; return []
  | n + 1, a => do tick; let r ← upT n (a + 1); return a :: r

instance : Inhabited Pre := ⟨⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, none⟩, ⟨0, 0, 0, 0, none⟩, 0⟩, 0, 0, 0, 0⟩⟩

/-- The hull times the ends of the box lies in the term. -/
def inT (t : Term) (p : Pre) : Bool := decide ((t.X₀ ≤ p.q.fst.x ∧ p.q.lst.x ≤ t.X₁) ∧ t.C₀ ≤ p.q.B.c₁ ∧ p.q.B.c₂ ≤ t.C₁)

/-- The boxes that the marked term `j` meets, with their results. -/
def markT (Y : Station τ) (A : Array Pre) (j : ℕ) : Steps (List (ℕ × Option ℤ)) := do
  let t ← Y.G.term j
  match t with
  | none => return []
  | some t => do
    let a ← firstT (fun i => decide (t.box.X₀ ≤ (A.getD i default).q.lst.x ∧ t.box.C₀ ≤ (A.getD i default).q.B.c₂)) (2 * L Y.n) 0 A.size
    let c ← firstT (fun i => decide (t.box.X₁ < (A.getD i default).q.fst.x ∨ t.box.C₁ < (A.getD i default).q.B.c₁)) (2 * L Y.n) 0 A.size
    let I ← upT (c - a) a
    let I₁ ← filterL (fun i => inT t.box (A.getD i default)) I
    let I₂ ← filterL (fun i => !inT t.box (A.getD i default)) I
    let P ← mapL (fun i => A.getD i default) I₁
    let R ← boxT Y j t P
    let R₁ ← zipT Prod.mk I₁ R
    let R₂ ← mapL (fun i => (i, none)) I₂
    appendL R₁ R₂

/-- Write all results. -/
def fillT : List (ℕ × Option ℤ) → Array (Option (Option ℤ)) → Steps (Array (Option (Option ℤ)))
  | [], M => do tick; return M
  | x :: X, M => do tick; let M ← writeA M x.1 (some x.2); fillT X M

/-- The end: a box that no marked term meets has `ΔT_f = 0`. -/
def endF (p : Pre) (o : Option (Option ℤ)) : Option ℤ := match o with
  | some r => r
  | none => (p.item (some 0)).accept

/-- **Program of lem:group-boxes.** -/
def groupB (Y : Station τ) (qs : List Block) : Steps (List (Option ℤ)) := do
  let P ← traverseL (preT Y) qs
  let A ← toArrayL P
  let J ← Y.G.marked
  let W ← traverseL (markT Y A) J
  let W ← Curve.High.joinL W
  let n ← lenL qs
  let M ← replicateL n (none : Option (Option ℤ))
  let M ← toArrayL M
  let M ← fillT W M
  let I ← upT n 0
  mapL (fun i => endF (A.getD i default) (M.getD i none)) I
end

end RangeLIS.Short.Grp
