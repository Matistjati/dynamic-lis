import RangeLIS.Machine.Basic
import RangeLIS.Machine.Statement

/-!
# Trees and heaps: what a word of the heap machine stands for

`Basic.lean` runs programs on finite trees `V`; certificates are about it. `Statement.lean` runs the same programs on a heap of pairs with addresses.
Here: when a word in a heap represents a tree (`Rep`; two trees may share pairs), and that new pairs change nothing that was represented before.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Sim

open V State
open Final (Word Heap Tree)

/-! ### Representation -/

/-- `w` stands for the tree in the heap `h`. -/
def Rep (h : Heap) : Word → V → Prop
  | w, int z => w = .num z
  | w, pair x y => ∃ a u v, w = .ptr a ∧ h[a]? = some (u, v) ∧ Rep h u x ∧ Rep h v y

/-- All pairs of `h` are in `h'`, at the same addresses. -/
def Ext (h h' : Heap) : Prop := ∀ (a : ℕ) (p : Word × Word), h[a]? = some p → h'[a]? = some p

variable {h h' h'' : Heap} {u v w : Word} {x y : V}

theorem Ext.refl (h : Heap) : Ext h h := fun _ _ e => e

theorem Ext.trans (e : Ext h h') (e' : Ext h' h'') : Ext h h'' := fun a p i => e' a p (e a p i)

theorem Ext.cons (h : Heap) (u v : Word) : Ext h (Final.cons h u v).1 := fun a p e => by
  have := (Array.getElem?_eq_some_iff.1 e).1
  simp only [Final.cons, Array.getElem?_push]
  rwa [ite_eq_right (by omega)]

/-- What was represented still is. -/
theorem Rep.mono (e : Ext h h') : ∀ {w : Word} {x : V}, Rep h w x → Rep h' w x
  | _, int _, i => i
  | _, pair _ _, ⟨a, u, v, i, j, k, l⟩ => ⟨a, u, v, i, e _ _ j, k.mono e, l.mono e⟩

theorem Rep.cons (i : Rep h u x) (j : Rep h v y) : Rep (Final.cons h u v).1 (Final.cons h u v).2 (pair x y) :=
  ⟨h.size, u, v, rfl, by simp [Final.cons], i.mono (Ext.cons h u v), j.mono (Ext.cons h u v)⟩

theorem size_cons (h : Heap) (u v : Word) : (Final.cons h u v).1.size = h.size + 1 := by simp [Final.cons]

/-! ### Programs and inputs of `Statement.lean` -/

/-- The tree of `Basic.lean`. -/
def _root_.RangeLIS.Final.Tree.val : Tree → V
  | .num z => int z
  | .pair a b => pair a.val b.val

def _root_.RangeLIS.Final.Tree.pairs : Tree → ℕ
  | .num _ => 0
  | .pair a b => a.pairs + b.pairs + 1

theorem load_spec : ∀ (t : Tree) (h : Heap), Rep (t.load h).1 (t.load h).2 t.val ∧ Ext h (t.load h).1 ∧ (t.load h).1.size = h.size + t.pairs
  | .num _, h => ⟨rfl, Ext.refl h, rfl⟩
  | .pair a b, h => by
    obtain ⟨r1, e1, s1⟩ := load_spec a h
    obtain ⟨r2, e2, s2⟩ := load_spec b (a.load h).1
    refine ⟨Rep.cons (r1.mono e2) r2, (e1.trans e2).trans (Ext.cons _ _ _), ?_⟩
    change (Final.cons _ _ _).1.size = _
    rw [size_cons, s2, s1]
    simp only [Tree.pairs]
    omega

end RangeLIS.Machine.Sim
