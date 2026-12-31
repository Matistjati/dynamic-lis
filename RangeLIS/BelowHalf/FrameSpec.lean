module

public import RangeLIS.BelowHalf.FrameDefs
public import RangeLIS.BelowHalf.OddsPolicy

/-!
# Range LIS with both operations below `√n`: what the parts 4 to 9 have to supply (`Parts`)

**The run is fixed first**. A `Ctx a c` is an array size `n`, the slots `f` at the start, a legal list `zs` of phases, and random words that are `Good` for all of them. The
*date* `t` is the state after `t` phases; `C.pts t` are its points. All contracts speak of the dates of such a run, so a structure may use every certificate at every date:
`Born.cert` for the outer partition, `Ctx.covered` (`FrameCover.lean`) for small pieces in both orientations.

**A term** (`TermGood`): let `R = side n`, `T`, `W`, `D`, `E` as in `ScaleNat.lean`, and `u = K (lg n) ^ e`.

| Operation | Steps | on paper |
|---|---|---|
| `build` from `m` points | `u (m + R W)` | leaf `m + T`, high `m + M T`, low `m + R T + R W` |
| `edit`, on average (potential `φ`) | `u T` | own phase `T`, restart `T ^ 2` for `T / 2` phases, capture `R W` for `D` phases |
| a phase outside of its span | 0 | |
| `ask` | `u T` | leaf `T`, high `M`, low `R + R D` |

`Inv C s t en x φ`: the state `x` of the term `en`, built at the date `s`, is right at the date `t`, with potential `φ`. It is chosen by the proof. A term lives for at most `E` phases.
`AccountTable.lean` makes `φ` from ages, restarts and captures.

**`Parts a c`**: three kinds of terms with such contracts. `FrameMain.lean` makes the final theorem from it. `Tests/Lib/BelowFrameToy.lean` has an instance (with uncharged work), so the contracts do not
contradict each other.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps WaveLIS
open PivotAlg (lg)
open Odds (Good gridAt gridN numDraws)
open Scale (side)

variable {a c : ℕ}

/-! ### The fixed run -/

/-- **A run that is fixed in advance, with good words.** -/
structure Ctx (a c : ℕ) where
  n : ℕ
  f : Slots
  zs : List Phase
  ws : List ℕ
  pos : 1 ≤ n
  proper : Proper n f
  legal : Legal n f zs
  width : f.length ≤ 12 * n
  words : ws.length = numDraws a c n
  good : Good 256 n f zs ws

/-- The points at the date `t`. -/
def Ctx.pts (C : Ctx a c) (t : ℕ) : List Point := gridOf (after C.f (C.zs.take t))

/-- What the operations are told. -/
def Ctx.env (C : Ctx a c) : Env := .std C.n (side C.n) (2 * C.f.length) C.ws

/-- The scores over the full width, at the date `t`. -/
def Ctx.H (C : Ctx a c) (t : ℕ) (i j : ℤ) : ℤ := strip (C.pts t) 0 (wide C.f) i j

/-- **The term `en` belongs to a right outer partition of the points at the date `s`.** So `TermOk` holds for it (`IsPart.entry`): shape, points, old scores. -/
def Born (C : Ctx a c) (s : ℕ) (en : Entry) : Prop := ∃ p : Part, IsPart (C.pts s) 0 (wide C.f) 256 W⟮side C.n⟯ (T⟮side C.n⟯ ^ 2) (perNode 256 C.n) 0 (2 * C.n) p ∧ en ∈ p.entries

/-! ### Contracts -/

/-- One unit: a power of the logarithm. -/
def unit (K e n : ℕ) : ℕ := K * lg n ^ e

/-- **The contract of one kind of terms.** -/
structure TermGood (O : TermOps) (Inv : Ctx a c → ℕ → ℕ → Entry → O.State → ℕ → Prop) (k : Kind) (K e : ℕ) : Prop where
  build : ∀ (C : Ctx a c) (s : ℕ) (en : Entry), s ≤ C.zs.length → Born C s en → en.term.kind = k → let r := O.build C.env en
    Inv C s s en r.val 0 ∧ r.cost ≤ unit K e C.n * (en.pts.length + side C.n * W⟮side C.n⟯)
  keep : ∀ (C : Ctx a c) (s t : ℕ) (en : Entry) (x : O.State) (φ : ℕ), Inv C s t en x φ → s ≤ t → t < s + E⟮side C.n⟯ → (h : t < C.zs.length) →
    ¬ en.term.Sees C.zs[t].head.2 → Inv C s (t + 1) en x φ
  edit : ∀ (C : Ctx a c) (s t : ℕ) (en : Entry) (x : O.State) (φ : ℕ), Inv C s t en x φ → s ≤ t → t < s + E⟮side C.n⟯ → (h : t < C.zs.length) → en.term.Sees C.zs[t].head.2 →
    let r := O.edit C.env x C.zs[t].head C.zs[t].fill
    ∃ φ', Inv C s (t + 1) en r.val φ' ∧ r.cost + φ' ≤ φ + unit K e C.n * T⟮side C.n⟯
  ask : ∀ (C : Ctx a c) (s t : ℕ) (en : Entry) (x : O.State) (φ : ℕ), Inv C s t en x φ → s ≤ t → t ≤ C.zs.length → ∀ i j, en.term.Has i j → let r := O.ask C.env x i j
    r.val = C.H t i j ∧ r.cost ≤ unit K e C.n * T⟮side C.n⟯

/-- **Everything that the parts 4 to 9 have to supply**, for at most `n ^ a` operations and error `n ^ (-c)`: programs for the three kinds of terms of the outer partition, their
invariants, a constant and a power of the logarithm. -/
structure Parts (a c : ℕ) where
  leaf : TermOps
  low : TermOps
  high : TermOps
  leafInv : Ctx a c → ℕ → ℕ → Entry → leaf.State → ℕ → Prop
  lowInv : Ctx a c → ℕ → ℕ → Entry → low.State → ℕ → Prop
  highInv : Ctx a c → ℕ → ℕ → Entry → high.State → ℕ → Prop
  K : ℕ
  e : ℕ
  leafGood : TermGood leaf leafInv .leaf K e
  lowGood : TermGood low lowInv .low K e
  highGood : TermGood high highInv .high K e

/-- **The contract of an epoch**, for the frame. `u`: a phase; `g`: the construction; `q`: a query. -/
structure EpochGood (O : EpochOps) (Inv : Ctx a c → ℕ → ℕ → O.State → ℕ → Prop) (u g q : ℕ → ℕ) : Prop where
  opn : ∀ (C : Ctx a c) (s : ℕ), s ≤ C.zs.length → Inv C s s (O.opn C.env (C.pts s)).val 0 ∧ (O.opn C.env (C.pts s)).cost ≤ g C.n
  push : ∀ (C : Ctx a c) (s t : ℕ) (x : O.State) (φ : ℕ), Inv C s t x φ → s ≤ t → t < s + E⟮side C.n⟯ → (h : t < C.zs.length) → let r := O.push C.env x C.zs[t].head C.zs[t].fill
    ∃ φ', Inv C s (t + 1) r.val φ' ∧ r.cost + φ' ≤ φ + u C.n
  ask : ∀ (C : Ctx a c) (s t : ℕ) (x : O.State) (φ : ℕ), Inv C s t x φ → s ≤ t → t ≤ C.zs.length → ∀ i j : ℤ, 0 ≤ i → i ≤ j → j ≤ 2 * C.n → let r := O.ask C.env x i j
    r.val = C.H t i j ∧ r.cost ≤ q C.n

/-! ### Basic facts -/

theorem Ctx.wide_pts (C : Ctx a c) (t : ℕ) : wide (after C.f (C.zs.take t)) = wide C.f := Odds.wide_after _ _

theorem Ctx.sorted (C : Ctx a c) (t : ℕ) : Sorted (C.pts t) := gridOf_sorted _

theorem Ctx.inside (C : Ctx a c) (t : ℕ) : ∀ z ∈ C.pts t, (0 < z.1 ∧ z.1 ≤ wide C.f) ∧ 0 < z.2 ∧ z.2 ≤ 2 * C.n := fun z hz => by
  have := (gridOf_bounds (C.legal.proper C.proper t) z hz).1
  rw [C.wide_pts] at this
  omega

theorem Ctx.size (C : Ctx a c) (t : ℕ) : (C.pts t).length ≤ C.n := (length_gridOf _).trans_le (C.legal.proper C.proper t).length_le

theorem Ctx.phase (C : Ctx a c) {t : ℕ} (h : t < C.zs.length) : after C.f (C.zs.take (t + 1)) = Phase.act (after C.f (C.zs.take t)) C.zs[t] ∧
    C.zs[t].Ok C.n (after C.f (C.zs.take t)) := by
  have cut : C.zs.take (t + 1) = C.zs.take t ++ [C.zs[t]] := by rw [List.take_succ_eq_append_getElem h]
  refine ⟨by rw [cut, after_append]; rfl, ?_⟩
  have l := C.legal
  rw [← List.take_append_drop t C.zs, List.drop_eq_getElem_cons h] at l
  exact (Odds.Legal.right l).1

/-- **What a phase does to the points.** -/
theorem Ctx.next (C : Ctx a c) {t : ℕ} (h : t < C.zs.length) :
    if C.zs[t].fill then C.zs[t].head ∈ C.pts (t + 1) ∧ C.pts t = (C.pts (t + 1)).erase C.zs[t].head else C.zs[t].head ∈ C.pts t ∧ C.pts (t + 1) = (C.pts t).erase C.zs[t].head := by
  obtain ⟨e, ok⟩ := C.phase h
  obtain ⟨m, l⟩ := gridOf_low ok
  unfold Ctx.pts
  rw [e]
  unfold Phase.low Phase.high at l
  unfold Phase.high at m
  split_ifs at l m ⊢ with hf
  · exact ⟨m, l⟩
  · exact ⟨m, l⟩

/-- **The certificate of a high term** of the outer partition, at every date of its epoch. -/
theorem Born.cert {C : Ctx a c} {s t : ℕ} {en : Entry} (h : Born C s en) (hs : s ≤ t) (hE : t ≤ s + E⟮side C.n⟯) (ht : t ≤ C.zs.length) (hk : en.term.kind = .high) :
    Cert (C.pts t) 0 (wide C.f) en.term (layersS 256 C.ws en.pts).val.2 := by
  obtain ⟨p, hp, he⟩ := h
  have R2 := Scale.two_le_side C.n
  have w : wide C.f < gridN C.n := by have := C.width; unfold wide gridN; push_cast; omega
  have wh := Odds.span_whole C.proper C.legal false s
  refine C.good.cert (o := false) C.legal w (by positivity) hs ht ⟨le_rfl, by unfold wide; positivity, le_rfl⟩ ⟨le_rfl, le_rfl⟩ wh.symm hp he hk ?_
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_drop, List.length_take]
  have := Scale.E_le_W R2
  change E⟮side C.n⟯ ≤ W⟮side C.n⟯ at this
  omega

end RangeLIS.BelowHalf.Frame
