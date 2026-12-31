import RangeLIS.PaperText.KText
import RangeLIS.PaperText.HDates

/-!
# `lem:piece` for the whole life of a piece

`PieceTime` (`KTime.lean`) says what one operation does in any state that keeps an invariant.  Here the statement is for the whole life: a piece is born, at most `S` events follow, and **every version that the program ever makes** can be used again, at the date to which it belongs.  There is no invariant in the statement.
`Made … k i β v`: the program can make the version `v` of input `i`, for the input `β` and the points after the first `k` events: it is the first version, or it comes from an older one by a change of the input, or by the ticket of the next event.  An older version may be used any number of times.
**`lem_piece_life`**: the lemma for the small piece of the text, `pieceT innerT`.
-/

namespace RangeLIS.PaperText.Below
open Finset
open RangeLIS.BelowHalf.Piece (Ink Setup PieceInv PieceOps PieceGood Spot)

section
variable {ι γ τ ν : Type} (O : PieceOps ι γ τ ν) (q : Spot) (I : Ink) (s : ι) (g₀ : γ) (es : List Ev)

/-- The state of the points after the first `k` events: each event is prepared once. -/
def stateAt (k : ℕ) : γ := (es.take k).foldl (fun g e => (O.edit q s g e.c e.ins).val.1) g₀

/-- The ticket of the event `k+1`. -/
def ticketAt (k : ℕ) (h : k < es.length) : τ := (O.edit q s (stateAt O q s g₀ es k) es[k].c es[k].ins).val.2

/-- **All versions that the program can make**, each with its date `k`, its input `i` and the present function `β` of this input. -/
inductive Made (K : ℕ) : ℕ → ℤ → (ℤ → ℤ) → ν → Prop
  /-- at the birth: the version for the values at the birth -/
  | first (i : ℤ) : 0 ≤ i → i < K → Made K 0 i (fun t => (I.wt i t).val) (O.name q I s i).val
  /-- operation (d): "An input `ω_i` is changed by `±1` on an interval of heights" -/
  | change {k : ℕ} {i : ℤ} {β : ℤ → ℤ} {v : ν} (up : Bool) (y₁ y₂ : ℤ) : Made K k i β v →
      Made K k i (bump β y₁ y₂ (if up then 1 else -1)) (O.shift q I s (stateAt O q s g₀ es k) v up y₁ y₂).val.1
  /-- operation (c): "the ticket of the next event can be applied to it" -/
  | next {k : ℕ} {i : ℤ} {β : ℤ → ℤ} {v : ν} (h : k < es.length) : Made K k i β v → Made K (k + 1) i β (O.apply q I s (ticketAt O q s g₀ es k h) v).val.1
end

/-- **The statement of `lem:piece`, for the whole life of the piece.**  `P k` are the points after the first `k` events, `u = Õ(1)`.
"A *small piece* is a slab together with a range of heights, in which there are at most `2S²` points at its birth.  It lives for at most `S` events in it" (`Valid`, and `es` with at most `S` events).
"Suppose that the values of all `ω_i(s)` at the birth of the piece can be read in `Õ(1)` time, then and later, that `l_i` does not decrease with `i`, that every `ω_i` does not decrease with `s`, and that (eq:inputs) holds" (`AtBirth`; all operations get the same readers `I`).
"Suppose that all high rectangles of the piece are good at all dates while the piece is in use": at the dates `0,…,|es|`, so both at the birth and directly after the last event.  Then:
(a) "It is built in `Õ(m+S)` time", and each input gets its first version in `u` steps; and at every date `k`:
(b) "the event is *prepared* in `Õ(S)` time, once for all inputs"; (f) "A value `T(x,z)` is found in `Õ(S)` time";
and for **every** version `v` that was made for this date:
(e) "A value `g_i(z)` and its least and greatest best row are found in `Õ(1)` time";
(d) "An input `ω_i` is changed by `±1` on an interval of heights in `Õ(1)` time"; (c) "A ticket is *applied* to one input in `Õ(1)` time"; both "return the interval on which `g_i` changes, and make a new version", which is in `Made` again.
"Every old version can be used again with the state of the points to which it belongs: it can be read, its input can be changed, and the ticket of the next event can be applied to it."  Difference: none. -/
def PieceLife {ι γ τ ν : Type} (O : PieceOps ι γ τ ν) (c e : ℕ) : Prop := ∀ (Q : ℕ) (χ : Fin Q → ℕ) (pc : Piece) (n K κ : ℕ) (ω : ℤ → ℤ → ℤ) (l : ℤ → ℤ) (I : Ink) (es : List Ev),
    pc.Valid → AtBirth pc n K κ ω l I → OkRun pc.P₀ es → (∀ e ∈ es, e.InBox pc.a pc.b pc.xm pc.xp) → es.length ≤ pc.S →
    (∀ k ≤ es.length, pc.Good χ (runEv pc.P₀ (es.take k))) →
    let q := pc.spot n K χ; let u := soft c e n κ Q; let P : ℕ → Finset Pt := fun k => runEv pc.P₀ (es.take k)
    let r := O.build q I (pc.list pc.P₀); let s := r.val.1; let g := stateAt O q s r.val.2 es
    r.cost ≤ u * (pc.m + pc.S) ∧ (∀ i : ℤ, 0 ≤ i → i < K → (O.name q I s i).cost ≤ u) ∧
    ∀ k ≤ es.length,
      (∀ h : k < es.length, (O.edit q s (g k) es[k].c es[k].ins).cost ≤ 3 * u * pc.S) ∧
      (∀ x z, pc.xm ≤ x → x ≤ z → z ≤ pc.xp → (O.raw q s (g k) x z).val = tr (P k) pc.a pc.b x z ∧ (O.raw q s (g k) x z).cost ≤ 3 * u * pc.S) ∧
      ∀ i β v, Made O q I s r.val.2 es K k i β v →
        (∀ z, l i ≤ z → z ≤ pc.xp → let a := O.ask q I s (g k) v z;
          out (P k) pc.a pc.b (l i) β z = a.val.1 ∧ IsLeast {t | Best (P k) pc.a pc.b (l i) β z t} a.val.2.1 ∧ IsGreatest {t | Best (P k) pc.a pc.b (l i) β z t} a.val.2.2 ∧ a.cost ≤ u) ∧
        (∀ (up : Bool) (y₁ y₂ : ℤ), let a := O.shift q I s (g k) v up y₁ y₂; let τ : ℤ := if up then 1 else -1;
          a.cost ≤ u ∧ (a.val.2.1 ≤ a.val.2.2 → l i ≤ a.val.2.1 ∧ a.val.2.2 ≤ pc.xp) ∧
          ∀ z, l i ≤ z → z ≤ pc.xp → out (P k) pc.a pc.b (l i) (bump β y₁ y₂ τ) z =
            if a.val.2.1 ≤ z ∧ z ≤ a.val.2.2 then out (P k) pc.a pc.b (l i) β z + (τ : WithBot ℤ) else out (P k) pc.a pc.b (l i) β z) ∧
        ∀ h : k < es.length, let a := O.apply q I s (ticketAt O q s r.val.2 es k h) v;
          a.cost ≤ u ∧ (a.val.2.1 ≤ a.val.2.2 → l i ≤ a.val.2.1 ∧ a.val.2.2 ≤ pc.xp) ∧
          ∀ z, l i ≤ z → z ≤ pc.xp → out (P (k + 1)) pc.a pc.b (l i) β z =
            if a.val.2.1 ≤ z ∧ z ≤ a.val.2.2 then out (P k) pc.a pc.b (l i) β z + (es[k].sgn : WithBot ℤ) else out (P k) pc.a pc.b (l i) β z

/-- **Every small piece with the times `PieceTime` has this life.** -/
theorem pieceLife_of {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν} {c e : ℕ} (T : PieceTime O V c e) : PieceLife O c e := by
  intro Q χ pc n K κ ω l I es hv hb ok box few good q u P r s g
  obtain ⟨⟨a1, a2⟩, T⟩ := T Q χ pc n K κ I hv hv.one hb.reads
  set A : Setup := ⟨pc.spot n K χ, pc.list pc.P₀, I, κ⟩
  have one : ∀ k, OneEach (P k) := fun k => (okRun_take ok k).1.one hv.one
  -- the state of the points is right at every date
  have geo : ∀ k ≤ es.length, V.geo A s (g k) (pc.list (P k)) k := by
    intro k
    induction k with
    | zero => exact fun _ => a1
    | succ k ih =>
      intro hk
      have h : k < es.length := hk
      have := ((T s (g k) (P k) k (one k) (ih h.le)).2.1 es[k] ((okRun_take ok k).2 h) (box _ (List.getElem_mem h)) (h.trans_le few)).1
      have e1 : g (k + 1) = (O.edit q s (g k) es[k].c es[k].ins).val.1 := by
        change (es.take (k + 1)).foldl _ _ = _
        rw [List.take_succ_eq_append_getElem h, List.foldl_append]; rfl
      rw [e1, show P (k + 1) = es[k].app (P k) from runEv_take h]
      exact this
  have low : ∀ i : ℤ, 0 ≤ i → i < K → (I.low i).val = l i := fun i h1 h2 => (hb.read i h1 h2).1.1
  -- every version that was made is right
  have made : ∀ {k i β v}, Made O q I s r.val.2 es K k i β v → k ≤ es.length ∧ (0 ≤ i ∧ i < K) ∧ V.name A s i β (pc.list (P k)) v := by
    intro k i β v m
    induction m with
    | first i h1 h2 => exact ⟨Nat.zero_le _, ⟨h1, h2⟩, ((T s (g 0) (P 0) 0 (one 0) (geo 0 (Nat.zero_le _))).1 i h1 h2).1⟩
    | @change k i β v up y₁ y₂ _ ih =>
      obtain ⟨hk, hi, hn⟩ := ih
      exact ⟨hk, hi, (((T s (g k) (P k) k (one k) (geo k hk)).2.2.2 i β v hi.1 hi.2 hn (good k hk)).2.1 up y₁ y₂).1⟩
    | @next k i β v h _ ih =>
      obtain ⟨hk, hi, hn⟩ := ih
      have t := ((T s (g k) (P k) k (one k) (geo k hk)).2.1 es[k] ((okRun_take ok k).2 h) (box _ (List.getElem_mem h)) (h.trans_le few)).2.1
      have g' := good (k + 1) h
      rw [runEv_take h] at g'
      refine ⟨h, hi, ?_⟩
      rw [show P (k + 1) = es[k].app (P k) from runEv_take h]
      exact (((T s (g k) (P k) k (one k) (geo k hk)).2.2.2 i β v hi.1 hi.2 hn (good k hk)).2.2 es[k] _ ((okRun_take ok k).2 h) t g').1
  refine ⟨a2, fun i h1 h2 => ((T s (g 0) (P 0) 0 (one 0) (geo 0 (Nat.zero_le _))).1 i h1 h2).2, fun k hk => ?_⟩
  obtain ⟨-, t2, t3, t4⟩ := T s (g k) (P k) k (one k) (geo k hk)
  have tick := fun h : k < es.length => t2 es[k] ((okRun_take ok k).2 h) (box _ (List.getElem_mem h)) (h.trans_le few)
  refine ⟨fun h => (tick h).2.2, t3 (good k hk), fun i β v m => ?_⟩
  obtain ⟨-, ⟨i1, i2⟩, hn⟩ := made m
  obtain ⟨u1, u2, u3⟩ := t4 i β v i1 i2 hn (good k hk)
  rw [low i i1 i2] at u1 u2 u3
  refine ⟨u1, fun up y₁ y₂ => (u2 up y₁ y₂).2, fun h => ?_⟩
  have g' := good (k + 1) h
  rw [runEv_take h] at g'
  have := (u3 es[k] _ ((okRun_take ok k).2 h) (tick h).2.1 g').2
  rw [show P (k + 1) = es[k].app (P k) from runEv_take h]
  exact this

/-- **`lem:piece` for the whole life of a piece, for the program of the text.**  No hypothesis is left. -/
theorem lem_piece_life : ∃ c e : ℕ, PieceLife (pieceT innerT) c e := by
  obtain ⟨c, e, V, T⟩ := lem_piece_text
  exact ⟨c, e, pieceLife_of T⟩

end RangeLIS.PaperText.Below
