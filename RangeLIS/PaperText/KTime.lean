import RangeLIS.PaperText.KPiece
import RangeLIS.PaperText.KTies
import RangeLIS.PaperText.FPieceTime

/-!
# Lemma "Small piece" with its times, for the program of the text

`PieceTime O V c e`: the statement of `lem_piece_time` for any small piece `O`.  `pieceTime_of`: every program with the contract `PieceGood` has it (the proof is the one of `lem_piece_time`).  **`lem_piece_timeT`**: the program of the text, `pieceT innerK`, has it, without a
hypothesis.  `ticket_is_J`: the interval that a ticket returns is the set `J` of the procedures of the text (`applyT`: the vote, `Ties` in `J_η`, the union).
-/

namespace RangeLIS.PaperText.Below
open Finset
open RangeLIS.BelowHalf.Piece (Ink Setup PieceInv PieceOps PieceGood innerK Spot shifted)

variable {P : Finset Pt} {l x z : ℤ} {ω : ℤ → ℤ}

/-- **The statement of Lemma "Small piece" with times** for a small piece `O`; `V` says when its states are right.  For every small piece (`Valid`, which includes "at most `2S²` points"), all random numbers `χ`, and all inputs with the conditions of the lemma (`Reads`),
with `u = soft c e n κ Q` steps for "`Õ(1)`" and `m` points at birth.
"Suppose that the values of all `ω_i(s)` at the birth of the piece can be read in `Õ(1)` time, then and later, that `l_i` does not decrease with `i`, that every `ω_i` does not decrease with `s`, and that (eq:inputs) holds" is `pc.Reads n K κ I`
(in these words: `AtBirth`, `KText.lean`).  `I.wt i s` reads the value `ω_i(s)` at the birth, in `κ` steps, and all operations below get the same readers `I`: "then and later".  The present input is `β`; it is in the version `v`, not in `I`.
(a) "It is built in `Õ(m+S)` time": the common structures in `u(m+S)` steps, and each of the `K ≤ S` inputs gets its first version in `u` steps;
and in every state `g` that belongs to the present points `P`:
(b) an event in the piece is *prepared* in `3uS` steps, as long as fewer than `S` events were before it, and gives a ticket;
(f) `T(x,z)` is found in `3uS` steps;
and for every version `v` that is right for the input `β` and the points `P` (`V.name`), also a saved one:
(e) `g(z)` and its least and greatest best row are found in `u` steps;
(d) a change of the input by `±1` on `[y₁,y₂]` gives a new version and the interval on which `g` changes, in `u` steps;
(c) the ticket of an event gives a version for the points after it and the interval on which `g` changes, in `u` steps.
"All high rectangles are good" is used for (c)-(f), for the points before and after the event. -/
def PieceTime {ι γ τ ν : Type} (O : PieceOps ι γ τ ν) (V : PieceInv ι γ τ ν) (c e : ℕ) : Prop := ∀ (Q : ℕ) (χ : Fin Q → ℕ) (pc : Piece) (n K κ : ℕ) (I : Ink),
    pc.Valid → OneEach pc.P₀ → pc.Reads n K κ I →
    let q := pc.spot n K χ; let u := soft c e n κ Q
    let A : Setup := ⟨q, pc.list pc.P₀, I, κ⟩;
    (let r := O.build q I (pc.list pc.P₀);
      V.geo A r.val.1 r.val.2 (pc.list pc.P₀) 0 ∧ r.cost ≤ u * (pc.m + pc.S)) ∧
    ∀ s g P age, OneEach P → V.geo A s g (pc.list P) age →
      (∀ i : ℤ, 0 ≤ i → i < K → let r := O.name q I s i;
        V.name A s i (fun t => (I.wt i t).val) (pc.list pc.P₀) r.val ∧ r.cost ≤ u) ∧
      (∀ e : Ev, e.Ok P → e.InBox pc.a pc.b pc.xm pc.xp → age < pc.S → let r := O.edit q s g e.c e.ins;
        V.geo A s r.val.1 (pc.list (e.app P)) (age + 1) ∧ V.tick A s r.val.2 e.ins (pc.list P) (pc.list (e.app P)) ∧
          r.cost ≤ 3 * u * pc.S) ∧
      (pc.Good χ P → ∀ x z, pc.xm ≤ x → x ≤ z → z ≤ pc.xp → let r := O.raw q s g x z;
        r.val = tr P pc.a pc.b x z ∧ r.cost ≤ 3 * u * pc.S) ∧
      ∀ (i : ℤ) (β : ℤ → ℤ) v, 0 ≤ i → i < K → V.name A s i β (pc.list P) v → pc.Good χ P → let l := (I.low i).val;
        (∀ z, l ≤ z → z ≤ pc.xp → let r := O.ask q I s g v z;
          out P pc.a pc.b l β z = r.val.1 ∧ IsLeast {s | Best P pc.a pc.b l β z s} r.val.2.1 ∧
            IsGreatest {s | Best P pc.a pc.b l β z s} r.val.2.2 ∧ r.cost ≤ u) ∧
        (∀ (up : Bool) (y₁ y₂ : ℤ), let r := O.shift q I s g v up y₁ y₂; let τ : ℤ := if up then 1 else -1;
          V.name A s i (bump β y₁ y₂ τ) (pc.list P) r.val.1 ∧ r.cost ≤ u ∧
          (r.val.2.1 ≤ r.val.2.2 → l ≤ r.val.2.1 ∧ r.val.2.2 ≤ pc.xp) ∧
          ∀ z, l ≤ z → z ≤ pc.xp → out P pc.a pc.b l (bump β y₁ y₂ τ) z =
            if r.val.2.1 ≤ z ∧ z ≤ r.val.2.2 then out P pc.a pc.b l β z + (τ : WithBot ℤ) else out P pc.a pc.b l β z) ∧
        ∀ (e : Ev) t, e.Ok P → V.tick A s t e.ins (pc.list P) (pc.list (e.app P)) → pc.Good χ (e.app P) →
          let r := O.apply q I s t v;
          V.name A s i β (pc.list (e.app P)) r.val.1 ∧ r.cost ≤ u ∧
          (r.val.2.1 ≤ r.val.2.2 → l ≤ r.val.2.1 ∧ r.val.2.2 ≤ pc.xp) ∧
          ∀ z, l ≤ z → z ≤ pc.xp → out (e.app P) pc.a pc.b l β z =
            if r.val.2.1 ≤ z ∧ z ≤ r.val.2.2 then out P pc.a pc.b l β z + (e.sgn : WithBot ℤ) else out P pc.a pc.b l β z

/-- Every program with the contract has these times. -/
theorem pieceTime_of {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν} {Pr : DynLIS.CubeOuter.Price} (hV : PieceGood O V Pr) : PieceTime O V Pr.c Pr.e := by
  intro Q χ pc n K κ I h h0 hr q u A
  have hA : A.Good := Piece.setup_good h h0 hr
  have hu : q.unit Pr κ = u := by
    change Pr.unit n κ * ((List.ofFn χ).length + 1) ^ 2 = _
    rw [List.length_ofFn]; rfl
  have hm : (pc.list pc.P₀).length = pc.m := pl_length _
  have hS := h.size
  have few : pc.m ≤ 2 * pc.S ^ 2 := h.few
  have hd : pc.m / pc.S ≤ 2 * pc.S := by
    refine Nat.div_le_of_le_mul (few.trans (le_of_eq (by ring)))
  obtain ⟨h1, h2⟩ := hV A hA
  simp only [show A.q = q from rfl, show A.Z₀ = pc.list pc.P₀ from rfl, show A.I = I from rfl, show A.κ = κ from rfl, hu, hm] at h1 h2
  refine ⟨h1, fun s g P age hP hgeo => ?_⟩
  obtain ⟨k1, k2, k3, k4⟩ := h2 s g (pc.list P) age hgeo
  have ix : ∀ i : ℤ, 0 ≤ i → i < K → q.n0 ≤ i ∧ i ≤ q.n1 := fun i i1 i2 => ⟨i1, by change i ≤ (K : ℤ) - 1; omega⟩
  refine ⟨fun i i1 i2 => k1 i (ix i i1 i2).1 (ix i i1 i2).2, fun e he hb ha => ?_, fun hg x z x1 x2 x3 => ?_, ?_⟩
  · obtain ⟨g1, g2, g3⟩ := k3 e.c e.ins (pc.list (e.app P)) ha (Piece.turns hP he hb) (Piece.holds (Ev.one_app hP he) hr.low hr.high)
    refine ⟨g1, g2, g3.trans ?_⟩
    calc u * (pc.S + pc.m / pc.S) ≤ u * (3 * pc.S) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * u * pc.S := by ring
  · obtain ⟨g1, g2⟩ := k2 (Piece.covered h h0 hP hg) x z x1 x2 x3
    refine ⟨g1.trans (Piece.strip_list hP x1 x3), g2.trans ?_⟩
    calc u * (pc.m / pc.S + 1) ≤ u * (3 * pc.S) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * u * pc.S := by ring
  · intro i β v i1 i2 hv hg l
    have hl : pc.xm ≤ l := (hr.start i i1 i2).1
    obtain ⟨g1, g2, g3⟩ := k4 i β v (ix i i1 i2).1 (ix i i1 i2).2 hv (Piece.covered h h0 hP hg)
    refine ⟨fun z z1 z2 => ?_, fun up y₁ y₂ => ?_, fun e t he ht hg' => ?_⟩
    · obtain ⟨⟨f1, f2, f3⟩, f4⟩ := g1 z z1 z2
      have w : ∀ s, q.Wins (pc.list P) l β z s ↔ Best P pc.a pc.b l β z s := fun s => Piece.wins_iff hP hl z2 s
      refine ⟨(Piece.out_iff hP hl z2 _).1 f1, ?_, ?_, f4⟩
      · exact ⟨(w _).1 f2.1, fun s hs => f2.2 ((w s).2 hs)⟩
      · exact ⟨(w _).1 f3.1, fun s hs => f3.2 ((w s).2 hs)⟩
    · obtain ⟨⟨f1, f2⟩, f3⟩ := g2 up y₁ y₂
      rw [shifted_bump] at f1 f2
      have := moves hP hP hl f2
      exact ⟨f1, f3, this.1, this.2⟩
    · obtain ⟨⟨f1, f2⟩, f3⟩ := g3 t e.ins (pc.list (e.app P)) ht (Piece.covered h h0 (Ev.one_app hP he) hg')
      have := moves hP (Ev.one_app hP he) hl f2
      exact ⟨f1, f3, this.1, this.2⟩

/-- **Lemma "Small piece" with times, for the program of the text** (`pieceT`, `KNameOps.lean`; its live maxima are those of `lem:live`).  Difference: one constant for all parts.  Old versions stay usable, because `V.name` and `V.geo` speak of values. -/
theorem lem_piece_timeT : ∃ c e : ℕ, ∃ V : PieceInv _ _ _ _, PieceTime (pieceT innerK) V c e := by
  obtain ⟨Pr, V, hV⟩ := pieceT_all
  exact ⟨Pr.c, Pr.e, V, pieceTime_of hV⟩

/-- **The interval `J` that a ticket returns is the one of the text**: a column is in it if and only if it is in the union of the results of `Ties(η)`, `[z₁,z₂] := J_η`, over the changed terms.  For any program whose interval is where the output changes, as (c) says. -/
theorem ticket_is_J {Q : ℕ} {χ : Fin Q → ℕ} {pc : Piece} (h : pc.Valid) (hP : OneEach P) {e : Ev} (he : e.Ok P) (hg : pc.Good χ P) (hg' : pc.Good χ (e.app P)) (hl : pc.xm ≤ l) {J : ℤ × ℤ}
    (h1 : J.1 ≤ J.2 → l ≤ J.1 ∧ J.2 ≤ pc.xp) (h2 : ∀ z, l ≤ z → z ≤ pc.xp → out (e.app P) pc.a pc.b l ω z =
      if J.1 ≤ z ∧ z ≤ J.2 then out P pc.a pc.b l ω z + (e.sgn : WithBot ℤ) else out P pc.a pc.b l ω z) (z : ℤ) :
    (J.1 ≤ z ∧ z ≤ J.2) ↔ z ∈ pc.applyT χ (e.lo P) (e.hi P) e.c l ω := by
  obtain ⟨t1, t2, -⟩ := lem_piece_cT h hP he hg hg' hl ω
  have ne : ∀ z, l ≤ z → out P pc.a pc.b l ω z + (e.sgn : WithBot ℤ) ≠ out P pc.a pc.b l ω z := fun z hz => by
    obtain ⟨s, -, e1, -⟩ := exists_maxW (w := fun s => ω s + tr P pc.a pc.b s z) (⟨l, mem_Icc.2 ⟨le_rfl, hz⟩⟩ : (Icc l z).Nonempty)
    change out P pc.a pc.b l ω z = _ at e1
    have : e.sgn ≠ 0 := by unfold Ev.sgn; split_ifs <;> decide
    rw [e1, ← WithBot.coe_add, Ne, WithBot.coe_eq_coe]; omega
  have key : ∀ z, l ≤ z → z ≤ pc.xp → ((J.1 ≤ z ∧ z ≤ J.2) ↔ z ∈ pc.applyT χ (e.lo P) (e.hi P) e.c l ω) := fun z z1 z2 => by
    have a := h2 z z1 z2
    rw [t1 z z1 z2] at a
    have n := ne z z1
    by_cases c : J.1 ≤ z ∧ z ≤ J.2 <;> by_cases d : z ∈ pc.applyT χ (e.lo P) (e.hi P) e.c l ω
    · exact ⟨fun _ => d, fun _ => c⟩
    · rw [if_neg d, if_pos c] at a; exact absurd a.symm n
    · rw [if_pos d, if_neg c] at a; exact absurd a n
    · exact ⟨fun h => absurd h c, fun h => absurd h d⟩
  exact ⟨fun hz => (key z ((h1 (hz.1.trans hz.2)).1.trans hz.1) (hz.2.trans (h1 (hz.1.trans hz.2)).2)).1 hz, fun hz => (key z (t2 z hz).1 (t2 z hz).2).2 hz⟩

end RangeLIS.PaperText.Below
