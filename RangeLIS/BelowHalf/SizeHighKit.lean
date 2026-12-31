module

public import RangeLIS.BelowHalf.SizeBirth
public import RangeLIS.BelowHalf.SizeHighCell
public import RangeLIS.BelowHalf.SizeSnapTree

/-!
# The size of the numbers in vectors, names and versions: all fields

`kit_meter` (`SizeLow.lean`) bounds values and tags. Here also the numbers of the sources, columns, ends of the stores, the static oracle, the spot, the points and the vectors that a version
keeps. No operation changes them, so one more count is not needed (`Meter.and`).

* `RootQ I H N₀ r`: the vector `r` belongs to a source with a number below `I`; all its columns and heights are between `-H` and `H`, those of its oracle between `-(2 H + 2)` and `2 H + 2`; the
  scores, gains, links and numbers in the tree of its oracle are at most `N₀`.
* `NameQ`, `VerQ`: the same for a name and for a version; the vectors in a version have had at most `m` changes.
* **`kit_meter'`**: all together, for the small piece of the final program. `roots_new`: the first vectors.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS Store
open DynLIS.CubeOuter (lg)

/-- What no operation changes is kept, and one count for all is enough. -/
theorem Meter.and {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {H : ℤ} {r₀ m : ℕ} (M : Meter K P N G T H r₀ m)
    {Q : ρ → Prop} {R : ν → Prop} {S : γ → Prop} (fQ : ∀ {r} e, Q r → Q (K.fix r e).val) (sR : ∀ g {v} e, R v → R (K.shift g v e).val.1) (aR : ∀ t {v}, R v → R (K.apply t v).val.1)
    (eS : ∀ {g} z up, S g → S (K.edit g z up).val.1)
    (b : ∀ F ins Z, Fits H F Z → ins.length ≤ r₀ → (∀ p ∈ ins, |p.1| ≤ H ∧ P m p.2 ∧ Q p.2) → S (K.build F ins Z).val.1 ∧ ∀ v ∈ (K.build F ins Z).val.2, R v) :
    Meter K (fun k r => P k r ∧ Q r) (fun k v => N k v ∧ R v) (fun k g => G k g ∧ S g) T H r₀ m where
  moreP h r := ⟨M.moreP h r.1, r.2⟩
  moreN h v := ⟨M.moreN h v.1, v.2⟩
  moreG h g := ⟨M.moreG h g.1, g.2⟩
  moreT := M.moreT
  fix e h := ⟨M.fix e h.1, fQ e h.2⟩
  shift e hg hv := ⟨M.shift e hg.1 hv.1, sR _ e hv.2⟩
  apply ht hv := ⟨M.apply ht hv.1, aR _ hv.2⟩
  edit z up hg := ⟨⟨(M.edit z up hg.1).1, eS z up hg.2⟩, (M.edit z up hg.1).2⟩
  build F ins Z hF hl hi := by
    obtain ⟨a1, a2⟩ := M.build F ins Z hF hl fun p hp => ⟨(hi p hp).1, (hi p hp).2.1⟩
    obtain ⟨b1, b2⟩ := b F ins Z hF hl hi
    exact ⟨⟨a1, b1⟩, fun v hv => ⟨a2 v hv, b2 v hv⟩⟩

/-! ### Fields -/

/-- A vector: number of the source, column, ends, oracle. -/
structure RootQ (I : ℕ) (H N₀ : ℤ) (r : Root) : Prop where
  num : r.i < I
  col : |r.x| ≤ H
  ends : r.v.In H
  snap : r.snap.Box (2 * H + 2)
  tree : r.snap.tree.In N₀
  spots : (r.snap.spots.size : ℤ) ≤ N₀

/-- **The first vectors** of a family with the sources `ps`, from the oracle of these sources and the points `Z`. -/
theorem roots_new {n k I : ℕ} {H N₀ hi : ℤ} {ps Z : List Point} (hn : (n : ℤ) ≤ H) (hk : 2 * n + 2 < 2 ^ k) (hi' : |hi| ≤ H) (hp : ∀ p ∈ ps, |p.1| ≤ H ∧ |p.2| ≤ H)
    (hZ : ∀ p ∈ Z, |p.1| ≤ H ∧ |p.2| ≤ H) (hN : (((ps.length + 2 * Z.length) * k : ℕ) : ℤ) ≤ N₀) (hI : ps.length ≤ I) :
    Fresh (fun k r => RootK N₀ k r ∧ RootQ I H N₀ r) H ps.length ps ((snapFrom n).root hi ((snapFrom n).build ps Z).val) := by
  intro i p x h1 h2 h3
  obtain ⟨b1, b2⟩ := DynLIS.CubeBlock.K4.build_box (src := ps) (Z := Z) hn (fun p h => (List.mem_append.1 h).elim (hp p) (hZ p)) hk
  have b3 : ((DynLIS.CubeBlock.K4.build n ps Z).val.spots.size : ℤ) ≤ N₀ := le_trans (by exact_mod_cast b2) hN
  obtain ⟨a1, a2⟩ := root_new n ps Z hi i p x
  refine ⟨⟨fun j v => (a1 j v).trans b3, a2.mono le_rfl (by omega)⟩, ⟨h1.trans_le hI, h3, Piece.vec_in (hp p h2).2 hi', b1, DynLIS.CubeBlock.K4.build_tree (le_trans ?_ hN) b3, b3⟩⟩
  have k1 : 1 ≤ k := by
    rcases k with _ | k
    · simp at hk
    · omega
  exact_mod_cast (show ps.length ≤ ps.length + 2 * Z.length by omega).trans (Nat.le_mul_of_pos_right _ k1)

namespace OfPiece

open Piece (Spot Name Inst pieceOps)

variable {σs σl : Type}

/-- A name: its number twice, its start, and the ends of its store. -/
structure NameQ (r₀ : ℕ) (H : ℤ) (v : Nm Name) : Prop where
  num : 0 ≤ v.i ∧ v.i < r₀
  same : v.v.i = v.i
  low : |v.v.lo| ≤ H
  ends : v.v.b.In H

/-- A version: its spot, its points, and its vectors, which have the property `P`. -/
structure VerQ (P : Root → Prop) (n T : ℕ) (ws : List ℕ) (r₀ : ℕ) (H : ℤ) (g : Ver (Inst σs σl) (Piece.Geo σs σl) Root) : Prop where
  spot : ∃ F, g.q = spotOf n T ws F g.roots.size ∧ Fits H F g.Z₀
  size : g.roots.size ≤ r₀
  roots : ∀ p ∈ g.roots, |p.1| ≤ H ∧ P p.2

theorem names_q {K : Piece.Inner σs σl} {q : Spot} {s : Inst σs σl} {H : ℤ} {r₀ : ℕ} {R : Array (ℤ × Root)} (hq : |q.b| ≤ H) (hR : ∀ p ∈ R, |p.1| ≤ H) :
    ∀ (is : List (ℤ × Root)) (i : ℕ), i + is.length ≤ r₀ → ∀ v ∈ (names (pieceOps K) q (ink vecs R) s i is).val, NameQ r₀ H v
  | [], i, _, v, h => by simp [names] at h
  | p :: is, i, hi, v, h => by
    rw [List.length_cons] at hi
    have h0 : 0 ≤ H := (abs_nonneg _).trans hq
    have low : |((ink vecs R).low i).val| ≤ H := by
      simp only [ink, lowS, val_bind]
      cases hr : R[(i : ℤ).toNat]? with
      | none => simpa using h0
      | some p => exact hR p (Array.mem_of_getElem? hr)
    simp only [names, val_bind, val_pure, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨⟨by positivity, by dsimp only; omega⟩, rfl, low, Piece.vec_in low hq⟩
    · exact names_q hq hR is (i + 1) (by omega) v h

theorem shift_q {K : Piece.Inner σs σl} {q : Spot} {I : Piece.Ink} {s : Inst σs σl} {g : Piece.Geo σs σl} {v : Name} (up : Bool) (c d : ℤ) : let v' := (Piece.shift K q I s g v up c d).val.1
    v'.i = v.i ∧ v'.lo = v.lo ∧ v'.b.lo = v.b.lo ∧ v'.b.hi = v.b.hi ∧ v'.b.d = v.b.d := by
  intro v'
  by_cases h : c ≤ d
  · have e : v' = ⟨v.i, v.lo, (v.b.add (v.cold I) c d (Piece.sign up)).val, v'.t⟩ := by simp only [v', Piece.shift, h, if_true]; rfl
    rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have e : v' = v := by simp only [v', Piece.shift, h, if_false]; rfl
    rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem apply_q {K : Piece.Inner σs σl} {q : Spot} {I : Piece.Ink} {s : Inst σs σl} {t : Piece.Ticket σs σl} {v : Name} : let v' := (Piece.apply K q I s t v).val.1
    v'.i = v.i ∧ v'.lo = v.lo ∧ v'.b = v.b := by
  intro v'
  have e : v' = ⟨v.i, v.lo, v.b, v'.t⟩ := by
    simp only [v', Piece.apply, val_bind, val_ite]
    split_ifs <;> rfl
  rw [e]; exact ⟨rfl, rfl, rfl⟩

/-- **All numbers of a small piece of the final program**, with `N₀` for the readings of the oracles, `I` for the numbers of the sources, and at most `m` changes. -/
theorem kit_meter' {K : Piece.Inner σs σl} {n S : ℕ} {ws : List ℕ} {H M₀ X N₀ : ℤ} (hP : Placed K n S ws H M₀ X) (h0 : 0 ≤ N₀) (I r₀ m : ℕ) :
    Meter (kitR K n S ws) (fun k r => RootK N₀ k r ∧ RootQ I H N₀ r) (fun k v => v.v.After (N₀ + m) M₀ X k ∧ NameQ r₀ H v)
      (fun _ g => VerS K (N₀ + m) M₀ X g ∧ VerQ (fun r => RootK N₀ m r ∧ RootQ I H N₀ r) n S ws r₀ H g) (fun _ t => VerS K (N₀ + m) M₀ X t.old ∧ ∀ x ∈ t.t.ts, x.1.term.Near X) H r₀ m := by
  refine (kit_meter hP h0 r₀ m).and (fun {r} e h => ⟨h.num, h.col, h.ends, h.snap, h.tree, h.spots⟩) (fun g {v} e h => ?_) (fun t {v} h => ?_)
    (fun {g} z up h => ⟨h.spot, h.size, h.roots⟩) fun F ins Z hF hl hi => ?_
  · obtain ⟨a1, a2, a3, a4, a5⟩ := shift_q (K := K) (q := g.q) (I := ink vecs g.roots) (s := g.s) (g := g.g) (v := v.v) e.up e.lo e.hi
    exact ⟨h.num, a1.trans h.same, by change |(Piece.shift K g.q (ink vecs g.roots) g.s g.g v.v e.up e.lo e.hi).val.1.lo| ≤ H; rw [a2]; exact h.low, by
      have := h.ends
      change |(Piece.shift K g.q (ink vecs g.roots) g.s g.g v.v e.up e.lo e.hi).val.1.b.lo| ≤ H ∧ |(Piece.shift K g.q (ink vecs g.roots) g.s g.g v.v e.up e.lo e.hi).val.1.b.hi| ≤ H ∧
        (Piece.shift K g.q (ink vecs g.roots) g.s g.g v.v e.up e.lo e.hi).val.1.b.d ≤ _
      rw [a3, a4, a5]; exact this⟩
  · obtain ⟨a1, a2, a3⟩ := apply_q (K := K) (q := t.old.q) (I := ink vecs t.old.roots) (s := t.old.s) (t := t.t) (v := v.v)
    refine ⟨h.num, a1.trans h.same, ?_, ?_⟩
    · change |(Piece.apply K t.old.q (ink vecs t.old.roots) t.old.s t.t v.v).val.1.lo| ≤ H; rw [a2]; exact h.low
    · change (Piece.apply K t.old.q (ink vecs t.old.roots) t.old.s t.t v.v).val.1.b.In H; rw [a3]; exact h.ends
  · have mem : ∀ p ∈ ins.toArray, p ∈ ins := fun p h => by simpa using h
    exact ⟨⟨⟨F, rfl, hF⟩, by change ins.toArray.size ≤ r₀; simpa using hl, fun p hp => hi p (mem p hp)⟩, names_q (R := ins.toArray) hF.2.2.2.1 (fun p hp => (hi p (mem p hp)).1) ins 0 (by simpa using hl)⟩

end OfPiece

end RangeLIS.BelowHalf.Route
