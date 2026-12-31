module

public import RangeLIS.BelowHalf.SizeHighKit
public import RangeLIS.BelowHalf.SizeHighTicket
public import RangeLIS.BelowHalf.SizeHighWave

/-!
# The size of the numbers in small pieces: everything together

* **`kit_full`**: `kit_meter'` (`SizeHighKit.lean`), the sites of all cells (`Name.Sites`), what an installation stores (`Near`), the table of the present indices (`Held`) and the masks of the
  tickets (`TicketIn`), for the small piece of the routes.
* **`shift_wave`**, **`apply_wave`**: the interval of a wave that a piece returns. Both have bounds that do not depend on the wave that comes in.
* **`nears`**: what is asked of the installations beside `placed` (`SizePlaced.lean`), so that there is no hypothesis: coordinates of terms and marks, and the number of the terms.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS

/-- `Meter` with one more property for names, versions and tickets, which no operation changes. -/
theorem Meter.with {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : γ → Prop} {T : τ → Prop} {H : ℤ} {r₀ m : ℕ} (M : Meter K P N (fun _ => G) (fun _ => T) H r₀ m)
    {R : ν → Prop} {S : γ → Prop} {U : τ → Prop} (sR : ∀ {g v} e, S g → R v → R (K.shift g v e).val.1) (aR : ∀ {t v}, U t → R v → R (K.apply t v).val.1)
    (eS : ∀ {g} z up, S g → S (K.edit g z up).val.1 ∧ U (K.edit g z up).val.2) (b : ∀ F ins Z, Fits H F Z → ins.length ≤ r₀ → S (K.build F ins Z).val.1 ∧ ∀ v ∈ (K.build F ins Z).val.2, R v) :
    Meter K P (fun k v => N k v ∧ R v) (fun _ g => G g ∧ S g) (fun _ t => T t ∧ U t) H r₀ m where
  moreP := M.moreP
  moreN h v := ⟨M.moreN h v.1, v.2⟩
  moreG _ h := h
  moreT _ h := h
  fix := M.fix
  shift {j} _ _ _ e hg hv := ⟨M.shift (j := j) e hg.1 hv.1, sR e hg.2 hv.2⟩
  apply {j} _ _ _ ht hv := ⟨M.apply (j := j) ht.1 hv.1, aR ht.2 hv.2⟩
  edit {k} _ z up hg := ⟨⟨(M.edit (k := k) z up hg.1).1, (eS z up hg.2).1⟩, (M.edit (k := k) z up hg.1).2, (eS z up hg.2).2⟩
  build F ins Z hF hl hi := by
    obtain ⟨a1, a2⟩ := M.build F ins Z hF hl hi
    obtain ⟨b1, b2⟩ := b F ins Z hF hl
    exact ⟨⟨a1, b1⟩, fun v hv => ⟨a2 v hv, b2 v hv⟩⟩

/-- One more property of tickets, which they have from the version that is edited. -/
theorem Meter.tick {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : γ → Prop} {T : τ → Prop} {H : ℤ} {r₀ m : ℕ} (M : Meter K P N (fun _ => G) (fun _ => T) H r₀ m)
    {U : τ → Prop} (e : ∀ {g} z up, G g → U (K.edit g z up).val.2) : Meter K P N (fun _ => G) (fun _ t => T t ∧ U t) H r₀ m where
  moreP := M.moreP
  moreN := M.moreN
  moreG _ h := h
  moreT _ h := h
  fix := M.fix
  shift {j} _ _ _ e hg hv := M.shift (j := j) e hg hv
  apply {j} _ _ _ ht hv := M.apply (j := j) ht.1 hv
  edit {k} _ z up hg := ⟨(M.edit (k := k) z up hg).1, (M.edit (k := k) z up hg).2, e z up hg⟩
  build := M.build

/-- One more property of versions and tickets, which counts the edits. -/
theorem Meter.aging {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : γ → Prop} {T : τ → Prop} {H : ℤ} {r₀ m : ℕ} (M : Meter K P N (fun _ => G) (fun _ => T) H r₀ m)
    {S : ℕ → γ → Prop} {U : ℕ → τ → Prop} (mS : ∀ {k k' g}, k ≤ k' → S k g → S k' g) (mU : ∀ {k k' t}, k ≤ k' → U k t → U k' t)
    (eS : ∀ {k g} z up, S k g → S (k + 1) (K.edit g z up).val.1 ∧ U (k + 1) (K.edit g z up).val.2) (b : ∀ F ins Z, Fits H F Z → S 0 (K.build F ins Z).val.1) :
    Meter K P N (fun k g => G g ∧ S k g) (fun k t => T t ∧ U k t) H r₀ m where
  moreP := M.moreP
  moreN := M.moreN
  moreG h g := ⟨g.1, mS h g.2⟩
  moreT h t := ⟨t.1, mU h t.2⟩
  fix := M.fix
  shift {j} _ _ _ e hg hv := M.shift (j := j) e hg.1 hv
  apply {j} _ _ _ ht hv := M.apply (j := j) ht.1 hv
  edit {k} _ z up hg := ⟨⟨(M.edit (k := k) z up hg.1).1, (eS z up hg.2).1⟩, (M.edit (k := k) z up hg.1).2, (eS z up hg.2).2⟩
  build F ins Z hF hl hi := ⟨⟨(M.build F ins Z hF hl hi).1, b F ins Z hF⟩, (M.build F ins Z hF hl hi).2⟩

namespace OfPiece

open Piece (Spot Name Inst pieceOps Near Held TicketIn Reports Close cap)

variable {σs σl : Type} {K : Piece.Inner σs σl} {n S : ℕ} {ws : List ℕ} {H M₀ X N₀ : ℤ} {I r₀ m k : ℕ} {Q : σl → Prop}

/-- What is asked of the installations for the coordinates; `Q` is a property of the leg indices. -/
def Nears (K : Piece.Inner σs σl) (n S : ℕ) (ws : List ℕ) (H X : ℤ) (Q : σl → Prop) : Prop := ∀ (F : Frame) (ins : List (ℤ × Root)) (Z : List Point), Fits H F Z → (ins.length : ℤ) ≤ X →
  Near X ((kitR K n S ws).build F ins Z).val.1.s ∧ Held Q X ((kitR K n S ws).build F ins Z).val.1.s ((kitR K n S ws).build F ins Z).val.1.g

/-- A name after `k` changes. -/
abbrev NameA (N₀ M₀ X H : ℤ) (r₀ m k : ℕ) (v : Nm Name) : Prop := (v.v.After (N₀ + m) M₀ X k ∧ NameQ r₀ H v) ∧ v.v.Sites X

/-- A version. -/
abbrev VerA (K : Piece.Inner σs σl) (n S : ℕ) (ws : List ℕ) (N₀ M₀ X H : ℤ) (I r₀ m : ℕ) (Q : σl → Prop) (g : Ver (Inst σs σl) (Piece.Geo σs σl) Root) : Prop :=
  (VerS K (N₀ + m) M₀ X g ∧ VerQ (fun r => RootK N₀ m r ∧ RootQ I H N₀ r) n S ws r₀ H g) ∧ Near X g.s ∧ Held Q X g.s g.g ∧ g.q.n = n

/-- A ticket: the old version, and what is new. -/
abbrev TktA (K : Piece.Inner σs σl) (n S : ℕ) (ws : List ℕ) (N₀ M₀ X H : ℤ) (I r₀ m : ℕ) (Q : σl → Prop) (t : Tkt (Inst σs σl) (Piece.Geo σs σl) Root (Piece.Ticket σs σl)) : Prop :=
  ((VerS K (N₀ + m) M₀ X t.old ∧ ∀ x ∈ t.t.ts, x.1.term.Near X) ∧ Near X t.old.s ∧ TicketIn Q X t.old.s n t.t) ∧ VerA K n S ws N₀ M₀ X H I r₀ m Q t.old

theorem names_sites {q : Spot} {I : Piece.Ink} {s : Inst σs σl} (hS : Near X s) (hr : (r₀ : ℤ) ≤ X) : ∀ (is : List (ℤ × Root)) (i : ℕ), i + is.length ≤ r₀ →
    ∀ v ∈ (names (pieceOps K) q I s i is).val, v.v.Sites X
  | [], i, _, v, h => by simp [names] at h
  | _ :: is, i, hi, v, h => by
    rw [List.length_cons] at hi
    simp only [names, val_bind, val_pure, List.mem_cons] at h
    rcases h with rfl | h
    · exact Piece.name_sites hS (by rw [abs_le]; omega)
    · exact names_sites hS hr is (i + 1) (by omega) v h

/-- **All numbers of a small piece**, also the sites of its cells, the selectors, and the masks. -/
theorem kit_full (hP : Placed K n S ws H M₀ X) (hN : Nears K n S ws H X Q) {r : ℕ} (hK : Reports K r Q) (hrX : (r : ℤ) ≤ X) (h0 : 0 ≤ N₀) (I r₀ m : ℕ) (hr : (r₀ : ℤ) ≤ X) :
    Meter (kitR K n S ws) (fun k r => RootK N₀ k r ∧ RootQ I H N₀ r) (NameA N₀ M₀ X H r₀ m) (fun _ => VerA K n S ws N₀ M₀ X H I r₀ m Q) (fun _ => TktA K n S ws N₀ M₀ X H I r₀ m Q) H r₀ m := by
  have M : Meter (kitR K n S ws) (fun k r => RootK N₀ k r ∧ RootQ I H N₀ r) (NameA N₀ M₀ X H r₀ m) (fun _ => VerA K n S ws N₀ M₀ X H I r₀ m Q)
      (fun _ (t : Tkt (Inst σs σl) (Piece.Geo σs σl) Root (Piece.Ticket σs σl)) => (VerS K (N₀ + m) M₀ X t.old ∧ ∀ x ∈ t.t.ts, x.1.term.Near X) ∧ Near X t.old.s ∧ TicketIn Q X t.old.s n t.t) H r₀ m :=
    (kit_meter' hP h0 I r₀ m).with (fun {g v} e hg hv => Piece.shift_sites hg.1 hv _ e.up e.lo e.hi) (fun {t v} ht hv => Piece.apply_sites ht.1 hv _ ht.2.term)
      (fun {g} z up hg => by
        obtain ⟨a, b⟩ := Piece.edit_held (K := K) (q := g.q) hK hrX hg.1 hg.2.1 z up
        rw [hg.2.2] at b
        exact ⟨⟨hg.1, a, hg.2.2⟩, hg.1, b⟩)
      fun F ins Z hF hl =>
        have h := hN F ins Z hF (le_trans (by exact_mod_cast hl) hr)
        ⟨⟨h.1, h.2, rfl⟩, names_sites h.1 hr ins 0 (by simpa using hl)⟩
  exact M.tick fun {g} z up hg => hg

/-! ### Waves -/

/-- **The wave after an edit of the input** is next to the piece. -/
theorem shift_wave {g : Ver (Inst σs σl) (Piece.Geo σs σl) Root} {v : Nm Name} (hg : VerA K n S ws N₀ M₀ X H I r₀ m Q g) (hv : NameA N₀ M₀ X H r₀ m k v) (e : Wave) :
    |((kitR K n S ws).shift g v e).val.2.lo| ≤ H + 1 ∧ |((kitR K n S ws).shift g v e).val.2.hi| ≤ H + 1 := by
  obtain ⟨F, hq, hF⟩ := hg.1.2.spot
  have b : |g.q.b| ≤ H := by rw [hq]; exact hF.2.2.2.1
  exact Piece.shift_close hv.1.2.low b e.up e.lo e.hi

/-- **The wave of a ticket**. -/
theorem apply_wave (hM : 0 ≤ M₀) {t : Tkt (Inst σs σl) (Piece.Geo σs σl) Root (Piece.Ticket σs σl)} {v : Nm Name} (ht : TktA K n S ws N₀ M₀ X H I r₀ m Q t) (hv : NameA N₀ M₀ X H r₀ m k v) :
    |((kitR K n S ws).apply t v).val.2.lo| ≤ cap (N₀ + m) M₀ X + 5 * k + 3 ∧ |((kitR K n S ws).apply t v).val.2.hi| ≤ cap (N₀ + m) M₀ X + 5 * k + 3 :=
  Piece.apply_close ht.1.1.1 ht.1.2.1 hM hv.1.1 hv.2 t.t fun x hx => ⟨ht.1.1.2 x hx, ht.1.2.2.term x hx⟩

end OfPiece

end RangeLIS.BelowHalf.Route

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel

/-- **`Nears` for any inner program** with at most `2 H + 1` reports. -/
theorem nears {σs σl : Type} {K : Inner σs σl} {Q : σl → Prop} (n S H : ℕ) (hK : Reports K (2 * H + 1) Q) (ws : List ℕ) : Route.OfPiece.Nears K n S ws H (2 * H + 2) Q := by
  intro F ins Z hF hl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF
  have len : Z.length ≤ 2 * H + 1 := by have := h5.length; omega
  refine ⟨build_near K { Route.spotOf n S ws F 0 with n0 := 0, n1 := (ins.toArray.size : ℤ) - 1 } (Route.OfPiece.ink Route.OfPiece.vecs ins.toArray) h3 h4 (fun z hz => ?_)
    len (by change |(0 : ℤ)| ≤ _; simp; omega) (by change |(ins.toArray.size : ℤ) - 1| ≤ _; rw [List.size_toArray, abs_le]; omega),
    build_held hK le_rfl { Route.spotOf n S ws F 0 with n0 := 0, n1 := (ins.toArray.size : ℤ) - 1 } (Route.OfPiece.ink Route.OfPiece.vecs ins.toArray) h3 h4 (fun z hz => (h5.2 z hz).2.2) len⟩
  obtain ⟨a, b, c⟩ := h5.2 z hz
  exact ⟨by rw [abs_le]; omega, c⟩

end RangeLIS.BelowHalf.Piece
