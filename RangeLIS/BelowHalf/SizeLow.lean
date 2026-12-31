module

public import RangeLIS.BelowHalf.PieceKitDefs
public import RangeLIS.BelowHalf.SizeName
public import RangeLIS.BelowHalf.SizeRoute

/-!
# The size of the numbers in routes, captures and replays of the final program

* **`push_low`**, **`ask_low`**: a low term after `k ≤ m` phases: vectors and names have at most `k` changes, the strands of a capture at most `m + Y`, and the private copy of a query at most
  `3 m + Y`, if no vector ever has a value above `Y`.
* **`kit_meter`**: the small piece of the final program with the vectors `rootVecs` satisfies `Meter`. The hypothesis `Placed` is about installations only: the readings of the imported indices at
  the installation are at most `M₀`, and the coordinates of the terms at most `X` (by reading).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS Store

section Low

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {m k Y r₀ : ℕ} {H : ℤ}

/-- A low term after `k` phases. -/
structure LowK (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (T : ℕ → τ → Prop) (H : ℤ) (r₀ Y m k : ℕ) (L : Low ρ γ τ ν) : Prop where
  fwd : FamK P N G H r₀ k L.fwd
  rot : FamK P N G H r₀ k L.rot
  q₀ : P m L.q₀
  saved : ∀ (i : ℕ) (s : Strand ρ γ ν), L.saved[i]? = some s → StrandK P N G H (m + Y) s
  log : ∀ E ∈ L.log, G k E.ver ∧ T k E.tkt
  len : L.log.length ≤ k

variable (M : Meter K P N G T H r₀ m) (hY : ∀ {r} t, P m r → (K.rd r t).val ≤ Y)
include M hY

theorem capture_low (hk : k ≤ m) (d : ℕ) {L : Low ρ γ τ ν} (h : LowK P N G T H r₀ Y m k L) : LowK P N G T H r₀ Y m k (L.capture K d).val := by
  have f := renewal_count M h.fwd hk ((d + 1) / 2)
  simp only [Low.capture, val_bind]
  generalize (L.fwd.refresh K ((d + 1) / 2)).val = F' at f
  split
  · rename_i F Fs B Bs h1 h2
    have hB := h.rot.lines B (by rw [h2]; exact List.mem_cons_self)
    have hF := f.lines F (by rw [h1]; exact List.mem_cons_self)
    have v := hY (L.Y - L.l) (M.moreP hk hB.1.2)
    refine ⟨f, h.rot, M.moreP hk hB.1.2, fun i s hs => ?_, by simp, by simp⟩
    simp only [val_bind, val_pure, val_toArrayL, List.getElem?_toArray] at hs
    exact (sweep_count M _ _ _ _ k _ hF.1 s (List.mem_of_getElem? hs)).more M (by omega)
  · exact h

/-- **One phase at a low term.** -/
theorem push_low (hk : k + 1 ≤ m) (d D : ℕ) {L : Low ρ γ τ ν} (h : LowK P N G T H r₀ Y m k L) {z : Point} (hz : |z.2| ≤ H)
    (hz' : |(turnP L.X L.Y z).2| ≤ H) (up : Bool) : LowK P N G T H r₀ Y m (k + 1) (L.push K d D z up).val := by
  have more : ∀ {F : Family ρ γ ν}, FamK P N G H r₀ k F → FamK P N G H r₀ (k + 1) F := fun h => h.more M (Nat.le_succ k)
  obtain ⟨e1, e2⟩ := edit_count M h.fwd hz up []
  have log := fun E hE => And.imp (M.moreG (Nat.le_succ k)) (M.moreT (Nat.le_succ k)) (h.log E hE)
  have hr := push_count M h.rot hk d hz' up []
  -- the part after the first line, for any second family with one more change
  have rest : ∀ b : Family ρ γ ν × List Wave, FamK P N G H r₀ (k + 1) b.1 → LowK P N G T H r₀ Y m (k + 1) (do
      let f ← L.fwd.edit K z up []
      match f.2.1 with
      | none => return L
      | some e =>
        let L' := { L with fwd := f.1, rot := b.1, log := ⟨Low.turnsW L.Y L.l L.c b.2, z.1, e.1, e.2⟩ :: L.log, count := L.count + 1 }
        if D ≤ L.count + 1 then L'.capture K d else return L' : Steps (Low ρ γ τ ν)).val := by
    intro b hb
    simp only [val_bind]
    cases he : (L.fwd.edit K z up []).val.2.1 with
    | none => exact ⟨more h.fwd, more h.rot, h.q₀, h.saved, log, h.len.trans (Nat.le_succ k)⟩
    | some e =>
      have new : LowK P N G T H r₀ Y m (k + 1) { L with fwd := (L.fwd.edit K z up []).val.1, rot := b.1, log := ⟨Low.turnsW L.Y L.l L.c b.2, z.1, e.1, e.2⟩ :: L.log, count := L.count + 1 } :=
        ⟨e1, hb, h.q₀, h.saved, fun E hE => by
          rcases List.mem_cons.1 hE with rfl | hE
          · exact e2 e he
          · exact log E hE, by simp only [List.length_cons]; have := h.len; omega⟩
      simp only [val_ite]
      split_ifs
      · exact capture_low M hY hk d new
      · exact new
  by_cases hc : z.2 ≤ L.c
  · have := rest _ hr
    unfold Low.push; rw [if_pos hc]; exact this
  · have := rest (L.rot, []) (more h.rot)
    unfold Low.push; rw [if_neg hc]; exact this

omit hY in
/-- **The private copy of a query.** -/
theorem ask_low (hk : k ≤ m) {L : Low ρ γ τ ν} (h : LowK P N G T H r₀ Y m k L) (i : ℤ) {j : ℕ} {s : Strand ρ γ ν} (hs : L.saved[j]? = some s) :
    StrandK P N G H (3 * m + Y) (replay K L.l i L.log s).val :=
  (replay_count M L.l i L.log s (fun E hE => (h.log E hE).imp (M.moreG (by omega)) (M.moreT (by omega))) (h.saved j s hs)).more M (by have := h.len; omega)

end Low

/-! ### The vectors of the final program -/

/-- The oracle has at most `N₀` vertices, and the store has had at most `k` changes. -/
def RootK (N₀ : ℤ) (k : ℕ) (r : Root) : Prop := (∀ i v, |(DynLIS.CubeBlock.snapOps.read r.snap i v).val| ≤ N₀) ∧ r.v.Fits k (N₀ + k)

variable {N₀ : ℤ} {k : ℕ} {r : Root}

theorem RootK.cold (h : RootK N₀ k r) : r.cold.Small N₀ := ⟨fun i => h.1 _ _, fun _ _ => by
  have := (abs_nonneg _).trans (h.1 0 0); simpa [Root.cold, Cold.points] using this⟩

theorem root_fix (h : RootK N₀ k r) (e : Wave) : RootK N₀ (k + 1) (r.fix e).val := by
  have s : |Piece.sign e.up| ≤ 1 := by unfold Piece.sign; split_ifs <;> simp
  exact ⟨h.1, (Vec.add_one h.cold le_rfl h.2 _ _ s).mono (by push_cast; omega) (by push_cast; omega)⟩

theorem root_rd (h : RootK N₀ k r) (t : ℤ) : |(r.rd t).val| ≤ N₀ + k := Vec.get_size h.cold le_rfl h.2 t

/-- **The first vectors**, from the oracle of any sources and points. -/
theorem root_new (n : ℕ) (ps Z : List Point) (hi : ℤ) (i : ℕ) (p : Point) (x : ℤ) :
    RootK (DynLIS.CubeBlock.K4.build n ps Z).val.spots.size 0 ((snapFrom n).root hi ((snapFrom n).build ps Z).val i p x).val := by
  refine ⟨fun i v => ?_, Vec.start_size _ _ (by simp)⟩
  obtain ⟨a, b⟩ := DynLIS.CubeBlock.K4.read_size n ps Z i v
  exact abs_le.2 ⟨le_trans (by have := a.trans b; omega) a, b⟩

/-! ### The small piece of the final program -/

namespace OfPiece

open Piece (Spot Small Name BirthSmall pieceOps Inst)

variable {σs σl : Type} {K : Piece.Inner σs σl} {n S : ℕ} {ws : List ℕ} {W M₀ X : ℤ} {m : ℕ}

/-- The programs of `rootVecs` (`SnapStart.lean`). -/
abbrev vecs : Vecs Root := ⟨Root.rd, Root.fix⟩

/-- The small piece with the vectors of the routes. -/
abbrev kitR (K : Piece.Inner σs σl) (n S : ℕ) (ws : List ℕ) : Kit Root (Ver (Inst σs σl) (Piece.Geo σs σl) Root) (Tkt (Inst σs σl) (Piece.Geo σs σl) Root (Piece.Ticket σs σl)) (Nm Name) :=
  kit (pieceOps K) vecs n S ws

def VerS (K : Piece.Inner σs σl) (W M₀ X : ℤ) (g : Ver (Inst σs σl) (Piece.Geo σs σl) Root) : Prop := Small K g.q (ink vecs g.roots) g.s W M₀ X

/-- What is asked of the installations: `M₀` bounds the readings of the new indices, `X` the coordinates. -/
def Placed (K : Piece.Inner σs σl) (n S : ℕ) (ws : List ℕ) (H M₀ X : ℤ) : Prop := ∀ (F : Frame) (ins : List (ℤ × Root)) (Z : List Point), Fits H F Z →
  let g := ((kitR K n S ws).build F ins Z).val.1; (∀ (id : ℕ) B, (g.s.birth.get id).val = some B → BirthSmall K g.q B M₀ X) ∧ ∀ e ∈ g.s.p.entries, e.term.Near X

theorem names_new (O : Piece.PieceOps (Inst σs σl) (Piece.Geo σs σl) (Piece.Ticket σs σl) Name) (hO : O.name = Piece.name) (q : Spot) (I : Piece.Ink) (s : Inst σs σl) :
    ∀ (is : List (ℤ × Root)) (i : ℕ), ∀ v ∈ (names O q I s i is).val, v.v.After W M₀ X 0
  | [], i, v, h => by simp [names] at h
  | _ :: is, i, v, h => by
    simp only [names, val_bind, val_pure, List.mem_cons] at h
    rcases h with rfl | h
    · dsimp only; rw [hO]
      exact ⟨Vec.start_size _ _ (by simp), fun i N h => by simp [Piece.name, Table.start, Table.get, Arr.look] at h⟩
    · exact names_new O hO q I s is (i + 1) v h

theorem editAll_mem (q : Spot) (s : Inst σs σl) (g : Piece.Geo σs σl) (z : Point) (up : Bool) : ∀ (es : List RangeLIS.BelowHalf.Entry) (g' : Piece.Geo σs σl),
    ∀ x ∈ (Piece.editAll K q s g z up es g').val.2, x.1 ∈ es
  | [], g', x, h => by simp [Piece.editAll] at h
  | e :: es, g', x, h => by
    simp only [Piece.editAll, val_bind] at h
    split at h
    · simp only [val_bind, val_pure, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (editAll_mem q s g z up es _ x h)
    · exact List.mem_cons_of_mem _ (editAll_mem q s g z up es _ x h)

/-- **The small piece of the final program counts right.** `N₀` bounds the readings of the oracles. -/
theorem kit_meter {σs σl : Type} {K : Piece.Inner σs σl} {n S : ℕ} {ws : List ℕ} {H M₀ X : ℤ} (hP : Placed K n S ws H M₀ X) (h0 : 0 ≤ N₀) (r₀ m : ℕ) :
    Meter (kitR K n S ws) (RootK N₀) (fun k (v : Nm Name) => v.v.After (N₀ + m) M₀ X k) (fun _ => VerS K (N₀ + m) M₀ X)
      (fun _ (t : Tkt (Inst σs σl) (Piece.Geo σs σl) Root (Piece.Ticket σs σl)) => VerS K (N₀ + m) M₀ X t.old ∧ ∀ x ∈ t.t.ts, x.1.term.Near X) H r₀ m where
  moreP h r := ⟨r.1, r.2.mono (by omega) (by omega)⟩
  moreN h v := ⟨v.b.mono (by omega) (by omega), fun i N e => (v.t i N e).mono h⟩
  moreG _ h := h
  moreT _ h := h
  fix e h := root_fix h e
  shift e hg hv := Piece.shift_size hg hv _ e.up e.lo e.hi
  apply ht hv := Piece.apply_size ht.1 hv _ ht.2
  edit {_ g} z up hg := ⟨hg, hg, fun x hx => hg.term _ (by
    have := editAll_mem (K := K) g.q g.s g.g z up _ _ x hx
    exact Piece.near_entries z.2 g.s.p _ (by simp only [incidentS, val_bind, val_filterL] at this; exact List.mem_of_mem_filter this))⟩
  build F ins Z hF _ hi := by
    obtain ⟨a, b⟩ := hP F ins Z hF
    refine ⟨⟨fun i t => ?_, a, b⟩, names_new _ rfl _ _ _ _ _⟩
    change |(wtS vecs ins.toArray i t).val| ≤ N₀ + m
    simp only [wtS, val_bind, List.getElem?_toArray]
    cases hr : ins[i.toNat]? with
    | none => simp only [val_pure, abs_zero]; omega
    | some p => exact root_rd (hi p (List.mem_of_getElem? hr)).2 t

end OfPiece

end RangeLIS.BelowHalf.Route
