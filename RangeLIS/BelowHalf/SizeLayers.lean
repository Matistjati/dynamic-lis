module

public import RangeLIS.BelowHalf.SizeMain
public import RangeLIS.BelowHalf.SizeThin

/-!
# Two lengths, in every state: the layers of a high term and the breakpoints of a selector

A high term of a small piece keeps an array with one entry for each of its layers, and a node of a selector keeps an array of breakpoints. The programs count up to these lengths, so they have to fit into a word. They are not among
the numbers of `Words.state` (`SizeWords.lean`), which speaks about stored numbers and not about lengths. By a search over all conditions of a query (`Machine/`) these two are the only lengths that were missing there.

* `Piece.Layered d s`: every high term of the installation `s` has at most `d` layers. `build_layered`: an installation has it with `d = q.ws.length`, the number of random words.
* `Piece.Shape d N s`: `Layered d s`, and at most `N` breakpoints at every node of a selector (`SizeThin.lean`). No edit changes an installation.
* `VerL`, `TktL`: versions and tickets with all their numbers (`VerG`, `TktG`) and `Shape`; `layer_meter`: the small pieces of the program count right with it.
* `low_run_new`, `low_run_push`, `high_run_new`, `high_run_push`: the life of a low and of a high term, for any property of names, versions and tickets that is kept (`Meter`).

The terms, the epoch and the frame are in `SizeLayersRun.lean`. Nothing is said here about the number of random words (`numDraws`).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel

variable {σs σl : Type} {K : Inner σs σl} {q : Spot} {I : Ink} {d : ℕ}

/-- Every high term of an installation has at most `d` layers. -/
def Layered (d : ℕ) (s : Inst σs σl) : Prop := ∀ (i : ℤ) B, (s.birth.get i).val = some B → ∀ Ls, B.1 = .high Ls → Ls.size ≤ d

theorem make_layered (I : Ink) (d : ℕ) (e : Entry) : ∀ Ls, (make K q I d e).val.1 = .high Ls → Ls.size ≤ d := by
  intro Ls h
  simp only [make, val_bind, val_ite] at h
  split_ifs at h
  · simp only [val_bind, val_pure] at h
    obtain rfl : _ = Ls := by injection h
    simp [each, eachFrom_val]

theorem build_layered (K : Inner σs σl) (q : Spot) (I : Ink) (Z : List Point) : Layered q.ws.length (Piece.build K q I Z).val.1 := by
  intro id B hB
  have hB : ((fillAll (make K q I q.ws.length) (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.1
      (Table.start 0 ((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℤ)).val).val.get id).val = some B := hB
  rcases fillAll_from _ _ _ _ _ hB with ⟨e, he, rfl⟩ | h
  · exact make_layered I _ e
  · simp [Table.start, Table.get, Arr.look] at h

/-- **Both lengths**: at most `d` layers, at most `N` breakpoints. -/
structure Shape (d : ℕ) (N : ℤ) (s : Inst σs σl) : Prop where
  layers : Layered d s
  thin : ShapeThin N s

end RangeLIS.BelowHalf.Piece

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS

/-- `Meter` with one more property of versions and tickets, which no edit changes. -/
theorem Meter.keep {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {H : ℤ} {r₀ m : ℕ} (M : Meter K P N G T H r₀ m)
    {S : γ → Prop} {U : τ → Prop} (e : ∀ {g} z up, S g → S (K.edit g z up).val.1 ∧ U (K.edit g z up).val.2) (b : ∀ F ins Z, Fits H F Z → ins.length ≤ r₀ → S (K.build F ins Z).val.1) :
    Meter K P N (fun k g => G k g ∧ S g) (fun k t => T k t ∧ U t) H r₀ m where
  moreP := M.moreP
  moreN := M.moreN
  moreG h g := ⟨M.moreG h g.1, g.2⟩
  moreT h t := ⟨M.moreT h t.1, t.2⟩
  fix := M.fix
  shift e hg hv := M.shift e hg.1 hv
  apply ht hv := M.apply ht.1 hv
  edit z up hg := ⟨⟨(M.edit z up hg.1).1, (e z up hg.2).1⟩, (M.edit z up hg.1).2, (e z up hg.2).2⟩
  build F ins Z hF hl hi := ⟨⟨(M.build F ins Z hF hl hi).1, b F ins Z hF hl⟩, (M.build F ins Z hF hl hi).2⟩

end RangeLIS.BelowHalf.Route

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps WaveLIS Route
open DynLIS.CubeOuter (lg)
open Odds (gridN)
open Scale (side)
open Piece (Layered Shape build_layered installed_thin innerK)

variable {env : Env} {m k : ℕ}

/-- A version of a small piece, with its lengths. -/
def VerL (env : Env) (m k : ℕ) (g : PieceI) : Prop := VerG env m k g ∧ Shape env.ws.length (4 * gridN env.n + 7) g.s

/-- A ticket, with the lengths. -/
def TktL (env : Env) (m k : ℕ) (t : TicketI) : Prop := TktG env m k t ∧ Shape env.ws.length (4 * gridN env.n + 7) t.old.s

/-- A new version. -/
theorem kit_shape (env : Env) (F : Route.Frame) (ins : List (ℤ × Root)) (Z : List Point) (h : Fits (gridN env.n) F Z) (hl : ins.length ≤ gridN env.n) :
    Shape env.ws.length (4 * gridN env.n + 7) ((kitS env).build F ins Z).val.1.s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [(kitS_build env F ins Z).1]
  exact ⟨build_layered innerK _ _ _, installed_thin innerK { Route.spotOf (gridN env.n) (four env.R) env.ws F 0 with n0 := 0, n1 := (ins.toArray.size : ℤ) - 1 } (Route.OfPiece.ink Route.OfPiece.vecs ins.toArray) (Z := Z)
    h3 h4 (fun z hz => by obtain ⟨a, b, c⟩ := h5.2 z hz; exact ⟨by rw [abs_le] at *; omega, c⟩) (by have := h5.length; omega) (by change |(0 : ℤ)| ≤ _; simp; omega)
    (by change |(ins.toArray.size : ℤ) - 1| ≤ _; rw [abs_le, List.size_toArray]; omega)⟩

/-- **The small pieces of the program count right**, also with the lengths. -/
theorem layer_meter (env : Env) (m : ℕ) : Meter (kitS env) (VecK env.n) (NameK env m) (VerL env m) (TktL env m) (gridN env.n) (gridN env.n) m :=
  (term_meter env m).keep (S := fun g => Shape env.ws.length (4 * gridN env.n + 7) g.s) (U := fun t => Shape env.ws.length (4 * gridN env.n + 7) t.old.s) (fun _ _ h => ⟨h, h⟩) (kit_shape env)

/-! ### The three kinds of terms, for any property of names, versions and tickets that is kept -/

section Kinds

variable {N : ℕ → NameI → Prop} {G : ℕ → PieceI → Prop} {Tk : ℕ → TicketI → Prop} (M : Meter (kitS env) (VecK env.n) N G Tk (gridN env.n) (gridN env.n) m)

/-- A low term. -/
abbrev LowRun (env : Env) (N : ℕ → NameI → Prop) (G : ℕ → PieceI → Prop) (Tk : ℕ → TicketI → Prop) (m k : ℕ) (L : lowTerms.State) : Prop :=
  LowK (VecK env.n) N G Tk (gridN env.n) (gridN env.n) (highN env.n + m) m k L ∧ L.X = env.X ∧ L.Y = 2 * env.n

/-- A high term. -/
abbrev HighRun (env : Env) (N : ℕ → NameI → Prop) (G : ℕ → PieceI → Prop) (k : ℕ) (A : highTerms.State) : Prop :=
  HighK (VecK env.n) N G (gridN env.n) (gridN env.n) k (four env.R) env.X (2 * env.n) A

include M

theorem low_run_new (hW : env.Wide) {e : Entry} (he : Within env e) (hh : 0 ≤ e.term.h ∧ e.term.h ≤ 2 * env.n) : LowRun env N G Tk m 0 (lowTerms.build env e).val := by
  have g := grid_two env.n
  have x := hW.X
  obtain ⟨s1, s2, s3⟩ := he.span
  have box : InBox (gridN env.n) 0 env.X e.pts := ⟨he.sorted, fun z hz => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.cols z hz; exact ⟨a1.le, a2, by rw [abs_le]; omega⟩⟩
  have few : e.pts.length ≤ gridN env.n := by have := box.length; omega
  have site : Site (gridN env.n) env.X (2 * env.n) e.pts := ⟨by omega, by positivity, box, fun z hz => by
    obtain ⟨-, a3, a4⟩ := he.cols z hz; rw [abs_le]; omega⟩
  have one : ∀ {y : ℤ}, |y| ≤ gridN env.n → Heads (gridN env.n) (gridN env.n) [((0 : ℤ), y)] := fun h => ⟨by simp only [List.length_singleton]; omega, fun p hp => by
    obtain rfl := List.mem_singleton.1 hp; exact ⟨by simp, h⟩⟩
  have all : Heads (gridN env.n) (gridN env.n) e.pts := ⟨few, fun z hz => by obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.cols z hz; rw [abs_le, abs_le]; omega⟩
  have l0 : |e.term.l| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have w0 : |e.term.w| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have c0 : |e.term.h| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have c1 : |2 * (env.n : ℤ) - e.term.h| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have l1 : |2 * (env.n : ℤ) - e.term.l| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have turned : Heads (gridN env.n) (gridN env.n) (turnS env.X (2 * env.n) (e.pts.filter fun z => decide (z.2 ≤ e.term.h))).val := by
    have t := turn_box (X := env.X) (Y := 2 * env.n) (box.sub (List.filter_sublist (p := fun z => decide (z.2 ≤ e.term.h)))) fun z hz => site.turned z (List.mem_filter.1 hz).1
    refine ⟨?_, fun p hp => ?_⟩
    · rw [(turnS_spec _ _ _).1]
      simp only [turn, List.length_reverse, List.length_map]
      exact (List.length_filter_le _ _).trans few
    · obtain ⟨a, b, c⟩ := t.2 p hp; exact ⟨by rw [abs_le]; omega, c⟩
  have st : LowStart (VecK env.n) (gridN env.n) (startS env) env.X (2 * env.n) e.term.l e.term.h e.term.w e.pts := ⟨starts env _ _ _ w0 (one l0) all, starts env _ _ _ l1 (one c1) turned⟩
  exact low_life M (Y := highN env.n + m) (fun t h => vec_top t h) (four env.R) (three env.R) env.P st site l0 w0 c1 l1 (by omega : 1 ≤ gridN env.n) (by omega) [] (by simp) (Nat.zero_le m)

theorem low_run_push {L : lowTerms.State} (h : LowRun env N G Tk m k L) (hk : k + 1 ≤ m) {z : Point} (hz : 0 < z.2 ∧ z.2 ≤ 2 * env.n) (up : Bool) :
    LowRun env N G Tk m (k + 1) (lowTerms.edit env L z up).val := by
  have g := grid_two env.n
  obtain ⟨a1, a2, -⟩ := push_plain (K := kitS env) (four env.R) (three env.R) L z up
  exact ⟨push_low M (fun t h => vec_top t h) hk (four env.R) (three env.R) h.1 (by rw [abs_le]; omega) (by rw [h.2.1, h.2.2]; simp only [turnP]; rw [abs_le]; omega) up, a1.trans h.2.1, a2.trans h.2.2⟩

theorem high_run_new (hW : env.Wide) {e : Entry} (he : Within env e) : HighRun env N G 0 (highTerms.build env e).val := by
  have g := grid_two env.n
  have x := hW.X
  obtain ⟨s1, s2, s3⟩ := he.span
  have box : InBox (gridN env.n) 0 env.X e.pts := ⟨he.sorted, fun z hz => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.cols z hz; exact ⟨a1.le, a2, by rw [abs_le]; omega⟩⟩
  have few : e.pts.length ≤ gridN env.n := by have := box.length; omega
  refine high_new M (starts env) (four_pos hW.R) env.R env.P ⟨by omega, by positivity, box, fun z hz => ?_⟩ (by omega) few (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    (by rw [abs_le]; omega) (by rw [abs_le]; omega) fun ps hp => ?_
  · obtain ⟨-, a3, a4⟩ := he.cols z hz; rw [abs_le]; omega
  · rw [(layersS_spec he.sorted _).2] at hp
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hp
    have mem := fun (p : Point) (h : p ∈ layer env.B (DynLIS.lis (e.pts.map Prod.snd)) e.pts (1 + w % DynLIS.lis (e.pts.map Prod.snd))) => (mem_layer.1 h).2.1
    refine ⟨(layer_anti he.sorted _).imp fun h => h.1, ⟨?_, fun p h => ?_⟩, fun p h => ?_⟩
    · unfold layer
      split_ifs
      · rw [List.length_reverse]; exact (List.length_filter_le _ _).trans few
      · exact Nat.zero_le _
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.cols p (mem p h); rw [abs_le, abs_le]; omega
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.cols p (mem p h); rw [abs_le, abs_le]; omega

theorem high_run_push (hW : env.Wide) {A : highTerms.State} (h : HighRun env N G k A) (hk : k + 1 ≤ m) {z : Point} (hz : 0 < z.2 ∧ z.2 ≤ 2 * env.n) (up : Bool) :
    HighRun env N G (k + 1) (highTerms.edit env A z up).val :=
  high_push M (four_pos hW.R) h hk ⟨by have := grid_two env.n; rw [abs_le]; omega, by have := grid_two env.n; simp only [turnP]; rw [abs_le]; omega⟩ up

end Kinds

end RangeLIS.BelowHalf.Frame
