module

public import RangeLIS.BelowHalf.SizeWordsPiece

/-!
# From the clauses of `Size*.lean` to `Words`: routes, terms, the epoch
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Words

open Steps WaveLIS Frame
open scoped Scale
open Odds (gridN)
open Route (Root)

variable {env : Env} {E k : ℕ} {B : ℤ}

/-- What is asked of `B` for the parameters. -/
structure Room (env : Env) (B : ℤ) : Prop where
  big : Big env.n env.E B
  four : (Route.four env.R : ℤ) ≤ B
  ws : ∀ w ∈ env.ws, (w : ℤ) ≤ B
  X : (env.X : ℤ) ≤ B
  age : (T⟮env.R⟯ : ℤ) ≤ B
  leaf : 2 * (leafH env.n : ℤ) + 4 ≤ B ∧ 6 * (2 * (leafH env.n : ℤ) + 2) ^ 3 + 2 ≤ B
  deep : Deep (leafH env.n) (env.X + 2 * env.n + T⟮env.R⟯) env.E B
  code : ((env.X + 2 * env.n + T⟮env.R⟯ : ℕ) : ℤ) ≤ B
  bins : (env.B : ℤ) ≤ B
  part : (1 + 6 * (2 * env.n + 1) * env.n ^ 2 : ℤ) ≤ B

/-- All entries of a shelf. -/
theorem flat_leaves {H : ℤ} : ∀ (t : Store.Arr (Option ℤ)), Route.Flat H t → ∀ o ∈ t.leaves, ∀ y, o = some y → |y| ≤ H
  | .nil, _, _, h => absurd h List.not_mem_nil
  | .leaf x, f, o, h => by rw [List.mem_singleton.1 h]; exact f
  | .node l r, f, o, h => (List.mem_append.1 h).elim (flat_leaves l f.1 o) (flat_leaves r f.2 o)

variable (r : Room env B)
include r

/-! ### Routes -/

theorem strand_of (hk : k ≤ 4 * env.E + highN env.n) {s : Route.Strand Root PieceI NameI} (h : Route.StrandK (VecK env.n) (NameK env env.E) (VerG env env.E) (gridN env.n) k s) : strand B s :=
  ⟨fun c hc => by
    obtain ⟨a, b, d, e⟩ := h.1 c hc
    exact ⟨e.trans (by have := r.big.grid; omega), ver_of r.big r.four r.ws hk d, root_of r.big hk a, name_of r.big hk b⟩, root_of r.big hk h.2⟩

theorem family_of (hk : k ≤ 4 * env.E + highN env.n) {F : Route.Family Root PieceI NameI} (h : Route.FamK (VecK env.n) (NameK env env.E) (VerG env env.E) (gridN env.n) (gridN env.n) k F)
    (ha : ∀ s ∈ F.slabs, (s.age : ℤ) ≤ B) : family B F := by
  have g := r.big.grid
  have g3 := (coord_ge env.n)
  refine ⟨h.lo.trans (by omega), h.hi.trans (by omega), fun s hs => ?_, fun L hL => ⟨⟨(h.lines L hL).2.1.trans (by omega), (h.lines L hL).2.2.trans (by omega)⟩, strand_of r hk (h.lines L hL).1⟩⟩
  obtain ⟨a, b, c, d, e⟩ := h.slabs s hs
  have dp := e.depth b d
  have l := lg_self (x := (2 * (gridN env.n : ℤ)).toNat) (by omega)
  refine ⟨by rw [abs_le]; omega, by rw [abs_le]; omega, ver_of r.big r.four r.ws hk a, ha s hs, by rw [e.1, abs_le]; omega, by rw [e.2.1, abs_le]; omega, by omega, fun o ho y hy => ?_⟩
  have := flat_leaves _ e.2.2.1 o ho y hy
  omega

theorem duo_of (hk : k ≤ 4 * env.E + highN env.n) {D : Route.Duo Root PieceI NameI} (h : Route.DuoK (VecK env.n) (NameK env env.E) (VerG env env.E) (gridN env.n) (gridN env.n) k (Route.four env.R) D) :
    duo B D := by
  have f := r.four
  exact ⟨family_of r hk h.main fun s hs => by have := h.young.1 s hs; omega, fun F hF => family_of r hk (h.inner F hF) fun s hs => by have := h.young.2 F hF s hs; omega⟩

/-! ### Terms -/

theorem high_of (hk : k ≤ env.E) {A : highTerms.State} (h : HighSize env env.E k A) : high B A := by
  have g := r.big.grid; have x := r.X; have t := grid_two env.n
  refine ⟨by rw [h.X, abs_of_nonneg (by positivity)]; exact x, by rw [h.Y, abs_of_nonneg (by positivity)]; omega, fun L hL => ?_⟩
  obtain ⟨a, b⟩ := h.layers L hL
  exact ⟨duo_of r (by omega) a, duo_of r (by omega) b⟩

theorem low_of (hk : k ≤ env.E) {L : lowTerms.State} (h : LowSize env env.E k L) : low B L := by
  have g := r.big.grid; have x := r.X; have t := grid_two env.n; have e := r.big.par.2; have w := r.big.wave
  refine ⟨by rw [h.Y, abs_of_nonneg (by positivity)]; omega, by rw [h.X, abs_of_nonneg (by positivity)]; exact x, h.l.trans (by omega), h.c.trans (by omega),
    family_of r (by omega) h.runs.fwd fun s hs => by have := h.ages.1 s hs; omega, family_of r (by omega) h.runs.rot fun s hs => by have := h.ages.2 s hs; omega, fun s hs => ?_, root_of r.big (by omega) h.runs.q₀,
    fun e he => ?_, by have := h.count; omega⟩
  · obtain ⟨i, hi, e⟩ := Array.getElem_of_mem hs
    exact strand_of r (by omega) (h.runs.saved i s (by rw [Array.getElem?_eq_getElem hi, e]))
  · obtain ⟨a, b⟩ := h.log e he
    obtain ⟨c, d⟩ := h.runs.log e he
    exact ⟨b.1.trans w, b.2.trans w, a.trans (by omega), ver_of r.big r.four r.ws (by omega) c, ticket_of r.big r.four r.ws (by omega) d⟩

theorem leaf_of {N : ℕ} (hk : k ≤ env.E) {x : leafTerms.State} (h : LeafSize env N k x) : leaf B x := by
  have l := r.leaf
  have pts : ∀ {Z : List Point}, Spread (leafH env.n) Z → ∀ p ∈ Z, pt B p := fun h p hp => ⟨(h p hp).1.trans (by omega), (h p hp).2.trans (by omega)⟩
  obtain ⟨t, e, h1, h2⟩ := h.spot
  have deep : Deep (leafH env.n) x.q.n env.E B := by rw [e, leafSpot_eq]; exact r.deep
  refine ⟨?_, inst_of h.near (fun i x e => index_of deep hk (h.inside.birth i x e)) (by omega) l.2, table_of h.table (fun i G e => index_of deep hk (h.inside.geo i G e)) (by omega) l.2, pts h.base, pts h.ins, pts h.outs, le_trans (by exact_mod_cast h.age) r.age⟩
  rw [e, leafSpot_eq]
  have z : |(0 : ℤ)| ≤ B := by rw [abs_zero]; omega
  exact ⟨r.code, r.age, r.bins, r.ws, z, by rw [abs_of_nonneg (by positivity)]; exact r.X, h1.trans (by omega), h2.trans (by omega), z, z⟩

theorem tri_of (hk : k ≤ env.E) : ∀ s : (joinT leafTerms lowTerms highTerms).State, TermSize env k s → tri B s
  | .leaf _, ⟨_, a, h⟩ => leaf_of r (a.trans hk) h
  | .low _, ⟨_, a, h⟩ => low_of r (a.trans hk) h
  | .high _, ⟨_, a, h⟩ => high_of r (a.trans hk) h

/-! ### The epoch -/

theorem epoch_of (hk : k ≤ env.E) {G : epochS.State} (h : EpochSize env k G) : epoch B G := by
  have g := r.big.grid; have x := r.X; have t := grid_two env.n; have p := h.part; have c := r.part
  refine ⟨part_of _ (fun e he => ?_) fun d hd => by have := p.divs d hd; rw [abs_le]; omega, fun s hs => by obtain ⟨i, e⟩ := getD_of hs; exact tri_of r hk s (h.terms i s e)⟩
  have s := p.entries e he
  have id : e.id < G.part.entries.length := by
    have m : e.id ∈ List.range' 0 G.part.entries.length := p.nums ▸ List.mem_map_of_mem he
    simpa using m
  have cnt : ((G.part.entries.length : ℕ) : ℤ) ≤ 1 + 6 * (2 * env.n + 1) * env.n ^ 2 := by exact_mod_cast p.count
  obtain ⟨s1, s2, s3⟩ := s.within.span
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := s.mid
  refine ⟨by omega, term_of (Y := 2 * env.n) ⟨by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega⟩ (by omega), fun z hz => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := s.within.cols z hz
  exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩

end RangeLIS.BelowHalf.Words
