import RangeLIS.PaperText.FSmallWords

/-!
# The size of the numbers in the small pieces of `textS`

The small pieces of the text are those of the library with another store for the profiles (`Twin`: the static scores have doubled coordinates).  So the facts of the library about an installation, an event, a ticket and a wave are used, which hold for any inputs (`Ink`);
only what is about the profiles is new here.

* `ProfS n k r`: the profile `r` after at most `k` changes.  `profs_new`: the first profiles.
* `VerS`, `TktS`, `NameS`: a version after at most `k` events, a ticket that leads to one, and the version of an input after at most `k` changes.
* **`text_meter`**: the operations of a small piece keep these conditions (`Meter` of the library, `BelowHalf/SizeRoute.lean`).  `text_waves`: the interval of a change that a small piece returns.

`m` is the number of events in an epoch.  An oracle of the text has up to `twinN n` vertices, more than the `highN n` of the library; so the conditions of the library for a name are used with `lift n m` in the place of `m`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open RangeLIS.BelowHalf.Route (Kit Vecs Meter Waves Fits Start)
open RangeLIS.BelowHalf.Route.OfPiece (NameA NameQ ink names wtS)
open RangeLIS.BelowHalf.Piece (innerK pieceOps Near Held TicketIn Aged)
open RangeLIS.BelowHalf.Odds (gridN)
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock (snapOps)

/-- The number of vertices of the doubled static scores of at most `gridN n` sources and points. -/
def twinN (n : ℕ) : ℕ := 3 * gridN n * lg (4 * gridN n + 4)

theorem high_twin (n : ℕ) : highN n ≤ twinN n := Nat.mul_le_mul_left _ (DynLIS.CubeBlock.K3.lg_mono (by omega))

def lift (n m : ℕ) : ℕ := m + (twinN n - highN n)

theorem lift_eq (n m : ℕ) : (highN n : ℤ) + (lift n m : ℕ) = twinN n + m := by have := high_twin n; unfold lift; omega

/-! ### Profiles -/

/-- **A profile after at most `k` changes**: the values of its oracle, its changes, the number and the slot of its source, its ends, and the oracle. -/
structure ProfS (n k : ℕ) (r : Twin) : Prop where
  read : ∀ i v, |(snapOps.read r.snap i v).val| ≤ twinN n
  fits : r.v.Fits k (twinN n + k)
  num : r.i < gridN n
  slot : |r.x| ≤ gridN n
  ends : r.v.In (gridN n)
  box : r.snap.Box (4 * gridN n + 4)
  tree : r.snap.tree.In (twinN n)
  size : (r.snap.spots.size : ℤ) ≤ twinN n

variable {n m k : ℕ} {r : Twin}

theorem ProfS.cold (h : ProfS n k r) : r.cold.Small (twinN n) := ⟨fun i => h.read _ _, fun _ _ => by
  have := (abs_nonneg _).trans (h.read 0 0); simpa [Twin.cold, Store.Cold.points] using this⟩

theorem ProfS.more {k' : ℕ} (hk : k ≤ k') (h : ProfS n k r) : ProfS n k' r := { h with fits := h.fits.mono (by omega) (by omega) }

theorem profs_fix (h : ProfS n k r) (e : Route.Wave) : ProfS n (k + 1) (r.fix e).val := by
  have s : |BelowHalf.Piece.sign e.up| ≤ 1 := by unfold BelowHalf.Piece.sign; split_ifs <;> simp
  exact ⟨h.read, (Store.Vec.add_one h.cold le_rfl h.fits _ _ s).mono (by push_cast; omega) (by push_cast; omega), h.num, h.slot, h.ends, h.box, h.tree, h.size⟩

theorem profs_rd (h : ProfS n k r) (t : ℤ) : |(r.rd t).val| ≤ twinN n + k := Store.Vec.get_size h.cold le_rfl h.fits t

theorem static_root (n : ℕ) (hi : ℤ) (S : DynLIS.CubeBlock.K4.Snap) (i : ℕ) (p : Pt) (x : ℤ) : ((staticT n).root hi S i p x).val = ⟨S, i, x, (Store.Vec.start p.2 hi).val⟩ := by simp only [staticT, val_bind, val_pure]

/-- **The first profiles**, for any sources and points of the grid. -/
theorem profs_new {hi : ℤ} {ps Z : List Pt} (h1 : |hi| ≤ gridN n) (h2 : ps.length ≤ gridN n ∧ ∀ p ∈ ps, |p.1| ≤ gridN n ∧ |p.2| ≤ gridN n) (h3 : Z.length ≤ gridN n ∧ ∀ p ∈ Z, |p.1| ≤ gridN n ∧ |p.2| ≤ gridN n)
    {i : ℕ} {p : Pt} {x : ℤ} (hi' : i < gridN n) (hp : |p.2| ≤ gridN n) (hx : |x| ≤ gridN n) : ProfS n 0 ((staticT (gridN n)).root hi ((staticT (gridN n)).build ps Z).val i p x).val := by
  have e : ((staticT (gridN n)).build ps Z).val = (DynLIS.CubeBlock.K4.build (2 * gridN n + 1) (ps.map twoV) (Z.map twoP)).val := by simp only [staticT, val_bind, val_mapL]; rfl
  rw [e, static_root]
  have k2 : 2 * (2 * gridN n + 1) + 2 < 2 ^ lg (4 * gridN n + 4) := by have := DynLIS.CubeBlock.K3.lt_two_pow_lg (4 * gridN n + 4); omega
  have k1 : 1 ≤ lg (4 * gridN n + 4) := by
    by_contra h
    rw [show lg (4 * gridN n + 4) = 0 by omega] at k2; omega
  obtain ⟨b1, b2⟩ := DynLIS.CubeBlock.K4.build_box (n := 2 * gridN n + 1) (k := lg (4 * gridN n + 4)) (H := 2 * gridN n + 1) (src := ps.map twoV) (Z := Z.map twoP) (by push_cast; omega) (fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
      obtain ⟨a, b⟩ := h2.2 u hu
      rw [abs_le] at a b
      unfold twoV; rw [abs_le, abs_le]; dsimp only; omega
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
      obtain ⟨a, b⟩ := h3.2 u hu
      rw [abs_le] at a b
      unfold twoP; rw [abs_le, abs_le]; dsimp only; omega) k2
  rw [List.length_map, List.length_map] at b2
  have few : (ps.length + 2 * Z.length) * lg (4 * gridN n + 4) ≤ twinN n := Nat.mul_le_mul_right _ (by omega)
  have b3 : ((DynLIS.CubeBlock.K4.build (2 * gridN n + 1) (ps.map twoV) (Z.map twoP)).val.spots.size : ℤ) ≤ twinN n := by exact_mod_cast b2.trans few
  rw [show 2 * (2 * (gridN n : ℤ) + 1) + 2 = 4 * gridN n + 4 by ring] at b1
  refine ⟨fun j v => ?_, Store.Vec.start_size _ _ (by omega), hi', hx, BelowHalf.Piece.vec_in hp h1, b1, DynLIS.CubeBlock.K4.build_tree ?_ b3, b3⟩
  · obtain ⟨a, b⟩ := DynLIS.CubeBlock.K4.read_size (2 * gridN n + 1) (ps.map twoV) (Z.map twoP) j v
    exact (abs_le.2 ⟨le_trans (by have := a.trans b; omega) a, b⟩ : |_| ≤ _).trans b3
  · rw [List.length_map]
    have : ps.length ≤ (ps.length + 2 * Z.length) * lg (4 * gridN n + 4) := (show ps.length ≤ ps.length + 2 * Z.length by omega).trans (Nat.le_mul_of_pos_right _ k1)
    exact_mod_cast this.trans few

/-! ### Names, versions, tickets -/

/-- The version of an input after at most `k` changes, of at most `m`: the condition of the library. -/
abbrev NameS (n m k : ℕ) (v : NmT) : Prop := NameA (highN n) (readN n) (coordN n) (gridN n) (gridN n) (lift n m) k v

/-- The leg indices have at most this many pivots. -/
abbrev Legs (n : ℕ) : LegI → Prop := DynLIS.CubeBlock.K9.Few (2 * gridN n + 1)

/-! The insides of the indices are a parameter `K`, with a condition `L` for a leg index and `A k` for the indices after `k` events.  The proofs are for every `K`, because other kernels unfold the program `innerK` when two terms with it are compared. -/

section
variable {σs σl : Type}

/-- **A version of a small piece after at most `k` events.**  Everything but `aged` is the same for all versions since the birth of the piece. -/
structure VerV (K : BelowHalf.Piece.Inner σs σl) (L : σl → Prop) (A : ℕ → BelowHalf.Piece.Inst σs σl → BelowHalf.Piece.Geo σs σl → Prop) (env : Env) (m k : ℕ)
    (g : Route.OfPiece.Ver (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin) : Prop where
  small : BelowHalf.Piece.Small K g.q (ink twinVecs g.roots) g.s (highN env.n + (lift env.n m : ℕ)) (readN env.n) (coordN env.n)
  spot : ∃ F, g.q = Route.spotOf (gridN env.n) (Route.four env.R) env.ws F g.roots.size ∧ Fits (gridN env.n) F g.Z₀
  size : g.roots.size ≤ gridN env.n
  roots : ∀ p ∈ g.roots, |p.1| ≤ gridN env.n ∧ ProfS env.n m p.2
  near : Near (coordN env.n) g.s
  held : Held L (coordN env.n) g.s g.g
  cols : g.q.n = gridN env.n
  aged : A k g.s g.g

/-- **A ticket** that leads to a version after at most `k` events. -/
structure TktV (K : BelowHalf.Piece.Inner σs σl) (L : σl → Prop) (A : ℕ → BelowHalf.Piece.Inst σs σl → BelowHalf.Piece.Geo σs σl → Prop) (env : Env) (m k : ℕ)
    (t : Route.OfPiece.Tkt (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin (BelowHalf.Piece.Ticket σs σl)) : Prop where
  old : VerV K L A env m k t.old
  near : ∀ x ∈ t.t.ts, x.1.term.Near (coordN env.n)
  held : TicketIn L (coordN env.n) t.old.s (gridN env.n) t.t
  before : A k t.old.s t.t.g
  after : A k t.old.s t.t.g'

end

variable {env : Env}

/-- A version, for the indices of the program. -/
abbrev VerS (env : Env) (m k : ℕ) (g : VerT) : Prop := VerV innerK (Legs env.n) (Aged (gridN env.n) (gridN env.n)) env m k g

/-- A ticket, for the indices of the program. -/
abbrev TktS (env : Env) (m k : ℕ) (t : TktT) : Prop := TktV innerK (Legs env.n) (Aged (gridN env.n) (gridN env.n)) env m k t

/-- The first versions of the inputs. -/
theorem names_first {q : BelowHalf.Piece.Spot} {R : Array (ℤ × Twin)} {s : BelowHalf.Piece.Inst ShortI LegI} (hS : Near (coordN n) s) (hq : |q.b| ≤ gridN n) (hR : ∀ p ∈ R, |p.1| ≤ gridN n) :
    ∀ (is : List (ℤ × Twin)) (i : ℕ), i + is.length ≤ gridN n → ∀ v ∈ (names (pieceOps innerK) q (ink twinVecs R) s i is).val, NameS n m 0 v
  | [], i, _, v, h => by simp [names] at h
  | p :: is, i, hi, v, h => by
    rw [List.length_cons] at hi
    have low : |((ink twinVecs R).low i).val| ≤ gridN n := by
      simp only [ink, Route.OfPiece.lowS, val_bind]
      cases hr : R[(i : ℤ).toNat]? with
      | none => simp
      | some p => exact hR p (Array.mem_of_getElem? hr)
    simp only [names, val_bind, val_pure, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨⟨⟨Store.Vec.start_size _ _ (by simp), fun i N h => by simp [pieceOps, BelowHalf.Piece.name, Store.Table.start, Store.Table.get, Store.Arr.look] at h⟩, ⟨⟨by positivity, by dsimp only; omega⟩, rfl, low, BelowHalf.Piece.vec_in low hq⟩⟩, ?_⟩
      exact BelowHalf.Piece.name_sites hS (by unfold coordN; rw [abs_le]; omega)
    · exact names_first hS hq hR is (i + 1) (by omega) v h

/-- By `rfl` for an arbitrary inner program first, as `kitR_build` in the library. -/
theorem kitV_build {σs σl : Type} (K : BelowHalf.Piece.Inner σs σl) (n S : ℕ) (ws : List ℕ) (F : Route.Frame) (ins : List (ℤ × Twin)) (Z : List Pt) :
    let q := { Route.spotOf n S ws F 0 with n0 := 0, n1 := (ins.toArray.size : ℤ) - 1 }
    let r := (BelowHalf.Piece.build K q (ink twinVecs ins.toArray) Z).val
    let g := ((Route.OfPiece.kit (pieceOps K) twinVecs n S ws).build F ins Z).val
    g.1 = ⟨q, Z, ins.toArray, r.1, r.2⟩ ∧ g.2 = (names (pieceOps K) q (ink twinVecs ins.toArray) r.1 0 ins).val := ⟨rfl, rfl⟩

theorem kitW_build (env : Env) (F : Route.Frame) (ins : List (ℤ × Twin)) (Z : List Pt) :
    let q := { Route.spotOf (gridN env.n) (Route.four env.R) env.ws F 0 with n0 := 0, n1 := (ins.toArray.size : ℤ) - 1 }
    let r := (BelowHalf.Piece.build innerK q (ink twinVecs ins.toArray) Z).val
    let g := ((kitW env).build F ins Z).val
    g.1 = ⟨q, Z, ins.toArray, r.1, r.2⟩ ∧ g.2 = (names (pieceOps innerK) q (ink twinVecs ins.toArray) r.1 0 ins).val := by
  unfold kitW kitL
  exact kitV_build innerK (gridN env.n) (Route.four env.R) env.ws F ins Z

/-- **A small piece is built.** -/
theorem ver_new {F : Route.Frame} {ins : List (ℤ × Twin)} {Z : List Pt} (hF : Fits (gridN env.n) F Z) (hl : ins.length ≤ gridN env.n) (hi : ∀ p ∈ ins, |p.1| ≤ gridN env.n ∧ ProfS env.n m p.2) :
    VerS env m 0 ((kitW env).build F ins Z).val.1 ∧ ∀ v ∈ ((kitW env).build F ins Z).val.2, NameS env.n m 0 v := by
  obtain ⟨e1, e2⟩ := kitW_build env F ins Z
  rw [e1, e2]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF
  have len : Z.length ≤ 2 * gridN env.n + 1 := by have := h5.length; omega
  have mem : ∀ p ∈ ins.toArray, p ∈ ins := fun p h => by simpa using h
  have pt : ∀ z ∈ Z, |z.1| ≤ 2 * (gridN env.n : ℤ) + 2 ∧ |z.2| ≤ gridN env.n := fun z hz => by
    obtain ⟨a, b, c⟩ := h5.2 z hz; exact ⟨by rw [abs_le]; omega, c⟩
  set q : BelowHalf.Piece.Spot := { Route.spotOf (gridN env.n) (Route.four env.R) env.ws F 0 with n0 := 0, n1 := (ins.toArray.size : ℤ) - 1 } with hq
  have qx : |q.x₁ - q.x₀| ≤ (2 * gridN env.n : ℕ) := by change |F.x₁ - F.x₀| ≤ _; rw [abs_le]; push_cast; omega
  have near : Near (coordN env.n) (BelowHalf.Piece.build innerK q (ink twinVecs ins.toArray) Z).val.1 :=
    BelowHalf.Piece.build_near innerK q _ h3 h4 pt len (by change |(0 : ℤ)| ≤ _; simp; omega) (by change |(ins.toArray.size : ℤ) - 1| ≤ _; rw [List.size_toArray, abs_le]; omega)
  obtain ⟨s1, s2⟩ := BelowHalf.Piece.build_small q (ink twinVecs ins.toArray) qx h3 h4 (fun z hz => (pt z hz).2) len
  refine ⟨⟨⟨fun i t => ?_, s1, fun e he => (s2 e he).1⟩, ⟨F, rfl, h1, h2, h3, h4, h5, h6⟩, by simpa using hl, fun p hp => hi p (mem p hp), near, ?_, rfl, ?_⟩,
    names_first near h4 (fun p hp => (hi p (mem p hp)).1) ins 0 (by simpa using hl)⟩
  · rw [lift_eq]
    change |(wtS twinVecs ins.toArray i t).val| ≤ _
    simp only [wtS, val_bind, List.getElem?_toArray]
    cases hr : ins[i.toNat]? with
    | none => simp only [val_pure, abs_zero]; omega
    | some p => exact profs_rd (hi p (List.mem_of_getElem? hr)).2 t
  · exact BelowHalf.Piece.build_held (BelowHalf.Piece.innerK_reports _) le_rfl q _ h3 h4 (fun z hz => (pt z hz).2) len
  · exact BelowHalf.Piece.build_aged (H := gridN env.n) q (ink twinVecs ins.toArray) (by change |F.x₀| ≤ _; rw [abs_le]; omega) (by refine qx.trans ?_; push_cast; omega) h3 h4 pt len

end RangeLIS.PaperText.Below
