import RangeLIS.PaperText.FTimeDefs

/-!
# One event for one source: value and steps of `passT`

`CellSim`: a cell is right for the points `P` if it has the present version of its piece, the profile at its left cut, and a version of this input.
`passT_spec`: one event makes all cells of a path right for the points after it, and returns the change of the profile behind the last piece.
Its steps are bounded by the number of the pieces of the path that contain the slot or lie to the right of it: this is where `Π_c` comes from.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame thru)
open RangeLIS.BelowHalf (strip)
open RouteData (meets)

variable {ρ γ τ ν : Type} {r : ℕ} {P : Finset Pt} {v : Pt} {e : Ev}

/-! ### The pieces of a path from its end -/

/-- The slabs of a path, the last one first: they lie one behind the other from the cut `b` down to `v`. -/
def Back (v : ℤ) : ℤ → List (ℤ × ℤ) → Prop
  | b, [] => v = b
  | b, L :: Ls => L.2 = b ∧ L.1 < L.2 ∧ Back v L.1 Ls

theorem back_snoc {b : ℤ} {L : ℤ × ℤ} (hL : L.1 < L.2) : ∀ {Ls : List (ℤ × ℤ)} {X : ℤ}, X = b → Back L.2 X Ls → Back L.1 X (Ls ++ [L])
  | [], _, _, h => ⟨h, hL, rfl⟩
  | _ :: _, _, _, h => ⟨h.1, h.2.1, back_snoc hL rfl h.2.2⟩

theorem back_of_path {S : ℕ} {X : ℤ} : ∀ {Ls : List (ℤ × ℤ)} {a : ℤ}, PathOk S X a Ls → Back a X Ls.reverse
  | [], _, h => h
  | L :: Ls, a, h => by
    obtain ⟨rfl, h2, -, h4⟩ := h
    rw [List.reverse_cons]
    exact back_snoc h2 rfl (back_of_path h4)

theorem back_le {v : ℤ} : ∀ {Ls : List (ℤ × ℤ)} {b : ℤ}, Back v b Ls → v ≤ b
  | [], _, h => le_of_eq h
  | _ :: _, _, h => by have := back_le h.2.2; have := h.1; have := h.2.1; omega

theorem back_right {v : ℤ} : ∀ {Ls : List (ℤ × ℤ)} {b : ℤ}, Back v b Ls → ∀ L ∈ Ls, v ≤ L.1 ∧ L.1 < L.2 ∧ L.2 ≤ b
  | [], _, _, _, h => absurd h List.not_mem_nil
  | M :: Ls, b, h, L, hL => by
    have := h.1; have := h.2.1
    rcases List.mem_cons.1 hL with rfl | hL
    · exact ⟨back_le h.2.2, h.2.1, h.1.le⟩
    · have := back_right h.2.2 L hL; omega

/-! ### Frames and lists of points -/

namespace RouteData
variable (D : RouteData r)

def frame (L : ℤ × ℤ) : Frame := ⟨L.1, L.2, D.xm, D.xp⟩

/-- The points of the slab `L` with heights in the range, by slots. -/
noncomputable def lst (L : ℤ × ℤ) (P : Finset Pt) : List Pt := (D.piece (fun _ => ∅) L).list P

variable {D}

theorem lst_off (he : e.Ok P) {L : ℤ × ℤ} (h : ¬ (meets e L ∧ D.inRange e)) : D.lst L (e.app P) = D.lst L P := by
  have k : btw (e.app P) (L.1, D.xm) (L.2, D.xp) = btw P (L.1, D.xm) (L.2, D.xp) := by
    ext c
    rw [mem_btw, mem_btw]
    refine and_congr_left fun hc => ?_
    have ne : c ≠ e.c := by
      rintro rfl
      exact h ⟨⟨hc.1.1, hc.2.1⟩, hc.1.2, hc.2.2⟩
    unfold Ev.app
    split_ifs
    · rw [mem_insert]; exact ⟨fun h => h.resolve_left ne, .inr⟩
    · rw [mem_erase]; exact ⟨fun h => h.2, fun h => ⟨ne, h⟩⟩
  unfold lst Piece.list
  exact congrArg pl k

theorem strip_lst (hP : OneEach P) {L : ℤ × ℤ} {x z : ℤ} (h1 : D.xm ≤ x) (h2 : z ≤ D.xp) :
    strip (D.lst L P) L.1 L.2 x z = tr P L.1 L.2 x z := Piece.strip_list (pc := D.piece (fun _ => ∅) L) hP h1 h2

/-- (profile-step) in the words of the library. -/
theorem thru_prof (hP : OneEach P) {L : ℤ × ℤ} (h1 : v.1 ≤ L.1) (h2 : L.1 ≤ L.2) (h3 : D.xm ≤ v.2) {j : ℤ} (j1 : v.2 ≤ j) (j2 : j ≤ D.xp) :
    thru (strip (D.lst L P) L.1 L.2) v.2 (prof P v L.1) j = prof P v L.2 j := by
  have a := BelowHalf.Route.OfPiece.out_thru ((D.piece (fun _ => ∅) L).spot 0 0 (fun _ : Fin 0 => 0)) (D.lst L P) (prof P v L.1) j1
  have b := (Piece.out_iff (pc := D.piece (fun _ => ∅) L) (χ := fun _ : Fin 0 => 0) (n := 0) (K := 0) hP h3 j2 _).1 a
  have c := eq_profile_step hP h1 h2 j1
  exact (WithBot.coe_inj.1 (c.trans b)).symm

end RouteData

/-! ### Cells -/

/-- The cell `c` of the piece `L` is right for the source `v` and the points `P`; `vs L` is the present version of the piece. -/
structure CellSim (D : RouteData r) (V : KitInv ρ γ τ ν) (P : Finset Pt) (vs : ℤ × ℤ → γ) (v : Pt) (L : ℤ × ℤ) (c : TCell ρ γ ν) : Prop where
  slab : c.a = L.1 ∧ c.b = L.2
  ver : c.ver = vs L
  inp : V.vec c.inp v.2 D.xp (prof P v L.1)
  name : V.name (vs L) (D.lst L P) c.name v.2 (prof P v L.1)

theorem prof_off (he : e.Ok P) {a : ℤ} (h : a < e.c.1) : prof (e.app P) v a = prof P v a := by
  funext s; unfold prof
  rw [ch_event he fun k => absurd (k.2.1 : e.c.1 ≤ a) (not_le.2 h)]

/-- The ticket of the piece `L` in the list. -/
theorem findT_spec {vs' : ℤ × ℤ → γ} {tk : ℤ × ℤ → τ} : ∀ (Ms : List (ℤ × ℤ)) {L : ℤ × ℤ}, L ∈ Ms →
    let r := findT L.1 L.2 (Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩); r.val = some ⟨L.1, L.2, vs' L, tk L⟩ ∧ r.cost ≤ Ms.length + 1
  | [], _, h => absurd h List.not_mem_nil
  | M :: Ms, L, h => by
    intro r
    by_cases c : M.1 = L.1 ∧ M.2 = L.2
    · have : M = L := Prod.ext c.1 c.2
      subst this
      simp [r, findT]
    · have hL : L ∈ Ms := by
        rcases List.mem_cons.1 h with rfl | h
        · exact absurd ⟨rfl, rfl⟩ c
        · exact h
      obtain ⟨h1, h2⟩ := findT_spec (vs' := vs') (tk := tk) Ms hL
      simp only [r, List.map_cons, findT, val_bind, cost_bind, val_ite, cost_ite, ite_eq_right c, cost_tick, List.length_cons]
      exact ⟨h1, by omega⟩

variable {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Pt → List Pt → Prop} {n κ : ℕ} {D : RouteData r} {vs vs' : ℤ × ℤ → γ} {tk : ℤ × ℤ → τ}

/-- What the first line of `Route` gives: old and new versions of the pieces, and the tickets. -/
structure Moved (D : RouteData r) (V : KitInv ρ γ τ ν) (P : Finset Pt) (e : Ev) (vs vs' : ℤ × ℤ → γ) (tk : ℤ × ℤ → τ) (L : ℤ × ℤ) : Prop where
  old : ∃ k, V.geo (vs L) (D.frame L) (D.lst L P) k
  off : ¬ meets e L → vs' L = vs L
  new : meets e L → (∃ k, V.geo (vs' L) (D.frame L) (D.lst L (e.app P)) k) ∧ V.tick (tk L) (vs L) (D.lst L P) (vs' L) (D.lst L (e.app P))

theorem wave_at_none {w : Wave} (h : ¬ w.lo ≤ w.hi) (t : ℤ) : w.at t = 0 := by
  unfold Wave.at; exact ite_eq_right fun k => h (k.1.trans k.2)

/-- **One event for one source to the left of the slot.** -/
theorem passT_spec (G : K.Good V cov n D.S κ) (hP : OneEach P) (he : e.Ok P) (hv : D.xm ≤ v.2) {Ms : List (ℤ × ℤ)} :
    ∀ {Ls : List (ℤ × ℤ)} {cs : List (TCell ρ γ ν)} {b : ℤ}, Back v.1 b Ls → v.1 < e.c.1 → e.c.1 ≤ b → List.Forall₂ (CellSim D V P vs v) Ls cs →
    (∀ L ∈ Ls, Moved D V P e vs vs' tk L ∧ (meets e L → L ∈ Ms)) →
    let r := passT K e.c.1 (Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩) cs
    List.Forall₂ (CellSim D V (e.app P) vs' v) Ls r.val.1 ∧ (∀ j, v.2 ≤ j → j ≤ D.xp → prof (e.app P) v b j = prof P v b j + r.val.2.at j) ∧
      r.cost ≤ (2 * κ + 1) * (Ls.filter fun L => e.c.1 ≤ L.2).length + Ms.length + 1
  | [], _, b, hb, h1, h2, _, _ => absurd (h1.trans_le h2) (by rw [show v.1 = b from hb]; exact lt_irrefl _)
  | L :: Ls, _, b, hb, h1, h2, .cons hc hcs, hM => by
    rename_i c cs
    obtain ⟨rfl, hL, hb⟩ := hb
    have hP' := Ev.one_app hP he
    obtain ⟨hm, hMs⟩ := hM L List.mem_cons_self
    obtain ⟨k, hk⟩ := hm.old
    have va := back_le hb
    have cnt : ((L :: Ls).filter fun L => e.c.1 ≤ L.2).length = (Ls.filter fun L => e.c.1 ≤ L.2).length + 1 := by
      rw [List.filter_cons_of_pos (by simpa using h2)]; rfl
    intro r
    by_cases hx : L.1 < e.c.1
    · -- the piece of `c*`
      have me : meets e L := ⟨hx, h2⟩
      obtain ⟨⟨k', hk'⟩, ht⟩ := hm.new me
      obtain ⟨f1, f2⟩ := findT_spec (vs' := vs') (tk := tk) Ms (hMs me)
      obtain ⟨⟨a1, a2⟩, a3⟩ := G.apply hk hk' ht hc.name
      have er : r = passT K e.c.1 (Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩) (c :: cs) := rfl
      simp only [passT, hc.slab.1, hc.slab.2, ite_eq_left hx] at er
      have ev : r.val = (⟨L.1, L.2, vs' L, c.inp, (K.apply (tk L) c.name).val.1⟩ :: cs, (K.apply (tk L) c.name).val.2) := by
        rw [er]; simp only [val_bind, f1, val_pure]
      have ec : r.cost ≤ Ms.length + 2 + κ := by
        rw [er]; simp only [val_bind, cost_bind, f1, cost_tick, cost_pure]; omega
      rw [ev]
      have p0 := prof_off (v := v) he hx
      refine ⟨.cons ⟨⟨rfl, rfl⟩, rfl, by rw [p0]; exact hc.inp, by rw [p0]; exact a1⟩ ?_, fun j j1 j2 => ?_, ?_⟩
      · have : ∀ {Ls : List (ℤ × ℤ)} {cs : List (TCell ρ γ ν)}, (∀ M ∈ Ls, Moved D V P e vs vs' tk M ∧ M.2 ≤ L.1 ∧ M.1 < M.2) →
            List.Forall₂ (CellSim D V P vs v) Ls cs → List.Forall₂ (CellSim D V (e.app P) vs' v) Ls cs := by
          intro Ls cs hh H
          induction H with
          | nil => exact .nil
          | cons h t ih =>
            rename_i M c' Ls cs
            obtain ⟨m1, m2, m3⟩ := hh M List.mem_cons_self
            have nm : ¬ meets e M := fun k => by have := k.2; omega
            have q := prof_off (v := v) he (show M.1 < e.c.1 by omega)
            refine .cons ⟨h.slab, h.ver.trans (m1.off nm).symm, by rw [q]; exact h.inp, ?_⟩ (ih fun M hM => hh M (List.mem_cons_of_mem _ hM))
            rw [m1.off nm, RouteData.lst_off he fun k => nm k.1, q]; exact h.name
        refine this (fun M hM' => ⟨(hM M (List.mem_cons_of_mem _ hM')).1, ?_⟩) hcs
        have := back_right hb M hM'
        exact ⟨this.2.2, this.2.1⟩
      · have := a2 j j1 j2
        simp only [RouteData.frame] at this
        rw [RouteData.thru_prof hP va hL.le hv j1 j2, ← p0, RouteData.thru_prof hP' va hL.le hv j1 j2] at this
        exact this
      · rw [cnt]; nlinarith
    · -- behind the piece of `c*`
      have nm : ¬ meets e L := fun k => hx k.1
      obtain ⟨g1, g2, g3⟩ := passT_spec G hP he hv hb h1 (not_lt.1 hx) hcs fun M hM' => hM M (List.mem_cons_of_mem _ hM')
      have er : r = passT K e.c.1 (Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩) (c :: cs) := rfl
      simp only [passT, hc.slab.1, ite_eq_right hx] at er
      set q := passT K e.c.1 (Ms.map fun M => (⟨M.1, M.2, vs' M, tk M⟩ : TTick γ τ)) cs with hq
      have ln : D.lst L (e.app P) = D.lst L P := RouteData.lst_off he fun k => nm k.1
      have vn := hm.off nm
      by_cases hne : q.val.2.lo ≤ q.val.2.hi
      · obtain ⟨u1, u2⟩ := G.fix q.val.2 hc.inp
        obtain ⟨⟨w1, w2⟩, w3⟩ := G.shift q.val.2 hk hc.name
        rw [← hc.ver] at w1 w2 w3
        have ev : r.val = (⟨L.1, c.b, c.ver, (K.fix c.inp q.val.2).val, (K.shift c.ver c.name q.val.2).val.1⟩ :: q.val.1, (K.shift c.ver c.name q.val.2).val.2) := by
          rw [er]; simp only [val_bind, val_ite, ite_eq_left hne, val_pure]
        have ec : r.cost ≤ q.cost + 1 + 2 * κ := by
          rw [er]; simp only [val_bind, cost_bind, cost_ite, ite_eq_left hne, cost_tick, cost_pure]; omega
        have e1 : ∀ t, v.2 ≤ t → t ≤ D.xp → prof P v L.1 t + q.val.2.at t = prof (e.app P) v L.1 t := fun t t1 t2 => (g2 t t1 t2).symm
        rw [ev]
        refine ⟨.cons ⟨⟨rfl, hc.slab.2⟩, hc.ver.trans vn.symm, G.vec_congr u1 e1, ?_⟩ g1, fun j j1 j2 => ?_, ?_⟩
        · rw [vn, ln]
          rw [hc.ver] at w1 ⊢
          exact G.name_congr hk w1 e1
        · have := w2 j j1 j2
          simp only [RouteData.frame] at this
          rw [RouteData.thru_prof hP va hL.le hv j1 j2, BelowHalf.Route.OfPiece.thru_congr' _ e1 j2, ← ln, RouteData.thru_prof hP' va hL.le hv j1 j2] at this
          exact this
        · rw [cnt, Nat.mul_succ]; omega
      · have ev : r.val = (c :: q.val.1, q.val.2) := by
          rw [er]; simp only [val_bind, val_ite, ite_eq_right hne, val_pure]
        have ec : r.cost = q.cost + 1 := by
          rw [er]; simp only [val_bind, cost_bind, cost_ite, ite_eq_right hne, cost_tick, cost_pure]; omega
        have e1 : ∀ t, v.2 ≤ t → t ≤ D.xp → prof P v L.1 t = prof (e.app P) v L.1 t := fun t t1 t2 => by
          rw [g2 t t1 t2, wave_at_none hne, add_zero]
        rw [ev]
        refine ⟨.cons ⟨hc.slab, hc.ver.trans vn.symm, G.vec_congr hc.inp e1, ?_⟩ g1, fun j j1 j2 => ?_, ?_⟩
        · rw [vn, ln]; exact G.name_congr hk hc.name e1
        · rw [wave_at_none hne, add_zero, ← RouteData.thru_prof hP va hL.le hv j1 j2, ← RouteData.thru_prof hP' va hL.le hv j1 j2, ln]
          exact (BelowHalf.Route.OfPiece.thru_congr' _ e1 j2).symm
        · rw [cnt, Nat.mul_succ]; omega

end RangeLIS.PaperText.Below
