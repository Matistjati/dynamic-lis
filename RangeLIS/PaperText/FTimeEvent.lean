import RangeLIS.PaperText.FTimeNew

/-!
# An event of a route: the tickets

`PieceSim`, `LineSim`: the program state is right for the points `P`.  `B L` and `A L` are the points at the birth of the present copy of the piece `L` and its age.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame)
open DynLIS.CubeOuter (lg)
open RouteData (meets)

variable {ρ γ τ ν : Type} {r Q : ℕ} {χ : Fin Q → ℕ} {P : Finset Pt} {D : RouteData r} {n κ : ℕ} {e : Ev} {B : ℤ × ℤ → Finset Pt} {A : ℤ × ℤ → ℕ} {vs vs' : ℤ × ℤ → γ}
  {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Pt → List Pt → Prop}

/-- The piece `p` of the program is the piece `L` of the route. -/
structure PieceSim (D : RouteData r) (V : KitInv ρ γ τ ν) (n : ℕ) (P : Finset Pt) (B : ℤ × ℤ → Finset Pt) (A : ℤ × ℤ → ℕ) (vs : ℤ × ℤ → γ) (L : ℤ × ℤ) (p : TPiece γ) : Prop where
  slab : p.a = L.1 ∧ p.b = L.2
  ver : p.ver = vs L
  geo : V.geo (vs L) (D.frame L) (D.lst L P) (A L)
  base : V.base (vs L) = D.lst L (B L)
  age : p.age = A L
  pts : ∃ k, p.pts.Is n L.1 L.2 (D.lst L P) k ∧ k ≤ D.S ^ 2 + A L

/-- The line `l` of the program is the source `i`, with right cells for the pieces `M i` and the right profile at `X`. -/
structure LineSim (D : RouteData r) (V : KitInv ρ γ τ ν) (P : Finset Pt) (vs : ℤ × ℤ → γ) (M : Fin r → List (ℤ × ℤ)) (i : Fin r) (l : TLine ρ γ ν) : Prop where
  num : l.num = i
  src : l.src = D.v i
  cells : List.Forall₂ (CellSim D V P vs (D.v i)) (M i) l.cells
  out : V.vec l.out (D.v i).2 D.xp (prof P (D.v i) D.X)

/-- The paths, the last piece first. -/
def backs (D : RouteData r) (i : Fin r) : List (ℤ × ℤ) := (D.path i).reverse

/-! ### The tickets -/

/-- The next version of the piece `L`, and its ticket. -/
def nextV (K : Kit ρ γ τ ν) (e : Ev) (vs : ℤ × ℤ → γ) (L : ℤ × ℤ) : γ := if meets e L then (K.edit (vs L) e.c e.ins).val.1 else vs L
def tickV (K : Kit ρ γ τ ν) (e : Ev) (vs : ℤ × ℤ → γ) (L : ℤ × ℤ) : τ := (K.edit (vs L) e.c e.ins).val.2

/-- The ages after an event, before pieces are built again. -/
def older (e : Ev) (A : ℤ × ℤ → ℕ) (L : ℤ × ℤ) : ℕ := if meets e L then A L + 1 else A L

theorem ticketsT_spec (G : K.Good V cov n D.S κ) (hκ : 2 * lg n + 3 ≤ κ) (hD : D.Ok) (h0 : 0 ≤ D.xm) (h1 : D.xp ≤ n) (hP : OneEach P) (he : e.Ok P) (hr : D.inRange e) :
    ∀ {Ls : List (ℤ × ℤ)} {ps : List (TPiece γ)}, (∀ L ∈ Ls, SlabOk D n L ∧ A L < D.S ∧ (meets e L → cov (D.frame L) (D.lst L (B L)) (D.lst L (e.app P)))) →
    List.Forall₂ (PieceSim D V n P B A vs) Ls ps → let q := ticketsT K e.c e.ins ps
    List.Forall₂ (PieceSim D V n (e.app P) B (older e A) (nextV K e vs)) Ls q.val.1 ∧
      q.val.2 = (Ls.filter fun L => meets e L).map (fun L => ⟨L.1, L.2, nextV K e vs L, tickV K e vs L⟩) ∧
      (∀ L ∈ Ls, Moved D V P e vs (nextV K e vs) (tickV K e vs) L) ∧ q.cost ≤ Ls.length + 1 + 2 * κ * D.S * (Ls.filter fun L => meets e L).length
  | [], _, _, .nil => ⟨.nil, rfl, fun L h => absurd h List.not_mem_nil, by simp [ticketsT]⟩
  | L :: Ls, p :: ps, hh, .cons hp hps => by
    obtain ⟨g1, g2, g3, g4⟩ := ticketsT_spec G hκ hD h0 h1 hP he hr (fun M hM => hh M (List.mem_cons_of_mem _ hM)) hps
    obtain ⟨hL, ha, hc⟩ := hh L List.mem_cons_self
    have hP' := Ev.one_app hP he
    have T1 := hD.size
    by_cases m : meets e L
    · have hF' := frame_good hP' hD h0 h1 hL
      have ht : BelowHalf.Piece.Turns e.ins e.c (D.lst L P) (D.lst L (e.app P)) :=
        Piece.turns (pc := D.piece (fun _ => ∅) L) hP he ⟨m.1, m.2, hr.1, hr.2⟩
      obtain ⟨⟨a1, a2, a3⟩, a4⟩ := G.edit e.c e.ins hp.geo ha ht hF' (by rw [hp.base]; exact hc m)
      obtain ⟨k, k1, k2⟩ := hp.pts
      obtain ⟨s1, s2⟩ := BelowHalf.Route.Shelf.put_spec (n := n) hL.size k1 ht (frame_good hP hD h0 h1 hL).sorted hF'.sorted ⟨m.1.le, m.2⟩
      have m' : p.a < e.c.1 ∧ e.c.1 ≤ p.b := by rw [hp.slab.1, hp.slab.2]; exact m
      have nv : nextV K e vs L = (K.edit (vs L) e.c e.ins).val.1 := ite_eq_left m
      have ol : older e A L = A L + 1 := ite_eq_left m
      have ev : (ticketsT K e.c e.ins (p :: ps)).val = (⟨p.a, p.b, (K.edit p.ver e.c e.ins).val.1, p.age + 1, (p.pts.put e.c e.ins).val⟩ :: (ticketsT K e.c e.ins ps).val.1,
          ⟨p.a, p.b, (K.edit p.ver e.c e.ins).val.1, (K.edit p.ver e.c e.ins).val.2⟩ :: (ticketsT K e.c e.ins ps).val.2) := by
        simp only [ticketsT, val_bind, val_ite, ite_eq_left m', val_pure]
      have ec : (ticketsT K e.c e.ins (p :: ps)).cost = 1 + ((ticketsT K e.c e.ins ps).cost + ((K.edit p.ver e.c e.ins).cost + (p.pts.put e.c e.ins).cost)) := by
        simp only [ticketsT, cost_bind, cost_ite, ite_eq_left m', cost_pure, cost_tick, add_zero]
      intro q
      change List.Forall₂ _ _ (ticketsT K e.c e.ins (p :: ps)).val.1 ∧ (ticketsT K e.c e.ins (p :: ps)).val.2 = _ ∧ _ ∧ (ticketsT K e.c e.ins (p :: ps)).cost ≤ _
      rw [ev, ec]
      rw [List.filter_cons_of_pos (by simpa using m)]
      refine ⟨.cons ⟨hp.slab, by rw [nv, hp.ver], by rw [nv, ol]; exact a1, by rw [nv, a2]; exact hp.base, by rw [ol, ← hp.age], k + 1, s1, by rw [ol]; omega⟩ g1, ?_, ?_, ?_⟩
      · rw [List.map_cons, g2, hp.slab.1, hp.slab.2, hp.ver, nv]; rfl
      · intro M hM
        rcases List.mem_cons.1 hM with rfl | hM
        · exact ⟨⟨_, hp.geo⟩, fun k => absurd m k, fun _ => ⟨⟨_, by rw [nv]; exact a1⟩, by rw [nv]; exact a3⟩⟩
        · exact g3 M hM
      · rw [List.length_cons, List.length_cons, hp.ver, Nat.mul_succ]
        have : κ ≤ κ * D.S := Nat.le_mul_of_pos_right _ T1
        have : 2 * κ * D.S = κ * D.S + κ * D.S := by ring
        omega
    · have m' : ¬ (p.a < e.c.1 ∧ e.c.1 ≤ p.b) := by rw [hp.slab.1, hp.slab.2]; exact m
      have nv : nextV K e vs L = vs L := ite_eq_right m
      have ol : older e A L = A L := ite_eq_right m
      have ln : D.lst L (e.app P) = D.lst L P := RouteData.lst_off he fun k => m k.1
      have ev : (ticketsT K e.c e.ins (p :: ps)).val = (p :: (ticketsT K e.c e.ins ps).val.1, (ticketsT K e.c e.ins ps).val.2) := by
        simp only [ticketsT, val_bind, val_ite, ite_eq_right m', val_pure]
      have ec : (ticketsT K e.c e.ins (p :: ps)).cost = 1 + (ticketsT K e.c e.ins ps).cost := by
        simp only [ticketsT, cost_bind, cost_ite, ite_eq_right m', cost_pure, cost_tick, add_zero]
      intro q
      change List.Forall₂ _ _ (ticketsT K e.c e.ins (p :: ps)).val.1 ∧ (ticketsT K e.c e.ins (p :: ps)).val.2 = _ ∧ _ ∧ (ticketsT K e.c e.ins (p :: ps)).cost ≤ _
      rw [ev, ec, List.filter_cons_of_neg (by simpa using m)]
      refine ⟨.cons ⟨hp.slab, by rw [nv, hp.ver], by rw [nv, ol, ln]; exact hp.geo, by rw [nv]; exact hp.base, by rw [ol, hp.age], by rw [ln, ol]; exact hp.pts⟩ g1, g2, ?_,
        by rw [List.length_cons]; omega⟩
      intro M hM
      rcases List.mem_cons.1 hM with rfl | hM
      · exact ⟨⟨_, hp.geo⟩, fun _ => nv, fun k => absurd k m⟩
      · exact g3 M hM

end RangeLIS.PaperText.Below
