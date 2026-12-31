import RangeLIS.PaperText.FTimeEvent

/-!
# An event of a route: the pass over the sources, and the cell of a piece
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame)
open RouteData (meets)

variable {ρ γ τ ν : Type} {r Q : ℕ} {χ : Fin Q → ℕ} {P : Finset Pt} {D : RouteData r} {n κ : ℕ} {e : Ev} {vs vs' : ℤ × ℤ → γ} {tk : ℤ × ℤ → τ}
  {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Pt → List Pt → Prop}

/-- The pieces of the path of the source `i` that count in `Π_c`: "a piece of its path that contains `c` or lies to the right of `c`", if the source is to the left of `c`. -/
def reach (D : RouteData r) (c : ℤ) (i : Fin r) : ℕ := if (D.v i).1 < c then ((D.path i).filter fun L => c ≤ L.2).length else 0

theorem sum_reach (D : RouteData r) (c : ℤ) : ((nums r).map (reach D c)).sum = D.pairs c := by
  unfold RouteData.pairs
  rw [Finset.sum_filter, Fin.sum_univ_def]
  rfl

theorem reach_back {c : ℤ} {i : Fin r} (h : (D.v i).1 < c) : ((backs D i).filter fun L => c ≤ L.2).length = reach D c i := by
  unfold reach backs; rw [ite_eq_left h, List.filter_reverse, List.length_reverse]

theorem both_imp {α β : Type} {R S : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (∀ a b, a ∈ l → R a b → S a b) → List.Forall₂ S l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, H => .cons (H _ _ List.mem_cons_self h) (both_imp t fun a b ha => H a b (List.mem_cons_of_mem _ ha))

/-- Nothing changes for cells whose pieces do not contain the slot. -/
theorem cells_off (he : e.Ok P) {v : Pt} : ∀ {Ls : List (ℤ × ℤ)} {cs : List (TCell ρ γ ν)}, (∀ L ∈ Ls, vs' L = vs L ∧ ¬ meets e L ∧ prof (e.app P) v L.1 = prof P v L.1) →
    List.Forall₂ (CellSim D V P vs v) Ls cs → List.Forall₂ (CellSim D V (e.app P) vs' v) Ls cs
  | [], _, _, .nil => .nil
  | L :: Ls, _ :: _, h, .cons h1 h2 => by
    obtain ⟨a, b, c⟩ := h L List.mem_cons_self
    refine .cons ⟨h1.slab, h1.ver.trans a.symm, by rw [c]; exact h1.inp, ?_⟩ (cells_off he (fun M hM => h M (List.mem_cons_of_mem _ hM)) h2)
    rw [a, RouteData.lst_off he fun k => b k.1, c]; exact h1.name

/-- A source in the slot of `c*` or to the right of it "is not concerned, because its scores count only points in later slots". -/
theorem prof_right (he : e.Ok P) {v : Pt} (h : e.c.1 ≤ v.1) (a : ℤ) : prof (e.app P) v a = prof P v a := by
  funext s; unfold prof
  rw [ch_event he fun k => absurd (k.1.1 : v.1 < e.c.1) (not_lt.2 h)]

/-- **The second line of `Route`, for all sources.**  The returned waves are the changes of the profiles at `X`. -/
theorem passesT_spec (G : K.Good V cov n D.S κ) (hD : D.Ok) (hP : OneEach P) (he : e.Ok P) (hX : e.c.1 ≤ D.X) {Ms : List (ℤ × ℤ)}
    (hM : ∀ i, ∀ L ∈ D.path i, Moved D V P e vs vs' tk L ∧ (meets e L → L ∈ Ms)) :
    ∀ {is : List (Fin r)} {ls : List (TLine ρ γ ν)}, List.Forall₂ (LineSim D V P vs (backs D)) is ls →
    let q := passesT K e.c.1 (Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩) ls
    List.Forall₂ (LineSim D V (e.app P) vs' (backs D)) is q.val.1 ∧
      List.Forall₂ (fun i w => ∀ j, (D.v i).2 ≤ j → j ≤ D.xp → prof (e.app P) (D.v i) D.X j = prof P (D.v i) D.X j + w.at j) is q.val.2 ∧
      q.cost ≤ 1 + (is.map fun i => (2 * κ + 1) * reach D e.c.1 i + (Ms.length + 2 + κ)).sum
  | [], _, .nil => ⟨.nil, .nil, by simp [passesT]⟩
  | i :: is, l :: ls, .cons h hs => by
    obtain ⟨g1, g2, g3⟩ := passesT_spec G hD hP he hX hM hs
    have hb := back_of_path (hD.paths i)
    rw [List.map_cons, List.sum_cons]
    intro q
    by_cases c : (D.v i).1 < e.c.1
    · obtain ⟨p1, p2, p3⟩ := passT_spec (Ms := Ms) G hP he (hD.inside i).1 hb c hX h.cells fun L hL => hM i L (List.mem_reverse.1 hL)
      rw [show (D.path i).reverse = backs D i from rfl, reach_back c] at p3
      obtain ⟨f1, f2⟩ := G.fix (passT K e.c.1 (Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩) l.cells).val.2 h.out
      have c' : l.src.1 < e.c.1 := by rw [h.src]; exact c
      simp only [q, passesT, val_bind, cost_bind, val_ite, cost_ite, ite_eq_left c', val_pure, cost_pure, cost_tick]
      exact ⟨.cons ⟨h.num, h.src, p1, G.vec_congr f1 fun t t1 t2 => (p2 t t1 t2).symm⟩ g1, .cons p2 g2, by omega⟩
    · have c' : ¬ l.src.1 < e.c.1 := by rw [h.src]; exact c
      have o := prof_right he (not_lt.1 c)
      simp only [q, passesT, val_bind, cost_bind, val_ite, cost_ite, ite_eq_right c', val_pure, cost_pure, cost_tick]
      refine ⟨.cons ⟨h.num, h.src, cells_off he (fun L hL => ?_) h.cells, by rw [o]; exact h.out⟩ g1, .cons (fun j _ _ => ?_) g2, by omega⟩
      · have hL' := List.mem_reverse.1 hL
        have := back_right hb L hL
        have nm : ¬ meets e L := fun k => c (this.1.trans_lt k.1)
        exact ⟨(hM i L hL').1.off nm, nm, o _⟩
      · rw [o, wave_at_none (show ¬ Wave.none.lo ≤ Wave.none.hi by decide), add_zero]

/-! ### The cell of a piece -/

/-- "`L` := the piece on the path of `v` that contains this slot": is it the piece `L`?  Then `cellT` returns the profile at its left cut. -/
theorem cellT_spec {v : Pt} {x : ℤ} {L : ℤ × ℤ} (hx : L.1 < x ∧ x ≤ L.2) : ∀ {Ls : List (ℤ × ℤ)} {cs : List (TCell ρ γ ν)} {b : ℤ}, Back v.1 b Ls → v.1 < x → x ≤ b →
    List.Forall₂ (CellSim D V P vs v) Ls cs → let q := cellT x L.1 L.2 cs
    (L ∈ Ls → ∃ w, q.val = some w ∧ V.vec w v.2 D.xp (prof P v L.1)) ∧ (L ∉ Ls → q.val = none) ∧ q.cost ≤ (Ls.filter fun L => x ≤ L.2).length
  | [], _, b, hb, h1, h2, _ => absurd (h1.trans_le h2) (by rw [show v.1 = b from hb]; exact lt_irrefl _)
  | M :: Ls, c :: cs, b, hb, h1, h2, .cons hc hcs => by
    obtain ⟨rfl, hM, hb⟩ := hb
    intro q
    rw [List.filter_cons_of_pos (by simpa using h2), List.length_cons]
    by_cases m : M.1 < x
    · have ev : q.val = if M.1 = L.1 ∧ M.2 = L.2 then some c.inp else none := by
        simp only [q, cellT, val_bind, val_ite, hc.slab.1, hc.slab.2, ite_eq_left m, val_pure]
      have ec : q.cost = 1 := by
        simp only [q, cellT, cost_bind, cost_ite, hc.slab.1, ite_eq_left m, cost_pure, cost_tick]
      have out : L ∉ Ls := fun h => by have := (back_right hb L h).2.2; omega
      rw [ev, ec]
      refine ⟨fun h => ?_, fun h => ?_, by omega⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact ⟨c.inp, by simp, hc.inp⟩
        · exact absurd h out
      · exact ite_eq_right fun k => h (by rw [show L = M from Prod.ext k.1.symm k.2.symm]; exact List.mem_cons_self)
    · obtain ⟨g1, g2, g3⟩ := cellT_spec hx hb h1 (not_lt.1 m) hcs
      have ev : q.val = (cellT x L.1 L.2 cs).val := by simp only [q, cellT, val_bind, val_ite, hc.slab.1, ite_eq_right m]
      have ec : q.cost = 1 + (cellT x L.1 L.2 cs).cost := by simp only [q, cellT, cost_bind, cost_ite, hc.slab.1, ite_eq_right m, cost_tick]
      have ne : L ≠ M := fun k => m (k ▸ hx.1)
      rw [ev, ec]
      exact ⟨fun h => g1 ((List.mem_cons.1 h).resolve_left ne), fun h => g2 fun k => h (List.mem_cons_of_mem _ k), by omega⟩

theorem swapT_spec {v : Pt} {x : ℤ} {L : ℤ × ℤ} (hx : L.1 < x ∧ x ≤ L.2) {c' : TCell ρ γ ν} (h' : CellSim D V P vs' v L c') (hv : ∀ M, M ≠ L → vs' M = vs M) :
    ∀ {Ls : List (ℤ × ℤ)} {cs : List (TCell ρ γ ν)} {b : ℤ}, Back v.1 b Ls → L ∈ Ls → List.Forall₂ (CellSim D V P vs v) Ls cs → let q := swapT x c' cs
    List.Forall₂ (CellSim D V P vs' v) Ls q.val ∧ q.cost ≤ (Ls.filter fun L => x ≤ L.2).length := by
  have keep : ∀ {M c}, M ≠ L → CellSim D V P vs v M c → CellSim D V P vs' v M c := fun ne h => by
    have := hv _ ne
    exact ⟨h.slab, h.ver.trans this.symm, h.inp, by rw [this]; exact h.name⟩
  intro Ls
  induction Ls with
  | nil => intro cs b _ h; exact absurd h List.not_mem_nil
  | cons M Ls ih =>
    rintro (_ | ⟨c, cs⟩) b hb h H
    · cases H
    cases H with
    | cons hc hcs =>
    obtain ⟨rfl, hM, hb⟩ := hb
    intro q
    have xM : x ≤ M.2 := by
      rcases List.mem_cons.1 h with rfl | h
      · exact hx.2
      · have := (back_right hb L h).2.2; omega
    rw [List.filter_cons_of_pos (by simpa using xM), List.length_cons]
    by_cases m : M.1 < x
    · have eL : L = M := by
        rcases List.mem_cons.1 h with h | h
        · exact h
        · have := (back_right hb L h).2.2; omega
      subst eL
      have ev : q.val = c' :: cs := by simp only [q, swapT, val_bind, val_ite, hc.slab.1, ite_eq_left m, val_pure]
      have ec : q.cost = 1 := by simp only [q, swapT, cost_bind, cost_ite, hc.slab.1, ite_eq_left m, cost_pure, cost_tick]
      rw [ev, ec]
      refine ⟨.cons h' (both_imp hcs fun M c hM2 hc => keep ?_ hc), by omega⟩
      rintro rfl
      have := (back_right hb _ hM2).2.2; omega
    · have ne : L ≠ M := fun k => m (k ▸ hx.1)
      obtain ⟨g1, g2⟩ := ih hb ((List.mem_cons.1 h).resolve_left ne) hcs
      have ev : q.val = c :: (swapT x c' cs).val := by simp only [q, swapT, val_bind, val_ite, hc.slab.1, ite_eq_right m, val_pure]
      have ec : q.cost = 1 + (swapT x c' cs).cost := by simp only [q, swapT, cost_bind, cost_ite, hc.slab.1, ite_eq_right m, cost_tick, cost_pure, add_zero]
      rw [ev, ec]
      exact ⟨.cons (keep ne.symm hc) g1, by omega⟩

end RangeLIS.PaperText.Below
