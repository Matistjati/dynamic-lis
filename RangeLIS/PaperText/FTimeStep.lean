import RangeLIS.PaperText.FTimeAgain

/-!
# `Route(c*,±)`: value and steps of one event, and of every sequence of events

The state of the program follows the state `RouteSt` of the procedure of `FRouteDefs.lean` (`RouteSim`), so "all high rectangles of the pieces are good" is the same hypothesis as in
`lem_route`.  **Amortisation**: a piece that is built again has had `S` events; `ages` is the sum of the ages of all pieces, and each event adds at most `c₀` to it, if a slot is in at most `c₀` pieces.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame)
open DynLIS.CubeOuter (lg)
open RouteData (meets)

variable {ρ γ τ ν : Type} {r Q : ℕ} {χ : Fin Q → ℕ} {P : Finset Pt} {D : RouteData r} {n κ c₀ : ℕ} {e : Ev} {A : ℤ × ℤ → ℕ} {Ps : List (ℤ × ℤ)} {st : RouteSt r}
  {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Pt → List Pt → Prop}

/-- What is known of the route: `Ps` are its pieces, `n` bounds the coordinates, and each slot is in at most `c₀` pieces. -/
structure Plan (D : RouteData r) (n c₀ : ℕ) (Ps : List (ℤ × ℤ)) : Prop where
  ok : D.Ok
  low : 0 ≤ D.xm
  high : D.xp ≤ n
  nodup : Ps.Nodup
  pieces : ∀ L, L ∈ Ps ↔ D.isPiece L
  size : ∀ L ∈ Ps, L.2 - L.1 ≤ n
  few : ∀ c : ℤ, (Ps.filter fun L => L.1 < c ∧ c ≤ L.2).length ≤ c₀

theorem Plan.slab (H : Plan D n c₀ Ps) {L : ℤ × ℤ} (h : L ∈ Ps) : SlabOk D n L := by
  obtain ⟨i, hi⟩ := (H.pieces L).1 h
  have := RouteData.pathOk_ge (H.ok.paths i) L hi
  exact ⟨this.2.1, this.2.2.1, H.size L h⟩

/-- "All high rectangles of the piece are good" gives what the small piece of the library asks for. -/
def Covers (D : RouteData r) (χ : Fin Q → ℕ) (Ps : List (ℤ × ℤ)) (cov : Frame → List Pt → List Pt → Prop) : Prop :=
  ∀ (birth : ℤ × ℤ → Finset Pt) (P : Finset Pt), ∀ L ∈ Ps, OneEach (birth L) → OneEach P → (D.piece birth L).Good χ P → cov (D.frame L) (D.lst L (birth L)) (D.lst L P)

/-- The program state `R` belongs to the state `st` of the procedure. -/
def RouteSim (D : RouteData r) (V : KitInv ρ γ τ ν) (n : ℕ) (Ps : List (ℤ × ℤ)) (st : RouteSt r) (R : TRoute ρ γ ν) : Prop :=
  ∃ vs : ℤ × ℤ → γ, List.Forall₂ (PieceSim D V n st.P st.birth st.age vs) Ps R.pieces ∧ List.Forall₂ (LineSim D V st.P vs (backs D)) (nums r) R.lines

/-- The sum of the ages of the pieces. -/
def ages (Ps : List (ℤ × ℤ)) (A : ℤ × ℤ → ℕ) : ℕ := (Ps.map A).sum

theorem ages_step (D : RouteData r) (e : Ev) (A : ℤ × ℤ → ℕ) : ∀ Ps : List (ℤ × ℤ), ages Ps (age' D e (older e A)) + (Ps.filter fun L => Due D e (older e A) L).length * D.S ≤
    ages Ps A + (Ps.filter fun L => meets e L).length ∧ (Ps.filter fun L => Due D e (older e A) L).length ≤ (Ps.filter fun L => meets e L).length
  | [] => by simp [ages]
  | L :: Ps => by
    obtain ⟨h, h'⟩ := ages_step D e A Ps
    unfold ages at h ⊢
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    by_cases d : Due D e (older e A) L
    · have o : older e A L = A L + 1 := ite_eq_left d.1
      have k := d.2
      rw [List.filter_cons_of_pos (by simpa using d), List.filter_cons_of_pos (by simpa using d.1), List.length_cons, List.length_cons, Nat.succ_mul,
        show age' D e (older e A) L = 0 from ite_eq_left d]
      omega
    · rw [List.filter_cons_of_neg (by simpa using d), show age' D e (older e A) L = older e A L from ite_eq_right d]
      by_cases m : meets e L
      · rw [List.filter_cons_of_pos (by simpa using m), List.length_cons, show older e A L = A L + 1 from ite_eq_left m]; omega
      · rw [List.filter_cons_of_neg (by simpa using m), show older e A L = A L from ite_eq_right m]; omega

/-- The amortised price of an event at the slot `c`: `Õ(S + Π_c)`, and one look at each of the `g` pieces. -/
def eventPrice (κ c₀ g : ℕ) (D : RouteData r) (c : ℤ) : ℕ := 20 * κ * (c₀ + 1) * (D.S + g + D.pairs c)

/-- **One event.**  The program does what `Route` does, returns the change of each profile at `X`, and takes `Õ(S + g + Π_c)` steps, if the sum of the ages is used as an account. -/
theorem eventT_spec (H : Plan D n c₀ Ps) (G : K.Good V cov n D.S κ) (hκ : 2 * lg n + 3 ≤ κ) (hc : Covers D χ Ps cov) (I : D.Inv st) (he : e.Ok st.P) (hX : e.c.1 ≤ D.X)
    (g1 : D.inRange e → D.GoodAt χ st (e.app st.P)) (g2 : D.GoodAt χ (D.step χ st e) (e.app st.P))
    {R : TRoute ρ γ ν} (hR : RouteSim D V n Ps st R) :
    let q := eventT K D.S D.xm D.xp R e.c e.ins
    RouteSim D V n Ps (D.step χ st e) q.val.1 ∧
      (D.inRange e → List.Forall₂ (fun i w => ∀ j, (D.v i).2 ≤ j → j ≤ D.xp → prof (e.app st.P) (D.v i) D.X j = prof st.P (D.v i) D.X j + w.at j) (nums r) q.val.2.1) ∧
      (D.inRange e → q.val.2.2.map (fun t => (t.a, t.b)) = Ps.filter fun L => meets e L) ∧
      q.cost + 9 * κ * D.S * ages Ps (D.step χ st e).age ≤ 9 * κ * D.S * ages Ps st.age + eventPrice κ c₀ Ps.length D e.c.1 := by
  obtain ⟨vs, h1, h2⟩ := hR
  have hP' := Ev.one_app I.one he
  intro q
  by_cases hr : D.inRange e
  swap
  · -- the event does not concern the route
    have hq : q = pure (R, [], []) := by
      simp only [q, eventT]; exact ite_eq_right hr
    have hs : D.step χ st e = { st with P := e.app st.P } := by unfold RouteData.step; exact ite_eq_right hr
    rw [hq, hs]
    refine ⟨⟨vs, h1.imp fun L p h => ?_, h2.imp fun i l h => ?_⟩, fun k => absurd k hr, fun k => absurd k hr, by simp⟩
    · have ln : D.lst L (e.app st.P) = D.lst L st.P := RouteData.lst_off he fun k => hr k.2
      exact ⟨h.slab, h.ver, by rw [ln]; exact h.geo, h.base, h.age, by rw [ln]; exact h.pts⟩
    · have pr : ∀ a s, (D.v i).2 ≤ s → s ≤ D.xp → prof st.P (D.v i) a s = prof (e.app st.P) (D.v i) a s := fun a s s1 s2 => by
        unfold prof
        rw [ch_event he fun k => hr ⟨(H.ok.inside i).1.trans_lt k.1.2, (k.2.2 : e.c.2 ≤ s).trans s2⟩]
      refine ⟨h.num, h.src, both_imp h.cells fun L c hL hc' => ⟨hc'.slab, hc'.ver, G.vec_congr hc'.inp (pr _), ?_⟩, G.vec_congr h.out (pr _)⟩
      have hLP : L ∈ Ps := (H.pieces L).2 ⟨i, List.mem_reverse.1 hL⟩
      obtain ⟨p, -, hp⟩ : ∃ p ∈ R.pieces, PieceSim D V n st.P st.birth st.age vs L p := by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hLP
        exact ⟨_, List.getElem_mem (h1.length_eq ▸ hk), (List.forall₂_iff_get.1 h1).2 k hk (h1.length_eq ▸ hk)⟩
      rw [RouteData.lst_off he fun k => hr k.2]
      exact G.name_congr hp.geo hc'.name (pr _)
  -- the three lines of `Route`
  obtain ⟨a1, a2, a3, a4⟩ := ticketsT_spec G hκ H.ok H.low H.high I.one he hr (B := st.birth) (A := st.age) (fun L hL => ⟨H.slab hL, I.young L, fun _ => by
    obtain ⟨i, hi⟩ := (H.pieces L).1 hL
    exact hc st.birth _ L hL (I.births L) hP' (g1 hr i L hi)⟩) h1
  obtain ⟨b1, b2, b3⟩ := passesT_spec G H.ok I.one he hX (Ms := Ps.filter fun L => meets e L) (fun i L hL => by
    have hLP : L ∈ Ps := (H.pieces L).2 ⟨i, hL⟩
    exact ⟨a3 L hLP, fun m => List.mem_filter.2 ⟨hLP, by simpa using m⟩⟩) h2
  rw [← a2] at b1 b2 b3
  have cond : ∀ L, (meets e L ∧ st.age L + 1 = D.S) ↔ Due D e (older e st.age) L := fun L => by
    unfold Due
    refine and_congr_right fun m => ?_
    rw [show older e st.age L = st.age L + 1 from ite_eq_left m]
    have := I.young L; omega
  have hsB : (D.step χ st e).birth = birth' D e (older e st.age) (e.app st.P) st.birth := by
    unfold RouteData.step
    rw [ite_eq_left hr]
    funext L; unfold birth'; simp only [cond]
  have hsA : (D.step χ st e).age = age' D e (older e st.age) := by
    unfold RouteData.step
    rw [ite_eq_left hr]
    funext L
    unfold age'
    by_cases m : meets e L
    · simp only [← cond, m, true_and, ite_true]
      rw [show older e st.age L = st.age L + 1 from ite_eq_left m]
    · simp only [ite_eq_right m]
      rw [ite_eq_right fun k => m k.1, show older e st.age L = st.age L from ite_eq_right m]
  obtain ⟨vs₁, -, d2, d3, d4⟩ := rebuildT_spec G hκ hP' H.ok H.low H.high hX H.nodup (fun L hL => ⟨H.slab hL, by
    have := I.young L; unfold older; split_ifs <;> omega, fun k => by
    obtain ⟨i, hi⟩ := (H.pieces L).1 hL
    have g := g2 i L hi
    have hb : (D.step χ st e).birth L = e.app st.P := by rw [hsB]; exact ite_eq_left k
    refine hc (fun _ => e.app st.P) _ L hL hP' hP' ?_
    unfold RouteData.piece at g ⊢
    rw [hb] at g; exact g⟩) a1 b1
  set t := ticketsT K e.c e.ins R.pieces with ht
  set l := passesT K e.c.1 t.val.2 R.lines with hl
  set u := rebuildT K D.S D.xm D.xp e.c.1 t.val.1 l.val.1 with hu
  have ev : q.val = (⟨u.val.1, u.val.2⟩, l.val.2, t.val.2) := by
    simp only [q, eventT, val_ite, ite_eq_left (show D.xm < e.c.2 ∧ e.c.2 ≤ D.xp from hr), val_bind, val_pure, ← ht, ← hl, ← hu]
  have ec : q.cost = t.cost + (l.cost + u.cost) := by
    simp only [q, eventT, cost_ite, ite_eq_left (show D.xm < e.c.2 ∧ e.c.2 ≤ D.xp from hr), cost_bind, cost_pure, ← ht, ← hl, ← hu, add_zero]
  unfold RouteSim
  rw [RouteData.step_P, hsB, hsA, ev]
  refine ⟨⟨vs₁, d2, d3⟩, fun _ => b2, fun _ => by simp only [a2, List.map_map]; exact List.map_id _, ?_⟩
  -- the steps
  rw [ec]
  obtain ⟨k1, k2⟩ := ages_step D e st.age Ps
  have k3 : (Ps.filter fun L => meets e L).length ≤ c₀ := H.few e.c.1
  rw [List.sum_map_add, List.sum_map_mul_left, sum_reach] at b3
  simp only [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul] at b3
  have hS := H.ok.size
  have hrS := H.ok.few
  have hκ3 : 3 ≤ κ := by omega
  unfold eventPrice
  unfold againPrice at d4
  generalize ages Ps (age' D e (older e st.age)) = Φ' at *
  generalize ages Ps st.age = Φ at *
  generalize (Ps.filter fun L => Due D e (older e st.age) L).length = du at *
  generalize (Ps.filter fun L => meets e L).length = me at *
  generalize D.pairs e.c.1 = pc at *
  generalize Ps.length = g at *
  generalize D.S = S at *
  have m1 : 9 * κ * S * (Φ' + du * S) ≤ 9 * κ * S * (Φ + me) := Nat.mul_le_mul_left _ k1
  have m2 : du * (3 * κ * S ^ 2 + 2 * κ * S + κ + 3 + 3 * (pc + r)) ≤ 9 * κ * S * (du * S) + 3 * c₀ * (pc + S) := by
    have e1 : 3 * κ * S ^ 2 + 2 * κ * S + κ + 3 ≤ 9 * κ * S ^ 2 := by
      have : S ≤ S ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left κ this, Nat.mul_le_mul_left κ (hS.trans this)]
    have e2 : du * (3 * (pc + r)) ≤ c₀ * (3 * (pc + S)) := Nat.mul_le_mul (k2.trans k3) (by omega)
    calc du * (3 * κ * S ^ 2 + 2 * κ * S + κ + 3 + 3 * (pc + r)) = du * (3 * κ * S ^ 2 + 2 * κ * S + κ + 3) + du * (3 * (pc + r)) := by ring
      _ ≤ du * (9 * κ * S ^ 2) + c₀ * (3 * (pc + S)) := Nat.add_le_add (Nat.mul_le_mul_left _ e1) e2
      _ = _ := by ring
  have m3 : 9 * κ * S * me ≤ 9 * κ * S * c₀ := Nat.mul_le_mul_left _ k3
  have m4 : 2 * κ * S * me ≤ 2 * κ * S * c₀ := Nat.mul_le_mul_left _ k3
  have m5 : r * (me + 2 + κ) ≤ S * (c₀ + 2 + κ) := Nat.mul_le_mul hrS (by omega)
  have n1 : 3 * (c₀ * (pc + S)) ≤ κ * (c₀ * (pc + S)) := Nat.mul_le_mul_right _ hκ3
  have n2 : 3 * (g + S + S * c₀ + pc) ≤ κ * (g + S + S * c₀ + pc) := Nat.mul_le_mul_right _ hκ3
  nlinarith [Nat.zero_le (κ * c₀ * g), Nat.zero_le (κ * c₀ * S), Nat.zero_le (κ * c₀ * pc), Nat.zero_le (κ * g), Nat.zero_le (κ * S), Nat.zero_le (κ * pc)]

end RangeLIS.PaperText.Below
