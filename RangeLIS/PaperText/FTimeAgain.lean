import RangeLIS.PaperText.FTimeLines

/-!
# "for each piece of the first line that has had `S` events since its birth: build it again for the present points and profiles"

Value and steps of `rebuildT`: the points are listed from the search tree of the piece, the inputs are the stored profiles.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame)
open DynLIS.CubeOuter (lg)
open RouteData (meets)

variable {ρ γ τ ν : Type} {r : ℕ} {P : Finset Pt} {D : RouteData r} {n κ : ℕ} {e : Ev} {B : ℤ × ℤ → Finset Pt} {A : ℤ × ℤ → ℕ} {vs vs' : ℤ × ℤ → γ}
  {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Pt → List Pt → Prop}

/-- The piece `L` is built again: it contains the slot and has had `S` events. -/
def Due (D : RouteData r) (e : Ev) (A : ℤ × ℤ → ℕ) (L : ℤ × ℤ) : Prop := meets e L ∧ D.S ≤ A L
instance (D : RouteData r) (e : Ev) (A : ℤ × ℤ → ℕ) (L : ℤ × ℤ) : Decidable (Due D e A L) := inferInstanceAs (Decidable (_ ∧ _))

/-- The birth of the present copy, and its age, after the last line of `Route`. -/
def birth' (D : RouteData r) (e : Ev) (A : ℤ × ℤ → ℕ) (P : Finset Pt) (B : ℤ × ℤ → Finset Pt) (L : ℤ × ℤ) : Finset Pt := if Due D e A L then P else B L
def age' (D : RouteData r) (e : Ev) (A : ℤ × ℤ → ℕ) (L : ℤ × ℤ) : ℕ := if Due D e A L then 0 else A L

/-- The price of one new copy at the slot `c`: `Õ(S²)`, and one walk along the paths. -/
def againPrice (κ : ℕ) (D : RouteData r) (c : ℤ) : ℕ := 3 * κ * D.S ^ 2 + 2 * κ * D.S + κ + 3 + 3 * (D.pairs c + r)

theorem PieceSim.other {L : ℤ × ℤ} {p : TPiece γ} (h : PieceSim D V n P B A vs L p) (hv : vs' L = vs L) : PieceSim D V n P B A vs' L p :=
  ⟨h.slab, h.ver.trans hv.symm, by rw [hv]; exact h.geo, by rw [hv]; exact h.base, h.age, h.pts⟩

theorem sum_reach' (D : RouteData r) (c : ℤ) : ((nums r).map fun i => reach D c i + 1).sum = D.pairs c + r := by
  rw [List.sum_map_add, sum_reach]; simp

theorem rebuildT_spec (G : K.Good V cov n D.S κ) (hκ : 2 * lg n + 3 ≤ κ) (hP : OneEach P) (hD : D.Ok) (h0 : 0 ≤ D.xm) (h1 : D.xp ≤ n) (hX : e.c.1 ≤ D.X) :
    ∀ {Ls : List (ℤ × ℤ)} {ps : List (TPiece γ)} {ls : List (TLine ρ γ ν)}, Ls.Nodup →
    (∀ L ∈ Ls, SlabOk D n L ∧ A L ≤ D.S ∧ (Due D e A L → cov (D.frame L) (D.lst L P) (D.lst L P))) → List.Forall₂ (PieceSim D V n P B A vs) Ls ps →
    List.Forall₂ (LineSim D V P vs (backs D)) (nums r) ls → let q := rebuildT K D.S D.xm D.xp e.c.1 ps ls
    ∃ vs₁ : ℤ × ℤ → γ, (∀ L, L ∉ Ls → vs₁ L = vs L) ∧ List.Forall₂ (PieceSim D V n P (birth' D e A P B) (age' D e A) vs₁) Ls q.val.1 ∧
      List.Forall₂ (LineSim D V P vs₁ (backs D)) (nums r) q.val.2 ∧ q.cost ≤ Ls.length + 1 + (Ls.filter fun L => Due D e A L).length * againPrice κ D e.c.1
  | [], _, ls, _, _, .nil, hl => ⟨vs, fun _ _ => rfl, .nil, hl, by simp [rebuildT]⟩
  | L :: Ls, p :: ps, ls, hn, hh, .cons hp hps, hl => by
    obtain ⟨vs₁, g1, g2, g3, g4⟩ := rebuildT_spec G hκ hP hD h0 h1 hX hn.of_cons (fun M hM => hh M (List.mem_cons_of_mem _ hM)) hps hl
    have hLn : L ∉ Ls := (List.nodup_cons.1 hn).1
    obtain ⟨hL, ha, hc⟩ := hh L List.mem_cons_self
    have v1 := g1 L hLn
    set t := rebuildT K D.S D.xm D.xp e.c.1 ps ls with ht
    by_cases m : Due D e A L
    swap
    · have m' : ¬ ((p.a < e.c.1 ∧ e.c.1 ≤ p.b) ∧ D.S ≤ p.age) := by rw [hp.slab.1, hp.slab.2, hp.age]; exact m
      have ev : (rebuildT K D.S D.xm D.xp e.c.1 (p :: ps) ls).val = (p :: t.val.1, t.val.2) := by
        simp only [rebuildT, val_bind, val_ite, ite_eq_right m', val_pure, ← ht]
      have ec : (rebuildT K D.S D.xm D.xp e.c.1 (p :: ps) ls).cost = 1 + t.cost := by
        simp only [rebuildT, cost_bind, cost_ite, ite_eq_right m', cost_pure, cost_tick, add_zero, ← ht]
      refine ⟨vs₁, fun M hM => g1 M fun k => hM (List.mem_cons_of_mem _ k), ?_⟩
      rw [ev, ec, List.filter_cons_of_neg (by simpa using m)]
      have b1 : birth' D e A P B L = B L := ite_eq_right m
      have a1 : age' D e A L = A L := ite_eq_right m
      have := hp.other v1
      exact ⟨.cons ⟨this.slab, this.ver, by rw [a1]; exact this.geo, by rw [b1]; exact this.base, by rw [a1]; exact this.age, by rw [a1]; exact this.pts⟩ g2, g3,
        by rw [List.length_cons]; omega⟩
    · have m' : (p.a < e.c.1 ∧ e.c.1 ≤ p.b) ∧ D.S ≤ p.age := by rw [hp.slab.1, hp.slab.2, hp.age]; exact m
      have me : L.1 < e.c.1 ∧ e.c.1 ≤ L.2 := m.1
      have hF := frame_good hP hD h0 h1 hL
      obtain ⟨k, k1, k2⟩ := hp.pts
      obtain ⟨z1, z2⟩ := BelowHalf.Route.Shelf.list_spec hL.lt.le k1 hF.sorted fun z hz => (hF.inside z hz).1
      have back := fun i => back_of_path (hD.paths i)
      -- the piece is active for the sources with `L` on their path
      have LK : Looks D (LineSim D V P vs₁ (backs D)) (fun i w => V.vec w (D.v i).2 D.xp (prof P (D.v i) L.1)) (fun i => decide (L ∈ D.path i)) (reach D e.c.1)
          (lookR e.c.1 L) := by
        have left : ∀ i, L ∈ D.path i → (D.v i).1 ≤ L.1 := fun i hi => (back_right (back i) L (List.mem_reverse.2 hi)).1
        refine ⟨fun i l h => h.src, fun i l h => ?_, fun i l h a => ?_, fun i l h a => ?_⟩
        · by_cases c : (D.v i).1 < e.c.1
          · have := (cellT_spec (x := e.c.1) me (back i) c hX h.cells).2.2
            rw [show (D.path i).reverse = backs D i from rfl, reach_back c] at this
            unfold lookR; rw [h.src, ite_eq_left c]; exact this
          · unfold lookR; rw [h.src, ite_eq_right c]; exact Nat.zero_le _
        · have a' : L ∈ D.path i := by simpa using a
          have c : (D.v i).1 < e.c.1 := (left i a').trans_lt me.1
          unfold lookR; rw [h.src, ite_eq_left c]
          exact (cellT_spec (x := e.c.1) me (back i) c hX h.cells).1 (List.mem_reverse.2 a')
        · have a' : L ∉ D.path i := by simpa using a
          unfold lookR; rw [h.src]
          by_cases c : (D.v i).1 < e.c.1
          · rw [ite_eq_left c]
            exact (cellT_spec (x := e.c.1) me (back i) c hX h.cells).2.1 fun k => a' (List.mem_reverse.1 k)
          · rw [ite_eq_right c]; rfl
      obtain ⟨n1, n2, n3⟩ := makeT_spec G hκ hP hD h0 h1 hL (hc m) (R' := fun g => LineSim D V P (Function.update vs₁ L g) (backs D)) (put := putR e.c.1 L) LK
        (fun i a => (back_right (back i) L (List.mem_reverse.2 (by simpa using a))).1)
        (fun g i l w y h a hw hy => by
          have a' : L ∈ D.path i := by simpa using a
          have b := (back_right (back i) L (List.mem_reverse.2 a')).1
          obtain ⟨s1, s2⟩ := swapT_spec (vs' := Function.update vs₁ L g) (c' := ⟨L.1, L.2, g, w, y⟩) me
            ⟨⟨rfl, rfl⟩, by simp, hw, by simpa using hy⟩ (fun M hM => Function.update_of_ne hM _ _) (back i) (List.mem_reverse.2 a') h.cells
          rw [show (D.path i).reverse = backs D i from rfl, reach_back (b.trans_lt me.1)] at s2
          exact ⟨⟨h.num, h.src, s1, h.out⟩, by simpa [putR] using s2⟩)
        (fun g i l h a => ⟨h.num, h.src, both_imp h.cells fun M c hM hc => by
          have ne : M ≠ L := fun k => by simp only [decide_eq_false_iff_not] at a; exact a (k ▸ List.mem_reverse.1 hM)
          have u := Function.update_of_ne ne g vs₁
          exact ⟨hc.slab, hc.ver.trans u.symm, hc.inp, by rw [u]; exact hc.name⟩, h.out⟩) g3
      set q := makeT K D.xm D.xp L (lookR e.c.1 L) (putR e.c.1 L) (D.lst L P) t.val.2 with hq
      have pl : ((p.a, p.b) : ℤ × ℤ) = L := Prod.ext hp.slab.1 hp.slab.2
      have ev : (rebuildT K D.S D.xm D.xp e.c.1 (p :: ps) ls).val = (q.val.1 :: t.val.1, q.val.2) := by
        simp only [rebuildT, val_bind, val_ite, ite_eq_left m', val_pure, ← ht, z1, pl, ← hq]
      have ec : (rebuildT K D.S D.xm D.xp e.c.1 (p :: ps) ls).cost = 1 + (t.cost + (p.pts.list.cost + q.cost)) := by
        simp only [rebuildT, cost_bind, cost_ite, ite_eq_left m', cost_pure, cost_tick, add_zero, ← ht, z1, pl, ← hq]
      refine ⟨Function.update vs₁ L q.val.1.ver, fun M hM => ?_, ?_⟩
      · rw [Function.update_of_ne (show M ≠ L from fun k => hM (by rw [k]; exact List.mem_cons_self))]
        exact g1 M fun k => hM (List.mem_cons_of_mem _ k)
      rw [ev, ec, List.filter_cons_of_pos (by simpa using m)]
      have b1 : birth' D e A P B L = P := ite_eq_left m
      have a1 : age' D e A L = 0 := ite_eq_left m
      refine ⟨.cons ⟨n1.slab, by simp, by rw [a1, Function.update_self]; exact n1.geo, by rw [b1, Function.update_self]; exact n1.base, by rw [a1]; exact n1.age,
        _, n1.pts, (lst_len hP hL).trans (Nat.le_add_right _ _)⟩ (both_imp g2 fun M c hM h => h.other (Function.update_of_ne (show M ≠ L from fun k => hLn (by rw [← k]; exact hM)) _ _)), n2, ?_⟩
      rw [sum_reach'] at n3
      rw [List.length_cons, List.length_cons, Nat.succ_mul]
      have z3 : p.pts.list.cost ≤ κ * (D.S ^ 2 + D.S) + 1 :=
        z2.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (k2.trans (by omega))) _)
      have z4 : 2 * κ * (D.lst L P).length ≤ 2 * κ * D.S ^ 2 := Nat.mul_le_mul_left _ (lst_len hP hL)
      have : t.cost + (p.pts.list.cost + q.cost) ≤ t.cost + againPrice κ D e.c.1 + 0 := by unfold againPrice; nlinarith
      omega

end RangeLIS.PaperText.Below
