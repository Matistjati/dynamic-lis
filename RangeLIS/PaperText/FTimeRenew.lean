import RangeLIS.PaperText.FTimeDrops

/-!
# First line of `Save`: "build every piece of the forward route again that has had at least `S/2` events since its birth"
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame)
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν : Type} {r : ℕ} {P : Finset Pt} {D : RouteData r} {n κ g : ℕ} {B : ℤ × ℤ → Finset Pt} {A : ℤ × ℤ → ℕ} {vs vs' : ℤ × ℤ → γ}
  {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Pt → List Pt → Prop}

/-- The birth of the present copy, and its age, after the first line of `Save`. -/
def birthS (S : ℕ) (A : ℤ × ℤ → ℕ) (P : Finset Pt) (B : ℤ × ℤ → Finset Pt) (L : ℤ × ℤ) : Finset Pt := if S ≤ 2 * A L then P else B L
def ageS (S : ℕ) (A : ℤ × ℤ → ℕ) (L : ℤ × ℤ) : ℕ := if S ≤ 2 * A L then 0 else A L

/-- "Building a piece again at a date of `Save` takes `Õ(S²)` time", and three walks along the path. -/
def renewPrice (κ g : ℕ) (D : RouteData r) : ℕ := 3 * κ * D.S ^ 2 + 2 * κ * D.S + κ + 3 + 3 * (g + r)

theorem renewT_spec (G : K.Good V cov n D.S κ) (hκ : 2 * lg n + 3 ≤ κ) (hP : OneEach P) (hD : D.Ok) (h0 : 0 ≤ D.xm) (h1 : D.xp ≤ n) (hg : ∀ c, D.pairs c ≤ g) :
    ∀ {Ls : List (ℤ × ℤ)} {ps : List (TPiece γ)} {ls : List (TLine ρ γ ν)}, Ls.Nodup →
    (∀ L ∈ Ls, SlabOk D n L ∧ L.2 ≤ D.X ∧ A L ≤ D.S ∧ (D.S ≤ 2 * A L → cov (D.frame L) (D.lst L P) (D.lst L P))) → List.Forall₂ (PieceSim D V n P B A vs) Ls ps →
    List.Forall₂ (LineSim D V P vs (backs D)) (nums r) ls → let q := renewT K D.S D.xm D.xp ps ls
    ∃ vs₁ : ℤ × ℤ → γ, (∀ L, L ∉ Ls → vs₁ L = vs L) ∧ List.Forall₂ (PieceSim D V n P (birthS D.S A P B) (ageS D.S A) vs₁) Ls q.val.1 ∧
      List.Forall₂ (LineSim D V P vs₁ (backs D)) (nums r) q.val.2 ∧ q.cost ≤ Ls.length + 1 + (Ls.filter fun L => D.S ≤ 2 * A L).length * renewPrice κ g D
  | [], _, ls, _, _, .nil, hl => ⟨vs, fun _ _ => rfl, .nil, hl, by simp [renewT]⟩
  | L :: Ls, p :: ps, ls, hn, hh, .cons hp hps, hl => by
    obtain ⟨vs₁, g1, g2, g3, g4⟩ := renewT_spec G hκ hP hD h0 h1 hg hn.of_cons (fun M hM => hh M (List.mem_cons_of_mem _ hM)) hps hl
    have hLn : L ∉ Ls := (List.nodup_cons.1 hn).1
    obtain ⟨hL, hX, ha, hc⟩ := hh L List.mem_cons_self
    have v1 := g1 L hLn
    set t := renewT K D.S D.xm D.xp ps ls with ht
    by_cases m : D.S ≤ 2 * A L
    swap
    · have m' : ¬ D.S ≤ 2 * p.age := by rw [hp.age]; exact m
      have ev : (renewT K D.S D.xm D.xp (p :: ps) ls).val = (p :: t.val.1, t.val.2) := by simp only [renewT, val_bind, val_ite, ite_eq_right m', val_pure, ← ht]
      have ec : (renewT K D.S D.xm D.xp (p :: ps) ls).cost = 1 + t.cost := by
        simp only [renewT, cost_bind, cost_ite, ite_eq_right m', cost_pure, cost_tick, add_zero, ← ht]
      refine ⟨vs₁, fun M hM => g1 M fun k => hM (List.mem_cons_of_mem _ k), ?_⟩
      rw [ev, ec, List.filter_cons_of_neg (by simpa using m)]
      have b1 : birthS D.S A P B L = B L := ite_eq_right m
      have a1 : ageS D.S A L = A L := ite_eq_right m
      have := hp.other v1
      exact ⟨.cons ⟨this.slab, this.ver, by rw [a1]; exact this.geo, by rw [b1]; exact this.base, by rw [a1]; exact this.age, by rw [a1]; exact this.pts⟩ g2, g3,
        by rw [List.length_cons]; omega⟩
    · have m' : D.S ≤ 2 * p.age := by rw [hp.age]; exact m
      have me : L.1 < L.2 ∧ L.2 ≤ L.2 := ⟨hL.lt, le_rfl⟩
      have hF := frame_good hP hD h0 h1 hL
      obtain ⟨k, k1, k2⟩ := hp.pts
      obtain ⟨z1, z2⟩ := BelowHalf.Route.Shelf.list_spec hL.lt.le k1 hF.sorted fun z hz => (hF.inside z hz).1
      have back := fun i => back_of_path (hD.paths i)
      have LK : Looks D (LineSim D V P vs₁ (backs D)) (fun i w => V.vec w (D.v i).2 D.xp (prof P (D.v i) L.1)) (fun i => decide (L ∈ D.path i)) (reach D L.2) (lookR L.2 L) := by
        have left : ∀ i, L ∈ D.path i → (D.v i).1 ≤ L.1 := fun i hi => (back_right (back i) L (List.mem_reverse.2 hi)).1
        refine ⟨fun i l h => h.src, fun i l h => ?_, fun i l h a => ?_, fun i l h a => ?_⟩
        · by_cases c : (D.v i).1 < L.2
          · have := (cellT_spec (x := L.2) me (back i) c hX h.cells).2.2
            rw [show (D.path i).reverse = backs D i from rfl, reach_back c] at this
            unfold lookR; rw [h.src, ite_eq_left c]; exact this
          · unfold lookR; rw [h.src, ite_eq_right c]; exact Nat.zero_le _
        · have a' : L ∈ D.path i := by simpa using a
          have c : (D.v i).1 < L.2 := (left i a').trans_lt me.1
          unfold lookR; rw [h.src, ite_eq_left c]
          exact (cellT_spec (x := L.2) me (back i) c hX h.cells).1 (List.mem_reverse.2 a')
        · have a' : L ∉ D.path i := by simpa using a
          unfold lookR; rw [h.src]
          by_cases c : (D.v i).1 < L.2
          · rw [ite_eq_left c]
            exact (cellT_spec (x := L.2) me (back i) c hX h.cells).2.1 fun k => a' (List.mem_reverse.1 k)
          · rw [ite_eq_right c]; rfl
      obtain ⟨n1, n2, n3⟩ := makeT_spec G hκ hP hD h0 h1 hL (hc m) (R' := fun g => LineSim D V P (Function.update vs₁ L g) (backs D)) (put := putR L.2 L) LK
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
      set q := makeT K D.xm D.xp L (lookR L.2 L) (putR L.2 L) (D.lst L P) t.val.2 with hq
      have pl : ((p.a, L.2) : ℤ × ℤ) = L := Prod.ext hp.slab.1 rfl
      have ev : (renewT K D.S D.xm D.xp (p :: ps) ls).val = (q.val.1 :: t.val.1, q.val.2) := by
        simp only [renewT, val_bind, val_ite, ite_eq_left m', val_pure, ← ht, z1, hp.slab.2, pl, ← hq]
      have ec : (renewT K D.S D.xm D.xp (p :: ps) ls).cost = 1 + (t.cost + (p.pts.list.cost + q.cost)) := by
        simp only [renewT, cost_bind, cost_ite, ite_eq_left m', cost_pure, cost_tick, add_zero, ← ht, z1, hp.slab.2, pl, ← hq]
      refine ⟨Function.update vs₁ L q.val.1.ver, fun M hM => ?_, ?_⟩
      · rw [Function.update_of_ne (show M ≠ L from fun k => hM (by rw [k]; exact List.mem_cons_self))]
        exact g1 M fun k => hM (List.mem_cons_of_mem _ k)
      rw [ev, ec, List.filter_cons_of_pos (by simpa using m)]
      have b1 : birthS D.S A P B L = P := ite_eq_left m
      have a1 : ageS D.S A L = 0 := ite_eq_left m
      refine ⟨.cons ⟨n1.slab, by simp, by rw [a1, Function.update_self]; exact n1.geo, by rw [b1, Function.update_self]; exact n1.base, by rw [a1]; exact n1.age,
        _, n1.pts, (lst_len hP hL).trans (Nat.le_add_right _ _)⟩ (both_imp g2 fun M c hM h => h.other (Function.update_of_ne (show M ≠ L from fun k => hLn (by rw [← k]; exact hM)) _ _)), n2, ?_⟩
      rw [sum_reach'] at n3
      rw [List.length_cons, List.length_cons, Nat.succ_mul]
      have z3 : p.pts.list.cost ≤ κ * (D.S ^ 2 + D.S) + 1 :=
        z2.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (k2.trans (by omega))) _)
      have z4 : 2 * κ * (D.lst L P).length ≤ 2 * κ * D.S ^ 2 := Nat.mul_le_mul_left _ (lst_len hP hL)
      have := hg L.2
      have : t.cost + (p.pts.list.cost + q.cost) ≤ t.cost + renewPrice κ g D + 0 := by unfold renewPrice; nlinarith
      omega

/-- "is paid by the at least `S/2` events in it": the ages that disappear pay for the new copies. -/
theorem ages_renew (S : ℕ) (A : ℤ × ℤ → ℕ) : ∀ Ps : List (ℤ × ℤ), 2 * ages Ps (ageS S A) + (Ps.filter fun L => S ≤ 2 * A L).length * S ≤ 2 * ages Ps A
  | [] => by simp [ages]
  | L :: Ps => by
    have h := ages_renew S A Ps
    unfold ages at h ⊢
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    by_cases d : S ≤ 2 * A L
    · rw [List.filter_cons_of_pos (by simpa using d), List.length_cons, Nat.add_one_mul (List.length _), show ageS S A L = 0 from ite_eq_left d]; omega
    · rw [List.filter_cons_of_neg (by simpa using d), show ageS S A L = A L from ite_eq_right d]; omega

end RangeLIS.PaperText.Below
