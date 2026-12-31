import RangeLIS.PaperText.FTimeSlice

/-!
# The birth of a route, second part: "the route is built in `Õ(m + gS)` time"

The static scores are a contract (`Static`): built in `Õ(m + r)`, and one profile of a source at one cut in `Õ(1)`.  This is `lem:static-scores` for the `r` sources.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame Start)
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν σ : Type} {r Q : ℕ} {χ : Fin Q → ℕ} {P : Finset Pt} {D : RouteData r} {n κ c₀ : ℕ} {Ps : List (ℤ × ℤ)} {vs : ℤ × ℤ → γ}
  {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Pt → List Pt → Prop}

/-- **The static scores as a contract with its price**: "one structure of `lem:static-scores` for all `r` sources" is built in `κ(r + m + 1)` steps, and gives the profile of a source at a cut,
as a store that can be read and changed, in `κ` steps. -/
structure Static (W : Start σ ρ) (D : RouteData r) (V : KitInv ρ γ τ ν) (P : Finset Pt) (κ : ℕ) : Prop where
  build : (W.build ((nums r).map D.v) (D.points P)).cost ≤ κ * (r + (D.points P).length + 1)
  root : ∀ (i : Fin r) (x : ℤ), (D.v i).1 ≤ x → x ≤ D.X → let q := W.root D.xp (W.build ((nums r).map D.v) (D.points P)).val i (D.v i) x;
    V.vec q.val (D.v i).2 D.xp (prof P (D.v i) x) ∧ q.cost ≤ κ

/-- The question "is this piece on the path of this source?" is answered in `κ` steps.  For the division of the text it is a comparison of slots. -/
def Knows (D : RouteData r) (Ps : List (ℤ × ℤ)) (κ : ℕ) (on : ℕ → ℤ × ℤ → Steps Bool) : Prop :=
  ∀ (i : Fin r), ∀ L ∈ Ps, (on i L).val = decide (L ∈ D.path i) ∧ (on i L).cost ≤ κ

/-- A program that gives the profiles at the birth. -/
def Roots (D : RouteData r) (V : KitInv ρ γ τ ν) (P : Finset Pt) (κ : ℕ) (mk : ℕ → Pt → ℤ → Steps ρ) : Prop :=
  ∀ (i : Fin r) (x : ℤ), (D.v i).1 ≤ x → x ≤ D.X → V.vec (mk i (D.v i) x).val (D.v i).2 D.xp (prof P (D.v i) x) ∧ (mk i (D.v i) x).cost ≤ κ

/-- The pieces of `Ms` that are on the path of the source `i`, the last one first. -/
def part' (D : RouteData r) (Ms : List (ℤ × ℤ)) (i : Fin r) : List (ℤ × ℤ) := (Ms.filter fun L => decide (L ∈ D.path i)).reverse

theorem linesT_spec {mk : ℕ → Pt → ℤ → Steps ρ} (hm : Roots D V P κ mk) (hX : ∀ i, (D.v i).1 ≤ D.X) : ∀ is : List (Fin r),
    let q := linesT (γ := γ) (ν := ν) mk D.X (is.map fun i : Fin r => ((i : ℕ), D.v i)); List.Forall₂ (LineSim D V P vs (part' D [])) is q.val ∧ q.cost ≤ 1 + is.length * (κ + 1)
  | [] => ⟨.nil, by simp [linesT]⟩
  | i :: is => by
    obtain ⟨g1, g2⟩ := linesT_spec hm hX is
    obtain ⟨m1, m2⟩ := hm i D.X (hX i) le_rfl
    intro q
    refine ⟨.cons ⟨rfl, rfl, .nil, m1⟩ g1, ?_⟩
    simp only [q, List.map_cons, linesT, cost_bind, cost_tick, cost_pure, List.length_cons, Nat.succ_mul]
    omega

/-- The steps for one piece with `k` points. -/
def newPrice (κ S k : ℕ) : ℕ := 3 * κ * k + 15 * κ * S

theorem piecesT_spec (G : K.Good V cov n D.S κ) (hκ : 2 * lg n + 3 ≤ κ) (hP : OneEach P) (hD : D.Ok) (h0 : 0 ≤ D.xm) (h1 : D.xp ≤ n)
    {mk : ℕ → Pt → ℤ → Steps ρ} (hm : Roots D V P κ mk) {on : ℕ → ℤ × ℤ → Steps Bool} (ho : Knows D Ps κ on) :
    ∀ {Ls done : List (ℤ × ℤ)} {ls : List (TLine ρ γ ν)} {vs : ℤ × ℤ → γ}, (∀ L ∈ Ls, L ∈ Ps ∧ SlabOk D n L ∧ L.1 ≤ D.X ∧ cov (D.frame L) (D.lst L P) (D.lst L P)) → (done ++ Ls).Nodup →
    List.Forall₂ (LineSim D V P vs (part' D done)) (nums r) ls → let q := piecesT K D.xm D.xp on mk (D.points P).toArray Ls ls
    ∃ vs₁ : ℤ × ℤ → γ, (∀ L, L ∉ Ls → vs₁ L = vs L) ∧ List.Forall₂ (PieceSim D V n P (fun _ => P) (fun _ => 0) vs₁) Ls q.val.1 ∧
      List.Forall₂ (LineSim D V P vs₁ (part' D (done ++ Ls))) (nums r) q.val.2 ∧ q.cost ≤ 1 + (Ls.map fun L => newPrice κ D.S (D.lst L P).length).sum
  | [], done, ls, vs, _, _, hl => ⟨vs, fun _ _ => rfl, .nil, by rw [List.append_nil]; exact hl, by simp [piecesT]⟩
  | L :: Ls, done, ls, vs, hh, hn, hl => by
    obtain ⟨hLP, hL, hLX, hc⟩ := hh L List.mem_cons_self
    obtain ⟨z1, z2⟩ := sliceT_spec (points_sorted (D := D) hP) (points_len hP h0 h1) L
    rw [points_slab hP] at z1
    rw [z1] at z2
    have hn' : (done ++ [L] ++ Ls).Nodup := by rw [List.append_assoc]; exact hn
    have hLd : L ∉ done := fun h => (List.nodup_append.1 hn).2.2 L h L List.mem_cons_self rfl
    have hLl : L ∉ Ls := (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1
    have left : ∀ i, L ∈ D.path i → (D.v i).1 ≤ L.1 := fun i hi => (back_right (back_of_path (hD.paths i)) L (List.mem_reverse.2 hi)).1
    have LK : Looks D (LineSim D V P vs (part' D done)) (fun i w => V.vec w (D.v i).2 D.xp (prof P (D.v i) L.1)) (fun i => decide (L ∈ D.path i)) (fun _ => 2 * κ)
        (lookB on mk L) := by
      refine ⟨fun i l h => h.src, fun i l h => ?_, fun i l h a => ?_, fun i l h a => ?_⟩
      · obtain ⟨o1, o2⟩ := ho i L hLP
        simp only [lookB, h.num, h.src, cost_bind, cost_ite]
        split_ifs with b
        · rw [o1, decide_eq_true_eq] at b
          have := (hm i L.1 (left i b) hLX).2
          rw [cost_pure]; omega
        · rw [cost_pure]; omega
      · obtain ⟨o1, o2⟩ := ho i L hLP
        have a' : L ∈ D.path i := by simpa using a
        exact ⟨_, by simp only [lookB, h.num, h.src, val_bind, val_ite, o1, a, ite_true, val_pure], (hm i L.1 (left i a') hLX).1⟩
      · obtain ⟨o1, o2⟩ := ho i L hLP
        simp only [lookB, h.num, h.src, val_bind, val_ite, o1, a, Bool.false_eq_true, ite_false, val_pure]
    obtain ⟨n1, n2, n3⟩ := makeT_spec G hκ hP hD h0 h1 hL hc (R' := fun g => LineSim D V P (Function.update vs L g) (part' D (done ++ [L]))) (put := putB L) LK
      (fun i a => left i (by simpa using a))
      (fun g i l w y h a hw hy => ⟨⟨h.num, h.src, by
        unfold part'
        rw [List.filter_append, List.filter_cons_of_pos (by simpa using a), List.filter_nil, List.reverse_append]
        refine .cons ⟨⟨rfl, rfl⟩, by simp, hw, by simpa using hy⟩ (both_imp h.cells fun M c hM hc' => ?_)
        have ne : M ≠ L := fun k => hLd (by rw [← k]; exact (List.mem_filter.1 (List.mem_reverse.1 hM)).1)
        have u := Function.update_of_ne ne g vs
        exact ⟨hc'.slab, hc'.ver.trans u.symm, hc'.inp, by rw [u]; exact hc'.name⟩, h.out⟩, by simp [putB]⟩)
      (fun g i l h a => ⟨h.num, h.src, by
        have e : part' D (done ++ [L]) i = part' D done i := by
          unfold part'; rw [List.filter_append, List.filter_cons_of_neg (by simpa using a), List.filter_nil, List.append_nil]
        rw [e]
        refine both_imp h.cells fun M c hM hc' => ?_
        have ne : M ≠ L := fun k => hLd (by rw [← k]; exact (List.mem_filter.1 (List.mem_reverse.1 hM)).1)
        have u := Function.update_of_ne ne g vs
        exact ⟨hc'.slab, hc'.ver.trans u.symm, hc'.inp, by rw [u]; exact hc'.name⟩, h.out⟩) hl
    set p := makeT K D.xm D.xp L (lookB on mk L) (putB L) (D.lst L P) ls with hp
    obtain ⟨vs₁, g1, g2, g3, g4⟩ := piecesT_spec G hκ hP hD h0 h1 hm ho (Ls := Ls) (fun M hM => hh M (List.mem_cons_of_mem _ hM)) hn' n2
    have v1 : vs₁ L = p.val.1.ver := (g1 L hLl).trans (Function.update_self _ _ _)
    intro q
    have ev : q.val = (p.val.1 :: (piecesT K D.xm D.xp on mk (D.points P).toArray Ls p.val.2).val.1, (piecesT K D.xm D.xp on mk (D.points P).toArray Ls p.val.2).val.2) := by
      simp only [q, piecesT, val_bind, val_pure, z1, ← hp]
    have ec : q.cost = 1 + ((sliceT (D.points P).toArray L).cost + (p.cost + (piecesT K D.xm D.xp on mk (D.points P).toArray Ls p.val.2).cost)) := by
      simp only [q, piecesT, cost_bind, cost_pure, cost_tick, z1, ← hp, add_zero]
    rw [ev, ec]
    refine ⟨vs₁, fun M hM => ?_, .cons ⟨n1.slab, v1.symm, by rw [v1]; exact n1.geo, by rw [v1]; exact n1.base, n1.age, _, n1.pts, (lst_len hP hL).trans (Nat.le_add_right _ _)⟩ g2,
      by rw [show done ++ L :: Ls = done ++ [L] ++ Ls by simp]; exact g3, ?_⟩
    · exact (g1 M fun k => hM (List.mem_cons_of_mem _ k)).trans (Function.update_of_ne (show M ≠ L from fun k => hM (by rw [k]; exact List.mem_cons_self)) _ _)
    · rw [List.map_cons, List.sum_cons]
      simp only [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul] at n3
      have e1 : r * (2 * κ + 1) ≤ D.S * (2 * κ + 1) := Nat.mul_le_mul_right _ hD.few
      have S1 := hD.size
      have hκ3 : 3 ≤ κ := by omega
      have e2 : κ ≤ κ * D.S := Nat.le_mul_of_pos_right _ S1
      have e3 : 3 * D.S ≤ κ * D.S := Nat.mul_le_mul_right _ hκ3
      have e4 : 3 * (D.lst L P).length ≤ κ * (D.lst L P).length := Nat.mul_le_mul_right _ hκ3
      generalize (Ls.map fun L => newPrice κ D.S (D.lst L P).length).sum = s at *
      unfold newPrice
      nlinarith

end RangeLIS.PaperText.Below
