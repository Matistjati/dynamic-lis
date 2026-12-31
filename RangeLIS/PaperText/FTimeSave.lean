import RangeLIS.PaperText.FTimeRenew
import RangeLIS.PaperText.FTimeRoute

/-!
# `Save`: value and steps

"So `Save` takes `Õ(HR)` time, besides the pieces that are built again."
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame)
open DynLIS.CubeOuter (lg)
open RouteData (meets)

variable {ρ γ τ ν : Type} {n κ W Q : ℕ} {χ : Fin Q → ℕ} {P : Finset Pt} {D : LowData} {V : KitInv ρ γ τ ν} {K : Kit ρ γ τ ν} {cov : Frame → List Pt → List Pt → Prop} {vs : ℤ × ℤ → γ} {st : LowSt}

/-- The numbers of a low rectangle: `n` bounds all slots and heights. -/
structure LowPlan (D : LowData) (n : ℕ) : Prop where
  ok : D.Ok
  low : 0 ≤ D.x₁
  top : D.μ ≤ D.n
  high : D.z₂ ≤ n
  high' : D.n ≤ n
  wide : D.X ≤ n

theorem path_few {S : ℕ} {X : ℤ} (c : ℤ) : ∀ {Ls : List (ℤ × ℤ)} {a : ℤ}, PathOk S X a Ls → (Ls.filter fun L => L.1 < c ∧ c ≤ L.2).length ≤ 1
  | [], _, _ => Nat.zero_le _
  | L :: Ls, a, h => by
    by_cases k : L.1 < c ∧ c ≤ L.2
    · have : (Ls.filter fun L => decide (L.1 < c ∧ c ≤ L.2)) = [] := List.filter_eq_nil_iff.2 fun M hM => by
        have := RouteData.pathOk_ge h.2.2.2 M hM
        simp only [decide_eq_true_eq]; omega
      rw [List.filter_cons_of_pos (by simpa using k), this]; rfl
    · rw [List.filter_cons_of_neg (by simpa using k)]; exact path_few c h.2.2.2

theorem plan_one {D : RouteData 1} (hD : D.Ok) (h0 : 0 ≤ D.xm) (h1 : D.xp ≤ n) (h2 : 0 ≤ (D.v 0).1) (h3 : D.X ≤ n) : Plan D n 1 (D.path 0) where
  ok := hD
  low := h0
  high := h1
  nodup := (path_sorted (hD.paths 0)).imp fun h e => by rw [e] at h; exact lt_irrefl _ h
  pieces L := ⟨fun h => ⟨0, h⟩, fun ⟨i, h⟩ => by rwa [Subsingleton.elim i 0] at h⟩
  size L hL := by have := back_right (back_of_path (hD.paths 0)) L (List.mem_reverse.2 hL); omega
  few c := path_few c (hD.paths 0)

theorem LowPlan.fwd (H : LowPlan D n) : Plan D.fwd n 1 D.pathF := plan_one (D := D.fwd) (LowData.fwd_ok H.ok) H.low H.high le_rfl H.wide

theorem LowPlan.bwd (H : LowPlan D n) : Plan D.bwd n 1 D.pathB :=
  plan_one (D := D.bwd) (LowData.bwd_ok H.ok) (by have := H.top; change 0 ≤ D.n - D.μ; omega) (by have := H.low; have := H.high'; change D.n - D.x₁ ≤ n; omega)
    (by change 0 ≤ D.X - D.X; omega) H.wide

/-- With one source, `Π_c` is at most the number `g` of pieces. -/
theorem pairs_one (D : RouteData 1) (c : ℤ) : D.pairs c ≤ (D.path 0).length := by
  rw [← sum_reach]
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons, List.sum_cons, List.sum_nil, add_zero]
  unfold reach
  split_ifs
  · exact List.length_filter_le _ _
  · exact Nat.zero_le _

/-- The state of the route itself is a state for the input `0`. -/
theorem artSim_cells {r : ℕ} {D : RouteData r} (hP : OneEach P) {v : Pt} (hv : D.xm ≤ v.2) : ∀ {Ls : List (ℤ × ℤ)} {cs : List (TCell ρ γ ν)} {b : ℤ}, Back v.1 b Ls →
    List.Forall₂ (CellSim D V P vs v) Ls cs → ArtSim D V P vs v.2 (prof P v v.1) Ls cs (prof P v b)
  | [], _, b, hb, .nil => .nil fun j _ _ => by rw [show v.1 = b from hb]
  | L :: Ls, c :: cs, b, hb, .cons h hs => by
    obtain ⟨rfl, hL, hb⟩ := hb
    exact .cons (artSim_cells hP hv hb hs) h.slab h.ver h.inp h.name fun j j1 j2 => (RouteData.thru_prof hP (back_le hb) hL.le hv j1 j2).symm

/-- `q(s)` is read from the backward route. -/
theorem q_read (G : K.Good V cov n D.S κ) (bP : st.b.P = turn D.X D.n st.P) {B : TLine ρ γ ν} (hB : V.vec B.out (D.bwd.v 0).2 D.bwd.xp (prof st.b.P (D.bwd.v 0) D.bwd.X)) {t : ℤ}
    (h1 : D.x₁ ≤ t) (h2 : t ≤ D.μ) : (K.rd B.out (D.n - t)).val = qf st.P D.X D.μ t ∧ (K.rd B.out (D.n - t)).cost ≤ κ := by
  obtain ⟨a, b⟩ := G.rd hB (t := D.n - t) (by change D.n - D.μ ≤ _; omega) (by change _ ≤ D.n - D.x₁; omega)
  refine ⟨?_, b⟩
  rw [a, bP]
  unfold qf prof
  rw [ite_eq_left h2]
  exact congrArg _ (LowData.turned st.P D.X D.n D.μ t)

/-- The account for the pieces of the forward route, for each event that a piece has had. -/
def foreRate (κ S g : ℕ) : ℕ := 18 * κ * S + 6 * (g + 2)

/-- The price of `Save`, besides the new copies: `Õ(HR)`; `W` bounds `T(x₁,μ)`. -/
def savePrice (κ n g W : ℕ) : ℕ := (W + 1) * dropPrice κ n g + W + g + κ + 3

/-- What `Save` leaves behind. -/
structure Saved (D : LowData) (V : KitInv ρ γ τ ν) (n : ℕ) (st : LowSt) (L : TLow ρ γ τ ν) : Prop where
  bwd : RouteSim D.bwd V n D.pathB st.b L.bwd
  now : ∃ vs, List.Forall₂ (PieceSim D.fwd V n st.P (D.renew st).birth (D.renew st).age vs) D.pathF L.fwd.pieces ∧
    List.Forall₂ (LineSim D.fwd V st.P vs (backs D.fwd)) (nums 1) L.fwd.lines ∧ Saves D V st.P vs L.saved.toList
  first : ∃ s, L.saved.toList[0]? = some (D.x₁, s)
  size : L.saved.size ≤ n
  log : L.log = []
  count : L.count = 0

/-- **`Save`.** -/
theorem saveT_spec (H : LowPlan D n) (G : K.Good V cov n D.S κ) (hκ : 2 * lg n + 3 ≤ κ) (hc : Covers D.fwd χ D.pathF cov) (one : OneEach st.P) (bP : st.b.P = turn D.X D.n st.P)
    (young : ∀ L, st.f.age L ≤ D.S) (hg : D.fwd.GoodAt χ (D.renew st) st.P) (hW : tr st.P 0 D.X D.x₁ D.μ ≤ W) {L : TLow ρ γ τ ν} (hb : RouteSim D.bwd V n D.pathB st.b L.bwd)
    (h1 : List.Forall₂ (PieceSim D.fwd V n st.P st.f.birth st.f.age vs) D.pathF L.fwd.pieces) (h2 : List.Forall₂ (LineSim D.fwd V st.P vs (backs D.fwd)) (nums 1) L.fwd.lines) :
    let q := saveT K D L
    Saved D V n st q.val ∧ q.cost + foreRate κ D.S D.pathF.length * ages D.pathF (D.renew st).age ≤ foreRate κ D.S D.pathF.length * ages D.pathF st.f.age + savePrice κ n D.pathF.length W := by
  have hD := H.ok
  have Hf := H.fwd
  have hb' := hb
  obtain ⟨vb, -, b2⟩ := hb
  obtain ⟨vs₁, -, r2, r3, r4⟩ := renewT_spec G hκ one Hf.ok Hf.low Hf.high (g := D.pathF.length) (pairs_one D.fwd) Hf.nodup (fun L hL => ⟨Hf.slab hL, by
    have := back_right (back_of_path (Hf.ok.paths 0)) L (List.mem_reverse.2 hL); exact this.2.2, young L, fun k => by
    have g := hg 0 L hL
    have hb : (D.renew st).birth L = st.P := ite_eq_left k
    refine hc (fun _ => st.P) _ L hL one one ?_
    unfold RouteData.piece at g ⊢
    rw [hb] at g; exact g⟩) h1 h2
  change List.Forall₂ _ _ (renewT K D.S D.x₁ D.z₂ L.fwd.pieces L.fwd.lines).val.1 at r2
  change List.Forall₂ _ _ (renewT K D.S D.x₁ D.z₂ L.fwd.pieces L.fwd.lines).val.2 at r3
  change (renewT K D.S D.x₁ D.z₂ L.fwd.pieces L.fwd.lines).cost ≤ _ at r4
  set f := renewT K D.S D.x₁ D.z₂ L.fwd.pieces L.fwd.lines with hf
  have r3' := r3
  have nm : nums 1 = [0] := rfl
  rw [nm] at r3' b2
  obtain ⟨F, Fs, hF, hFs, eF⟩ := List.forall₂_cons_left_iff.1 r3'
  obtain ⟨B, Bs, hB, hBs, eB⟩ := List.forall₂_cons_left_iff.1 b2
  have q0 := q_read (V := V) G bP hB.out (t := D.x₁) le_rfl hD.starts.le
  have val0 : qf st.P D.X D.μ D.x₁ = (tr st.P 0 D.X D.x₁ D.μ : ℤ) := by unfold qf; rw [ite_eq_left hD.starts.le]
  have geo : ∀ L ∈ D.pathF.reverse, ∃ k, V.geo (vs₁ L) (D.fwd.frame L) (D.fwd.lst L st.P) k := fun M hM => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_reverse.1 hM)
    exact ⟨_, ((List.forall₂_iff_get.1 r2).2 k hk (r2.length_eq ▸ hk)).geo⟩
  have s0 : StateSim D.fwd V st.P vs₁ D.x₁ (art (qf st.P D.X D.μ) D.x₁) D.pathF.reverse ⟨F.cells, F.out⟩ := by
    refine ⟨_, (artSim_cells one (v := (0, D.x₁)) le_rfl (back_of_path hD.pathsF) hF.cells).input fun j j1 _ => ?_, hF.out⟩
    rw [prof_own, lem_drops.1 j j1]
  obtain ⟨d1, d2, d3, d4, d5⟩ := dropsT_spec hD G (by have := H.top; have := H.high'; have := H.low; omega) geo (q := fun s => K.rd B.out (D.n - s)) (fun t t1 t2 => q_read G bP hB.out t1 t2)
    (tr st.P 0 D.X D.x₁ D.μ) D.x₁ ⟨F.cells, F.out⟩ le_rfl hD.starts val0 s0
  set ss := dropsT K (fun s => K.rd B.out (D.n - s)) D.x₁ D.μ (tr st.P 0 D.X D.x₁ D.μ) D.x₁ ⟨F.cells, F.out⟩ with hss
  have v0 : (K.rd B.out (D.n - D.x₁)).val.toNat = tr st.P 0 D.X D.x₁ D.μ := by rw [q0.1, val0]; rfl
  intro q
  have ev : q.val = ⟨⟨f.val.1, f.val.2⟩, L.bwd, ((D.x₁, ⟨F.cells, F.out⟩) :: ss.val).toArray, [], 0⟩ := by
    simp only [q, saveT, val_bind, ← hf, eF, eB, v0, ← hss, val_toArrayL, val_pure]
  have ec : q.cost = f.cost + ((K.rd B.out (D.n - D.x₁)).cost + (ss.cost + (ss.val.length + 2))) := by
    simp only [q, saveT, cost_bind, ← hf, eF, eB, v0, ← hss, cost_toArrayL, cost_pure, List.length_cons, add_zero]
  rw [ev, ec]
  refine ⟨⟨hb', ⟨vs₁, r2, r3, by rw [List.toList_toArray]; exact d1⟩, ⟨_, by rw [List.toList_toArray]; rfl⟩, ?_, rfl, rfl⟩, ?_⟩
  · have := H.top; have := H.high'; have := H.low
    simp only [List.size_toArray, List.length_cons]; omega
  have k1 := ages_renew D.S st.f.age D.pathF
  change 2 * ages D.pathF (D.renew st).age + _ ≤ _ at k1
  have hS := Hf.ok.size
  change 1 ≤ D.S at hS
  have k2 : (tr st.P 0 D.X D.x₁ D.μ + 1) * dropPrice κ n D.pathF.length ≤ (W + 1) * dropPrice κ n D.pathF.length := Nat.mul_le_mul_right _ (by omega)
  unfold savePrice foreRate
  unfold renewPrice at r4
  change f.cost ≤ _ + _ * (3 * κ * D.S ^ 2 + 2 * κ * D.S + κ + 3 + 3 * (D.pathF.length + 1)) at r4
  change f.cost ≤ _ + (D.pathF.filter fun L => D.S ≤ 2 * st.f.age L).length * _ at r4
  generalize (D.pathF.filter fun L => D.S ≤ 2 * st.f.age L).length = du at *
  generalize ages D.pathF (D.renew st).age = Φ' at *
  generalize ages D.pathF st.f.age = Φ at *
  generalize D.pathF.length = g at *
  generalize (W + 1) * dropPrice κ n g = dp at *
  generalize (tr st.P 0 D.X D.x₁ D.μ + 1) * dropPrice κ n g = dp' at *
  generalize D.S = S at *
  have m1 : (9 * κ * S + 3 * (g + 2)) * (2 * Φ' + du * S) ≤ (9 * κ * S + 3 * (g + 2)) * (2 * Φ) := Nat.mul_le_mul_left _ k1
  have m2 : du * (3 * κ * S ^ 2 + 2 * κ * S + κ + 3 + 3 * (g + 1)) ≤ (9 * κ * S + 3 * (g + 2)) * (du * S) := by
    have e1 : 3 * κ * S ^ 2 + 2 * κ * S + κ + 3 ≤ 9 * κ * S ^ 2 := by
      have : S ≤ S ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left κ this, Nat.mul_le_mul_left κ (hS.trans this)]
    have e2 : 3 * (g + 1) ≤ 3 * (g + 2) * S := by nlinarith
    calc du * (3 * κ * S ^ 2 + 2 * κ * S + κ + 3 + 3 * (g + 1)) ≤ du * (9 * κ * S ^ 2 + 3 * (g + 2) * S) := Nat.mul_le_mul_left _ (Nat.add_le_add e1 e2)
      _ = _ := by ring
  have m3 : (18 * κ * S + 6 * (g + 2)) * Φ' = (9 * κ * S + 3 * (g + 2)) * (2 * Φ') := by ring
  have m4 : (18 * κ * S + 6 * (g + 2)) * Φ = (9 * κ * S + 3 * (g + 2)) * (2 * Φ) := by ring
  have q0' := q0.2
  rw [m3, m4]
  rw [Nat.mul_add] at m1
  omega

end RangeLIS.PaperText.Below
