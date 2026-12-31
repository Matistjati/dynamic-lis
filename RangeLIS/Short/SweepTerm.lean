import RangeLIS.Short.SweepCols

/-!
# Short proof: the desk of a term after a sweep

**Paper:** `lem:sweep`, *Reading*: "For an input `i`, a term uses the last version with a number `≤ i`. … So after the sweep all live maxima of (D2) are there."

`sweepDesk` reads the versions that the sweep has kept (`Kept`); `sweepDesk_good`: it is a right desk of the term.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (Ver Block Versions Layered Plain Drops famReadT)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.Curve.High (mx)
open RangeLIS.BelowHalf.Meet (Mat)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open OldRow (Old)
open Pass (Term)

/-- The desk of the term `τ` with the first item `k`: `K` is what the sweep keeps of the group. -/
def sweepDesk (d : ℕ) (K : Low.Kept Ver) (k : ℕ) (τ : TermView) (cs : List Cols) : TermDesk where
  live := match τ.body with
    | .ord s => (firstOld s.old (plainOf d τ.box s.old).slab (fun i => K.vers.getT i k) (famReadT K.store)).embed .first DeskVer.first?
    | .high _ => blankOld .none'
  site q := match τ.body with
    | .ord _ => blankOld .none'
    | .high ls => lateOld .none' (do
      let l ← nthT ls q
      return l.map fun l => (firstOld l.fst.old (l.rec' d τ.box).slab (fun i => K.vers.getT i (k + q)) (famReadT K.store)).embed .first DeskVer.first?)
  pivot q := match τ.body with
    | .ord _ => blankOld .none'
    | .high ls => lateOld .none' (do
      let l ← nthT ls q
      return l.map fun l => (secondOld (l.rec' d τ.box) (fun i => K.vers.getT i (k + q)) (famReadT K.store)).embed .second DeskVer.second?)
  edge q e x u v := do
    let c ← nthT cs q
    match c with
    | some c => c e x u v
    | none => return (0, 0)

theorem fits_mono {T : Layered} {A C : Mat} {h : ℤ → ℤ} {n κ κ' : ℕ} {W : ℤ} (H : T.Fits A C h n κ W) (hκ : κ ≤ κ') : T.Fits A C h n κ' W :=
  { H with drops := { H.drops with reads := H.drops.reads.mono hκ }, reads := H.reads.mono hκ, heights := fun p a b => ⟨(H.heights p a b).1, (H.heights p a b).2.trans hκ⟩ }

/-- **The desk of a term after a sweep is right.**  `G` is the price of what the sweep keeps, `E` that of the one-column structures. -/
theorem sweepDesk_good : ∃ P : Price, ∀ (b : ℕ) (W : Truth) (J : Place) (u D ω κ cφ cρ n₁ G E : ℕ) (fin : Prop) (V : GView) (src : List PaperText.Below.Pt) (i₀ : ℤ), W.Ok b → J.Ok W → 1 ≤ ω → W.n ≤ n₁ → V.Good W J u D ω κ cφ cρ fin (Pairs J) src i₀ →
    ∀ (B : Low.Block Ver) (A : Items) (s : ℕ → ℕ) (K : Low.Kept Ver) (F : Mat) (a₀ a₁ : ℤ), Numbered W.n (2 * L W.n) (lg W.n) V V.all.val A s → (∀ k j τ q, IsItem W V s k j τ q → k < B.N ∧ (B.term k).x₀ = τ.box.X₀) →
      K.Is B (blockI W J u V s) a₀ a₁ J.d J.e F G → ∀ j τ (cs : List Cols), (V.term j).val = some τ → (∀ ls, τ.body = .high ls → cs.length = ls.length ∧ ∀ (q : ℕ) (l : LayerView), ls[q]? = some l → 1 ≤ l.ps.size →
          ∃ c, cs[q]? = some c ∧ ∀ x, τ.box.Site x → Picks (c false x) (fun p => (l.at_ W J u).fl x p + (l.at_ W J u).sl p τ.box.C₀) E 1 l.W ∧ Picks (c true x) (fun p => (l.at_ W J u).fl x p + (l.at_ W J u).sl p τ.box.C₁) E 1 l.W) →
        (sweepDesk (lg W.n) K (s j) τ cs).Good W J u a₀ a₁ F (P.unit n₁ (ω + G) + E) τ := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => Low.twoReads.1.unit n κ + Low.oneReads.1.unit n κ + 2 * κ + κ + 1 := by cheap
  refine ⟨P, fun b W J u D ω κ cφ cρ n₁ G E fin V src i₀ hW hJ hω hn hV B A s K F a₀ a₁ hs hB hK j τ cs ej hcs => ?_⟩
  have pr := hP n₁ (ω + G)
  beta_reduce at pr
  have t := (hV.term j).2.2 τ ej
  have fine := term_fine hJ t hn
  have box := t.box.1
  have all : j ∈ V.all.val := (hV.term j).2.1.2 (by rw [ej]; simp)
  have hf : ∀ {κ'}, G ≤ κ' → (famReadT K.store).Reads (full a₀ a₁ τ.box.X₀ τ.box.X₁) F κ' := fun hκ i x f => by
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := feas_full.1 f
    have := box.x₀; have := box.x₁
    have r := hK.store i x (feas_full.2 ⟨⟨f1, f2⟩, by omega, by omega⟩)
    exact ⟨r.1, r.2.trans hκ⟩
  -- the version of an item
  have ver : ∀ q (h : q < (τ.items (lg W.n)).length) i, a₀ ≤ i → i ≤ a₁ → (K.vers.getT i (s j + q)).cost ≤ G ∧ ∃ v, (K.vers.getT i (s j + q)).val = some v ∧ τ.itemI W J u (lg W.n) q v fun x => F i x - F i τ.box.X₀ := fun q h i i1 i2 => by
    have a : IsItem W V s (s j + q) j τ q := ⟨all, ej, h, rfl⟩
    obtain ⟨k1, k2⟩ := hB _ j τ q a
    obtain ⟨c1, v, c2, c3⟩ := hK.vers i i1 i2 _ k1
    refine ⟨c1, v, c2, (blockI_iff hs a).1 ?_⟩
    rw [k2] at c3; exact c3
  unfold TermDesk.Good
  cases e : τ.body with
  | ord s' =>
    dsimp only
    obtain ⟨z1, z2⟩ := pts_ok (I := J) (u := u) hW
    have T := plain_fits (n := n₁) (d := lg W.n) (κ := ω + G) (W := (W.n : ℤ)) z1 z2 hJ.slab.2.1 (by have := Om_big W.n; omega) (Om_big W.n).1 fine ((t.ord s' e).old.mono (by omega))
    have g := firstOld_good (F := F) (i₀ := a₀) (i₁ := a₁) (ver := fun i => K.vers.getT i (s j)) (f := famReadT K.store) T.slab T.drops (hf (by omega)) fun i i1 i2 => by
      obtain ⟨c1, v, c2, c3⟩ := ver 0 (by unfold TermView.items; rw [e]; simp) i i1 i2
      refine ⟨c1.trans (by omega), v, c2, ?_⟩
      unfold TermView.itemI at c3; rw [e] at c3; exact c3
    have ev : (sweepDesk (lg W.n) K (s j) τ cs).live = (firstOld s'.old (plainOf (lg W.n) τ.box s'.old).slab (fun i => K.vers.getT i (s j)) (famReadT K.store)).embed .first DeskVer.first? := by
      unfold sweepDesk; simp only [e]
    rw [ev]
    exact ⟨_, (old_embed (e := DeskVer.first) (p := DeskVer.first?) (fun _ => rfl) g).mono (by omega)⟩
  | high ls =>
    dsimp only
    intro q l hq h1
    have hl : l ∈ ls := List.mem_of_getElem? hq
    obtain ⟨len, hc⟩ := hcs ls e
    have few := (t.high ls e).2.2.1
    have ql : q < ls.length := (List.getElem?_eq_some_iff.1 hq).1
    have T := fits_mono (layer_rec hW hJ t hω hn e hl (by omega)) (Nat.le_add_right ω G)
    obtain ⟨n1, n2⟩ := nthT_spec ls q
    have ver' : ∀ i, a₀ ≤ i → i ≤ a₁ → (K.vers.getT i (s j + q)).cost ≤ ω + G ∧ ∃ v, (K.vers.getT i (s j + q)).val = some v ∧ (l.rec' (lg W.n) τ.box).Is (l.at_ W J u).fl (l.at_ W J u).sl v fun x => F i x - F i τ.box.X₀ := fun i i1 i2 => by
      obtain ⟨c1, v, c2, c3⟩ := ver q (by unfold TermView.items; rw [e]; simpa using ql) i i1 i2
      refine ⟨c1.trans (by omega), v, c2, ?_⟩
      unfold TermView.itemI at c3; rw [e] at c3; simp only [hq] at c3; exact c3 (by omega)
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · have g := firstOld_good (F := F) (i₀ := a₀) (i₁ := a₁) (ver := fun i => K.vers.getT i (s j + q)) (f := famReadT K.store) T.slab T.drops (hf (by omega)) fun i i1 i2 => by
        obtain ⟨c1, v, c2, c3⟩ := ver' i i1 i2; exact ⟨c1, v, c2, c3.one⟩
      have g' := old_embed (e := DeskVer.first) (p := DeskVer.first?) (fun _ => rfl) g
      have ev : (sweepDesk (lg W.n) K (s j) τ cs).site q = lateOld .none' (do
          let l ← nthT ls q
          return l.map fun l => (firstOld l.fst.old (l.rec' (lg W.n) τ.box).slab (fun i => K.vers.getT i (s j + q)) (famReadT K.store)).embed .first DeskVer.first?) := by
        unfold sweepDesk; simp only [e]
      rw [ev]
      refine ⟨_, (late_good (c := ω + 1) ?_ ?_ g').mono (by omega)⟩
      · show Option.map _ (nthT ls q).val = _; rw [n1, hq]; rfl
      · show (nthT ls q).cost + 0 ≤ _; omega
    · obtain ⟨I, g⟩ := secondOld_good (F := F) (i₀ := a₀) (i₁ := a₁) (ver := fun i => K.vers.getT i (s j + q)) (f := famReadT K.store) T (hf (by omega)) ver'
      have g' := old_embed (e := DeskVer.second) (p := DeskVer.second?) (fun _ => rfl) g
      have ev : (sweepDesk (lg W.n) K (s j) τ cs).pivot q = lateOld .none' (do
          let l ← nthT ls q
          return l.map fun l => (secondOld (l.rec' (lg W.n) τ.box) (fun i => K.vers.getT i (s j + q)) (famReadT K.store)).embed .second DeskVer.second?) := by
        unfold sweepDesk; simp only [e]
      rw [ev]
      refine ⟨_, (late_good (c := ω + 1) ?_ ?_ g').mono (by omega)⟩
      · show Option.map _ (nthT ls q).val = _; rw [n1, hq]; rfl
      · show (nthT ls q).cost + 0 ≤ _; omega
    · obtain ⟨c, c1, c2⟩ := hc q l hq h1
      obtain ⟨m1, m2⟩ := nthT_spec cs q
      have up : ∀ (o : Bool) (G' : ℤ → ℤ), Picks (c o x) G' E 1 l.W → Picks ((sweepDesk (lg W.n) K (s j) τ cs).edge q o x) G' (P.unit n₁ (ω + G) + E) 1 l.W := fun o G' h u v h1 h2 h3 => by
        obtain ⟨a1, a2⟩ := h u v h1 h2 h3
        simp only [sweepDesk, val_bind, cost_bind, m1, c1]
        exact ⟨a1, by omega⟩
      exact ⟨up _ _ (c2 x hx).1, up _ _ (c2 x hx).2⟩

end RangeLIS.Short
