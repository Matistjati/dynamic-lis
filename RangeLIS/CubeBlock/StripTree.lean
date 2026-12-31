module

public import RangeLIS.CubeBlock.StripKer

/-!
# A point comes or goes in the tree (`togT_spec`)

`TInv T l r Z`: the node for the positions `(l, r]` stores the four kernels of `pts l r Z`, and so on below; a missing node has no points.
Nothing of the tree depends on points outside `(l, r]` (`TInv.congr`), so an update opens one path from the root to a leaf, and on its way back it
renews the four kernels of each node from those of its children (`newKers_spec`). A range of at most `2 ^ i` positions costs `i + 1` times the
price of a node (`togT_spec`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS DirectLIS

variable {X Y : ℤ} {P Q : ℤ → ℤ} {κ n h : ℕ} {z : Point} {l r d : ℤ} {p q : Eye} {Z Z' : Grid}
variable {δ : Type} {O : DomOps δ} {invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop} {D : Price}

/-! ### The points of a node -/

theorem InGrid.nodup (h : InGrid X Y Z) : Z.Nodup := h.keys.of_map

theorem pts_erase (hZ : Z.Nodup) : pts l r (Z.erase z) = (pts l r Z).erase z := by
  rw [hZ.erase_eq_filter, List.Nodup.erase_eq_filter (show (pts l r Z).Nodup from hZ.filter _)]
  unfold pts
  rw [List.filter_filter, List.filter_filter]
  exact List.filter_congr fun w _ => Bool.and_comm _ _

theorem Flip.pts (hf : Flip Z Z' z) (hZ : Z.Nodup) (hZ' : Z'.Nodup) (hz : l < z.1 ∧ z.1 ≤ r) : Flip (pts l r Z) (pts l r Z') z := by
  rcases hf with ⟨a, b, c⟩ | ⟨a, c⟩
  · exact Or.inl ⟨fun g => a (mem_pts.1 g).1, mem_pts.2 ⟨b, hz⟩, by rw [c, pts_erase hZ']⟩
  · exact Or.inr ⟨mem_pts.2 ⟨a, hz⟩, by rw [c, pts_erase hZ]⟩

theorem Flip.pts_out (hf : Flip Z Z' z) (hZ : Z.Nodup) (hZ' : Z'.Nodup) (hz : ¬ (l < z.1 ∧ z.1 ≤ r)) :
    K6.pts l r Z' = K6.pts l r Z := by
  rcases hf with ⟨-, -, c⟩ | ⟨-, c⟩
  · rw [c, pts_erase hZ', List.erase_of_not_mem fun g => hz (mem_pts.1 g).2]
  · rw [c, pts_erase hZ, List.erase_of_not_mem fun g => hz (mem_pts.1 g).2]

/-- A node of one position has at most one point. -/
theorem leaf_points (hZ : InGrid X Y Z) (hr : r ≤ l + 1) (hz : z ∈ pts l r Z) : pts l r Z = [z] := by
  have hs : Sorted (pts l r Z) := (inGrid_pts hZ).sorted
  have hx : ∀ w ∈ pts l r Z, w.1 = r := fun w hw => by have := (mem_pts.1 hw).2; omega
  match e : pts l r Z with
  | [] => rw [e] at hz; simp at hz
  | [w] => rw [e] at hz; rw [List.mem_singleton.1 hz]
  | w :: w' :: L =>
    rw [e] at hs hx
    have a := (List.pairwise_cons.1 hs).1 w' (by simp)
    have b := hx w (by simp); have c := hx w' (by simp); omega

theorem leaf_entry (hZ : InGrid X Y Z) (hZ' : InGrid X Y Z') (hr : r ≤ l + 1) (hf : Flip (pts l r Z) (pts l r Z') z) (u v : Point)
    (h1 : u.1 < z.1) (h2 : u.2 < z.2) (h3 : z.1 ≤ v.1) (h4 : z.2 ≤ v.2) : score (pts l r Z') u v = 1 - score (pts l r Z) u v := by
  have one : score [z] u v = 1 := by
    unfold score
    rw [List.filter_cons_of_pos (by unfold WaveLIS.interior; exact decide_eq_true ⟨h1, h2, h3, h4⟩)]
    exact congrArg Nat.cast (le_antisymm (DynLIS.lis_le_length _) (DynLIS.le_lis (List.Sublist.refl _) (List.pairwise_singleton _ z.2)))
  have nil : score [] u v = 0 := rfl
  rcases hf with ⟨-, b, c⟩ | ⟨b, c⟩
  · rw [leaf_points hZ' hr b] at c ⊢
    rw [c]; simp [one, nil]
  · rw [leaf_points hZ hr b] at c ⊢
    rw [c]; simp [one, nil]

/-! ### The invariant -/

/-- The four kernels of a node. -/
def KersInv (invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop) (n : ℕ) (X Y : ℤ) (P Q : ℤ → ℤ) (N : Grid) (k : Kers δ) : Prop :=
  Holds invD n X Y (mat P Q N) (mat P Q []) k.pq ∧ Holds invD n X Y (mat P (K1.top X Y) N) (mat P (K1.top X Y) []) k.pt ∧
    Holds invD n X Y (mat K1.bot Q N) (mat K1.bot Q []) k.bq ∧ Holds invD n X Y (mat K1.bot (K1.top X Y) N) (mat K1.bot (K1.top X Y) []) k.bt

def TInv (invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop) (n : ℕ) (X Y : ℤ) (P Q : ℤ → ℤ) : Tree δ → ℤ → ℤ → Grid → Prop
  | .nil, l, r, Z => pts l r Z = []
  | .node k a b, l, r, Z => KersInv invD n X Y P Q (pts l r Z) k ∧
      (l + 1 < r → TInv invD n X Y P Q a l ((l + r) / 2) Z ∧ TInv invD n X Y P Q b ((l + r) / 2) r Z)

theorem TInv.congr : ∀ {T : Tree δ} {l r : ℤ} {Z Z' : Grid}, TInv invD n X Y P Q T l r Z → pts l r Z' = pts l r Z → TInv invD n X Y P Q T l r Z'
  | .nil, _, _, _, _, h, e => e.trans h
  | .node k a b, l, r, Z, Z', h, e => by
    refine ⟨by rw [e]; exact h.1, fun g => ⟨TInv.congr (h.2 g).1 ?_, TInv.congr (h.2 g).2 ?_⟩⟩
    · rw [← pts_pts (l := l) (r := r) le_rfl (by omega), e, pts_pts le_rfl (by omega)]
    · rw [← pts_pts (l := l) (r := r) (by omega) le_rfl, e, pts_pts (by omega) le_rfl]

theorem TInv.ker {T : Tree δ} (h : TInv invD n X Y P Q T l r Z) : KInv invD n X Y P Q (pts l r Z) T.pq ∧
    KInv invD n X Y P (K1.top X Y) (pts l r Z) T.pt ∧ KInv invD n X Y K1.bot Q (pts l r Z) T.bq ∧
    KInv invD n X Y K1.bot (K1.top X Y) (pts l r Z) T.bt := by
  match T with
  | .nil => exact ⟨h, h, h, h⟩
  | .node k a b => exact h.1

theorem holds_empty (hO : DomGood O invD D) (m : ℤ → ℤ → ℤ) : Holds invD n X Y m m (O.empty n).val :=
  ⟨_, (hO n).1.1, fun _ _ _ _ => (sub_self _).symm⟩

theorem open_spec (hO : DomGood O invD D) {T : Tree δ} (h : TInv invD n X Y P Q T l r Z) :
    KersInv invD n X Y P Q (pts l r Z) (open' O n T).val.1 ∧
      (l + 1 < r → TInv invD n X Y P Q (open' O n T).val.2.1 l ((l + r) / 2) Z ∧ TInv invD n X Y P Q (open' O n T).val.2.2 ((l + r) / 2) r Z) ∧
      (open' O n T).cost ≤ 4 * D.unit n 0 := by
  match T with
  | .nil =>
    have h : pts l r Z = [] := h
    refine ⟨by rw [h]; exact ⟨holds_empty hO _, holds_empty hO _, holds_empty hO _, holds_empty hO _⟩, fun g => ⟨?_, ?_⟩, ?_⟩
    · change pts _ _ Z = []
      rw [← pts_pts (l := l) (r := r) le_rfl (by omega), h]; rfl
    · change pts _ _ Z = []
      rw [← pts_pts (l := l) (r := r) (by omega) le_rfl, h]; rfl
    · have := (hO n).1.2
      simp only [open', cost_bind, cost_pure]; omega
  | .node k a b => exact ⟨h.1, h.2, by simp [open']⟩

/-! ### The four kernels of a node -/

/-- The four pairs of cuts. -/
theorem NodeHyp.four (H : NodeHyp n κ h X Y l r P Q p q Z Z' z) : NodeHyp n κ h X Y l r P (K1.top X Y) p (topE X Y) Z Z' z ∧
    NodeHyp n κ h X Y l r K1.bot Q botE q Z Z' z ∧ NodeHyp n κ h X Y l r K1.bot (K1.top X Y) botE (topE X Y) Z Z' z := by
  have hz := H.box
  have t := K1.isCut_top H.hX H.hY; have b := K1.isCut_bot H.hX H.hY
  have nt : ¬ Past (K1.top X Y) z := by unfold Past K1.top; omega
  have pb : Past K1.bot z := by unfold Past K1.bot; omega
  exact ⟨⟨H.hX, H.hY, H.hn, H.hP, t, K1.under_top H.hP, H.hp, reads_top, H.hZ, H.hZ', H.flip, H.past, nt, H.low, H.low'⟩,
    ⟨H.hX, H.hY, H.hn, b, H.hQ, K1.under_bot H.hQ, reads_bot, H.hq, H.hZ, H.hZ', H.flip, pb, H.npast, H.low, H.low'⟩,
    ⟨H.hX, H.hY, H.hn, b, t, K1.under_bot t, reads_bot, reads_top, H.hZ, H.hZ', H.flip, pb, nt, H.low, H.low'⟩⟩

/-- What the update of a node returns, in at most `c` steps. -/
def NodeOK (invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop) (n : ℕ) (X Y : ℤ) (P Q : ℤ → ℤ) (N N' : Grid) (z : Point) (c : ℕ)
    (o : Run (Kers δ × Moves × Cells)) : Prop :=
  KersInv invD n X Y P Q N' o.val.1 ∧ IsMoves X Y P Q N N' o.val.2.1 ∧ IsBox X Y P Q N' z o.val.2.2 ∧ o.cost ≤ c

theorem newKers_spec (H : NodeHyp n κ h X Y l r P Q p q Z Z' z) (hO : DomGood O invD D) (tog : ToggleStmt) (hh : h ≤ n + 2) {k : Kers δ}
    (hk : KersInv invD n X Y P Q (pts l r Z) k) {a b : Tree δ} {leaf : Bool}
    (hl : leaf = true → r ≤ l + 1)
    (hn : leaf = false → l ≤ d ∧ d ≤ r ∧ TInv invD n X Y P Q a l d Z' ∧ TInv invD n X Y P Q b d r Z') :
    NodeOK invD n X Y P Q (pts l r Z) (pts l r Z') z (4 * (cKer D n κ * (h + 1))) (newKers O n X Y p q z leaf d k a b) := by
  obtain ⟨H2, H3, H4⟩ := H.four
  obtain ⟨k1, k2, k3, k4⟩ := hk
  suffices g : KerOK invD n X Y P Q (pts l r Z) (pts l r Z') z (cKer D n κ * (h + 1)) (newKer O n X Y z leaf d p q k.pq a.pq b.pq a.pt b.bq) ∧
      KerOK invD n X Y P (K1.top X Y) (pts l r Z) (pts l r Z') z (cKer D n κ * (h + 1))
        (newKer O n X Y z leaf d p (topE X Y) k.pt a.pt b.pt a.pt b.bt) ∧
      KerOK invD n X Y K1.bot Q (pts l r Z) (pts l r Z') z (cKer D n κ * (h + 1)) (newKer O n X Y z leaf d botE q k.bq a.bq b.bq a.bt b.bq) ∧
      KerOK invD n X Y K1.bot (K1.top X Y) (pts l r Z) (pts l r Z') z (cKer D n κ * (h + 1))
        (newKer O n X Y z leaf d botE (topE X Y) k.bt a.bt b.bt a.bt b.bt) by
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, -, -, b4⟩, ⟨c1, -, -, c4⟩, d1, -, -, d4⟩ := g
    refine ⟨⟨a1, b1, c1, d1⟩, a2, a3, ?_⟩
    simp only [newKers, cost_bind, cost_pure]; omega
  cases leaf with
  | true =>
    have one := leaf_entry H.hZ H.hZ' (hl rfl) H.flip
    exact ⟨newKer_leaf H hO tog one k1, newKer_leaf H2 hO tog one k2, newKer_leaf H3 hO tog one k3, newKer_leaf H4 hO tog one k4⟩
  | false =>
    obtain ⟨g1, g2, g3, g4⟩ := hn rfl
    obtain ⟨u1, u2, u3, u4⟩ := g3.ker
    obtain ⟨v1, v2, v3, v4⟩ := g4.ker
    exact ⟨newKer_node H hO tog hh ⟨g1, g2, u1, v1, u2, v3⟩ k1, newKer_node H2 hO tog hh ⟨g1, g2, u2, v2, u2, v4⟩ k2,
      newKer_node H3 hO tog hh ⟨g1, g2, u3, v3, u4, v3⟩ k3, newKer_node H4 hO tog hh ⟨g1, g2, u4, v4, u4, v4⟩ k4⟩

/-! ### The path -/

def cTog (D : Price) (n κ h : ℕ) : ℕ := 1 + 4 * D.unit n 0 + 4 * (cKer D n κ * (h + 1))

/-- What does not change on the path. -/
structure PathHyp (n κ h : ℕ) (X Y : ℤ) (P Q : ℤ → ℤ) (p q : Eye) (Z Z' : Grid) (z : Point) : Prop where
  hX : 0 ≤ X
  hY : 0 ≤ Y
  hn : X + Y ≤ n
  hP : IsCut X Y P
  hQ : IsCut X Y Q
  PQ : Under X Y P Q
  hp : Reads P p κ
  hq : Reads Q q κ
  hZ : InGrid X Y Z
  hZ' : InGrid X Y Z'
  flip : Flip Z Z' z
  past : Past P z
  npast : ¬ Past Q z
  low : lis (Z.map Prod.snd) ≤ h
  low' : lis (Z'.map Prod.snd) ≤ h

theorem PathHyp.node (H : PathHyp n κ h X Y P Q p q Z Z' z) (hz : l < z.1 ∧ z.1 ≤ r) : NodeHyp n κ h X Y l r P Q p q Z Z' z :=
  ⟨H.hX, H.hY, H.hn, H.hP, H.hQ, H.PQ, H.hp, H.hq, H.hZ, H.hZ', Flip.pts H.flip (InGrid.nodup H.hZ) (InGrid.nodup H.hZ') hz, H.past, H.npast,
    (DynLIS.lis_mono (List.filter_sublist.map _)).trans H.low, (DynLIS.lis_mono (List.filter_sublist.map _)).trans H.low'⟩

theorem togT_spec (H : PathHyp n κ h X Y P Q p q Z Z' z) (hO : DomGood O invD D) (tog : ToggleStmt) (hh : h ≤ n + 2) :
    ∀ (i : ℕ) (l r : ℤ) (T : Tree δ), r - l ≤ 2 ^ i → l < z.1 → z.1 ≤ r → TInv invD n X Y P Q T l r Z →
      let o := togT O n X Y p q z l r T
      TInv invD n X Y P Q o.val.1 l r Z' ∧ IsMoves X Y P Q (pts l r Z) (pts l r Z') o.val.2.1 ∧ IsBox X Y P Q (pts l r Z') z o.val.2.2 ∧
        o.cost ≤ cTog D n κ h * (i + 1) := by
  intro i
  induction i with
  | zero =>
    intro l r T hi h1 h2 hT
    obtain ⟨o1, -, o3⟩ := open_spec hO hT
    obtain ⟨a1, a2, a3, a4⟩ := newKers_spec (d := l) (leaf := true) (a := .nil) (b := .nil) (H.node ⟨h1, h2⟩) hO tog hh o1
      (fun _ => by rw [pow_zero] at hi; omega) (fun g => by simp at g)
    have g : ¬ l + 1 < r := by rw [pow_zero] at hi; omega
    rw [togT]
    simp only [dite_eq_right g, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    refine ⟨⟨a1, fun g' => absurd g' g⟩, a2, a3, ?_⟩
    unfold cTog; omega
  | succ i ih =>
    intro l r T hi h1 h2 hT
    obtain ⟨o1, o2, o3⟩ := open_spec hO hT
    have N := H.node ⟨h1, h2⟩
    have nd := InGrid.nodup H.hZ; have nd' := InGrid.nodup H.hZ'
    rw [pow_succ] at hi
    have grow : cTog D n κ h * (i + 1 + 1) = cTog D n κ h * (i + 1) + cTog D n κ h := by ring
    have cu : cTog D n κ h = 1 + 4 * D.unit n 0 + 4 * (cKer D n κ * (h + 1)) := rfl
    by_cases g : l + 1 < r
    · obtain ⟨t1, t2⟩ := o2 g
      by_cases c : z.1 ≤ (l + r) / 2
      · obtain ⟨b1, -, -, b4⟩ := ih l ((l + r) / 2) _ (by omega) h1 c t1
        have t2' := t2.congr (Flip.pts_out H.flip nd nd' (l := (l + r) / 2) (r := r) (by omega))
        obtain ⟨a1, a2, a3, a4⟩ := newKers_spec (d := (l + r) / 2) (leaf := false) N hO tog hh o1 (fun g => by simp at g)
          (fun _ => ⟨by omega, by omega, b1, t2'⟩)
        rw [togT]
        simp only [dite_eq_left g, ite_eq_left c, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
        exact ⟨⟨a1, fun _ => ⟨b1, t2'⟩⟩, a2, a3, by omega⟩
      · obtain ⟨b1, -, -, b4⟩ := ih ((l + r) / 2) r _ (by omega) (by omega) h2 t2
        have t1' := t1.congr (Flip.pts_out H.flip nd nd' (l := l) (r := (l + r) / 2) (by omega))
        obtain ⟨a1, a2, a3, a4⟩ := newKers_spec (d := (l + r) / 2) (leaf := false) N hO tog hh o1 (fun g => by simp at g)
          (fun _ => ⟨by omega, by omega, t1', b1⟩)
        rw [togT]
        simp only [dite_eq_left g, ite_eq_right c, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
        exact ⟨⟨a1, fun _ => ⟨t1', b1⟩⟩, a2, a3, by omega⟩
    · obtain ⟨a1, a2, a3, a4⟩ := newKers_spec (d := l) (leaf := true) (a := .nil) (b := .nil) N hO tog hh o1
        (fun _ => by omega) (fun g => by simp at g)
      rw [togT]
      simp only [dite_eq_right g, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      exact ⟨⟨a1, fun g' => absurd g' g⟩, a2, a3, by omega⟩

end DynLIS.CubeBlock.K6
