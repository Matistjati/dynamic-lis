import RangeLIS.Curve.GSeen
import RangeLIS.Curve.HAsk

/-!
# One group: the arrays of a call are right

**Paper:** `lem:group-points`.

`Called`: everything that the reads and the search need of the value of `callT`.  `called`: it holds for a right list of requests.  `Ds` are the visited cells in the order of the walk.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.High (sumL sumL_nil sumL_cons sumL_le sumL_const low joinL_spec)
open RangeLIS.Curve.Pass (Probe)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (last last_cost_le last_iff last_range Down wide_spec)

variable {σ τ α : Type} {N : Nums} {V : View σ τ} {G : Stand σ τ} {Φ : Family} {M : Mat} {n k r q miss κ B : ℕ} {L : List Probe}

/-- **The arrays of a call**, for the requests `L`. -/
structure Called (N : Nums) (G : Stand σ τ) (Φ : Family) (n r : ℕ) (L : List Probe) (C : Call σ τ) (t : ℕ) (Ds : List (CellS σ τ)) : Prop where
  size : C.J.size = L.length
  d : C.d = N.d
  get : ∀ i : ℤ, 0 ≤ i → i < L.length → L[i.toNat]? = some (C.req i)
  right : C.Right Φ.Name Φ.old (low Φ.l Φ.Λ Φ.f₁) n
  sub : Ds.Subperm G.cells
  lay : C.A.toList.map Seen.lay = Ds.flatMap CellS.layers
  seen : ∀ (c : ℕ) Y, C.A[c]? = some Y → ∃ D, Ds[Y.cell]? = some D ∧ Y.box = D.box ∧ Y.lay ∈ D.layers
  cell : ∀ (v : ℕ) D, Ds[v]? = some D → (C.A.toList.filter fun Y => decide (Y.cell = v)).map Seen.lay = D.layers
  all : ∀ D ∈ G.cells, (∃ p ∈ L, exit p.j D.box = true) → D ∈ Ds
  range : ∀ (c : ℕ) Y, C.A[c]? = some Y → 0 ≤ Y.a ∧ Y.a < Y.e ∧ Y.e ≤ L.length ∧ ∀ i : ℤ, 0 ≤ i → i < L.length → (Y.a ≤ i ∧ i < Y.e ↔ Y.box.c₁ ≤ (C.req i).j ∧ (C.req i).j ≤ Y.box.c₂)
  incident : ∀ p ∈ L, C.A.toList.countP (fun Y => exit p.j Y.box) ≤ t
  top : t ≤ r * r
  low : C.O.toList.Subperm G.lows
  part : ∀ i : ℤ, 0 ≤ i → i < L.length → ((C.S.getD i.toNat []).map Prod.snd).Perm (G.lows.filter fun Z => exit (C.req i).j Z.box) ∧ ∀ q ∈ C.S.getD i.toNat [], C.O[q.1]? = some q.2
  names : ∀ i : ℤ, 0 ≤ i → i < L.length → ((C.S.getD i.toNat []).map Prod.fst).Nodup
  wide : C.A.size < 2 ^ C.g ∧ C.O.size < 2 ^ C.g ∧ C.g ≤ lg (max C.A.size C.O.size) + 1
  short : C.A.size ≤ r * r * L.length ∧ C.O.size ≤ r * L.length

/-! ### The parts of the program -/

theorem splits_short {g : ℤ → ℤ} {h : ℤ} : ∀ {P : List Piece} {l : ℤ}, l ≤ h + 1 → Splits g h l P → (P.length : ℤ) ≤ h - l + 1
  | [], l, h1, _ => by simp; omega
  | p :: P, l, h1, H => by
    obtain ⟨⟨a1, a2, a3⟩, -, a5⟩ := H
    have := splits_short (by omega) a5
    rw [List.length_cons]; push_cast; omega

theorem addT_spec : ∀ L : List ℕ, (addT L).val = L.sum ∧ (addT L).cost = L.length + 1
  | [] => by simp [addT]
  | a :: L => by
    obtain ⟨h1, h2⟩ := addT_spec L
    simp only [addT, val_bind, val_pure, cost_bind, cost_pure, cost_tick, h1, h2, List.sum_cons, List.length_cons]
    exact ⟨trivial, by omega⟩

theorem mostT_spec {r s : ℕ} : ∀ L : List (List (ℕ × CellS σ τ)), (∀ N ∈ L, N.length ≤ r ∧ ∀ x ∈ N, x.2.layers.length ≤ s) →
    (∀ N ∈ L, (sumL N fun x => x.2.layers.length) ≤ (mostT L).val) ∧ (mostT L).val ≤ r * s ∧ (mostT L).cost ≤ (r * (s + 3) + 3) * L.length + 1
  | [], _ => by simp [mostT]
  | N :: L, h => by
    obtain ⟨i1, i2, i3⟩ := mostT_spec L fun N' h' => h N' (List.mem_cons_of_mem _ h')
    obtain ⟨h1, h2⟩ := h N List.mem_cons_self
    have a : (sumL N fun x => x.2.layers.length) ≤ r * s := by
      calc _ ≤ sumL N fun _ => s := sumL_le h2
        _ = N.length * s := sumL_const
        _ ≤ r * s := by gcongr
    have c : (traverseL (fun x : ℕ × CellS σ τ => lenL x.2.layers) N).cost ≤ (s + 2) * r + 1 := by
      refine (cost_traverseL_le _ N (s + 1) fun x hx => ?_).trans (by gcongr)
      rw [cost_lenL]; have := h2 x hx; omega
    have v : (mostT (N :: L)).val = max (sumL N fun x => x.2.layers.length) (mostT L).val := by
      simp only [mostT, val_bind, val_pure, (addT_spec _).1, val_traverseL, val_lenL, sumL]
    refine ⟨fun N' h' => ?_, by rw [v]; exact max_le a i2, ?_⟩
    · rw [v]
      rcases List.mem_cons.1 h' with rfl | h'
      · exact le_max_left _ _
      · exact (i1 N' h').trans (le_max_right _ _)
    · simp only [mostT, cost_bind, val_bind, cost_pure, cost_tick, (addT_spec _).2, val_traverseL, List.length_map, List.length_cons]
      have e : (r * (s + 3) + 3) * (L.length + 1) + 1 = (r * (s + 3) + 3) * L.length + 1 + ((s + 2) * r + r + 3) := by ring
      omega

/-- The end of the requests of a cell. -/
def endOf (J : Array Probe) (D : CellS σ τ) : ℤ := (last 0 ((J.size : ℤ) - 1) fun i => return decide ((J.getD i.toNat ⟨0, 0, 0, 0, []⟩).j ≤ D.box.c₂)).val + 1

theorem seenT_spec {J : Array Probe} {H : List (CellS σ τ × ℤ)} (h : ∀ x ∈ H, x.1.layers.length ≤ r) :
    (seenT J H).val = layersOf (endOf J) 0 H ∧ (seenT J H).cost ≤ (lg J.size + 2 * r + 7) * H.length + 3 := by
  set N := (H.zipIdx 0).map Prod.swap with hN
  have hl : N.length = H.length := by simp [hN]
  have mem : ∀ x ∈ N, x.2 ∈ H := fun q h => List.mem_of_getElem? (mem_num h).2
  constructor
  · simp only [seenT, val_bind, (numT_eq _ _).1, val_traverseL, val_mapL, (joinL_spec _).1]
    exact layersOf_eq (e := endOf J) H 0
  · have c1 : ∀ x ∈ N, ((do
        let e ← last 0 ((J.size : ℤ) - 1) fun i => return decide ((J.getD i.toNat ⟨0, 0, 0, 0, []⟩).j ≤ x.2.1.box.c₂)
        mapL (fun Y => (⟨x.1, x.2.2, e + 1, x.2.1.box, Y⟩ : Seen σ τ)) x.2.1.layers) : Steps (List (Seen σ τ))).cost ≤ lg J.size + r + 2 := fun x hx => by
      have a := last_cost_le (N := J.size) (κ := 0) (lo := 0) (hi := (J.size : ℤ) - 1) (p := fun i => return decide ((J.getD i.toNat ⟨0, 0, 0, 0, []⟩).j ≤ x.2.1.box.c₂)) (by omega) (fun i _ _ => by simp)
      have b := h _ (mem x hx)
      simp only [cost_bind, cost_mapL]
      omega
    have c2 := cost_traverseL_le _ N _ c1
    have c3 : sumL (N.map fun x => x.2.1.layers.map fun Y => (⟨x.1, x.2.2, endOf J x.2.1, x.2.1.box, Y⟩ : Seen σ τ)) List.length ≤ r * H.length := by
      rw [High.sumL_map]
      calc _ ≤ sumL N fun _ => r := sumL_le fun x hx => by rw [List.length_map]; exact h _ (mem x hx)
        _ = r * H.length := by rw [sumL_const, hl, Nat.mul_comm]
    simp only [seenT, val_bind, cost_bind, (numT_eq _ _).1, (numT_eq _ _).2, val_traverseL, val_mapL, (joinL_spec _).2]
    rw [← hN]
    change _ + (_ + (sumL (N.map fun x => x.2.1.layers.map fun Y => (⟨x.1, x.2.2, endOf J x.2.1, x.2.1.box, Y⟩ : Seen σ τ)) List.length + _ + 1)) ≤ _
    rw [List.length_map]
    rw [hl] at c2 ⊢
    have e : (lg J.size + 2 * r + 7) * H.length + 3 = (lg J.size + r + 2 + 1) * H.length + 1 + r * H.length + 4 * H.length + 2 := by ring
    omega

/-- The value of `callT`. -/
theorem callT_val (N : Nums) (V : View σ τ) (L : List Probe) :
    let H := walkT V.high CellS.box 0 [] none 0 (L.map Probe.j)
    let O := walkT V.low LowS.box 0 [] none 0 (L.map Probe.j)
    let A := (seenT L.toArray H.val.1).val
    (callT N V L).val = (⟨N.d, (DynLIS.CubeBlock.K3.wide (max A.length (O.val.1.map Prod.fst).length)).val.1, L.toArray, (L.map fun p => (mergeT p.runs).val.toArray).toArray, A.toArray, (O.val.1.map Prod.fst).toArray, O.val.2.toArray⟩, (mostT H.val.2).val) := by
  intro H O A
  simp only [callT, val_bind, val_pure, val_toArrayL, val_traverseL, val_mapL, List.size_toArray]
  rfl

end RangeLIS.Curve.One
