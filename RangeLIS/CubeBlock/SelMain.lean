module

public import RangeLIS.CubeBlock.SelStrip
public import RangeLIS.ProductIndex

/-!
# The shared selector satisfies its contract

`selGood`: for every store of functions with `MapGood`, the programs `selOps` satisfy `SelGood` with the invariant `selInv`, given the statements
`CornerStmt`, `LaterStmt`, `EventStmt`, `ToggleStmt`, `UnitStmt`, `LabelStmt` of `Grid*.lean` and `Cuts*.lean`. Here the pieces are put together: sorting the
cells by column (`byCol_does`), the four operations, and one price for all of them.

The tables have the size `N = max (X + Y) k`, which the build finds out itself. So the invariant does not mention the bound `n` of the contract,
and the costs hold for every `n` that fits the shelf. Without sources nothing is claimed about the tree.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.multiGoal false

namespace DynLIS.CubeBlock.K5

open WaveLIS DirectLIS CubeOuter RangeLIS RangeLIS.Steps K3

variable {μ : Type} {S S' : Shelf} {n κ : ℕ} {o : Eyes} {g : Base} {M : MapOps μ} {invM : ℕ → μ → (ℤ → ℤ) → Prop} {PM : Price}

/-- The invariant of the contract; in words in `SelDefs.lean`. -/
def selInv (invM : ℕ → μ → (ℤ → ℤ) → Prop) (s : Sel μ) (S : Shelf) : Prop :=
  Fits s.base S ∧ (0 < S.src.length → Ok S (invM s.base.N) s.root (-S.X) S.Y)

/-! ### Sorting cells -/

/-- Different cells of a strip are few enough for their sort. -/
theorem few (hU : Use S n κ o g) {cs : Cells} (h1 : cs.Nodup) (h2 : ∀ e c, (e, c) ∈ cs → IsE S.X S.Y e ∧ IsE S.X S.Y c) :
    cs.length ≤ 2 ^ (2 * lg g.N) := by
  have hw := hU.wide
  have h3 : cs.toFinset ⊆ Finset.Ico (-S.X) S.Y ×ˢ Finset.Ico (-S.X) S.Y := by
    rintro ⟨e, c⟩ h
    have := h2 e c (List.mem_toFinset.1 h)
    exact Finset.mem_product.2 ⟨Finset.mem_Ico.2 this.1, Finset.mem_Ico.2 this.2⟩
  have h4 := Finset.card_le_card h3
  rw [List.toFinset_card_of_nodup h1, Finset.card_product, Int.card_Ico] at h4
  have h5 : (S.Y - -S.X).toNat ≤ 2 ^ lg g.N := by have := lt_two_pow_lg g.N; omega
  calc cs.length ≤ _ := h4
    _ ≤ 2 ^ lg g.N * 2 ^ lg g.N := Nat.mul_le_mul h5 h5
    _ = _ := by rw [two_mul, pow_add]

theorem byCol_does {cs : Cells} {N : ℕ} (h : cs.length ≤ 2 ^ (2 * lg N)) : Does (byCol cs) ((cs.length + 1) * (8 * lg N + 2))
    fun cs' => cs'.Pairwise (fun p q => p.2 ≤ q.2) ∧ (∀ x, x ∈ cs' ↔ x ∈ cs) ∧ cs'.length = cs.length := by
  have hp := RangeLIS.msort_perm (fun p q : ℤ × ℤ => decide (p.2 ≤ q.2)) cs.length cs
  refine ⟨⟨?_, fun x => hp.mem_iff, hp.length_eq⟩, ?_⟩
  · exact (RangeLIS.KP.msort_pairwise (fun p q : ℤ × ℤ => decide (p.2 ≤ q.2)) (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) cs.length cs le_rfl).imp fun h => of_decide_eq_true h
  · have := RangeLIS.msort_cost (fun p q : ℤ × ℤ => decide (p.2 ≤ q.2)) cs.length _ cs h
    have e : (cs.length + 1) * (8 * lg N + 2) = 4 * cs.length * (2 * lg N) + 2 * cs.length + 8 * lg N + 2 := by ring
    simp only [byCol, cost_bind, cost_lenL, val_lenL, cost_ofPair]
    omega

/-! ### The four operations -/

def buildC (PM : Price) (n κ : ℕ) : ℕ := lg n * forkC PM n κ + 8 * lg n + 4
def sourceC (PM : Price) (n κ : ℕ) : ℕ := lg n * 2 * shiftC PM n κ + 1
def stripC (PM : Price) (n κ : ℕ) : ℕ := 2 * lg n * fixC PM n κ + 4 * (lg n * (κ + 1)) + 8 * lg n + 7

theorem rows (hS : S.Good n) (hk : 0 < S.src.length) : -S.X ≤ S.Y := by
  obtain ⟨_, _, s, hs, _⟩ := hS.src _ (List.getElem_mem hk)
  exact hs.1.trans hs.2

theorem build_does (hM : MapGood M invM PM) (hK : CornerStmt) (hL : LaterStmt) (hE : EventStmt) (h1 : UnitStmt) (hB : LabelStmt) (hS : S.Good n)
    (ho : S.See o κ) {cs : Cells} (hC : S.Coherent) (hZ : S.Z = S.Z₀) (hcs : IsCells S.X S.Y S.P S.Q S.Z cs) :
    Does (buildS M S.X S.Y o S.src cs) (buildC PM (max (S.X + S.Y).toNat S.src.length) κ * (cs.length + S.src.length + 1))
      fun s => selInv invM s S := by
  have hf : Fits ⟨S.X, S.Y, max (S.X + S.Y).toNat S.src.toArray.size, S.src.toArray⟩ S := ⟨rfl, rfl, by simp, rfl⟩
  have hU : Use S n κ o _ := ⟨hS, ho, hf⟩
  generalize hg : (⟨S.X, S.Y, max (S.X + S.Y).toNat S.src.toArray.size, S.src.toArray⟩ : Base) = g at hf hU
  have hA : Does (toArrayL S.src) (S.src.length + 1) (· = S.src.toArray) := ⟨rfl, le_rfl⟩
  have hsz : S.src.toArray.size = S.src.length := by simp
  unfold buildS
  apply Does.le
  · step hA with A rfl
    dsimp only
    rw [hg]
    refine Does.ite (c := 0) (d := (cs.length + 1) * (8 * lg g.N + 2) + (lg g.N * cs.length * forkC PM g.N κ + 1)) (fun h => ?_) fun h => ?_
    · exact Does.ret ⟨hf, fun hk => by omega⟩
    · have hk : 0 < S.src.length := by omega
      step byCol_does (few hU hcs.1 fun e c h => ⟨((hcs.2 e c).1 h).1, ((hcs.2 e c).1 h).2.1⟩) with cs' ⟨c1, c2, c3⟩
      have hb := bld_does hU hM hK hL hE h1 hB hC hZ hk (lg g.N) cs' (-S.X) S.Y ⟨c1, fun e c => (c2 _).trans (hcs.2 e c)⟩ le_rfl
        (rows hS hk) le_rfl (short hU le_rfl le_rfl)
      rw [c3] at hb
      exact Does.out (hb.imp fun T hT => ⟨hf, fun _ => hT⟩)
  · rw [← hf.N, Nat.zero_max, buildC]
    generalize forkC PM g.N κ = G
    generalize lg g.N = L
    have t1 : (L * G + 8 * L + 4) * (cs.length + S.src.length + 1) = L * cs.length * G + L * G * (S.src.length + 1) +
        (8 * L + 4) * (cs.length + S.src.length + 1) := by ring
    have t2 : (cs.length + 1) * (8 * L + 2) ≤ (cs.length + S.src.length + 1) * (8 * L + 2) := Nat.mul_le_mul_right _ (by omega)
    have t3 : (8 * L + 4) * (cs.length + S.src.length + 1) = (cs.length + S.src.length + 1) * (8 * L + 2) +
        2 * (cs.length + S.src.length + 1) := by ring
    omega

theorem Same.fits (h : Same S' S) (hf : Fits g S') : Fits g S :=
  ⟨hf.X.trans h.X, hf.Y.trans h.Y, by rw [hf.N, h.X, h.Y, h.src], by rw [hf.src, h.src]⟩

theorem source_does (hM : MapGood M invM PM) (hK : CornerStmt) (hL : LaterStmt) (hS : S.Good n) (ho : S.See o κ) {s : Sel μ} (hs : selInv invM s S')
    {i : ℕ} (hi : i < S.src.length) {a b δ : ℤ} (h : Shifted S' S i a b δ) :
    Does (sourceS M o s i a b) (sourceC PM s.base.N κ) fun s' => selInv invM s' S := by
  have hf := h.same.fits hs.1
  have hU : Use S n κ o s.base := ⟨hS, ho, hf⟩
  have hk : 0 < S.src.length := by omega
  have hT := hs.2 (by rwa [h.same.src])
  rw [h.same.X, h.same.Y] at hT
  have := shift_does hU hM hK hL h hi s.root (lg s.base.N) _ _ hT le_rfl (rows hS hk) le_rfl (short hU le_rfl le_rfl)
  unfold sourceS
  rw [hf.X, hf.Y]
  refine (Does.out (this.imp fun T hT => ⟨hf, fun _ => hT⟩)).le ?_
  have := Nat.mul_le_mul_right (shiftC PM s.base.N κ) (Nat.mul_le_mul_left (lg s.base.N) (ends_le (a - 1) b (-S.X) S.Y))
  unfold sourceC; omega

theorem strip_does (hM : MapGood M invM PM) (hK : CornerStmt) (hL : LaterStmt) (hE : EventStmt) (hT : ToggleStmt) (h1 : UnitStmt) (hB : LabelStmt)
    (hS : S.Good n) (ho : S.See o κ) {s : Sel μ} (hs : selInv invM s S') (hS' : S'.Good n) (hC : S.Coherent) (hE' : Same S' S) (hf' : S.f = S'.f)
    {z : Point} (hF : Flip S'.Z S.Z z) {mv : List (ℤ × ℤ × ℤ)} (hm : IsMoves S.X S.Y S.P S.Q S'.Z S.Z mv) {box : Cells}
    (hx : IsBox S.X S.Y S.P S.Q S.Z z box) :
    Does (stripS M o s z mv box) (stripC PM s.base.N κ * (mv.length + box.length + S.src.length + 1)) fun s' => selInv invM s' S := by
  have hf := hE'.fits hs.1
  have hU : Use S n κ o s.base := ⟨hS, ho, hf⟩
  have hsz : s.base.src.size = S.src.length := by rw [hf.src]; simp
  unfold stripS
  refine (Does.ite (c := 0) (d := stripC PM s.base.N κ * (mv.length + box.length + S.src.length + 1)) (fun h => ?_) fun h => ?_).le (by omega)
  · exact Does.ret ⟨hf, fun hk => by omega⟩
  have hk : 0 < S.src.length := by omega
  have hz := zone_of hT hS hS' hE' hf' hF hk
  have hOk := hs.2 (by rwa [hE'.src])
  rw [hE'.X, hE'.Y] at hOk
  apply Does.le
  · step locate_does hU hz with d hd
    step byCol_does (few hU hx.1 fun e c h => ⟨((hx.2 e c).1 h).1, ((hx.2 e c).1 h).2.1⟩) with box' ⟨c1, c2, c3⟩
    have := (fix_does hU hM hK hL hE h1 hB hC hz hd (lg s.base.N) mv box' s.root (-S.X) S.Y (fun e c c' => (hm.2 e c c'))
      ⟨c1, fun e c => (c2 _).trans (hx.2 e c)⟩ hOk le_rfl (rows hS hk) le_rfl (short hU le_rfl le_rfl)).le
        (d := lg s.base.N * (2 * (mv.length + box.length + S.src.length + 1)) * fixC PM s.base.N κ + 1) (by
          have := Nat.mul_le_mul_right (S.src.length + 1) (ends_le d.x d.y (-S.X) S.Y)
          rw [c3]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) 1)
    rw [hf.X, hf.Y]
    exact Does.out (this.imp (Q' := fun T => selInv invM ⟨s.base, T⟩ S) fun T hT => ⟨hf, fun _ => hT⟩)
  · unfold stripC
    generalize fixC PM s.base.N κ = G
    generalize lg s.base.N = L
    generalize hA : L * (κ + 1) = A
    have t1 : (box.length + 1) * (8 * L + 2) ≤ (mv.length + box.length + S.src.length + 1) * (8 * L + 2) := Nat.mul_le_mul_right _ (by omega)
    have t2 : 4 * A + 5 ≤ (mv.length + box.length + S.src.length + 1) * (4 * A + 5) := Nat.le_mul_of_pos_left _ (by omega)
    generalize mv.length + box.length + S.src.length + 1 = m at *
    have t3 : (2 * L * G + 4 * A + 8 * L + 7) * m = L * (2 * m) * G + m * (8 * L + 2) + m * (4 * A + 5) := by ring
    omega

def selGood (hM : MapGood M invM PM) (hK : CornerStmt) (hL : LaterStmt) (hE : EventStmt) (hT : ToggleStmt) (h1 : UnitStmt) (hB : LabelStmt) :
    {P // SelGood (selOps M) (selInv invM) P} := by
  have env : Cheap (envC PM) := by unfold envC; cheap
  have two : Cheap fun n κ => turn PM n (2 * envC PM n κ) := by unfold turn; cheap
  have frame : Cheap frameC := by unfold frameC; cheap
  have fork : Cheap (forkC PM) := by unfold forkC; cheap
  have shft : Cheap (shiftC PM) := by unfold shiftC; cheap
  have fx : Cheap (fixC PM) := by unfold fixC; cheap
  have c1 : Cheap (buildC PM) := by unfold buildC; cheap
  have c2 : Cheap (probeC PM) := by unfold probeC; cheap
  have c3 : Cheap (sourceC PM) := by unfold sourceC; cheap
  have c4 : Cheap (stripC PM) := by unfold stripC; cheap
  obtain ⟨P, hP⟩ := (c1.add c2).add (c3.add c4)
  obtain ⟨p1, p2, p3, p4⟩ : (∀ n κ, buildC PM n κ ≤ P.unit n κ) ∧ (∀ n κ, probeC PM n κ ≤ P.unit n κ) ∧
      (∀ n κ, sourceC PM n κ ≤ P.unit n κ) ∧ ∀ n κ, stripC PM n κ ≤ P.unit n κ := by
    refine ⟨fun n κ => ?_, fun n κ => ?_, fun n κ => ?_, fun n κ => ?_⟩ <;> have := hP n κ <;> beta_reduce at this <;> omega
  refine ⟨P, fun n κ S o hS ho => ?_⟩
  have hN : max (S.X + S.Y).toNat S.src.length ≤ n := by have := hS.size; omega
  have up : ∀ N, N = max (S.X + S.Y).toNat S.src.length → P.unit N κ ≤ P.unit n κ := fun N h => unit_mono_left P κ (h.trans_le hN)
  refine ⟨fun cs hC hZ hcs => ?_, fun s i t a b hs hi ht => ?_, fun s S' i a b δ hs _ hi _ _ _ h => ?_,
    fun s S' z mv box hs hS' _ hC h hF hm hx => ?_⟩
  · have := build_does hM hK hL hE h1 hB hS ho hC hZ hcs
    exact ⟨this.1, this.2.trans (Nat.mul_le_mul_right _ ((p1 _ κ).trans (up _ rfl)))⟩
  · have := probe_does ⟨hS, ho, hs.1⟩ hM hK hi ht (hs.2 (by omega)) a b
    exact ⟨this.1, this.2.trans ((p2 _ κ).trans (up _ hs.1.N))⟩
  · have hh : Shifted S' S i a b δ := by
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun j w => ?_⟩ <;> rw [h]
    have := source_does hM hK hL hS ho hs hi hh
    exact ⟨this.1, this.2.trans ((p3 _ κ).trans (up _ (hh.same.fits hs.1).N))⟩
  · have hh : Same S' S := by constructor <;> rw [h]
    have := strip_does hM hK hL hE hT h1 hB hS ho hs hS' hC hh (by rw [h]) hF hm hx
    exact ⟨this.1, this.2.trans (Nat.mul_le_mul_right _ ((p4 _ κ).trans (up _ (hh.fits hs.1).N)))⟩

end DynLIS.CubeBlock.K5
