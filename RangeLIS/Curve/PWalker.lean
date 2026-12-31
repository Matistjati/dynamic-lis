import RangeLIS.Curve.PTwin
import RangeLIS.Curve.SProgDefs

/-!
# The field `path` of `Walker.Good` from P4

**Paper:** `lem:flags`, `lem:term-tests`, `lem:row`.

`walkT`: least paths, notes and values of ordered pairs at one of the two dates.  A list of pairs may be longer than the axes (pairs are repeated); then each different pair is asked once (`packT`, `spreadT`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

/-! ### Equal neighbours -/

section Pack

variable {α β : Type} [DecidableEq α]

/-- Equal neighbours together, with their number. -/
def packT : List α → Steps (List (α × ℕ))
  | [] => do tick; return []
  | x :: L => do
    tick
    let r ← packT L
    match r with
    | [] => return [(x, 1)]
    | y :: r => if y.1 = x then return (x, y.2 + 1) :: r else return (x, 1) :: y :: r

/-- The answer of each different member, for all its copies. -/
def spreadT : List (α × ℕ) → List β → Steps (List β)
  | x :: G, b :: B => do
    tick
    let c ← replicateL x.2 b
    let r ← spreadT G B
    appendL c r
  | _, _ => do tick; return []

def unpack (G : List (α × ℕ)) : List α := G.flatMap fun x => List.replicate x.2 x.1

theorem packT_spec : ∀ L : List α, unpack (packT L).val = L ∧ ((packT L).val.map Prod.fst).IsChain (· ≠ ·) ∧ ((packT L).val.map Prod.fst).Sublist L ∧ (packT L).cost = L.length + 1
  | [] => ⟨rfl, List.isChain_nil, List.Sublist.refl _, rfl⟩
  | x :: L => by
    obtain ⟨h1, h2, h3, h4⟩ := packT_spec L
    simp only [packT, val_bind, cost_bind, cost_tick, h4, List.length_cons]
    revert h1 h2 h3
    generalize (packT L).val = r
    intro h1 h2 h3
    match r with
    | [] =>
      obtain rfl : L = [] := by rw [← h1]; rfl
      exact ⟨rfl, List.isChain_singleton _, List.Sublist.refl _, by simp⟩
    | (y, c) :: r =>
      by_cases e : y = x
      · subst e
        simp only [ite_true, val_pure, cost_pure]
        refine ⟨?_, h2, h3.cons _, by omega⟩
        rw [← h1]; simp [unpack, List.replicate_succ]
      · simp only [e, ite_false, val_pure, cost_pure]
        refine ⟨?_, ?_, ?_, by omega⟩
        · rw [← h1]; simp [unpack]
        · exact List.isChain_cons_cons.2 ⟨fun q => e q.symm, h2⟩
        · exact h3.cons_cons x

theorem spreadT_spec {A : α → β → Prop} : ∀ {G : List (α × ℕ)} {B : List β}, List.Forall₂ A (G.map Prod.fst) B → List.Forall₂ A (unpack G) (spreadT G B).val ∧ (spreadT G B).cost = 2 * (unpack G).length + 3 * G.length + 1
  | [], [], _ => ⟨.nil, by simp [spreadT, unpack]⟩
  | x :: G, b :: B, h => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.1 h
    obtain ⟨g1, g2⟩ := spreadT_spec h2
    have e : unpack (x :: G) = List.replicate x.2 x.1 ++ unpack G := rfl
    simp only [spreadT, val_bind, cost_bind, cost_tick, val_replicateL, cost_replicateL, val_appendL, cost_appendL, g2, e, List.length_append, List.length_replicate, List.length_cons]
    refine ⟨List.rel_append ?_ g1, by omega⟩
    induction x.2 with
    | zero => exact .nil
    | succ n ih => rw [List.replicate_succ, List.replicate_succ]; exact .cons h1 ih

end Pack

/-- Ordered different pairs on finite axes are not many. -/
theorem few_pairs {L : List (ℤ × ℤ)} {A B : ℤ} (ord : OrderedPts L) (ne : L.IsChain (· ≠ ·)) (h : ∀ x ∈ L, A ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ B) : (L.length : ℤ) ≤ max 0 (B - A + 1) := by
  have key : (L.map fun x => x.1 + x.2).Pairwise (· < ·) := by
    refine List.isChain_iff_pairwise.1 (List.isChain_map _ |>.2 ?_)
    have h1 : L.IsChain fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2 := List.Pairwise.isChain ord
    clear ord h
    induction L with
    | nil => exact List.isChain_nil
    | cons x L ih =>
      cases L with
      | nil => exact List.isChain_singleton _
      | cons y L =>
        rw [List.isChain_cons_cons] at ne h1 ⊢
        refine ⟨?_, ih ne.2 h1.2⟩
        have q : ¬(x.1 = y.1 ∧ x.2 = y.2) := fun q => ne.1 (Prod.ext q.1 q.2)
        have := h1.1
        omega
  have nd : (L.map fun x => x.1 + x.2).Nodup := key.imp fun h => ne_of_lt h
  have : (L.map fun x => x.1 + x.2).toFinset ⊆ Finset.Icc A B := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
    exact Finset.mem_Icc.2 (h x hx)
  have := Finset.card_le_card this
  rw [List.toFinset_card_of_nodup nd, List.length_map, Int.card_Icc] at this
  omega

/-! ### The program -/

variable {ν : Type} [Inhabited ν]

/-- `C s`: the services between the start of the period and the date `s`; `low i = l_i`; `old s` reads the profiles of the start at the last cut. -/
def walkT (C : Bool → Crew ν) (low : ℤ → Steps ℤ) (old : Bool → ℤ → ℤ → Steps ℤ) (g d h : ℕ) (s : Bool) (L : List (ℤ × ℤ)) : Steps (List (List ℤ × List ν × ℤ)) := do
  let G ← packT L
  let K ← mapL Prod.fst G
  let X ← traverseL (fun x => do
    let l ← low x.1
    return ((x.1, l, x.2) : ℤ × ℤ × ℤ)) K
  let A ← rowPointsT (C s) (old s) g d h X
  spreadT G A

/-- **`path` of `Walker.Good`**, literally, for `n = g + 1` factors.  `h` depths are enough for the different pairs.  The first factor (the family) is an ordinary one: the empty note must be right for it.
The price of an item contains `1 + g`: see `RowPointsGood`. -/
def WalkGood (P : Price) : Prop := ∀ (ν : Type) [Inhabited ν] (T : Twin) (C : Bool → Crew ν) (Note : ℕ → Bool → ℤ → ℤ → ν → Prop) (low : ℤ → Steps ℤ) (old : Bool → ℤ → ℤ → Steps ℤ) (κ φ D n d h : ℕ) (c PG P₀ : ℕ → ℕ) (can : Bool → ℤ × ℤ → ℕ → ℤ),
  (∀ s, (T.row s).Good D) → (∀ s, (C s).Good (T.row s) (fun k => Note (k + 1) s) κ φ D c PG P₀) → (∀ k < T.g, c k ≤ D) →
  (∀ s i x, Note 0 s i x default) → (∀ i, T.a ≤ i → i ≤ T.n₁ → (low i).val = T.l i ∧ (low i).cost ≤ κ) → (∀ s i j, T.shape.Feas i j → (old s i j).val = T.U s T.g i j ∧ (old s i j).cost ≤ κ) →
  T.e - T.d < 2 ^ d → d ≤ lg n + 1 → (T.n₁ + T.e) - (T.a + T.d) + 1 < 2 ^ h → h ≤ lg n + 1 →
  (∀ s x, T.shape.Feas x.1 x.2 → Canon T.factor (T.g + 1) s x.1 x.2 (can s x)) →
  ∀ s L, (∀ x ∈ L, T.shape.Feas x.1 x.2) → OrderedPts L →
    List.Forall₂ (PathAns (T.g + 1) T.last can Note s) L (walkT C low old T.g d h s L).val ∧
      (walkT C low old T.g d h s L).cost ≤ P.unit n 0 * ((κ + 1) * (φ + 1) * (T.g + 1)) * (L.length + 1) + P.unit n 0 * ((κ + 1) * (φ + 1) * ((T.g + 1) * (D + 1)) + ∑ k ∈ Finset.range T.g, PG k + ∑ k ∈ Finset.range (T.g + 1), P₀ k)

/-- A path of P4 with its notes is an answer for S2. -/
theorem pathAns {T : Twin} {D : ℕ} {Note : ℕ → Bool → ℤ → ℤ → ν → Prop} {can : Bool → ℤ × ℤ → ℕ → ℤ} (h : ∀ s, (T.row s).Good D) (h0 : ∀ s i x, Note 0 s i x default) {s : Bool} {x : ℤ × ℤ} (hx : T.shape.Feas x.1 x.2) (hc : Canon T.factor (T.g + 1) s x.1 x.2 (can s x))
    {p : List ℤ} {N : List ν} {v : ℤ} (hp : (T.row s).IsPath x.1 x.2 p) (hN : (T.row s).Noted (fun k => Note (k + 1) s) x.1 p N) (hv : v = T.last s x.1 x.2) : PathAns (T.g + 1) T.last can Note s x (x.1 :: p, default :: N, v) := by
  have hq := Twin.path_canon h hx hp
  have e : ∀ k ≤ T.g + 1, can s x k = Twin.cut x.1 p k := fun k hk => le_antisymm (hc.2 _ hq.1 k hk) (hq.2 _ hc.1 k hk)
  have lp : p.length = T.g + 1 := hp.length
  have lN : N.length = T.g := hN.length
  refine ⟨⟨?_, hv⟩, by rw [List.length_cons, lN], fun k n hk => ?_⟩
  · refine List.ext_getElem (by simp [lp]) fun k h1 h2 => ?_
    have hk : k ≤ T.g + 1 := by rw [List.length_cons, lp] at h1; omega
    rw [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, e k hk, Twin.cut, List.getD_eq_getElem _ _ h1]
  · match k with
    | 0 => obtain rfl : default = n := by simpa using hk
           exact h0 _ _ _
    | k + 1 =>
      have hk' : N[k]? = some n := by simpa using hk
      have lt : k < T.g := by rw [← lN]; exact (List.getElem?_eq_some_iff.1 hk').1
      have ha : T.a ≤ x.1 := hx.1.1
      have := hN.right k lt ha
      rw [show N.getD k default = n by rw [List.getD_eq_getElem?_getD, hk']; rfl] at this
      rw [e (k + 1) (by omega), e (k + 2) (by omega)]
      exact this

def walkGood : {P // WalkGood P} := by
  obtain ⟨P, hP⟩ := rowPointsGood
  obtain ⟨P', hP'⟩ : Cheap fun n _ => P.unit n 0 + 12 := by cheap
  refine ⟨P', fun ν _ T C Note low old κ φ D n d h c PG P₀ can hR hC hc h0 hlow hold hd hn hh hhn hcan s L hL ord => ?_⟩
  obtain ⟨p1, p2, p3, p4⟩ := packT_spec L
  set G := (packT L).val with hG
  set K := G.map Prod.fst with hK
  have hKf : ∀ x ∈ K, T.shape.Feas x.1 x.2 := fun x hx => hL x (p3.subset hx)
  have ordK : OrderedPts K := List.Pairwise.sublist p3 ord
  have Kl : K.length < 2 ^ h := by
    have hc : ∀ i, T.a ≤ i → i ≤ T.n₁ → T.d ≤ T.l i := fun i h1 h2 => ((hR true).clip i i h1 le_rfl h2).1
    have := few_pairs (A := T.a + T.d) (B := T.n₁ + T.e) ordK p2 fun x hx => by
      obtain ⟨h1, h2⟩ := (feas_iff (R := T.row s) (k := 0)).1 (hKf x hx)
      have h1 : T.a ≤ x.1 ∧ x.1 ≤ T.n₁ := h1
      have h2 : T.l x.1 ≤ x.2 ∧ x.2 ≤ T.e := h2
      have := hc _ h1.1 h1.2
      omega
    have q : (0 : ℤ) < 2 ^ h := by positivity
    zify; omega
  have kl : K.length ≤ L.length := p3.length_le
  set X := K.map fun x => (x.1, T.l x.1, x.2) with hX
  have lows : ∀ x ∈ K, (low x.1).val = T.l x.1 ∧ (low x.1).cost ≤ κ := fun x hx => hlow _ (hKf x hx).1.1 (Int.lt_add_one_iff.1 (hKf x hx).1.2)
  obtain ⟨r1, r2⟩ := hP ν (T.row s) (C s) (fun k => Note (k + 1) s) (old s) κ φ D n d h c PG P₀ (hR s) (hC s) hc (hold s) hd hn hhn X (by rwa [hX, List.length_map]) (List.pairwise_map.2 ordK) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨rfl, hKf y hy⟩)
  have r1' := List.forall₂_map_left_iff.1 r1
  obtain ⟨s1, s2⟩ := spreadT_spec (A := PathAns (T.g + 1) T.last can Note s) (G := G) (B := (rowPointsT (C s) (old s) T.g d h X).val) ((forall₂_mem r1').imp fun x a hx => by
    obtain ⟨hx, p, N, e1, e2, e3, e4, e5⟩ := hx
    obtain ⟨a1, a2, a3⟩ := a
    obtain rfl : a1 = x.1 :: p := e1
    obtain rfl : a2 = default :: N := e2
    exact pathAns hR h0 (hKf x hx) (hcan s x (hKf x hx)) e3 e4 e5)
  rw [p1] at s1 s2
  have eX : (traverseL (fun x : ℤ × ℤ => do
      let l ← low x.1
      return ((x.1, l, x.2) : ℤ × ℤ × ℤ)) K).val = X := by
    rw [val_traverseL]
    exact List.map_congr_left fun x hx => by
      change (x.1, (low x.1).val, x.2) = _
      rw [(lows x hx).1]
  have ev : (walkT C low old T.g d h s L).val = (spreadT G (rowPointsT (C s) (old s) T.g d h X).val).val := by
    rw [← eX]; rfl
  have ec : (walkT C low old T.g d h s L).cost = (L.length + 1) + ((G.length + 1) + ((traverseL (fun x : ℤ × ℤ => do
      let l ← low x.1
      return ((x.1, l, x.2) : ℤ × ℤ × ℤ)) K).cost + ((rowPointsT (C s) (old s) T.g d h X).cost + (spreadT G (rowPointsT (C s) (old s) T.g d h X).val).cost))) := by
    rw [← eX, ← p4]; rfl
  refine ⟨by rw [ev]; exact s1, ?_⟩
  have c1 := cost_traverseL_le (fun x : ℤ × ℤ => do
      let l ← low x.1
      return ((x.1, l, x.2) : ℤ × ℤ × ℤ)) K κ fun x hx => (lows x hx).2
  have gl : G.length = K.length := (List.length_map _).symm
  rw [ec, s2, gl]
  rw [show X.length = K.length from List.length_map _] at r2
  replace r2 : (rowPointsT (C s) (old s) T.g d h X).cost ≤ P.unit n 0 * ((κ + 1) * (φ + 1) * ((T.g + 1) * (K.length + D + 1)) + ∑ k ∈ Finset.range T.g, PG k + ∑ k ∈ Finset.range (T.g + 1), P₀ k) := r2
  set S := ∑ k ∈ Finset.range T.g, PG k + ∑ k ∈ Finset.range (T.g + 1), P₀ k with hS
  rw [add_assoc] at r2
  rw [add_assoc ((κ + 1) * (φ + 1) * _)]
  set E := (κ + 1) * (φ + 1) * (T.g + 1) with hE
  have r3 : (rowPointsT (C s) (old s) T.g d h X).cost ≤ P.unit n 0 * (E * (L.length + 1) + (E * (D + 1) + S)) := by
    refine r2.trans (Nat.mul_le_mul_left _ ?_)
    have : (κ + 1) * (φ + 1) * ((T.g + 1) * (K.length + D + 1)) = E * (K.length + D + 1) := by rw [hE]; ring
    rw [this]
    have : E * (K.length + D + 1) ≤ E * (L.length + 1) + E * (D + 1) := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have e1 : κ + 1 ≤ E := by rw [hE, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have c2 : (κ + 1) * K.length + 1 ≤ E * (L.length + 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul e1 (by omega)) 1
  have c3 : L.length + 1 ≤ E * (L.length + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have fin := Nat.mul_le_mul_right (E * (L.length + 1) + (E * (D + 1) + S)) (hP' n 0)
  dsimp only at fin
  have e2 : (P.unit n 0 + 12) * (E * (L.length + 1) + (E * (D + 1) + S)) = P.unit n 0 * (E * (L.length + 1) + (E * (D + 1) + S)) + 12 * (E * (L.length + 1) + (E * (D + 1) + S)) := by ring
  have e3 : P'.unit n 0 * E * (L.length + 1) + P'.unit n 0 * ((κ + 1) * (φ + 1) * ((T.g + 1) * (D + 1)) + S) = P'.unit n 0 * (E * (L.length + 1) + (E * (D + 1) + S)) := by rw [hE]; ring
  rw [e3]
  omega

/-- **A walker for two rows on the same axes**, whose names all reach the first cut ("the first factor is the family at the cut 0"): only the tests of the factors are left to be given; they are the raw screens of T5 and the screen of the first family.
`κ'`, the price of a test and of `low`, has no `g`; the price of a path has the factor `1 + g`. -/
theorem walker_good {R : Bool → Row} (hT : Twins R) {C : Bool → Crew ν} {Note : ℕ → Bool → ℤ → ℤ → ν → Prop} {low : ℤ → Steps ℤ} {old : Bool → ℤ → ℤ → Steps ℤ} {κ φ D n d h : ℕ} {c PG P₀ : ℕ → ℕ}
    (hR : ∀ s, (R s).Good D) (hC : ∀ s, (C s).Good (R s) (fun k => Note (k + 1) s) κ φ D c PG P₀) (hc : ∀ k < (R false).g, c k ≤ D) (h0 : ∀ s i x, Note 0 s i x default)
    (hlow : ∀ i, (R false).a 0 ≤ i → i ≤ (R false).n₁ → (low i).val = (R false).l i ∧ (low i).cost ≤ κ) (hold : ∀ s i j, ((R false).shape 0).Feas i j → (old s i j).val = (R s).F (R false).g false i j ∧ (old s i j).cost ≤ κ)
    (hd : (R false).e - (R false).d < 2 ^ d) (hn : d ≤ lg n + 1) (hh : ((R false).n₁ + (R false).e) - ((R false).a 0 + (R false).d) + 1 < 2 ^ h) (hhn : h ≤ lg n + 1)
    {test : ℕ → List (Case ν) → Steps (List Bool)} {N τ : ℕ → ℕ} {κ' : ℕ} (hκ : κ ≤ κ') (ht : ∀ k < (R false).g + 1, TestGood (Twin.of R).factor Note k (test k) (N k) κ' (τ k)) :
    ∃ can, (⟨walkT C low old (R false).g d h, test, low⟩ : Walker ν).Good (Twin.of R).factor ((R false).g + 1) ((R false).shape 0) (Twin.of R).last can Note N κ'
      (walkGood.1.unit n 0 * ((κ + 1) * (φ + 1) * (((R false).g + 1) * (D + 1)) + ∑ k ∈ Finset.range (R false).g, PG k + ∑ k ∈ Finset.range ((R false).g + 1), P₀ k)) τ
      (walkGood.1.unit n 0 * ((κ + 1) * (φ + 1) * ((R false).g + 1))) := by
  have hR' : ∀ s, ((Twin.of R).row s).Good D := fun s => hT.good (hR s)
  have ex : ∀ s (x : ℤ × ℤ), ∃ P, (Twin.of R).shape.Feas x.1 x.2 → Canon (Twin.of R).factor ((R false).g + 1) s x.1 x.2 P := fun s x => by
    by_cases hx : (Twin.of R).shape.Feas x.1 x.2
    · obtain ⟨p, hp⟩ := path_exists ((Twin.of R).row s) (i := x.1) (j := x.2) hx.2.1
      exact ⟨_, fun _ => Twin.path_canon hR' hx hp⟩
    · exact ⟨fun _ => 0, fun h => absurd h hx⟩
  choose can hcan using ex
  refine ⟨can, hcan, fun s L hL ord => ?_, ht, fun x hx => ?_⟩
  · exact walkGood.2 ν (Twin.of R) C Note low old κ φ D n d h c PG P₀ can hR' (fun s => hT.crew (hC s)) hc h0 hlow hold hd hn hh hhn hcan s L hL ord
  · obtain ⟨h1, h2⟩ := hlow x hx.1 (Int.lt_add_one_iff.1 hx.2)
    exact ⟨h1, h2.trans hκ⟩

end RangeLIS.Curve.Pass
