import RangeLIS.Short.GroupLayerSpec
import RangeLIS.Short.ClaimsGroupDefs

/-!
# Short proof: one high term, the program for a list of pairs

**Paper:** `sec:contacts` and `lem:group-points`, "A high term".

* `Visit`: a pair `(i,z)` that uses the term, its solved neighbours, `Ξ ∩ [x_-,x_+] = xl … xh`, the runs of `ΔF_i` on it, and what the neighbours have reported for the layers of this term.
* `colT`: "For `z_- < c₀` we find it at the column `c₀`": lem:one-column for all pairs, in one layer.
* `edgeLo`, `edgeHi`: the pivots `p_-`, `p_+`, or `none`: "If a contact that we need does not exist, we do not use the layer."  At a column the layer hits if its offer is the largest one over all layers.
* `highT`: for each pair value and site, and for each layer the first contact if the layer gives this value and this site.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Short.Pass
open OldRow (Old Req)

/-- One pair for one term. -/
structure Visit where
  (i z : ℤ)
  (lo up : Option Rep)
  (rl ru : Array (Option ℤ))
  (xl xh : ℤ)
  runs : List Piece

/-- The column `c` in one layer, for the sites `xs`; a layer without pivots has no answer. -/
def colT {τ : Type} (t : Term) (w : ℕ) (last : Bool) (xs : List ℤ) (K : LayDesk τ) : Steps (List (Option (ℤ × ℤ))) :=
  if K.W < 1 then mapL (fun _ => none) xs else do
    let A ← oneColT K.qa K.qc (K.edge last) 1 K.W (if last then t.C₁ else t.C₀) w w xs
    mapL some A

/-- The larger offer. -/
def maxF (c : Option (ℤ × ℤ)) (m : Option ℤ) : Option ℤ :=
  match c, m with
  | some u, some v => some (max u.1 v)
  | some u, none => some u.1
  | none, m => m

/-- The contact at a column, if the offer is the largest one. -/
def hitF (c : Option (ℤ × ℤ)) (m : Option ℤ) : Option ℤ :=
  match c, m with
  | some u, some v => if v ≤ u.1 then some u.2 else none
  | _, _ => none

/-- `p_-`. -/
def edgeLo (t : Term) (v : Visit) (q : ℕ) (m : Option ℤ) (c : Option (ℤ × ℤ)) : Option ℤ :=
  match v.lo with
  | none => some 1
  | some r => if t.X₀ ≤ r.x ∧ r.x ≤ t.X₁ then (if t.C₀ ≤ r.z then v.rl.getD q none else hitF c m) else some 1

/-- `p_+`. -/
def edgeHi (t : Term) (W : ℤ) (v : Visit) (q : ℕ) (m : Option ℤ) (c : Option (ℤ × ℤ)) : Option ℤ :=
  match v.up with
  | none => some W
  | some r => if t.X₀ ≤ r.x ∧ r.x ≤ t.X₁ then (if r.z ≤ t.C₁ then v.ru.getD q none else hitF c m) else some W

/-- The question to one layer, if the layer is used. -/
def mkReq {τ : Type} (t : Term) (K : LayDesk τ) (v : Visit × Option ℤ × Option ℤ) (c : Option (ℤ × ℤ) × Option (ℤ × ℤ)) : Option LReq :=
  if K.W < 1 then none else
    match edgeLo t v.1 K.q v.2.1 c.1, edgeHi t K.W v.1 K.q v.2.2 c.2 with
    | some pm, some pp => some ⟨v.1.i, v.1.z, v.1.xl, v.1.xh, v.1.runs, pm, pp⟩
    | _, _ => none

/-- Larger values first, then smaller sites. -/
def bestF (a : Option (ℤ × ℤ × ℤ)) (r : Option (ℤ × ℤ)) : Option (ℤ × ℤ) :=
  match a, r with
  | some u, some s => if s.1 < u.1 ∨ (s.1 = u.1 ∧ u.2.1 < s.2) then some (u.1, u.2.1) else some s
  | some u, none => some (u.1, u.2.1)
  | none, r => r

/-- The report of one layer. -/
def told (a : Option (ℤ × ℤ × ℤ)) (r : Option (ℤ × ℤ)) : Option ℤ :=
  match a, r with
  | some u, some s => if u.1 = s.1 ∧ u.2.1 = s.2 then some u.2.2 else none
  | _, _ => none

/-- What a term says of a pair: value and site, and the reports of the layers. -/
abbrev TAns := Option (ℤ × ℤ) × List (Option ℤ)

def repF (a : Option (ℤ × ℤ × ℤ)) (r : TAns) : TAns := (r.1, told a r.1 :: r.2)

/-- All pairs in one layer. -/
def useT {τ : Type} (t : Term) (w : ℕ) (VM : List (Visit × Option ℤ × Option ℤ)) (k : LayDesk τ × List (Option (ℤ × ℤ)) × List (Option (ℤ × ℤ))) : Steps (List (Option (ℤ × ℤ × ℤ))) := do
  let c ← zipT Prod.mk k.2.1 k.2.2
  let U ← zipT (mkReq t k.1) VM c
  optT (layerT k.1 t w) U

/-- **A high term.** -/
def highT {τ : Type} (t : Term) (w : ℕ) (Ks : List (LayDesk τ)) (V : List Visit) : Steps (List TAns) := do
  let l ← mapL Visit.xl V
  let h ← mapL Visit.xh V
  let C0 ← traverseL (colT t w false l) Ks
  let C1 ← traverseL (colT t w true h) Ks
  let o ← mapL (fun _ => none) V
  let m0 ← foldT maxF o C0
  let m1 ← foldT maxF o C1
  let M ← zipT Prod.mk m0 m1
  let VM ← zipT Prod.mk V M
  let CC ← zipT Prod.mk C0 C1
  let KC ← zipT Prod.mk Ks CC
  let A ← traverseL (useT t w VM) KC
  let o' ← mapL (fun _ => none) V
  let b ← foldT bestF o' A
  let b' ← mapL (fun s => (s, [])) b
  foldT repF b' A

/-! ### Place by place -/

theorem maxF_le {δ : Type} {c : δ → Option (ℤ × ℤ)} : ∀ {X : List δ} {v : ℤ}, X.foldr (fun x r => maxF (c x) r) none = some v → (∀ x ∈ X, ∀ u ∈ c x, u.1 ≤ v) ∧ ∃ x ∈ X, ∃ u ∈ c x, u.1 = v
  | [], v, h => by simp at h
  | x :: X, v, h => by
    rw [List.foldr_cons] at h
    cases e : X.foldr (fun x r => maxF (c x) r) none with
    | none =>
      have no : ∀ y ∈ X, c y = none := by
        clear h
        induction X with
        | nil => simp
        | cons y X ih =>
          rw [List.foldr_cons] at e
          cases ey : c y with
          | some u => rw [ey] at e; cases h' : X.foldr (fun x r => maxF (c x) r) none <;> rw [h'] at e <;> simp [maxF] at e
          | none => rw [ey] at e; intro z hz; rcases List.mem_cons.1 hz with rfl | hz; exacts [ey, ih e z hz]
      rw [e] at h
      cases ex : c x with
      | none => rw [ex] at h; simp [maxF] at h
      | some u =>
        rw [ex] at h; simp only [maxF, Option.some.injEq] at h
        refine ⟨fun y hy s hs => ?_, x, List.mem_cons_self, u, ex, h⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · rw [ex] at hs; obtain rfl := Option.some.inj hs; omega
        · rw [no y hy] at hs; simp at hs
    | some v' =>
      obtain ⟨h1, y, hy, u, hu, h2⟩ := maxF_le e
      rw [e] at h
      cases ex : c x with
      | none =>
        rw [ex] at h; simp only [maxF, Option.some.injEq] at h
        subst h
        refine ⟨fun z hz s hs => ?_, y, List.mem_cons_of_mem _ hy, u, hu, h2⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · rw [ex] at hs; simp at hs
        · exact h1 z hz s hs
      | some s =>
        rw [ex] at h; simp only [maxF, Option.some.injEq] at h
        refine ⟨fun z hz s' hs => ?_, ?_⟩
        · rcases List.mem_cons.1 hz with rfl | hz
          · rw [ex] at hs; obtain rfl := Option.some.inj hs; omega
          · have := h1 z hz s' hs; omega
        · rcases le_total s.1 v' with k | k
          · exact ⟨y, List.mem_cons_of_mem _ hy, u, hu, by omega⟩
          · exact ⟨x, List.mem_cons_self, s, ex, by omega⟩

/-- **A layer hits at the column if its offer is the largest one.**  `offer x`: the answer of the layer `x`: at most `m`, and equal to `m` if and only if the layer hits; some layer hits. -/
theorem hit_iff {δ : Type} {c : δ → Option (ℤ × ℤ)} {X : List δ} {m : ℤ} (le : ∀ x ∈ X, ∀ u ∈ c x, u.1 ≤ m) (some' : ∃ x ∈ X, ∃ u ∈ c x, u.1 = m) (x : δ) (p : ℤ) :
    hitF (c x) (X.foldr (fun x r => maxF (c x) r) none) = some p ↔ ∃ u, c x = some u ∧ u.2 = p ∧ m ≤ u.1 := by
  have e : X.foldr (fun x r => maxF (c x) r) none = some m := by
    cases e : X.foldr (fun x r => maxF (c x) r) none with
    | none =>
      obtain ⟨y, hy, u, hu, -⟩ := some'
      exfalso
      induction X with
      | nil => simp at hy
      | cons z X ih =>
        rw [List.foldr_cons] at e
        have en : X.foldr (fun x r => maxF (c x) r) none = none ∧ c z = none := by
          cases h1 : c z <;> cases h2 : X.foldr (fun x r => maxF (c x) r) none <;> rw [h1, h2] at e <;> simp [maxF] at e ⊢
        rcases List.mem_cons.1 hy with rfl | hy
        · rw [en.2] at hu; simp at hu
        · exact ih (fun x hx => le x (List.mem_cons_of_mem _ hx)) en.1 hy
    | some v =>
      obtain ⟨h1, y, hy, u, hu, h2⟩ := maxF_le e
      obtain ⟨y', hy', u', hu', h3⟩ := some'
      have := h1 y' hy' u' hu'; have := le y hy u hu
      congr 1; omega
  rw [e]
  cases h : c x with
  | none => simp [hitF]
  | some u => simp only [hitF]; split_ifs with k <;> simp [k]

end RangeLIS.Short.Grp
