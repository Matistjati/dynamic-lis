module

public import RangeLIS.CubeBlock.StripMat

/-!
# Changing a kernel in a box (`patch`)

Two matrices with permutation densities `σ`, `σ'` that agree outside a box of entries (`PatchHyp`). Then a row outside the box keeps its
cell; a row at the box has its cell at the box before if and only if after (`band`: the row's cells in the band of columns are counted by
entries outside the box); and a row whose cell is not at the box keeps it (`off`). So the rows found in the old matrix are all rows that can move,
and moving their cells turns the store of `m - m₀` into one of `m' - m₀` (`patch_spec`). Steps: a constant number of searches for each row found.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps
open K3 (first)

variable {δ : Type} {O : DomOps δ} {invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop} {D : Price} {n : ℕ}

/-- The cell `(e, c)` as part of the sum below `s`, `t`. -/
def ind (e c s t : ℤ) : ℤ := if e < s ∧ c < t then 1 else 0

theorem shift_spec (hO : DomGood O invD D) (l : Moves) : ∀ (w : δ) (F : ℤ → ℤ → ℤ), invD n w F →
    (∀ x ∈ l, Fit n x.1 ∧ Fit n x.2.1 ∧ Fit n x.2.2) →
    invD n (shift O l w).val (fun s t => F s t + (l.map fun x => ind x.1 x.2.2 s t - ind x.1 x.2.1 s t).sum) ∧
      (shift O l w).cost ≤ (2 * D.unit n 0 + 1) * l.length + 1 := by
  induction l with
  | nil => intro w F hw _; exact ⟨by simpa [shift] using hw, by simp [shift]⟩
  | cons x l ih =>
    intro w F hw hl
    obtain ⟨h1, h2, h3⟩ := hl x (by simp)
    obtain ⟨i1, c1⟩ := ((hO n).2 w F hw).1 x.1 x.2.1 (-1) h1 h2
    obtain ⟨i2, c2⟩ := ((hO n).2 _ _ i1).1 x.1 x.2.2 1 h1 h3
    obtain ⟨i3, c3⟩ := ih _ _ i2 fun y hy => hl y (by simp [hy])
    refine ⟨?_, ?_⟩
    · have e : (fun s t => F s t + ((x :: l).map fun x => ind x.1 x.2.2 s t - ind x.1 x.2.1 s t).sum) = fun s t =>
          F s t + (if x.1 < s ∧ x.2.1 < t then -1 else 0) + (if x.1 < s ∧ x.2.2 < t then 1 else 0) +
            (l.map fun x => ind x.1 x.2.2 s t - ind x.1 x.2.1 s t).sum := by
        funext s t
        simp only [List.map_cons, List.sum_cons, ind]
        split_ifs <;> ring
      rw [e]; exact i3
    · simp only [shift, cost_bind, cost_tick, List.length_cons]
      rw [Nat.mul_succ]; omega

/-- The store holds the entries of `m` minus those of `m₀`. -/
def Holds (invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop) (n : ℕ) (X Y : ℤ) (m m₀ : ℤ → ℤ → ℤ) (w : δ) : Prop :=
  ∃ F, invD n w F ∧ ∀ s t, IsV X Y s → IsV X Y t → F s t = m s t - m₀ s t

/-- `m` and `m'` differ only in the box `r₀ … r₁` × `s₀ … s₁`, which does not touch the first and last row and column. -/
structure PatchHyp (X Y : ℤ) (m m' : ℤ → ℤ → ℤ) (σ σ' : ℤ → ℤ) (r₀ r₁ s₀ s₁ : ℤ) : Prop where
  old : IsCol X Y m σ
  new : IsCol X Y m' σ'
  r : -X < r₀ ∧ r₀ ≤ r₁ ∧ r₁ < Y
  s : -X < s₀ ∧ s₀ ≤ s₁ ∧ s₁ < Y
  same : ∀ s t, IsV X Y s → IsV X Y t → ¬ (r₀ ≤ s ∧ s ≤ r₁ ∧ s₀ ≤ t ∧ t ≤ s₁) → m' s t = m s t

variable {X Y : ℤ} {m m' m₀ : ℤ → ℤ → ℤ} {σ σ' : ℤ → ℤ} {r₀ r₁ s₀ s₁ : ℤ} {κ : ℕ}

theorem PatchHyp.band (H : PatchHyp X Y m m' σ σ' r₀ r₁ s₀ s₁) {e : ℤ} (he : IsE X Y e) :
    (s₀ - 1 ≤ σ e ∧ σ e < s₁ + 1) ↔ s₀ - 1 ≤ σ' e ∧ σ' e < s₁ + 1 := by
  have hs := H.s
  have a := row_count H.old he (c := s₀ - 1) (d := s₁ + 1) (by omega) (by omega) (by omega)
  have b := row_count H.new he (c := s₀ - 1) (d := s₁ + 1) (by omega) (by omega) (by omega)
  unfold IsE at he
  have v0 : IsV X Y e := ⟨he.1, by omega⟩
  have v1 : IsV X Y (e + 1) := ⟨by omega, by omega⟩
  have c0 : IsV X Y (s₀ - 1) := ⟨by omega, by omega⟩
  have c1 : IsV X Y (s₁ + 1) := ⟨by omega, by omega⟩
  rw [H.same _ _ v1 c1 (by omega), H.same _ _ v0 c0 (by omega), H.same _ _ v0 c1 (by omega), H.same _ _ v1 c0 (by omega), a] at b
  split_ifs at b with h1 h2 h2
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · exact absurd b (by norm_num)
  · exact absurd b (by norm_num)
  · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

theorem PatchHyp.off (H : PatchHyp X Y m m' σ σ' r₀ r₁ s₀ s₁) {e : ℤ} (he : IsE X Y e)
    (h : ¬ ((r₀ - 1 ≤ e ∧ e < r₁ + 1) ∧ s₀ - 1 ≤ σ e ∧ σ e < s₁ + 1)) : σ' e = σ e := by
  have hc := H.old.inE e he
  refine (H.new.eq_of_raw he hc ?_).symm
  have r := (H.old.raw_iff he hc).2 rfl
  unfold IsE at he hc
  have v0 : IsV X Y e := ⟨he.1, by omega⟩
  have v1 : IsV X Y (e + 1) := ⟨by omega, by omega⟩
  have c0 : IsV X Y (σ e) := ⟨hc.1, by omega⟩
  have c1 : IsV X Y (σ e + 1) := ⟨by omega, by omega⟩
  rw [← r]
  unfold raw
  rw [H.same _ _ v1 c1 (by omega), H.same _ _ v0 c0 (by omega), H.same _ _ v0 c1 (by omega), H.same _ _ v1 c0 (by omega)]

/-- The change of an entry, by rows. -/
theorem PatchHyp.diff (H : PatchHyp X Y m m' σ σ' r₀ r₁ s₀ s₁) {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) :
    m' s t - m s t = ∑ e ∈ Finset.Ico (-X) s, ((if σ' e < t then 1 else 0) - if σ e < t then 1 else 0) := by
  have h1 := H.r; have h2 := H.s
  unfold IsV at hs ht
  have a := box_count H.old le_rfl hs.1 hs.2 le_rfl ht.1 ht.2
  have b := box_count H.new le_rfl hs.1 hs.2 le_rfl ht.1 ht.2
  have x0 : IsV X Y (-X) := ⟨le_rfl, by omega⟩
  rw [H.same _ _ x0 x0 (by omega), H.same _ _ x0 ht (by omega), H.same _ _ hs x0 (by omega)] at b
  have e1 : ∀ e ∈ Finset.Ico (-X) s, (if -X ≤ σ' e ∧ σ' e < t then 1 else 0 : ℤ) = if σ' e < t then 1 else 0 := fun e he => by
    rw [Finset.mem_Ico] at he
    simp [(H.new.inE e ⟨he.1, by omega⟩).1]
  have e2 : ∀ e ∈ Finset.Ico (-X) s, (if -X ≤ σ e ∧ σ e < t then 1 else 0 : ℤ) = if σ e < t then 1 else 0 := fun e he => by
    rw [Finset.mem_Ico] at he
    simp [(H.old.inE e ⟨he.1, by omega⟩).1]
  rw [Finset.sum_congr rfl e1] at b
  rw [Finset.sum_congr rfl e2] at a
  rw [Finset.sum_sub_distrib, ← a, ← b]; ring

/-- The change of an entry, by the rows of a list that has all rows which move. -/
theorem PatchHyp.diff_rows (H : PatchHyp X Y m m' σ σ' r₀ r₁ s₀ s₁) {L : List ℤ} (hL : L.Nodup) (mem : ∀ e ∈ L, IsE X Y e)
    (all : ∀ e, IsE X Y e → e ∉ L → σ' e = σ e) {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) :
    m' s t - m s t = (L.map fun e => ind e (σ' e) s t - ind e (σ e) s t).sum := by
  rw [H.diff hs ht, ← List.sum_toFinset _ hL]
  have big : ∑ e ∈ Finset.Ico (-X) s, ((if σ' e < t then 1 else 0) - if σ e < t then 1 else 0 : ℤ) =
      ∑ e ∈ Finset.Ico (-X) Y, (ind e (σ' e) s t - ind e (σ e) s t) := by
    refine (Finset.sum_subset_zero_on_sdiff (Finset.Ico_subset_Ico le_rfl hs.2) (fun e he => ?_) fun e he => ?_)
    · rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico] at he
      simp [ind, show ¬ e < s by omega]
    · rw [Finset.mem_Ico] at he
      simp [ind, he.2]
  rw [big]
  refine (Finset.sum_subset (fun e he => ?_) fun e he hn => ?_).symm
  · rw [List.mem_toFinset] at he; exact Finset.mem_Ico.2 (mem e he)
  · rw [List.mem_toFinset] at hn
    rw [all e (Finset.mem_Ico.1 he) hn]; ring

/-- The change of an entry, by moved rows. -/
theorem PatchHyp.diff_list (H : PatchHyp X Y m m' σ σ' r₀ r₁ s₀ s₁) {L : List ℤ} (hL : L.Nodup) (mem : ∀ e ∈ L, IsE X Y e)
    (all : ∀ e, IsE X Y e → e ∉ L → σ' e = σ e) {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) :
    m' s t - m s t = (((L.map fun e => (e, σ e, σ' e)).filter fun x => decide (x.2.1 ≠ x.2.2)).map fun x =>
      ind x.1 x.2.2 s t - ind x.1 x.2.1 s t).sum := by
  rw [H.diff_rows hL mem all hs ht]
  clear hL mem all
  induction L with
  | nil => rfl
  | cons e L ih =>
    symm
    rw [List.map_cons, List.filter_cons]
    by_cases h : σ e = σ' e
    · rw [ite_eq_right (by simp [h]), ← ih, List.map_cons, List.sum_cons, h]; ring
    · rw [ite_eq_left (by simp [h]), List.map_cons, List.sum_cons, ← ih, List.map_cons, List.sum_cons]

/-- One unit of a patch, for readings of cost `κ`. -/
def cPatch (D : Price) (n κ : ℕ) : ℕ := (4 * κ + 3) * (2 * lg n + 1) + 2 * ((lg n + 1) * (2 * κ + 1)) + 2 * D.unit n 0 + 10

/-- **What `patch` does.** -/
theorem patch_spec (hO : DomGood O invD D) (hn : X + Y ≤ n) (hX : 0 ≤ X) (hY : 0 ≤ Y) (H : PatchHyp X Y m m' σ σ' r₀ r₁ s₀ s₁)
    {old new : ℤ → ℤ → Run ℤ} {w : δ} (hold : ∀ s t, IsV X Y s → IsV X Y t → Sees old m κ s t)
    (hnew : ∀ s t, r₀ ≤ s → s ≤ r₁ → s₀ ≤ t → t ≤ s₁ → Sees new m' κ s t) (hw : Holds invD n X Y m m₀ w) :
    let o := patch O old new r₀ r₁ s₀ s₁ w
    Holds invD n X Y m' m₀ o.val.1 ∧ (o.val.2.1.Nodup ∧ ∀ e c c', (e, c, c') ∈ o.val.2.1 ↔ IsE X Y e ∧ c ≠ c' ∧ c = σ e ∧ c' = σ' e) ∧
      (o.val.2.2.Nodup ∧ ∀ e c, (e, c) ∈ o.val.2.2 ↔ (r₀ - 1 ≤ e ∧ e ≤ r₁) ∧ (s₀ - 1 ≤ c ∧ c ≤ s₁) ∧ c = σ' e) ∧
      o.cost ≤ cPatch D n κ * (o.val.2.2.length + 1) := by
  intro o
  have h1 := H.r; have h2 := H.s
  have pow : (n : ℤ) ≤ 2 ^ lg n := by have := K3.lt_two_pow_lg n; exact_mod_cast (by omega : n ≤ 2 ^ lg n)
  obtain ⟨memL, ndL, costL⟩ := rowsIn_spec H.old (f := old) (κ := κ) (c := s₀ - 1) (d := s₁ + 1) (by omega) (by omega) (by omega) (lg n)
    (r₀ - 1) (r₁ + 1) (by omega) (by omega) (by omega) fun s a b =>
      ⟨hold _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩, hold _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩⟩
  set L := (rowsIn old (s₀ - 1) (s₁ + 1) (r₀ - 1) (r₁ + 1)).val with hLdef
  have inL : ∀ e ∈ L, IsE X Y e := fun e he => by have := (memL e).1 he; exact ⟨by omega, by omega⟩
  have seeB : ∀ s t, IsV X Y s → IsV X Y t → Sees (inBox old new r₀ r₁ s₀ s₁) m' κ s t := by
    intro s t hs ht
    simp only [Sees, inBox]
    split_ifs with g
    · exact hnew s t g.1 g.2.1 g.2.2.1 g.2.2.2
    · rw [H.same s t hs ht g]; exact hold s t hs ht
  let g := fun e => do
    let x ← strand old (s₀ - 1) (s₁ + 1) e
    let y ← strand (inBox old new r₀ r₁ s₀ s₁) (s₀ - 1) (s₁ + 1) e
    return (e, x, y)
  have col : ∀ e ∈ L, (g e).val = (e, σ e, σ' e) ∧ (g e).cost ≤ 2 * ((lg n + 1) * (2 * κ + 1)) := by
    intro e he
    have a := (memL e).1 he
    have b := (H.band (inL e he)).1 a.2
    have hE := inL e he
    unfold IsE at hE
    have v : ∀ t, s₀ - 1 ≤ t → t ≤ s₁ + 1 → IsV X Y e ∧ IsV X Y (e + 1) ∧ IsV X Y t := fun t _ _ =>
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have s1 := fun t p q => And.intro (hold e t (v t p q).1 (v t p q).2.2) (hold (e + 1) t (v t p q).2.1 (v t p q).2.2)
    have s2 := fun t p q => And.intro (seeB e t (v t p q).1 (v t p q).2.2) (seeB (e + 1) t (v t p q).2.1 (v t p q).2.2)
    have c1 := strand_cost (N := n) (e := e) (by omega) (by omega) s1
    have c2 := strand_cost (N := n) (e := e) (by omega) (by omega) s2
    have w1 := strand_val H.old (by omega) (by omega) (inL e he) a.2.1 a.2.2 s1
    have w2 := strand_val H.new (by omega) (by omega) (inL e he) b.1 b.2 s2
    refine ⟨?_, ?_⟩
    · simp only [g, val_bind, val_pure, w1, w2]
    · simp only [g, cost_bind, cost_pure]; omega
  have tr : (traverseL g L).val = L.map fun e => (e, σ e, σ' e) := by
    rw [val_traverseL]; exact List.map_congr_left fun e he => (col e he).1
  have trc := cost_traverseL_le g L _ fun e he => (col e he).2
  have v1 : o.val.2.1 = (L.map fun e => (e, σ e, σ' e)).filter fun x => decide (x.2.1 ≠ x.2.2) := by
    rw [← tr]; rfl
  have v2 : o.val.2.2 = (L.map fun e => (e, σ e, σ' e)).map fun x => (x.1, x.2.2) := by
    rw [← tr]; rfl
  obtain ⟨F, hF, eF⟩ := hw
  have fit : ∀ e, IsE X Y e → Fit n e := fun e he => ⟨by have := he.1; omega, by have := he.2; omega⟩
  obtain ⟨sv, sc⟩ := shift_spec hO o.val.2.1 w F hF fun x hx => by
    rw [v1, List.mem_filter, List.mem_map] at hx
    obtain ⟨⟨e, he, rfl⟩, _⟩ := hx
    exact ⟨fit _ (inL e he), fit _ (H.old.inE e (inL e he)), fit _ (H.new.inE e (inL e he))⟩
  have ndM : (L.map fun e => (e, σ e, σ' e)).Nodup := ndL.map fun a b h => (Prod.mk.inj h).1
  refine ⟨⟨_, sv, fun s t hs ht => ?_⟩, ⟨?_, fun e c c' => ?_⟩, ⟨?_, fun e c => ?_⟩, ?_⟩
  · rw [eF s t hs ht, v1, ← H.diff_list ndL inL (fun e he hn => H.off he fun h => hn ((memL e).2 h)) hs ht]; ring
  · rw [v1]; exact ndM.filter _
  · rw [v1, List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨⟨e', he, h⟩, ne⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨inL _ he, by simpa using ne, rfl, rfl⟩
    · rintro ⟨he, ne, rfl, rfl⟩
      refine ⟨⟨e, ?_, rfl⟩, by simpa using ne⟩
      by_contra hn
      exact ne (H.off he fun h => hn ((memL e).2 h)).symm
  · rw [v2, List.map_map]; exact ndL.map fun a b h => (Prod.mk.inj h).1
  · rw [v2, List.map_map, List.mem_map]
    constructor
    · rintro ⟨e', he, h⟩
      simp only [Function.comp, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have a := (memL e').1 he
      have b := (H.band (inL e' he)).1 a.2
      exact ⟨⟨a.1.1, by omega⟩, ⟨b.1, by omega⟩, rfl⟩
    · rintro ⟨h3, h4, rfl⟩
      refine ⟨e, (memL e).2 ⟨⟨h3.1, by omega⟩, (H.band ⟨by omega, by omega⟩).2 ⟨h4.1, by omega⟩⟩, rfl⟩
  · have len : o.val.2.2.length = L.length := by rw [v2]; simp
    have lm : o.val.2.1.length ≤ L.length := by rw [v1]; exact (List.length_filter_le _ _).trans (by simp)
    have co : o.cost = (rowsIn old (s₀ - 1) (s₁ + 1) (r₀ - 1) (r₁ + 1)).cost + ((traverseL g L).cost + (((traverseL g L).val.length + 1) +
        (((traverseL g L).val.length + 1) + (shift O o.val.2.1 w).cost))) := rfl
    have lt : (traverseL g L).val.length = L.length := by rw [tr]; simp
    rw [co, lt, len]
    have sc' : (shift O o.val.2.1 w).cost ≤ (2 * D.unit n 0 + 1) * L.length + 1 := sc.trans (by gcongr)
    unfold cPatch
    generalize L.length = N at *
    generalize (rowsIn old (s₀ - 1) (s₁ + 1) (r₀ - 1) (r₁ + 1)).cost = u1 at *
    generalize (traverseL g L).cost = u2 at *
    generalize (shift O o.val.2.1 w).cost = u3 at *
    generalize D.unit n 0 = d at *
    generalize lg n = L' at *
    generalize (L' + 1) * (2 * κ + 1) = S at *
    have e1 : (4 * κ + 3) * (2 * N * L' + 1) ≤ (4 * κ + 3) * (2 * L' + 1) * (N + 1) := by
      rw [Nat.mul_assoc (4 * κ + 3)]; exact Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith
end DynLIS.CubeBlock.K6
