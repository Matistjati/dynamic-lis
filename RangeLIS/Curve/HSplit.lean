import RangeLIS.Curve.HPair
import RangeLIS.Curve.HList

/-!
# Letter H, proofs 10: `split` for one layer and for all layers of a block (H2, "exclude a cell on its left subtree if …")

**Paper:** `thm:ordered-maxima`, `sec:halving`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Rising Mat)

variable {ι σ : Type} {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {pr t L : ℕ}

abbrev Lay.pot (G : Group ι) (Y : Lay ι σ) : ℕ := potOf G Y.c Y.l Y.r Y.keep
abbrev Lay.load (G : Group ι) (i : ℤ) (Y : Lay ι σ) : ℕ := loadOf G Y.c i Y.l Y.r Y.keep

/-- An available layer of the block `[lo, hi)` is right. -/
structure LayOk (G : Group ι) (I : ι → σ → (ℤ → ℤ) → Prop) (lo hi : ℤ) (Y : Lay ι σ) : Prop where
  vis : Y.c ∈ G.vis
  piv : (G.box Y.c).p0 ≤ (G.box Y.c).p1
  meets : max lo (G.box Y.c).a < min hi (G.box Y.c).e
  l : ∀ m, Y.l = some m → SepOk G Y.c m ∧ m.i < lo
  r : ∀ m, Y.r = some m → SepOk G Y.c m ∧ hi ≤ m.i
  keep : KeepOk G I Y.c Y.l Y.r Y.keep

/-- `Y'` is made from `Y`: the same layer, with separators that are at least as near. -/
structure From (Y Y' : Lay ι σ) : Prop where
  c : Y'.c = Y.c
  l : ∀ m, Y.l = some m → ∃ m', Y'.l = some m' ∧ m.i ≤ m'.i
  r : ∀ m, Y.r = some m → ∃ m', Y'.r = some m' ∧ m'.i ≤ m.i

theorem From.refl (Y : Lay ι σ) : From Y Y := ⟨rfl, fun m h => ⟨m, h, le_rfl⟩, fun m h => ⟨m, h, le_rfl⟩⟩

theorem Group.Ok.win_mono (h : G.Ok t) {i i' x x' : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ i') (h2 : i' < G.b) (hx : G.Win i x) (hx' : G.Win i' x') : x ≤ x' :=
  first_mono (Rising.add h.f h.T) h0 h1 (by omega) hx hx'

theorem look_spec [DecidableEq ι] (c : ι) : ∀ l : List (ι × ℤ), (∀ p, (look c l).val = some p → (c, p) ∈ l) ∧ ((∃ p, (c, p) ∈ l) → ∃ p, (look c l).val = some p) ∧ (look c l).cost ≤ l.length + 1
  | [] => ⟨fun p h => by simp [look] at h, fun ⟨p, h⟩ => by simp at h, by simp [look]⟩
  | (c', p') :: l => by
    obtain ⟨a1, a2, a3⟩ := look_spec c l
    unfold look
    simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, List.length_cons]
    split_ifs with k
    · subst k
      exact ⟨fun p h => by cases h; exact List.mem_cons_self, fun _ => ⟨p', rfl⟩, by omega⟩
    · refine ⟨fun p h => List.mem_cons_of_mem _ (a1 p h), fun ⟨p, h⟩ => a2 ⟨p, ?_⟩, by omega⟩
      rcases List.mem_cons.1 h with h | h
      · exact absurd (congrArg Prod.fst h).symm k
      · exact h

variable [DecidableEq ι]

/-- The size conditions on the limits: enough halvings, enough fuel. -/
def Fuel (G : Group ι) (L : ℕ) (i : ℤ) (Y : Lay ι σ) : Prop := (G.box Y.c).p1 - (G.box Y.c).p0 + 2 ≤ 2 ^ L ∧ 2 * Y.load G i + 2 ≤ 2 ^ L

section

variable (h : G.Ok t) (hE : E.Good G I F pr) {lo hi i x : ℤ} (l0 : 0 ≤ lo) (hb : hi ≤ G.b) (i1 : lo ≤ i) (i2 : i < hi) (hx : G.Win i x) {con : List (ι × ℤ)}
include h hE l0 hb i1 i2 hx

theorem split_spec {Y : Lay ι σ} (hY : LayOk G I lo hi Y) (hf : Fuel G L i Y) (hcon : ∀ p, (Y.c, p) ∈ con → G.First Y.c i x p) :
    let r := split E G.box G.j L i x con Y
    (∀ Y', r.val.1 = some Y' → From Y Y' ∧ (max lo (G.box Y.c).a < min i (G.box Y.c).e → LayOk G I lo i Y')) ∧
    (∀ Y', r.val.2 = some Y' → From Y Y' ∧ (max (i + 1) (G.box Y.c).a < min hi (G.box Y.c).e → LayOk G I (i + 1) hi Y')) ∧
    r.val.1.elim 0 (Lay.pot G) + r.val.2.elim 0 (Lay.pot G) ≤ Y.load G i ∧ r.cost ≤ con.length + 1 + 2 * pr + (Y.load G i + 1) * childK L pr ∧
    ((G.In Y.c i x → ∃ p, (Y.c, p) ∈ con) → (∀ i' x', lo ≤ i' → i' < i → G.Win i' x' → G.In Y.c i' x' → ∃ Y', r.val.1 = some Y') ∧ ∀ i' x', i < i' → i' < hi → G.Win i' x' → G.In Y.c i' x' → ∃ Y', r.val.2 = some Y') ∧
    ∀ Y' Z', r.val.1 = some Y' → r.val.2 = some Z' → ∃ m, Y'.r = some m ∧ Z'.l = some m := by
  have hc := hY.vis
  by_cases k : G.In Y.c i x
  · have k' : (G.box Y.c).z0 ≤ G.j i ∧ G.j i ≤ (G.box Y.c).z1 ∧ (G.box Y.c).x0 ≤ x ∧ x ≤ (G.box Y.c).x1 := ⟨k.2.2.1, k.2.2.2, k.1, k.2.1⟩
    obtain ⟨a1, a2, a3⟩ := look_spec Y.c con
    have q : split E G.box G.j L i x con Y = (do
        match ← look Y.c con with
        | none => return (none, none)
        | some p => do
          let s ← E.start Y.c i
          let q ← (E.old Y.c).ask s (G.j i)
          let kl ← child E G.box G.j L Y.c Y.keep Y.l (some ⟨i, p, q.2.1⟩)
          let kr ← child E G.box G.j L Y.c Y.keep (some ⟨i, p, q.2.1⟩) Y.r
          return (some ⟨Y.c, Y.l, some ⟨i, p, q.2.1⟩, kl⟩, some ⟨Y.c, some ⟨i, p, q.2.1⟩, Y.r, kr⟩)) := by
      unfold split
      dsimp only
      rw [if_pos k']
      rfl
    dsimp only
    rw [q]
    simp only [val_bind, cost_bind]
    rcases e : (look Y.c con).val with - | p
    · refine ⟨fun Y' e => by simp at e, fun Y' e => by simp at e, Nat.zero_le _, by simp only [cost_pure]; omega, fun H => ?_, fun Y' Z' e => by simp at e⟩
      obtain ⟨p, hp⟩ := a2 (H k)
      rw [e] at hp; simp at hp
    · have fp := hcon p (a1 p e)
      have rq : G.Req Y.c i := ((h.range Y.c hc).2.2.2 i (by omega) (by omega)).2 ⟨k.2.2.1, k.2.2.2⟩
      obtain ⟨s1, s2⟩ := hE.start Y.c hc i rq.1 rq.2
      obtain ⟨-, w1, -, w3⟩ := ask_spec (hE.old Y.c hc) s1 hY.piv k.2.2.1 k.2.2.2
      set m : Sep := ⟨i, p, ((E.old Y.c).ask (E.start Y.c i).val (G.j i)).val.2.1⟩ with hm
      have mok : SepOk G Y.c m := ⟨rq, ⟨x, hx, k, fp⟩, w1⟩
      obtain ⟨c1, c2, c3, c4⟩ := child_pair (L := L) h hc hE (l := Y.l) (r := Y.r) (m := m) (k := Y.keep) (fun s e => ⟨(hY.l s e).1, by have := (hY.l s e).2; show s.i < i; omega⟩)
        (fun s e => ⟨(hY.r s e).1, by have := (hY.r s e).2; show i < s.i; omega⟩) mok hY.keep hf.1 hf.2
      simp only [val_bind, cost_bind, val_pure, cost_pure]
      refine ⟨fun Y' e' => ?_, fun Y' e' => ?_, ?_, ?_, fun _ => ⟨fun _ _ _ _ _ _ => ⟨_, rfl⟩, fun _ _ _ _ _ _ => ⟨_, rfl⟩⟩, fun Y' Z' e' e'' => by cases e'; cases e''; exact ⟨m, rfl, rfl⟩⟩
      · cases e'
        exact ⟨⟨rfl, fun m' e => ⟨m', e, le_rfl⟩, fun m' e => ⟨m, rfl, by have := (hY.r m' e).2; show i ≤ m'.i; omega⟩⟩, fun mt => ⟨hc, hY.piv, mt, hY.l, fun m' e => by cases e; exact ⟨mok, le_rfl⟩, c1⟩⟩
      · cases e'
        exact ⟨⟨rfl, fun m' e => ⟨m, rfl, by have := (hY.l m' e).2; show m'.i ≤ i; omega⟩, fun m' e => ⟨m', e, le_rfl⟩⟩, fun mt => ⟨hc, hY.piv, mt, fun m' e => by cases e; exact ⟨mok, by show i < i + 1; omega⟩, hY.r, c2⟩⟩
      · exact c3
      · have c4' := c4
        unfold Lay.load
        rw [← hm]
        rw [show loadOf G Y.c m.i Y.l Y.r Y.keep = loadOf G Y.c i Y.l Y.r Y.keep from rfl] at c4'
        omega
  · have k' : ¬((G.box Y.c).z0 ≤ G.j i ∧ G.j i ≤ (G.box Y.c).z1 ∧ (G.box Y.c).x0 ≤ x ∧ x ≤ (G.box Y.c).x1) := fun a => k ⟨a.2.2.1, a.2.2.2, a.1, a.2.1⟩
    have q : split E G.box G.j L i x con Y = pure (if G.j i < (G.box Y.c).z0 ∨ x < (G.box Y.c).x0 then none else some Y, if (G.box Y.c).z1 < G.j i ∨ (G.box Y.c).x1 < x then none else some Y) := by
      unfold split
      dsimp only
      rw [if_neg k']
    dsimp only
    rw [q]
    simp only [val_pure, cost_pure]
    have lay1 : max lo (G.box Y.c).a < min i (G.box Y.c).e → LayOk G I lo i Y := fun mt => ⟨hc, hY.piv, mt, hY.l, fun m e => ⟨(hY.r m e).1, by have := (hY.r m e).2; omega⟩, hY.keep⟩
    have lay2 : max (i + 1) (G.box Y.c).a < min hi (G.box Y.c).e → LayOk G I (i + 1) hi Y := fun mt => ⟨hc, hY.piv, mt, fun m e => ⟨(hY.l m e).1, by have := (hY.l m e).2; omega⟩, hY.r, hY.keep⟩
    refine ⟨fun Y' e => ?_, fun Y' e => ?_, ?_, Nat.zero_le _, fun _ => ⟨fun i' x' j1 j2 w o => ⟨Y, if_neg ?_⟩, fun i' x' j1 j2 w o => ⟨Y, if_neg ?_⟩⟩, fun Y' Z' e e' => ?_⟩
    · split_ifs at e
      cases e
      exact ⟨From.refl _, lay1⟩
    · split_ifs at e
      cases e
      exact ⟨From.refl _, lay2⟩
    · unfold Lay.load loadOf Lay.pot
      split_ifs <;> simp only [Option.elim_none, Option.elim_some] <;> omega
    · have := h.win_mono (by omega) j2.le (by omega) w hx
      have := h.ends i' i (by omega) j2.le (by omega)
      obtain ⟨o1, o2, o3, o4⟩ := o
      omega
    · have := h.win_mono (by omega) j1.le (by omega) hx w
      have := h.ends i i' (by omega) j1.le (by omega)
      obtain ⟨o1, o2, o3, o4⟩ := o
      omega
    · split_ifs at e e' with q q'
      exfalso; omega

/-- The sum of `f` over the blocks of the layer `c`. -/
abbrev sumC (c : ι) (f : Lay ι σ → ℕ) (l : List (Lay ι σ)) : ℕ := sumL l fun Y => if Y.c = c then f Y else 0

/-- **All layers of a block.** -/
theorem splits_spec : ∀ ys : List (Lay ι σ), (∀ Y ∈ ys, LayOk G I lo hi Y ∧ Fuel G L i Y ∧ ∀ p, (Y.c, p) ∈ con → G.First Y.c i x p) →
    let r := splits E G.box G.j L lo i hi x con ys
    (∀ Y' ∈ r.val.1, ∃ Y ∈ ys, From Y Y' ∧ LayOk G I lo i Y') ∧ (∀ Y' ∈ r.val.2, ∃ Y ∈ ys, From Y Y' ∧ LayOk G I (i + 1) hi Y') ∧
    ((r.val.1.map Lay.c).Sublist (ys.map Lay.c) ∧ (r.val.2.map Lay.c).Sublist (ys.map Lay.c)) ∧
    (∀ c, sumC c (Lay.pot G) r.val.1 + sumC c (Lay.pot G) r.val.2 ≤ sumC c (Lay.load G i) ys) ∧
    r.cost ≤ sumL ys (fun Y => con.length + 2 + 2 * pr + (Y.load G i + 1) * childK L pr) + 1 ∧
    (∀ Y ∈ ys, (G.In Y.c i x → ∃ p, (Y.c, p) ∈ con) → (∀ i' x', lo ≤ i' → i' < i → G.Win i' x' → G.In Y.c i' x' → ∃ Y' ∈ r.val.1, Y'.c = Y.c) ∧ ∀ i' x', i < i' → i' < hi → G.Win i' x' → G.In Y.c i' x' → ∃ Y' ∈ r.val.2, Y'.c = Y.c) ∧
    ((ys.map Lay.c).Nodup → ∀ Y' ∈ r.val.1, ∀ Z' ∈ r.val.2, Y'.c = Z'.c → ∃ m, Y'.r = some m ∧ Z'.l = some m)
  | [], _ => ⟨fun Y h => by simp [splits] at h, fun Y h => by simp [splits] at h, by simp [splits], fun c => by simp [splits, sumC, sumL], by simp [splits], fun Y h => by simp at h, fun _ Y h => by simp [splits] at h⟩
  | Y :: ys, H => by
    obtain ⟨r1, r2, ⟨r3, r4⟩, r5, r6, r7, r8⟩ := splits_spec ys fun Y' h => H Y' (List.mem_cons_of_mem _ h)
    obtain ⟨hY, hf, hcon⟩ := H Y List.mem_cons_self
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := split_spec h hE l0 hb i1 i2 hx hY hf hcon
    unfold splits
    simp only [val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    set A := (splits E G.box G.j L lo i hi x con ys).val.1
    set B := (splits E G.box G.j L lo i hi x con ys).val.2
    generalize (split E G.box G.j L i x con Y).val.1 = u at *
    generalize (split E G.box G.j L i x con Y).val.2 = v at *
    refine ⟨fun Y' m => ?_, fun Y' m => ?_, ⟨?_, ?_⟩, fun c => ?_, ?_, fun Y' m hh => ?_, fun nd Y' m Z' m' e => ?_⟩
    · split_ifs at m with q
      · rcases u with - | u
        · obtain ⟨Z, z1, z2⟩ := r1 Y' m; exact ⟨Z, List.mem_cons_of_mem _ z1, z2⟩
        · rcases List.mem_cons.1 m with rfl | m
          · exact ⟨Y, List.mem_cons_self, (s1 _ rfl).1, (s1 _ rfl).2 q⟩
          · obtain ⟨Z, z1, z2⟩ := r1 Y' m; exact ⟨Z, List.mem_cons_of_mem _ z1, z2⟩
      · obtain ⟨Z, z1, z2⟩ := r1 Y' m; exact ⟨Z, List.mem_cons_of_mem _ z1, z2⟩
    · split_ifs at m with q
      · rcases v with - | v
        · obtain ⟨Z, z1, z2⟩ := r2 Y' m; exact ⟨Z, List.mem_cons_of_mem _ z1, z2⟩
        · rcases List.mem_cons.1 m with rfl | m
          · exact ⟨Y, List.mem_cons_self, (s2 _ rfl).1, (s2 _ rfl).2 q⟩
          · obtain ⟨Z, z1, z2⟩ := r2 Y' m; exact ⟨Z, List.mem_cons_of_mem _ z1, z2⟩
      · obtain ⟨Z, z1, z2⟩ := r2 Y' m; exact ⟨Z, List.mem_cons_of_mem _ z1, z2⟩
    · split_ifs
      · rcases u with - | u
        · exact r3.cons _
        · simp only [Option.elim_some, List.map_cons, (s1 u rfl).1.c]; exact r3.cons₂ _
      · exact r3.cons _
    · split_ifs
      · rcases v with - | v
        · exact r4.cons _
        · simp only [Option.elim_some, List.map_cons, (s2 v rfl).1.c]; exact r4.cons₂ _
      · exact r4.cons _
    · have a1 : ∀ (P : Prop) [Decidable P], sumC c (Lay.pot G) (if P then u.elim A (· :: A) else A) ≤ (if Y.c = c then u.elim 0 (Lay.pot G) else 0) + sumC c (Lay.pot G) A := fun P _ => by
        split_ifs with q q' q'
        · rcases u with - | u
          · simp
          · rw [Option.elim_some, Option.elim_some, sumC, sumL_cons, (s1 u rfl).1.c, if_pos q']
        · rcases u with - | u
          · simp
          · rw [Option.elim_some, sumC, sumL_cons, (s1 u rfl).1.c, if_neg q']
        · exact Nat.le_add_left _ _
        · exact Nat.le_add_left _ _
      have a2 : ∀ (P : Prop) [Decidable P], sumC c (Lay.pot G) (if P then v.elim B (· :: B) else B) ≤ (if Y.c = c then v.elim 0 (Lay.pot G) else 0) + sumC c (Lay.pot G) B := fun P _ => by
        split_ifs with q q' q'
        · rcases v with - | v
          · simp
          · rw [Option.elim_some, Option.elim_some, sumC, sumL_cons, (s2 v rfl).1.c, if_pos q']
        · rcases v with - | v
          · simp
          · rw [Option.elim_some, sumC, sumL_cons, (s2 v rfl).1.c, if_neg q']
        · exact Nat.le_add_left _ _
        · exact Nat.le_add_left _ _
      have b1 := a1 (max lo (G.box Y.c).a < min i (G.box Y.c).e)
      have b2 := a2 (max (i + 1) (G.box Y.c).a < min hi (G.box Y.c).e)
      have b3 := r5 c
      rw [show sumC c (Lay.load G i) (Y :: ys) = (if Y.c = c then Y.load G i else 0) + sumC c (Lay.load G i) ys from sumL_cons]
      by_cases q : Y.c = c
      · rw [if_pos q] at b1 b2 ⊢; omega
      · rw [if_neg q] at b1 b2 ⊢; omega
    · rw [sumL_cons]; omega
    · rcases List.mem_cons.1 m with rfl | m
      · refine ⟨fun i' x' j1 j2 w o => ?_, fun i' x' j1 j2 w o => ?_⟩
        · obtain ⟨Z, rfl⟩ := (s5 hh).1 i' x' j1 j2 w o
          have q := ((h.range _ hY.vis).2.2.2 i' (by omega) (by omega)).2 ⟨o.2.2.1, o.2.2.2⟩
          rw [if_pos (by omega)]
          exact ⟨Z, List.mem_cons_self, (s1 Z rfl).1.c⟩
        · obtain ⟨Z, rfl⟩ := (s5 hh).2 i' x' j1 j2 w o
          have q := ((h.range _ hY.vis).2.2.2 i' (by omega) (by omega)).2 ⟨o.2.2.1, o.2.2.2⟩
          rw [if_pos (by omega)]
          exact ⟨Z, List.mem_cons_self, (s2 Z rfl).1.c⟩
      · obtain ⟨f1, f2⟩ := r7 Y' m hh
        refine ⟨fun i' x' j1 j2 w o => ?_, fun i' x' j1 j2 w o => ?_⟩
        · obtain ⟨Z, z1, z2⟩ := f1 i' x' j1 j2 w o
          refine ⟨Z, ?_, z2⟩
          split_ifs
          · rcases u with - | u
            · exact z1
            · exact List.mem_cons_of_mem _ z1
          · exact z1
        · obtain ⟨Z, z1, z2⟩ := f2 i' x' j1 j2 w o
          refine ⟨Z, ?_, z2⟩
          split_ifs
          · rcases v with - | v
            · exact z1
            · exact List.mem_cons_of_mem _ z1
          · exact z1

    · obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
      have g1 : Y' ∈ A ∨ u = some Y' := by
        split_ifs at m
        · rcases u with - | u
          · exact Or.inl m
          · rcases List.mem_cons.1 m with rfl | m
            · exact Or.inr rfl
            · exact Or.inl m
        · exact Or.inl m
      have g2 : Z' ∈ B ∨ v = some Z' := by
        split_ifs at m'
        · rcases v with - | v
          · exact Or.inl m'
          · rcases List.mem_cons.1 m' with rfl | m'
            · exact Or.inr rfl
            · exact Or.inl m'
        · exact Or.inl m'
      rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2
      · exact r8 n2 Y' g1 Z' g2 e
      · refine absurd (r3.subset (List.mem_map_of_mem g1)) ?_
        rw [e, (s2 Z' g2).1.c]; exact n1
      · refine absurd (r4.subset (List.mem_map_of_mem g2)) ?_
        rw [← e, (s1 Y' g1).1.c]; exact n1
      · exact s6 Y' Z' g1 g2

end

end RangeLIS.Curve.High
