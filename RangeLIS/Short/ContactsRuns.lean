import RangeLIS.Short.VoteLemma

/-!
# Short proof, §12.6: **lem:group-intervals** without programs

**Paper:** `lem:group-intervals`.

* `runs_total`: "`ΔF^f_i` is found on all these intervals by runs, at most `ℓ + 6k` in total".  With `3k` patches: `ℓ + 2·3k`.
* `intervals_halved`: "at each depth `≲ k + Σ C_c` intervals are halved": those where `ΔF^{f-1}_i` is not constant on the hull, and those that lem:group-boxes refuses.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed)
open RangeLIS.Curve.Text (along lem_patch_list_b_sum)

/-- A name and an interval of ends. -/
structure Seg where
  (i z₁ z₂ : ℤ)

def Seg.box (s : Seg) : Box := ⟨s.i, s.i, s.z₁, s.z₂⟩

/-- The number of the runs of `D i ·` on the interval: one, and one more for each place where the value changes. -/
def Seg.runs (D : Mat) (s : Seg) : ℕ := 1 + ((Finset.Ico s.z₁ s.z₂).filter fun z => D s.i (z + 1) ≠ D s.i z).card

theorem runs_le (D : Mat) (s : Seg) : s.runs D ≤ 1 + vary (D s.i) s.z₁ s.z₂ := by
  unfold Seg.runs vary
  rw [Finset.card_filter]
  gcongr with z _
  split_ifs with h
  · exact Int.natAbs_pos.2 (sub_ne_zero.2 h)
  · exact Nat.zero_le _

/-- The points of an interval, in order. -/
def Seg.points (s : Seg) : List (ℤ × ℤ) := (List.range ((s.z₂ - s.z₁).toNat + 1)).map fun (n : ℕ) => (s.i, s.z₁ + n)

theorem mem_points {s : Seg} (h : s.z₁ ≤ s.z₂) {x : ℤ × ℤ} : x ∈ s.points ↔ x.1 = s.i ∧ s.z₁ ≤ x.2 ∧ x.2 ≤ s.z₂ := by
  unfold Seg.points
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩; exact ⟨rfl, by simp, by simp only; omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(x.2 - s.z₁).toNat, by omega, Prod.ext h1.symm (by simp only; omega)⟩

theorem along_append (D : Mat) : ∀ l l' : List (ℤ × ℤ), along D l + along D l' ≤ along D (l ++ l')
  | [], l' => by simp [along]
  | [x], [] => by simp [along]
  | [x], y :: l' => by simp [along]
  | x :: y :: l, l' => by
    have := along_append D (y :: l) l'
    simp only [along, List.cons_append] at this ⊢
    omega

theorem along_range (D : Mat) (i a : ℤ) : ∀ n : ℕ, along D ((List.range (n + 1)).map fun k : ℕ => (i, a + k)) = vary (D i) a (a + n) := fun n => by
  induction n generalizing a with
  | zero => simp [along, vary]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have e : (List.range (n + 1)).map ((fun k : ℕ => (i, a + (k : ℤ))) ∘ Nat.succ) = (List.range (n + 1)).map fun k : ℕ => (i, (a + 1) + (k : ℤ)) := List.map_congr_left fun k _ => by simp; ring
    have h0 := ih (a + 1)
    rw [e, List.range_succ_eq_map, List.map_cons] at *
    simp only [along] at h0 ⊢
    rw [h0, ← vary_add (g := D i) (l := a) (m := a + 1) (h := a + (n + 1 : ℕ)) (by omega) (by push_cast; omega)]
    congr 1
    · unfold vary
      rw [show Finset.Ico a (a + 1) = {a} from by ext; simp; omega, Finset.sum_singleton]
      simp
    · congr 1; push_cast; ring

/-- **The number of runs.**  `D - ξ` is a sum of `n` signed patches (`n = 3k` by (ii) of def:calculation); the intervals form an ordered list. -/
theorem runs_total {S : Shape} {n : ℕ} {D : Mat} {ξ : ℤ} (h : Masks S n fun i z => D i z - ξ) {L : List Seg} (ne : ∀ s ∈ L, s.z₁ ≤ s.z₂) (o : Ordered (L.map Seg.box)) (hin : ∀ s ∈ L, s.box.In S) : (L.map (Seg.runs D)).sum ≤ L.length + 2 * n := by
  -- all points of all intervals, in order
  have pts : ∀ x ∈ L.flatMap Seg.points, ∃ s ∈ L, x.1 = s.i ∧ s.z₁ ≤ x.2 ∧ x.2 ≤ s.z₂ := fun x hx => by
    obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 hx
    exact ⟨s, hs, (mem_points (ne s hs)).1 h⟩
  have ord : OrderedPts (L.flatMap Seg.points) := by
    refine List.pairwise_flatMap.2 ⟨fun s hs => ?_, (List.pairwise_map.1 o).imp_of_mem fun {s s'} hs hs' h x hx y hy => ?_⟩
    · exact List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => ⟨le_rfl, by simp only; omega⟩)
    · have a := (mem_points (ne s hs)).1 hx
      have b := (mem_points (ne s' hs')).1 hy
      have h1 : s.i ≤ s'.i := h.1
      have h2 : s.z₂ ≤ s'.z₁ := h.2
      exact ⟨by omega, by omega⟩
  have v := lem_patch_list_b_sum h ord fun x hx => by
    obtain ⟨s, hs, h1, h2, h3⟩ := pts x hx
    exact (hin s hs).2 x.1 x.2 ⟨⟨h1.ge, h1.le⟩, h2, h3⟩
  have e : ∀ L' : List Seg, (∀ s ∈ L', s.z₁ ≤ s.z₂) → (L'.map fun s => vary (D s.i) s.z₁ s.z₂).sum ≤ along (fun i z => D i z - ξ) (L'.flatMap Seg.points) := fun L' => by
    induction L' with
    | nil => intro _; simp
    | cons s L' ih =>
      intro hn
      rw [List.map_cons, List.sum_cons, List.flatMap_cons]
      refine le_trans (Nat.add_le_add ?_ (ih fun s hs => hn s (List.mem_cons_of_mem _ hs))) (along_append _ _ _)
      have h0 := hn s List.mem_cons_self
      unfold Seg.points
      rw [along_range, show s.z₁ + ((s.z₂ - s.z₁).toNat : ℤ) = s.z₂ by omega]
      unfold vary
      exact (Finset.sum_congr rfl fun p _ => by congr 1; ring).le
  have r : ∀ L' : List Seg, (L'.map (Seg.runs D)).sum ≤ L'.length + (L'.map fun s => vary (D s.i) s.z₁ s.z₂).sum := fun L' => by
    induction L' with
    | nil => simp
    | cons s L' ih =>
      have := runs_le D s
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have := e L ne; have := r L
  omega

variable {τ : Type} {Γ : τ → Type} [Fintype τ] [∀ t, Fintype (Γ t)] {H : GroupStep τ Γ} {High : τ → Prop}

/-- **One depth of the halving.**  The intervals `{i} × [z',z'']` of the depth with their solved ends, in order.  `flat w`: "`ΔF^{f-1}_i` is constant on its hull, which we see from the runs"; for these intervals `w` is the work of lem:group-boxes.
All others, at most `2 mF`, are halved, and so are those that are refused: `≲ k + Σ C_c` in all.  On the rest the change is the constant. -/
theorem intervals_halved {q : ℕ} (hq : ∀ t, Fintype.card (Γ t) ≤ q) (K : H.Ok High) {mF kT k D c e : ℕ} {M : ℕ → Mat} {A : ℕ → ℤ → ℤ → Prop} {con : Fin k → τ → Prop} (C : H.Changes High mF kT k D c e M A con) {L : List (Work τ Γ)} (o : Ordered (L.map Work.B))
    (hi : H.G.i₀ ≤ H.G.i₁) (flat : Work τ Γ → Bool)
    (sites : ∀ w ∈ L, (w.B.r₁ ≤ w.B.r₂ ∧ w.B.c₁ ≤ w.B.c₂) ∧ (H.G.i₀ ≤ w.B.r₁ ∧ w.B.r₂ ≤ H.G.i₁) ∧ (H.G.h₀ ≤ w.B.c₁ ∧ w.B.c₂ ≤ H.G.h₁) ∧ H.G.SiteOf w.B.r₁ w.B.c₁ w.x₁ ∧ H.G.SiteOf w.B.r₂ w.B.c₂ w.x₂)
    (not : ∀ w ∈ L, flat w = false → ¬Flat (fun i x => H.G.F i x - H.Go.F i x) (onRows w.B w.x₁ w.x₂)) (g : ∀ w ∈ L, flat w = true → w.Good H High)
    (reporters : ∀ w ∈ L, flat w = true → ∀ t, w.kind = .high t → by classical exact 3 * H.m t < (Finset.univ.filter fun γ => (w.job t γ).isSome).card) :
    (∀ w ∈ L, flat w = true → ∀ ξ, w.out H = some ξ → ∀ i z, w.B.Has i z → H.G.val i z - H.Go.val i z = ξ) ∧
      L.countP (fun w => !flat w || (w.out H).isNone) ≤ 2 * mF + (flagsT (L.filter flat) + ∑ t, ∑ γ, (flagsA (L.filter flat) t γ + flagsC (L.filter flat) t γ) + (6 * (mF + kT) + 4 * (e * k) + 12 * q * (e * k + 2 * c * D * mF))) := by
  classical
  have mem : ∀ w ∈ L.filter flat, w ∈ L ∧ flat w = true := fun w h => List.mem_filter.1 h
  obtain ⟨r1, r2⟩ := lem_group_boxes hq K C (L := L.filter flat) (fun w h => g w (mem w h).1 (mem w h).2) (List.pairwise_map.2 ((List.pairwise_map.1 o).filter _)) fun w h => reporters w (mem w h).1 (mem w h).2
  refine ⟨fun w hw f => r1 w (List.mem_filter.2 ⟨hw, f⟩), ?_⟩
  obtain ⟨n, hn, ξ, m1, -⟩ := group_masks K C hi
  obtain ⟨-, P'⟩ := group_products K.old K.new K.same K.range
  obtain ⟨⟨o1, i1⟩, -⟩ := hulls_ordered (L := L) (b := Work.B) (w₁ := Work.x₁) (w₂ := Work.x₂) P' o (fun w h => box_in (sites w h).1 (sites w h).2.1 (sites w h).2.2.1) fun w h => by
    obtain ⟨s1, -, s3, s4, s5⟩ := sites w h
    exact hull_of ⟨s3.1, s1.2.trans s3.2⟩ ⟨s3.1.trans s1.2, s3.2⟩ s4 s5
  have a := nonflat_shift m1 o1 i1 (fun w => !flat w) fun w hw h => not w hw (by simpa using h)
  have b : L.countP (fun w => !flat w || (w.out H).isNone) ≤ L.countP (fun w => !flat w) + (L.filter flat).countP fun w => (w.out H).isNone := by
    rw [List.countP_filter]
    clear r1 r2 mem a o1 i1 o sites not g reporters
    induction L with
    | nil => simp
    | cons w L ih =>
      simp only [List.countP_cons]
      cases h : flat w <;> cases h' : (w.out H).isNone <;> simp <;> omega
  omega

end RangeLIS.Short.Pass
