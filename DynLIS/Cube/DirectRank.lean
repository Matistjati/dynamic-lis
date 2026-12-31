module

public import DynLIS.Cube.WaveGrid

/-!
# Sampling old ending ranks in a changing rectangle

The old and live lists give points in strictly increasing position order.
The coordinates are integers, including for repeated values. Only the two
cardinalities of the differences inside the rectangle matter. A sampled
head is a fixed vertex even after its diagonal disappears.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS

open DynLIS WaveLIS

abbrev Grid := List Point

def dots (X : Grid) (p q : Point) : Finset Point := (X.filter (interior p q)).toFinset

/-- Count of points in the indicated rectangle belonging to X and absent from Y. -/
def edits (X Y : Grid) (p q : Point) : ℕ := (dots X p q \ dots Y p q).card

def height (X : Grid) (p q : Point) : ℕ := (score X p q).toNat

variable {X Y : Grid} {p q u v z : Point} {C : Grid}

theorem mem_dots : z ∈ dots X p q ↔ z ∈ X ∧ Dom p z ∧ z ≤ q := by
  simp only [dots, List.mem_toFinset, List.mem_filter, WaveLIS.interior, decide_eq_true_eq,
    Dom, Prod.le_def, and_assoc]

@[simp] theorem cast_height (X : Grid) (p q : Point) :
    (height X p q : ℤ) = score X p q := by
  simp [height, score]

theorem height_lower (hX : Sorted X) (h : Fits X p q C) :
    C.length ≤ height X p q := by
  have b := fits_le hX h
  unfold height
  omega

theorem optimal (hX : Sorted X) (p q : Point) :
    ∃ C, Fits X p q C ∧ height X p q = C.length := by
  obtain ⟨C, fit, e⟩ := realize hX p q
  exact ⟨C, fit, by simp [height, e]⟩

theorem nested (pu : p ≤ u) (vq : v ≤ q) : dots X u v ⊆ dots X p q := by
  intro t ht
  obtain ⟨m, h, k⟩ := mem_dots.mp ht
  exact mem_dots.mpr ⟨m, ⟨pu.1.trans_lt h.1, pu.2.trans_lt h.2⟩, k.trans vq⟩

theorem height_mono (hX : Sorted X) (pu : p ≤ u) (vq : v ≤ q) :
    height X u v ≤ height X p q := by
  obtain ⟨C, fit, e⟩ := optimal hX u v
  rw [e]
  exact height_lower hX ⟨fit.1, fun t ht =>
    mem_dots.mp (nested pu vq (mem_dots.mpr (fit.2 t ht)))⟩

theorem edits_mono (pu : p ≤ u) (vq : v ≤ q) :
    edits X Y u v ≤ edits X Y p q := by
  apply Finset.card_le_card
  intro t ht
  obtain ⟨m, h⟩ := Finset.mem_sdiff.mp ht
  exact Finset.mem_sdiff.mpr ⟨nested pu vq m, fun h' => h (mem_dots.mpr
    ⟨(mem_dots.mp h').1, (mem_dots.mp m).2⟩)⟩

theorem chain_nodup (h : IsChain C) : C.Nodup :=
  h.imp (fun {_ _} d e => d.1.ne (congrArg Prod.fst e))

theorem slice_slots (hX : Sorted X) (p q : Point) :
    height X p q ≤ (q.1 - p.1).toNat := by
  obtain ⟨C, fit, e⟩ := optimal hX p q
  have dest : Set.MapsTo (fun z : Point => z.1) C.toFinset (Finset.Ioc p.1 q.1 : Finset ℤ) := by
    intro z hz
    obtain ⟨_, d, s⟩ := fit.2 z (List.mem_toFinset.mp hz)
    exact Finset.mem_Ioc.mpr ⟨d.1,s.1⟩
  have inj : Set.InjOn (fun z : Point => z.1) C.toFinset := by
    intro z hz t ht h
    rcases pairwise_total fit.1 (List.mem_toFinset.mp hz) (List.mem_toFinset.mp ht)
      with rfl | d | d
    · rfl
    · exact False.elim (d.1.ne h)
    · exact False.elim (d.1.ne h.symm)
  have f := Finset.card_le_card_of_injOn Prod.fst dest inj
  rw [List.toFinset_card_of_nodup (chain_nodup fit.1), Int.card_Ioc] at f
  exact e.trans_le f

theorem common_count (hc : Fits X p q C) (Y : Grid) :
    C.length ≤ (C.toFinset ∩ dots Y p q).card + edits X Y p q := by
  have e := Finset.card_sdiff_add_card_inter C.toFinset (dots Y p q)
  have f : C.toFinset \ dots Y p q ⊆ dots X p q \ dots Y p q := by
    intro z hz
    obtain ⟨h, k⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨mem_dots.mpr (hc.2 _ (List.mem_toFinset.mp h)), k⟩
  rw [List.toFinset_card_of_nodup (chain_nodup hc.1)] at e
  have := Finset.card_le_card f
  unfold edits
  omega

theorem height_stable (hX : Sorted X) (hY : Sorted Y) (p q : Point) :
    height X p q ≤ height Y p q + edits X Y p q := by
  obtain ⟨C, hC, e⟩ := optimal hX p q
  let L := C.filter (fun z => decide (z ∈ dots Y p q))
  have fitsL : Fits Y p q L := by
    refine ⟨hC.1.filter _, ?_⟩
    intro a ha
    exact mem_dots.mp (of_decide_eq_true (List.mem_filter.mp ha).2)
  have same : C.toFinset ∩ dots Y p q = L.toFinset := by
    ext z
    simp [L]
  have prior := common_count hC Y
  rw [same, List.toFinset_card_of_nodup (chain_nodup fitsL.1)] at prior
  exact e.trans_le (prior.trans (Nat.add_le_add_right (height_lower hY fitsL) _))

theorem score_subadd (hX : Sorted X) (u v t : ℤ) (left right : ℤ) :
    height X (left,u) (right,v) ≤
      height X (left,u) (right,t) + height X (left,t) (right,v) := by
  obtain ⟨C, hC, e⟩ := optimal hX (left,u) (right,v)
  let a := fun z : Point => decide (z.2 ≤ t)
  have f : Fits X (left,u) (right,t) (C.filter a) := by
    refine ⟨hC.1.filter _, ?_⟩
    intro z hz
    obtain ⟨h, h'⟩ := List.mem_filter.mp hz
    obtain ⟨m, d, k⟩ := hC.2 z h
    exact ⟨m, d, ⟨k.1, of_decide_eq_true h'⟩⟩
  have g : Fits X (left,t) (right,v) (C.filter (!a ·)) := by
    refine ⟨hC.1.filter _, ?_⟩
    intro z hz
    obtain ⟨h, h'⟩ := List.mem_filter.mp hz
    obtain ⟨m, d, k⟩ := hC.2 z h
    exact ⟨m, ⟨d.1, by simpa [a] using h'⟩, k⟩
  rw [e, List.length_eq_length_filter_add a]
  exact Nat.add_le_add (height_lower hX f) (height_lower hX g)

/-- The score up to an old point is its ending rank. -/
def rank (Y : Grid) (p z : Point) : ℕ := height Y p z

theorem rank_pos (hY : Sorted Y) (hz : z ∈ dots Y p q) : 1 ≤ rank Y p z := by
  obtain ⟨m, d, _⟩ := mem_dots.mp hz
  have fit : Fits Y p z [z] := ⟨by simp [DynLIS.IsChain], by simp [m,d]⟩
  exact height_lower hY fit

theorem rank_lt (hY : Sorted Y) (hz : z ∈ dots Y p q)
    (hu : u ∈ dots Y p q) (d : Dom z u) : rank Y p z < rank Y p u := by
  have a := (mem_dots.mp hz).2.1
  have b : 1 ≤ rank Y z u := rank_pos (q := q) hY
    (mem_dots.mpr ⟨(mem_dots.mp hu).1, d, (mem_dots.mp hu).2.2⟩)
  have j := score_join hY (show p ≤ z from ⟨a.1.le, a.2.le⟩)
    (show z ≤ u from ⟨d.1.le,d.2.le⟩)
  simp only [rank, height] at b ⊢
  have nonneg : 0 ≤ score Y p z := by simp [score]
  omega

def layer (Y : Grid) (p q : Point) (k : ℕ) : Finset Point :=
  (dots Y p q).filter (fun z => rank Y p z = k)

/-- Comparable distinct old points cannot share a sampled layer. -/
theorem antichain (hY : Sorted Y) {k : ℕ} (a : z ∈ layer Y p q k)
    (b : u ∈ layer Y p q k) : ¬ Dom z u := by
  obtain ⟨hz, rz⟩ := Finset.mem_filter.mp a
  obtain ⟨hu, ru⟩ := Finset.mem_filter.mp b
  intro d
  exact (rank_lt hY hz hu d).ne (rz.trans ru.symm)

def allowed (Y : Grid) (p q : Point) (ℓ c k : ℕ) : Prop :=
  (layer Y p q k).card * ℓ ≤ c * (dots Y p q).card

instance (Y : Grid) (p q : Point) (ℓ c k : ℕ) : Decidable (allowed Y p q ℓ c k) :=
  inferInstanceAs (Decidable (_ ≤ (_ : ℕ)))

def kept (Y : Grid) (p q : Point) (ℓ c k : ℕ) : Finset Point :=
  if allowed Y p q ℓ c k then layer Y p q k else ∅

def large (Y : Grid) (p q : Point) (ℓ c P : ℕ) : Finset ℕ :=
  (Finset.Icc 1 P).filter (fun k => ¬ allowed Y p q ℓ c k)

/-- Discarding every oversized layer loses at most ℓ/c ranks. -/
theorem large_count (Y : Grid) (p q : Point) (ℓ c P : ℕ) :
    (large Y p q ℓ c P).card * c ≤ ℓ := by
  let R := large Y p q ℓ c P
  let S := dots Y p q
  by_cases h : S.card = 0
  · have empty : R = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have count : (layer Y p q i).card = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans h.le)
      exact (Finset.mem_filter.mp hi).2 (by simp [allowed,count])
    change R.card * c ≤ ℓ
    simp [empty]
  have mass : (∑ k ∈ R, (layer Y p q k).card) ≤ S.card :=
    (Finset.sum_card_fiberwise_eq_card_filter S R (rank Y p)).trans_le
      (Finset.card_filter_le _ _)
  have bd : R.card * c * S.card ≤ ℓ * S.card := calc
    _ = ∑ _k ∈ R, c * S.card := by simp [Nat.mul_assoc]
    _ ≤ ∑ k ∈ R, (layer Y p q k).card * ℓ := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      exact (lt_of_not_ge (Finset.mem_filter.mp hk).2).le
    _ = (∑ k ∈ R, (layer Y p q k).card) * ℓ := (Finset.sum_mul ..).symm
    _ ≤ ℓ * S.card := by rw [Nat.mul_comm ℓ]; exact Nat.mul_le_mul_right _ mass
  exact Nat.le_of_mul_le_mul_right bd (Nat.pos_of_ne_zero h)

/-- A route goes through a fixed vertex. The vertex need not still score. -/
def route (X : Grid) (u v z : Point) : ℤ := score X u z + score X z v

def best (X : Grid) (u v z : Point) : Prop :=
  u ≤ z ∧ z ≤ v ∧ route X u v z = score X u v

instance (X : Grid) (u v z : Point) : Decidable (best X u v z) := by
  unfold best
  infer_instance

theorem member_best (hX : Sorted X) (hc : Fits X u v C)
    (e : height X u v = C.length) (hz : z ∈ C) : best X u v z := by
  obtain ⟨_, h, zv⟩ := hc.2 z hz
  have uz : u ≤ z := ⟨h.1.le,h.2.le⟩
  refine ⟨uz, zv, le_antisymm (score_join hX uz zv) ?_⟩
  rw [← cast_height, e]
  apply score_split hX hc
  intro t ht
  rcases pairwise_total hc.1 ht hz with rfl | d | d
  · exact Or.inl le_rfl
  · exact Or.inl ⟨d.1.le,d.2.le⟩
  · exact Or.inr d

/-- All ranks giving a genuine attained score for the fixed pair. -/
def hits (Y X : Grid) (p q u v : Point) (ℓ c P : ℕ) : Finset ℕ :=
  (Finset.Icc 1 P).filter (fun k => ∃ z ∈ kept Y p q ℓ c k, best X u v z)

theorem mem_hits {ℓ c P k : ℕ} :
    k ∈ hits Y X p q u v ℓ c P ↔
      k ∈ Finset.Icc 1 P ∧ ∃ z ∈ kept Y p q ℓ c k, best X u v z :=
  Finset.mem_filter

/-- Every old head on one optimal live chain has a distinct old rank.
Only missing heads and oversized ranks can reduce this count. -/
theorem hit_count (hY : Sorted Y) (hX : Sorted X)
    (pu : p ≤ u) (vq : v ≤ q) {P : ℕ} (size : height Y p q ≤ P) (ℓ c : ℕ) :
    height X u v ≤ (hits Y X p q u v ℓ c P).card +
      (large Y p q ℓ c P).card + edits X Y p q := by
  obtain ⟨C, fit, e⟩ := optimal hX u v
  let A := C.toFinset ∩ dots Y u v
  let B := hits Y X p q u v ℓ c P
  let F := large Y p q ℓ c P
  have ac {z : Point} (h : z ∈ A) := List.mem_toFinset.mp (Finset.mem_inter.mp h).1
  have ag {z : Point} (h : z ∈ A) : z ∈ dots Y p q :=
    nested pu vq (Finset.mem_inter.mp h).2
  have inj : Set.InjOn (rank Y p) A := by
    intro a ha b hb r
    rcases pairwise_total fit.1 (ac ha) (ac hb) with eq | ab | ba
    · exact eq
    · exact False.elim ((rank_lt hY (ag ha) (ag hb) ab).ne r)
    · exact False.elim ((rank_lt hY (ag hb) (ag ha) ba).ne r.symm)
  have maps : Set.MapsTo (rank Y p) A ↑(B ∪ F) := by
    intro z hz
    have old := ag hz
    have good : rank Y p z ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr
      ⟨rank_pos hY old, (height_mono hY le_rfl (mem_dots.mp old).2.2).trans size⟩
    apply Finset.mem_union.mpr
    by_cases ok : allowed Y p q ℓ c (rank Y p z)
    · left
      apply mem_hits.mpr
      refine ⟨good,z,?_,member_best hX fit e (ac hz)⟩
      rw [kept, ite_eq_left ok]
      exact Finset.mem_filter.mpr ⟨old,rfl⟩
    · exact Or.inr (Finset.mem_filter.mpr ⟨good,ok⟩)
  have count : A.card ≤ B.card + F.card :=
    (Finset.card_le_card_of_injOn _ maps inj).trans (Finset.card_union_le _ _)
  rw [e]
  exact (common_count fit Y).trans (Nat.add_le_add count (edits_mono pu vq))

/-- The probability statement is an exact integer inequality on ranks. -/
theorem hit_fraction (hY : Sorted Y) (hX : Sorted X)
    (pu : p ≤ u) (vq : v ≤ q) {P ℓ c : ℕ} (size : height Y p q ≤ P)
    (span : P ≤ 1600 * ℓ) (long : 52 * ℓ < height X u v)
    (recent : edits X Y p q ≤ ℓ) (cutoff : 1 ≤ c) :
    P ≤ 32 * (hits Y X p q u v ℓ c P).card := by
  have h := hit_count hY hX pu vq size ℓ c
  have f := large_count Y p q ℓ c P
  have b : (large Y p q ℓ c P).card ≤ (large Y p q ℓ c P).card * c :=
    Nat.le_mul_of_pos_right _ cutoff
  omega

end DirectLIS
