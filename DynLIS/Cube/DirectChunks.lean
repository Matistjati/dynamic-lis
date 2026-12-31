module

public import DynLIS.Cube.DirectCover

/-!
# Why adjacent greedy chunks give a sufficient old cover

A part of a larger file of the development: only what the theorems and tests of this project use, `slice`,
`slice_empty`, `slice_step`, `last`, `next`, `Chunks`, `adjacent`, `head`, `heightBound`, `covers`, `scales`,
`mem_scales`.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS

open DynLIS WaveLIS

variable {X Y : Grid} {a b d e l r i j : ℤ} {cap : ℕ}

abbrev slice (X : Grid) (l r i j : ℤ) := height X (l,i) (r,j)

theorem slice_empty (hX : Sorted X) (l r a : ℤ) : slice X l r a a = 0 := by
  obtain ⟨C, fit, eq⟩ := optimal hX (l,a) (r,a)
  cases C with
  | nil => exact eq
  | cons z C =>
    obtain ⟨_, d, k⟩ := fit.2 z (List.mem_cons_self ..)
    exact False.elim (d.2.not_ge k.2)

theorem slice_step (hX : Sorted X) (l r a b : ℤ) :
    slice X l r a b ≤ slice X l r a (b-1) + 1 := by
  apply (score_subadd hX a b (b-1) l r).trans
  apply Nat.add_le_add_left
  obtain ⟨C, fit, eq⟩ := optimal hX (l,b-1) (r,b)
  rw [eq]
  match C with
  | [] => simp
  | [_] => simp
  | z :: w :: C =>
    have zw := (List.pairwise_cons.mp fit.1).1 w (List.mem_cons_self ..)
    have x : b-1 < z.2 := (fit.2 z (List.mem_cons_self ..)).2.1.2
    have y : w.2 ≤ b := (fit.2 w (by simp)).2.2.2
    have := zw.2
    omega

/-- The first piece ends at d. Every subsequent right endpoint is in es. -/
inductive Chunks (H : ℤ → ℤ → ℕ) (cap : ℕ) : ℤ → ℤ → ℤ → List ℤ → Prop where
  | last {a b : ℤ} : a ≤ b → H a b ≤ cap → Chunks H cap a b b []
  | next {a b d e : ℤ} {es : List ℤ} : a < d → H a d = cap →
      (∀ y, a ≤ y → y < d → H a y < cap) →
      Chunks H cap d b e es → Chunks H cap a b d (e :: es)

/-- Adjacent pairs, with the whole interval in the single-chunk case. -/
def adjacent (a d : ℤ) : List ℤ → Finset (ℤ × ℤ)
  | [] => {(a,d)}
  | e :: es => insert (a,e) (if es = [] then ∅ else adjacent d e es)

namespace Chunks

variable {es : List ℤ} {H : ℤ → ℤ → ℕ}

theorem head (ch : Chunks H cap a b d es) :
    a ≤ d ∧ d ≤ b ∧ H a d ≤ cap ∧ (es = [] ∧ d = b ∨ H a d = cap) := by
  induction ch with
  | last h s => exact ⟨h, le_rfl, s, Or.inl ⟨rfl,rfl⟩⟩
  | next lo eq _ _ ih => exact ⟨lo.le,ih.1.trans ih.2.1,eq.le,Or.inr eq⟩

theorem heightBound (hX : Sorted X) (ch : Chunks (slice X l r) cap a b d es) :
    ∀ w ∈ adjacent a d es, slice X l r w.1 w.2 ≤ 2*cap := by
  induction ch with
  | last h s =>
    intro w m
    rw [adjacent, Finset.mem_singleton] at m
    rw [m]
    exact s.trans (by omega)
  | @next a b d e es _ eq _ tail ih =>
    intro w m
    rw [adjacent, Finset.mem_insert] at m
    rcases m with rfl | m
    · have h := tail.head.2.2.1
      exact (score_subadd hX a e d l r).trans
        ((Nat.add_le_add eq.le h).trans (by omega))
    · split_ifs at m
      · exact False.elim (Finset.notMem_empty _ m)
      · exact ih w m

theorem covers (hX : Sorted X) (ch : Chunks (slice X l r) cap a b d es)
    (ai : a ≤ i) (jb : j ≤ b) (small : slice X l r i j < cap) :
    ∃ w ∈ adjacent a d es, w.1 ≤ i ∧ j ≤ w.2 := by
  induction ch with
  | @last a b _ _ =>
    rw [adjacent]
    exact ⟨(a,b),Finset.mem_singleton_self _,ai,jb⟩
  | @next a b d e es _ _ _ tail ih =>
    rw [adjacent]
    rcases le_or_gt j e with je | ej
    · exact ⟨(a,e), Finset.mem_insert_self _ _,ai,je⟩
    have ne : es ≠ [] := by
      intro h
      subst es
      cases tail
      omega
    have eq : slice X l r d e = cap := tail.head.2.2.2.resolve_left (fun h => ne h.1)
    have di : d ≤ i := by
      by_contra! id
      have h := height_mono hX (show (l,i) ≤ (l,d) from ⟨le_rfl,id.le⟩)
        (show (r,e) ≤ (r,j) from ⟨le_rfl,ej.le⟩)
      exact small.not_ge (eq.ge.trans h)
    obtain ⟨w, hw, f⟩ := ih di jb
    rw [ite_eq_right ne]
    exact ⟨w, Finset.mem_insert_of_mem hw, f⟩

end Chunks

def scales (T M : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 M + 1)).filter (fun k => T * 2^k ≤ M)

theorem mem_scales {T M k : ℕ} (ht : 0 < T) :
    k ∈ scales T M ↔ T * 2^k ≤ M := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => ?_⟩
  have hp := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.le_mul_of_pos_left (2^k) ht).trans h)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp), h⟩

end DirectLIS
