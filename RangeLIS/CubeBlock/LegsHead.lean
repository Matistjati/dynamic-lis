module

public import RangeLIS.CubeBlock.LegsSweep

/-!
# The first strip, continued: the sweep

`gain_between`: the columns that gain on a row are an interval. `sweep_ok`: the sweep over sources and sorted moves gives each source the span of
its row. `head_ok`: sorted by `msort` from the moves that the strip returns, this is what `Gains` asks for at the upper cut (`SpanAt`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K8

open WaveLIS CubeOuter RangeLIS Steps K3
open DirectLIS (Grid)

variable {X Y : ℤ} {P Q : ℤ → ℤ} {lo hi : Grid} {z : Point}

/-- The span of a source at a cut, inside the diagonals. -/
def SpanAt (X Y : ℤ) (C : ℤ → ℤ) (lo hi : Grid) (p : Point) (o : Span) : Prop :=
  (∀ I ∈ o, IsV X Y I.1 ∧ IsV X Y I.2 ∧ I.1 ≤ I.2) ∧ Gains X Y C lo hi p o

/-- The diagonal of a point. -/
def diag (p : Point) : ℤ := p.2 - p.1

section

variable (S : StripStmt) (U : UnitStmt) (D : ReadStmt) (G : ToggleStmt) (h : Step X Y lo hi z) (hP : IsCut X Y P) (hQ : IsCut X Y Q)
  (hu : Under X Y P Q) (pP : Past P z) (pQ : ¬ Past Q z)

include G h hP hQ hu pP pQ

theorem gain_unit {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) : gain P Q lo hi s t = 0 ∨ gain P Q lo hi s t = 1 := by
  have := ((G X Y P Q lo hi z h.grid h.mem h.eq hP hQ hu pP pQ).1 s t hs ht).1
  unfold gain; omega

theorem gain_changed {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) :
    gain P Q lo hi s t = 1 ↔ Changed (between P Q hi) z (vertex P s) (vertex Q t) := by
  have e := (between_step h pP pQ).eq
  have srt := (inGrid_between h.grid P Q).sorted
  have key : Dom (vertex P s) z ∧ z ≤ vertex Q t → (gain P Q lo hi s t = 1 ↔ Changed (between P Q hi) z (vertex P s) (vertex Q t)) := fun d => by
    have le : vertex P s ≤ vertex Q t := le_trans ⟨d.1.1.le, d.1.2.le⟩ d.2
    have := score_erase_le srt z (vertex P s) (vertex Q t)
    have := score_erase_unit srt z (vertex P s) (vertex Q t)
    rw [gain, K2.mat_of_le le, K2.mat_of_le le, e, Changed]
    omega
  constructor
  · intro g
    have := ((G X Y P Q lo hi z h.grid h.mem h.eq hP hQ hu pP pQ).1 s t hs ht).2 (by unfold gain at g; omega)
    exact (key this).1 g
  · intro c; exact (key (changed_dom srt c)).2 c

theorem gain_between {s t₁ t₂ t₃ : ℤ} (hs : IsV X Y s) (h1 : IsV X Y t₁) (h3 : IsV X Y t₃) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃)
    (g1 : gain P Q lo hi s t₁ = 1) (g3 : gain P Q lo hi s t₃ = 1) : gain P Q lo hi s t₂ = 1 := by
  have h2 : IsV X Y t₂ := ⟨h1.1.trans h12, h23.trans h3.2⟩
  rw [gain_changed G h hP hQ hu pP pQ hs] at g1 g3 ⊢ <;> try assumption
  exact point_box (inGrid_between h.grid P Q).sorted g1 g3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    (K2.vertex_nw hQ h1.1 h12 h2.2) (K2.vertex_nw hQ h2.1 h23 h3.2)

include U D

theorem gain_glue {mv : List (ℤ × ℤ × ℤ)} (hm : IsMoves X Y P Q lo hi mv) {m : ℤ × ℤ × ℤ} (mem : m ∈ mv) {o : Span}
    (hf : Rep X Y (gain P Q lo hi m.1) o) : Rep X Y (gain P Q lo hi (m.1 + 1)) (glue o m.2.1 m.2.2) := by
  obtain ⟨a1, a2, a3, a4, _⟩ := (hm.2 m.1 m.2.1 m.2.2).1 mem
  have v : IsV X Y (m.1 + 1) := ⟨by have := a1.1; omega, a1.2⟩
  exact glue_ok a2 a3 a4 hf (fun t ht => gain_step U D h hP hQ hu hm mem ht) (fun t ht => gain_unit G h hP hQ hu pP pQ v ht)
    fun t₁ t₂ t₃ h12 h23 h1 h3 => gain_between G h hP hQ hu pP pQ v h1 h3 h12 h23

omit G pP pQ in
/-- No move, no change. -/
theorem gain_skip {mv : List (ℤ × ℤ × ℤ)} (hm : IsMoves X Y P Q lo hi mv) {s s' : ℤ} (hs : -X ≤ s) (ss : s ≤ s') (no : ∀ m ∈ mv, s ≤ m.1 → s' ≤ m.1)
    {o : Span} (hs' : s' ≤ Y) (hf : Rep X Y (gain P Q lo hi s) o) : Rep X Y (gain P Q lo hi s') o := by
  induction s', ss using Int.leInduction with
  | base => exact hf
  | succ k sk ih =>
    obtain ⟨a, b⟩ := ih (fun m hm' h' => by have := no m hm' h'; omega) (by omega)
    refine ⟨a, fun t ht => ?_⟩
    rw [gain_stay U D h hP hQ hu hm ⟨by omega, by omega⟩ (fun m hm' e => by have := no m hm' (by omega); omega) ht]
    exact b t ht

theorem sweep_ok {mv₀ : List (ℤ × ℤ × ℤ)} (hm : IsMoves X Y P Q lo hi mv₀) : ∀ (k : ℕ) (ps : List Point) (mv : List (ℤ × ℤ × ℤ)) (o : Span) (s : ℤ),
    ps.length + mv.length ≤ k → ps.Pairwise (fun p q => diag p < diag q) → (∀ p ∈ ps, s ≤ diag p ∧ diag p ≤ Y) → -X ≤ s →
    mv.Pairwise (fun a b => a.1 < b.1) → (∀ m, m ∈ mv ↔ m ∈ mv₀ ∧ s ≤ m.1) → Rep X Y (gain P Q lo hi s) o →
    List.Forall₂ (fun p o => Rep X Y (gain P Q lo hi (diag p)) o) ps (sweepS ps mv o).val := by
  intro k
  induction k with
  | zero =>
    intro ps mv o s len _ _ _ _ _ _
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [sweepS]
  | succ k ih =>
    intro ps mv o s len hps hd hs hmv mem hf
    cases ps with
    | nil => simp [sweepS]
    | cons p ps =>
      have hp := List.pairwise_cons.1 hps
      have dp := hd p (by simp)
      simp only [List.length_cons] at len
      cases mv with
      | nil =>
        have hf' := gain_skip U D h hP hQ hu hm hs dp.1 (fun m a b => absurd ((mem m).2 ⟨a, b⟩) (by simp)) dp.2 hf
        have := ih ps [] o (diag p) (by omega) hp.2 (fun q hq => ⟨(hp.1 q hq).le, (hd q (by simp [hq])).2⟩) (by omega) List.Pairwise.nil
          (fun m => ⟨fun a => by simp at a, fun a => (mem m).2 ⟨a.1, dp.1.trans a.2⟩⟩) hf'
        rw [sweepS]; exact List.Forall₂.cons hf' this
      | cons m mv =>
        have hmv' := List.pairwise_cons.1 hmv
        obtain ⟨m0, ms⟩ := (mem m).1 (by simp)
        have low : ∀ a ∈ mv₀, s ≤ a.1 → m.1 ≤ a.1 := fun a ha sa => by
          rcases List.mem_cons.1 ((mem a).2 ⟨ha, sa⟩) with rfl | r
          exacts [le_rfl, (hmv'.1 a r).le]
        have mE := ((hm.2 m.1 m.2.1 m.2.2).1 m0).1
        rw [sweepS]
        by_cases lt : m.1 < p.2 - p.1
        · have hf' := gain_glue U D G h hP hQ hu pP pQ hm m0 (gain_skip U D h hP hQ hu hm hs ms low mE.2.le hf)
          have := ih (p :: ps) mv _ (m.1 + 1) (by simp only [List.length_cons] at len ⊢; omega) hps
            (fun q hq => ⟨by
              have : diag p ≤ diag q := by rcases List.mem_cons.1 hq with rfl | r; exacts [le_rfl, (hp.1 q r).le]
              unfold diag at this ⊢; omega, (hd q hq).2⟩) (by omega) hmv'.2
            (fun a => ⟨fun ha => ⟨((mem a).1 (by simp [ha])).1, hmv'.1 a ha⟩, fun ⟨a1, a2⟩ => by
              rcases List.mem_cons.1 ((mem a).2 ⟨a1, by omega⟩) with rfl | r
              exacts [absurd a2 (by omega), r]⟩) hf'
          simpa [lt] using this
        · have hf' := gain_skip U D h hP hQ hu hm hs dp.1 (fun a ha sa => by have := low a ha sa; unfold diag; omega) dp.2 hf
          have := ih ps (m :: mv) o (diag p) (by omega) hp.2 (fun q hq => ⟨(hp.1 q hq).le, (hd q (by simp [hq])).2⟩) (by omega) hmv
            (fun a => ⟨fun ha => ⟨((mem a).1 ha).1, by have := low a ((mem a).1 ha).1 ((mem a).1 ha).2; unfold diag; omega⟩,
              fun a' => (mem a).2 ⟨a'.1, dp.1.trans a'.2⟩⟩) hf'
          have r : List.Forall₂ (fun p o => Rep X Y (gain P Q lo hi (diag p)) o) (p :: ps) (o :: (sweepS ps (m :: mv) o).val) := .cons hf' this
          simpa [lt] using r

include S

/-- The spans at the upper cut of the first strip, whose lower cut goes through the sources. -/
theorem head_ok {src : List Point} (ha : Antichain src) (hs : ∀ p ∈ src, vertex P (p.2 - p.1) = p ∧ IsV X Y (p.2 - p.1)) (hX : -X ≤ Y)
    {mv : List (ℤ × ℤ × ℤ)} (hm : IsMoves X Y P Q lo hi mv) :
    List.Forall₂ (SpanAt X Y Q lo hi) src (sweepS src (msort (fun a b => decide (a.1 ≤ b.1)) mv.length mv).1 none).val := by
  have perm := msort_perm (fun a b : ℤ × ℤ × ℤ => decide (a.1 ≤ b.1)) mv.length mv
  have srt := KP.msort_pairwise (fun a b : ℤ × ℤ × ℤ => decide (a.1 ≤ b.1)) (fun a b c => by simp only [decide_eq_true_eq]; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) mv.length mv le_rfl
  have nd := (perm.map Prod.fst).nodup_iff.2 (moves_rows U hP hQ hu h.lo_grid h.grid hm)
  have strict := (srt.and (List.pairwise_map.1 nd)).imp fun {a b} k => lt_of_le_of_ne (of_decide_eq_true k.1) k.2
  have main := sweep_ok U D G h hP hQ hu pP pQ hm _ src _ none (-X) le_rfl (ha.imp fun {p q} k => by unfold diag; omega)
    (fun p hp => (hs p hp).2) le_rfl strict
    (fun m => ⟨fun a => ⟨perm.mem_iff.1 a, ((hm.2 m.1 m.2.1 m.2.2).1 (perm.mem_iff.1 a)).1.1⟩, fun a => perm.mem_iff.2 a.1⟩)
    (rep_none.2 fun t ht => gain_first D h hP hQ hu hX ht)
  refine (List.forall₂_and_left (p := fun p => p ∈ src) _ _).2 ⟨fun p hp => hp, main⟩ |>.imp fun p o ⟨hp, r1, r2⟩ => ⟨r1, fun t ht le => ?_⟩
  obtain ⟨e, d⟩ := hs p hp
  have le' : vertex P (p.2 - p.1) ≤ vertex Q t := e.symm ▸ le
  have a := r2 t ht
  unfold gain diag at a
  rw [K2.mat_of_le le', K2.mat_of_le le', ← S X Y P Q hi _ t h.grid hP hQ d ht le', ← S X Y P Q lo _ t h.lo_grid hP hQ d ht le', e] at a
  omega

end

theorem sweep_cost : ∀ (k : ℕ) (ps : List Point) (mv : List (ℤ × ℤ × ℤ)) (o : Span), ps.length + mv.length ≤ k →
    (sweepS ps mv o).cost ≤ ps.length + mv.length + 1 := by
  intro k
  induction k with
  | zero =>
    intro ps mv o len
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [sweepS]
  | succ k ih =>
    intro ps mv o len
    match ps, mv with
    | [], mv => simp [sweepS]
    | p :: ps, [] =>
      have := ih ps [] o (by simp only [List.length_cons] at len; omega)
      rw [sweepS]; simp only [cost_bind, cost_tick, cost_pure, List.length_cons]; omega
    | p :: ps, m :: mv =>
      simp only [List.length_cons] at len
      have a := ih (p :: ps) mv (glue o m.2.1 m.2.2) (by simp only [List.length_cons]; omega)
      have b := ih ps (m :: mv) o (by simp only [List.length_cons]; omega)
      simp only [List.length_cons] at a b
      rw [sweepS]; simp only [cost_bind, cost_tick, cost_ite, cost_pure, List.length_cons]
      split_ifs <;> omega

end DynLIS.CubeBlock.K8
