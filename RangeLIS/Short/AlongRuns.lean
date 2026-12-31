import RangeLIS.Short.AlongRunsStep

/-!
# The short proof, §11.3: lem:along (b), with explicit numbers

"(b) In general `Δg_{i_j}` is found on all `Z_j` by runs, at most `ℓ + 2k` of them, in `≲ 1 + ℓ + ν + k + P` time."

`Span`: a box `{i} × [z₁,z₂]` with the interval `[lo,hi]` of rows and the runs of `ΔF_i` on it; `Spans`: the assumptions on the list; `runsT`: the program; `Moment.runs`: (b).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.Curve.High (sumL sumL_cons)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Splits)
open OldRow (Old Req)

/-- "boxes `{i_j} × Z_j` … intervals `I_j` of rows … `ΔF_{i_j}` on `I_j` by runs" -/
structure Span where
  (i z₁ z₂ lo hi : ℤ)
  runs : List Piece

def Span.left (B : Span) : Req := ⟨B.i, B.z₁, B.lo, B.hi, B.runs⟩
def Span.right (B : Span) : Req := ⟨B.i, B.z₂, B.lo, B.hi, B.runs⟩

/-- **What lem:along assumes** of the list: "an ordered list of `ℓ` boxes `{i_j} × Z_j`, and an ordered list of intervals `I_j` of rows such that `I_j` contains the least best rows of `g_{i_j}` at all columns of `Z_j`. Let `ΔF_{i_j}` on `I_j` be given by runs." -/
structure Spans (X : Axis) (F F' σ' g' : Mat) (Bs : List Span) : Prop where
  ord : Bs.Pairwise fun B B' => B.i ≤ B'.i ∧ B.z₂ ≤ B'.z₁ ∧ B.hi ≤ B'.lo
  has : ∀ B ∈ Bs, X.Has B.i B.z₁ ∧ X.Has B.i B.z₂ ∧ B.z₁ ≤ B.z₂
  rows : ∀ B ∈ Bs, X.r₀ ≤ B.lo ∧ B.hi ≤ X.r₁
  runs : ∀ B ∈ Bs, Splits (fun s => F' B.i s - F B.i s) B.hi B.lo B.runs
  mem : ∀ B ∈ Bs, ∀ z s, B.z₁ ≤ z → z ≤ B.z₂ → First X F' σ' g' B.i z s → B.lo ≤ s ∧ s ≤ B.hi

/-- The whole boxes with both ends solved; the runs are cut to the hull. -/
def stripsT : List Span → List End → List End → Steps (List Strip)
  | B :: Bs, a :: as, b :: bs => do
    tick
    let P ← cutLowT b.s B.runs
    let R ← cutHighT a.s P
    let r ← stripsT Bs as bs
    return ⟨B.i, a, b, R⟩ :: r
  | _, _, _ => do tick; return []

/-- The last column is added, and "at the end we join neighbouring runs". -/
def closeT : List Strip → List (List Piece) → Steps (List (List Piece))
  | S :: L, P :: Ps => do
    tick
    let A ← appendL P [(S.b.z, S.b.z, S.b.d)]
    let M ← mergeT A
    let r ← closeT L Ps
    return M :: r
  | _, _ => do tick; return []

/-- **lem:along (b).**  `n`: the number of depths. -/
def runsT {τ : Type} (E : Old τ) (X : Axis) (Q : Screen) (n d W : ℕ) (Bs : List Span) : Steps (List (List Piece)) := do
  let l ← mapL Span.left Bs
  let a ← solveT E X Q d W l
  let r ← mapL Span.right Bs
  let b ← solveT E X Q d W r
  let L ← stripsT Bs a b
  let A ← batchT (runStep E X Q d W) (fun _ => appendL) n L
  closeT L A

/-- All runs that are given. -/
def spanRuns (Bs : List Span) : ℕ := (Bs.map fun B => B.runs.length).sum

variable {τ : Type} {E : Old τ} {X : Axis} {F σ g F' σ' g' : Mat} {I : ℤ → τ → (ℤ → ℤ) → Prop} {Q : Screen} {k m κ φ ρ d W : ℕ}

theorem Spans.left {Bs : List Span} (h : Spans X F F' σ' g' Bs) : Listed X F F' σ' g' (Bs.map Span.left) := by
  refine ⟨List.pairwise_map.2 (h.ord.imp_of_mem fun {B B'} hB _ o => ⟨o.1, (h.has B hB).2.2.trans o.2.1, o.2.2⟩), fun R hR => ?_, fun R hR => ?_, fun R hR => ?_, fun R hR s hs => ?_⟩ <;> obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hR
  exacts [(h.has B hB).1, h.rows B hB, h.runs B hB, h.mem B hB B.z₁ s le_rfl (h.has B hB).2.2 hs]

theorem Spans.right {Bs : List Span} (h : Spans X F F' σ' g' Bs) : Listed X F F' σ' g' (Bs.map Span.right) := by
  refine ⟨List.pairwise_map.2 (h.ord.imp_of_mem fun {B B'} _ hB' o => ⟨o.1, o.2.1.trans (h.has B' hB').2.2, o.2.2⟩), fun R hR => ?_, fun R hR => ?_, fun R hR => ?_, fun R hR s hs => ?_⟩ <;> obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hR
  exacts [(h.has B hB).2.1, h.rows B hB, h.runs B hB, h.mem B hB B.z₂ s (h.has B hB).2.2 le_rfl hs]

/-- The strip of a span. -/
def FromSpan (X : Axis) (F σ g F' σ' g' : Mat) (B : Span) (S : Strip) : Prop := StripOk X F σ g F' σ' g' S ∧ S.i = B.i ∧ S.a.z = B.z₁ ∧ S.b.z = B.z₂

theorem stripsT_spec (P' : Product X F' σ' g') : ∀ {Bs : List Span} {as bs : List End}, (∀ B ∈ Bs, B.z₁ ≤ B.z₂ ∧ Splits (fun s => F' B.i s - F B.i s) B.hi B.lo B.runs ∧ ∀ z s, B.z₁ ≤ z → z ≤ B.z₂ → First X F' σ' g' B.i z s → B.lo ≤ s ∧ s ≤ B.hi) →
    List.Forall₂ (fun (B : Span) e => EndOk X F σ g F' σ' g' B.i e ∧ e.z = B.z₁) Bs as → List.Forall₂ (fun (B : Span) e => EndOk X F σ g F' σ' g' B.i e ∧ e.z = B.z₂) Bs bs →
    List.Forall₂ (FromSpan X F σ g F' σ' g') Bs (stripsT Bs as bs).val ∧ breaks (stripsT Bs as bs).val ≤ spanRuns Bs ∧ (stripsT Bs as bs).cost ≤ 4 * spanRuns Bs + 5 * Bs.length + 1
  | [], [], [], _, _, _ => ⟨by simp [stripsT], by simp [stripsT, breaks], by simp [stripsT]⟩
  | B :: Bs, a :: as, b :: bs, h, List.Forall₂.cons a1 a2, List.Forall₂.cons b1 b2 => by
    obtain ⟨i1, i2, i3⟩ := stripsT_spec P' (fun B hB => h B (List.mem_cons_of_mem _ hB)) a2 b2
    obtain ⟨h1, h2, h3⟩ := h B List.mem_cons_self
    have u := h3 a.z a.s (by omega) (by omega) a1.1.new
    have v := h3 b.z b.s (by omega) (by omega) b1.1.new
    obtain ⟨c1, c2, c3⟩ := OldRow.cut_spec h2 u.1 v.2
    simp only [stripsT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, breaks, spanRuns, List.map_cons, List.sum_cons, List.length_cons] at i2 i3 ⊢
    exact ⟨List.Forall₂.cons ⟨⟨a1.1, b1.1, by simp only; omega, c1⟩, rfl, a1.2, b1.2⟩ i1, by omega, by omega⟩

theorem closeT_spec : ∀ {L : List Strip} {A : List (List Piece)}, (∀ S ∈ L, S.a.z ≤ S.b.z ∧ S.b.d = g' S.i S.b.z - g S.i S.b.z) → List.Forall₂ (RunOk g g') L A →
    List.Forall₂ (fun S P => Runs (fun z => g' S.i z - g S.i z) S.a.z S.b.z P) L (closeT L A).val ∧ (closeT L A).cost ≤ 2 * tot A + 5 * L.length + 1
  | [], [], _, _ => ⟨by simp [closeT], by simp [closeT]⟩
  | S :: L, P :: A, h, List.Forall₂.cons a b => by
    obtain ⟨i1, i2⟩ := closeT_spec (fun S hS => h S (List.mem_cons_of_mem _ hS)) b
    obtain ⟨h1, h2⟩ := h S List.mem_cons_self
    have s : Splits (fun z => g' S.i z - g S.i z) S.b.z S.a.z (P ++ [(S.b.z, S.b.z, S.b.d)]) := by
      refine splits_append (m := S.b.z - 1) (by omega) (by omega) a ?_
      rw [show S.b.z - 1 + 1 = S.b.z by omega]
      exact splits_one le_rfl fun i h1 h3 => by rw [le_antisymm h3 h1, h2]
    obtain ⟨m1, m2, -⟩ := mergeT_spec _ rfl s
    simp only [closeT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, val_appendL, cost_appendL, tot, List.map_cons, List.sum_cons, List.length_cons, List.length_append, List.length_nil] at i2 m2 ⊢
    exact ⟨List.Forall₂.cons m1 i1, by omega⟩

/-- The intervals of one depth, at most. -/
def manyN (k φ l ν : ℕ) : ℕ := l + 2 * (ν + φ + 4 * k)

/-- The time of `runsT` for `l` boxes with `ν` runs. -/
def runsN (k κ φ ρ n d W l ν : ℕ) : ℕ :=
  2 * solveN k κ φ ρ d W l ν + 7 * l + 4 * ν + n * (stepN k κ φ ρ d W (manyN k φ l ν) ν + 3 * manyN k φ l ν + 3) + n * n * manyN k φ l ν + 2 * (n * manyN k φ l ν) + 5 * l + 5

/-- **lem:along (b)**, with explicit numbers; `k + m` patches in all. -/
theorem Moment.runs (H : Moment E X F σ g F' σ' g' I Q k m κ φ ρ d W) {Bs : List Span} (h : Spans X F F' σ' g' Bs) {n : ℕ} (hn : ∀ B ∈ Bs, 2 * (B.z₂ - B.z₁) ≤ 2 ^ n) (n1 : 1 ≤ n) (hW : manyN (k + m) φ Bs.length (spanRuns Bs) + 1 ≤ 2 ^ W) :
    List.Forall₂ (fun (B : Span) P => Runs (fun z => g' B.i z - g B.i z) B.z₁ B.z₂ P) Bs (runsT E X Q n d W Bs).val ∧ tot (runsT E X Q n d W Bs).val ≤ Bs.length + 2 * (k + m) ∧
      (runsT E X Q n d W Bs).cost ≤ runsN (k + m) κ φ ρ n d W Bs.length (spanRuns Bs) := by
  set N := manyN (k + m) φ Bs.length (spanRuns Bs) with hN
  have hN' : N = Bs.length + 2 * (spanRuns Bs + φ + 4 * (k + m)) := hN
  obtain ⟨l1, l2⟩ := H.solve h.left (by rw [List.length_map]; omega)
  obtain ⟨r1, r2⟩ := H.solve h.right (by rw [List.length_map]; omega)
  have e1 : runsOf (Bs.map Span.left) = spanRuns Bs := by simp [runsOf, spanRuns, Span.left, Function.comp_def]
  have e2 : runsOf (Bs.map Span.right) = spanRuns Bs := by simp [runsOf, spanRuns, Span.right, Function.comp_def]
  rw [List.length_map, e1] at l2
  rw [List.length_map, e2] at r2
  obtain ⟨s1, s2, s3⟩ := stripsT_spec (σ := σ) (g := g) H.new (fun B hB => ⟨(h.has B hB).2.2, h.runs B hB, h.mem B hB⟩) ((List.forall₂_map_left_iff.1 l1).imp fun _ _ h => h) ((List.forall₂_map_left_iff.1 r1).imp fun _ _ h => h)
  set L := (stripsT Bs (solveT E X Q d W (Bs.map Span.left)).val (solveT E X Q d W (Bs.map Span.right)).val).val with hL
  have len := s1.length_eq
  have from' : ∀ S ∈ L, ∃ B ∈ Bs, FromSpan X F σ g F' σ' g' B S := fun S hS => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hS
    exact ⟨_, List.getElem_mem (by omega : j < Bs.length), s1.get (i := j) (by omega) hj⟩
  have start : RunInv X F σ g F' σ' g' N (spanRuns Bs) n L := by
    refine ⟨fun S hS => (from' S hS).choose_spec.2.1, fun S hS => ?_, List.pairwise_iff_getElem.2 fun a b ha hb hab => ?_, s2, by omega⟩
    · obtain ⟨B, hB, f⟩ := from' S hS
      have := hn B hB
      rw [f.2.2.1, f.2.2.2]; exact ⟨this, n1⟩
    · have fa := s1.get (i := a) (by omega) ha
      have fb := s1.get (i := b) (by omega) hb
      have := List.pairwise_iff_getElem.1 h.ord a b (by omega) (by omega) hab
      simp only [List.get_eq_getElem] at fa fb
      exact ⟨by rw [fa.2.1, fb.2.1]; exact this.1, by rw [fa.2.2.2, fb.2.2.1]; exact this.2.1⟩
  have step := fun d' M (hM : RunInv X F σ g F' σ' g' N (spanRuns Bs) (d' + 1) M) => H.step (N := N) (ν := spanRuns Bs) (by omega) hW hM
  have b1 := batch_ok (turn := runStep E X Q d W) (glue := fun _ => appendL) (Ok := RunOk g g') (Inv := RunInv X F σ g F' σ' g' N (spanRuns Bs))
    (fun M hM => by
      match M, hM with
      | [], _ => rfl
      | S :: M, hM => exact absurd (hM.short S List.mem_cons_self).2 (by omega)) (fun d' M _ hM => (step d' M hM).1) n L start
  obtain ⟨b2, b3⟩ := batch_cost (turn := runStep E X Q d W) (Inv := RunInv X F σ g F' σ' g' N (spanRuns Bs)) (C := stepN (k + m) κ φ ρ d W N (spanRuns Bs)) (N := N) (Z := N)
    (fun d' M _ hM => ⟨(step d' M hM).2, (step d' M hM).1.2⟩) n L start
  obtain ⟨c1, c2⟩ := closeT_spec (fun S hS => ⟨(start.ok S hS).le, (start.ok S hS).lst.gain⟩) b1
  have val : (runsT E X Q n d W Bs).val = (closeT L (batchT (runStep E X Q d W) (fun _ => appendL) n L).val).val := by simp only [runsT, val_bind, val_mapL, ← hL]
  have right : List.Forall₂ (fun (B : Span) P => Runs (fun z => g' B.i z - g B.i z) B.z₁ B.z₂ P) Bs (runsT E X Q n d W Bs).val := by
    rw [val]
    refine List.forall₂_iff_get.2 ⟨by rw [len, c1.length_eq], fun j h1 h2 => ?_⟩
    have f := s1.get (i := j) h1 (by omega)
    have r := c1.get (i := j) (by omega) h2
    simp only [List.get_eq_getElem] at f r ⊢
    rw [f.2.1, f.2.2.1, f.2.2.2] at r
    exact r
  refine ⟨right, ?_, ?_⟩
  · -- "at most `ℓ + 2k` of them"
    obtain ⟨ξ, -, -, mg⟩ := H.change.masks H.axes H.old H.new
    have v := masks_sum mg Span.z₁ Span.z₂ (fun B z => (B.i, z)) (Q := Bs) (fun B hB => (h.has B hB).2.2) (fun _ _ _ _ _ h _ => ⟨le_rfl, h⟩) (h.ord.imp fun h => ⟨h.1, h.2.1⟩)
      (fun B hB t t1 t2 => feas_full.2 ⟨(h.has B hB).1.1, (h.has B hB).1.2.1.trans t1, t2.trans (h.has B hB).2.1.2.2⟩)
    have v : sumL Bs (fun B => vary (fun z => g' B.i z - g B.i z - ξ) B.z₁ B.z₂) ≤ 2 * (k + m) := v
    have key : ∀ {Bs : List Span} {A : List (List Piece)}, List.Forall₂ (fun (B : Span) P => Runs (fun z => g' B.i z - g B.i z) B.z₁ B.z₂ P) Bs A → (∀ B ∈ Bs, B.z₁ ≤ B.z₂) →
        tot A ≤ Bs.length + sumL Bs fun B => vary (fun z => g' B.i z - g B.i z - ξ) B.z₁ B.z₂ := by
      intro Bs A h
      induction h with
      | nil => intro _; simp [tot]
      | @cons B P Bs A a _ ih =>
        intro le
        have ih := ih fun B hB => le B (List.mem_cons_of_mem _ hB)
        have r := runs_length (le B List.mem_cons_self) a
        have e : vary (fun z => g' B.i z - g B.i z) B.z₁ B.z₂ = vary (fun z => g' B.i z - g B.i z - ξ) B.z₁ B.z₂ := Finset.sum_congr rfl fun p _ => by congr 1; ring
        rw [sumL_cons]
        simp only [tot, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
        omega
    exact (key right fun B hB => (h.has B hB).2.2).trans (by omega)
  · simp only [runsT, val_bind, cost_bind, val_mapL, cost_mapL, ← hL]
    unfold runsN
    rw [← hN]
    omega

end RangeLIS.Short
