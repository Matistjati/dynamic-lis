import RangeLIS.Machine.CubeSafeLayer

/-!
# The conditions of a layer of pivots, 2: the operations, for any leg index

`LayerFine`: the numbers in the layer are at most `B`, its lists and arrays have at most `4 (B + n + 1)` elements, and its leg index may be read. Then the conditions of `probe`, `shift` and `admit` hold, for every reader of a
profile with values up to `B`. `event` and `build` make a new leg index: what is needed of it is a hypothesis here.

NOT said here: that the leg index of the program has these properties (`CubeSafeLayerReal.lean`), nor that a layer stays `LayerFine`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open BlocksSafe (Far far_pos)
open C.DynLIS.CubeOuter C.RangeLIS

variable {σ : Setting} {B C : ℤ} {n : ℕ} {γ : Type} {O : LegOps γ} {D0 : Win → List Point → List Point → Prop} {D1 D2 : γ → ℕ → ℤ → Prop} {D3 : γ → Point → Bool → Prop} {d d' : ℤ → Run ℤ}

structure LayerFine (σ : Setting) (O : LegOps γ) (D1 D2 : γ → ℕ → ℤ → Prop) (B C : ℤ) (n : ℕ) (s : Layer γ RowTree) : Prop where
  front : FrontFine σ O D1 D2 B C n s.front
  nums : ∀ v ∈ s.nums, |v| ≤ B
  numA : ∀ v ∈ s.numA, |v| ≤ B
  base : ∀ v ∈ s.base, |v| ≤ B
  news : ∀ v ∈ s.news, |v| ≤ B
  newA : ∀ v ∈ s.newA, |v| ≤ B
  t2 : Words.rowTree B s.t2
  nums' : (s.nums.length : ℤ) ≤ 4 * (B + n + 1)
  numA' : (s.numA.size : ℤ) ≤ 4 * (B + n + 1)
  base' : (s.base.size : ℤ) ≤ 4 * (B + n + 1)
  news' : (s.news.length : ℤ) + 1 ≤ 4 * (B + n + 1)
  newA' : (s.newA.size : ℤ) ≤ 4 * (B + n + 1)

/-! ### Trees over short lists of small numbers -/

section
variable {e : ℤ → ℤ → Steps (Option ℤ)} {cs : List (Array ℤ)} (S : Small σ B C n) (hc : ∀ a ∈ cs, ∀ c ∈ a, |c| ≤ B) (lc : ∀ a ∈ cs, (a.size : ℤ) ≤ 4 * (B + n + 1))
include S hc

theorem cols_half : ∀ j ∈ colsOf cs, σ.Half j := fun j ⟨a, ha, hj⟩ => S.near ((hc a ha j (Array.mem_toList_iff.1 hj)).trans (by have := S.base; omega))

include lc

theorem tree_build {rows : List ℤ} (hr : ∀ v ∈ rows, |v| ≤ B) (lr : (rows.length : ℤ) ≤ 4 * (B + n + 1)) : O1.build.Safe σ e cs rows σ.At := by
  have h1 := S.sum; have h2 := S.legs; have h3 := S.base
  exact build_safe (far_upto σ) (fun a ha => upto_le (by have := lc a ha; push_cast; omega)) (upto_le (by omega)) fun v hv j hj => ⟨S.inner (hr v hv), cols_half S hc j hj⟩

theorem tree_repair {ms : List ℤ} {t : RowTree} (ht : Words.rowTree B t) : O1.repair.Safe σ e cs ms t σ.At := by
  have h1 := S.sum; have h2 := S.legs; have h3 := S.base
  exact repair_safe (far_upto σ) (fun a ha => upto_le (by have := lc a ha; push_cast; omega)) fun v hv j hj => ⟨S.inner (rows_near ht v hv), cols_half S hc j hj⟩

end

theorem size1 {a : Array ℤ} {X : ℤ} (h : (a.size : ℤ) ≤ X) : ∀ x ∈ [a], (x.size : ℤ) ≤ X := fun x hx => by rw [List.mem_singleton.1 hx]; exact h

theorem size2 {a b : Array ℤ} {X : ℤ} (h : (a.size : ℤ) ≤ X) (h' : (b.size : ℤ) ≤ X) : ∀ x ∈ [a, b], (x.size : ℤ) ≤ X := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · exact size1 h' x hx

/-! ### Probe and shift -/

theorem long_probe (S : Small σ B C n) (hd : Reads B d) {s : Layer γ RowTree} (h : LayerFine σ O D1 D2 B C n s) {j : ℤ} (hj : σ.Half j) :
    O3.probe.Safe σ γ RowTree O treeOps d s j D0 D1 D2 D3 σ.At (fun e cs rows => O1.build.Safe σ e cs rows σ.At) σ.At (fun e tie t j => O1.ask.Safe σ e tie t j σ.At) σ.At
      (fun e cs ms t => O1.repair.Safe σ e cs ms t σ.At) σ.Half := by
  have Q : ∀ tie, O1.ask.Safe σ (O3.secondE O treeOps d s.front) tie s.t2 j σ.At := fun _ => ask_safe fun v hv => ⟨S.inner (rows_near h.t2 v hv), hj⟩
  exact ⟨fun _ _ _ _ _ _ _ _ _ => secondE_safe S hd h.front, Q _, fun _ _ _ _ _ _ _ _ _ => secondE_safe S hd h.front, Q _, fun _ _ _ _ _ _ _ _ => weight_safe S hd h.front _,
    fun _ _ _ _ _ _ _ _ => weight_safe S hd h.front _⟩

theorem marks_safe (S : Small σ B C n) {I : Jump} (hI : Words.jump B I) : O3.shiftMarks.Safe σ I := by
  obtain ⟨a, b⟩ := I
  have h1 := S.sum; have h2 := S.legs; have h3 := S.base; have p := far_pos (σ := σ)
  have F : ∀ {z : ℤ}, |z| ≤ B → σ.fits (z + 1) = true := fun h => S.fit (by rw [abs_le] at *; omega)
  refine ⟨fun _ => F hI.1, fun _ _ => F hI.1, fun x e => F ?_⟩
  have := hI.2
  simp only at e
  subst e
  exact this

theorem long_shift (S : Small σ B C n) (hd : Reads B d) (hd' : Reads B d') {I : Jump} (hI : Words.jump B I) {s : Layer γ RowTree} (h : LayerFine σ O D1 D2 B C n s) :
    O3.shift.Safe σ γ RowTree O treeOps d d' I s D0 D1 D2 D3 σ.At (fun e cs rows => O1.build.Safe σ e cs rows σ.At) σ.At (fun e tie t j => O1.ask.Safe σ e tie t j σ.At) σ.At
      (fun e cs ms t => O1.repair.Safe σ e cs ms t σ.At) σ.Half σ.Half := by
  have hi : σ.Half I.first := S.near (hI.1.trans (by have := S.base; omega))
  have f : ∀ {v t}, σ.At v t → O3.firstE.Safe σ γ O d' s.front.legs s.front.ps v t D0 D1 D2 D3 σ.Half := fun h' => firstE_safe S hd' h.front.legs h'.1
  have new : FrontFine σ O D1 D2 B C n ⟨s.front.legs, s.front.ps, (treeOps.repair (O3.firstE O d' s.front.legs s.front.ps) [s.numA] (O3.shiftMarks I) s.front.t1).val,
      (treeOps.repair (O3.firstE O d' s.front.legs s.front.ps) [s.numA] (O3.shiftMarks I) s.front.n1).val⟩ :=
    ⟨h.front.legs, h.front.piv, h.front.few, Words.repair_row S.base (Words.arr1 h.numA) _ h.front.t1, Words.repair_row S.base (Words.arr1 h.numA) _ h.front.n1⟩
  refine ⟨fun _ => hi, fun _ => hi, fun _ _ _ _ _ _ _ _ _ h' => f h', fun _ => marks_safe S hI, fun _ => tree_repair S (Words.arr1 h.numA) (size1 h.numA') h.front.t1, fun _ _ _ _ _ _ _ _ _ h' => f h',
    fun _ => marks_safe S hI, fun _ => tree_repair S (Words.arr1 h.numA) (size1 h.numA') h.front.n1, ?_, ?_, ?_⟩
  · rintro _ _ _ _ _ _ rfl _ rfl
    refine gains_safe S hd ?_ I
    split_ifs
    · exact new
    · exact h.front
  · rintro _ _ rfl _ rfl _ _ _ _ _ _ _ _ _
    exact secondE_safe S hd' new
  · intros
    exact tree_repair S (Words.arr2 h.base h.newA) (size2 h.base' h.newA') h.t2

/-! ### Admit -/

theorem insert_length (y : ℤ) : ∀ l : List ℤ, (O3.insertS y l).val.length ≤ l.length + 1
  | [] => le_rfl
  | x :: l => by
    have := insert_length y l
    simp only [O3.insertS, val_bind, val_ite, val_pure]
    split_ifs <;> simp only [List.length_cons] <;> omega

theorem long_admit (S : Small σ B C n) (hd : Reads B d) {y : ℤ} (hy : |y| ≤ B) {s : Layer γ RowTree} (h : LayerFine σ O D1 D2 B C n s) :
    O3.admit.Safe σ γ RowTree O treeOps d y s D0 D1 D2 D3 σ.At (fun e cs rows => O1.build.Safe σ e cs rows σ.At) σ.At (fun e tie t j => O1.ask.Safe σ e tie t j σ.At) σ.At
      (fun e cs ms t => O1.repair.Safe σ e cs ms t σ.At) σ.Half := by
  refine ⟨fun _ _ _ _ _ _ _ _ h' => firstE_safe S hd h.front.legs h'.1, ?_⟩
  rintro _ rfl
  refine tree_build S (Words.arr1 h.numA) (size1 h.numA') (fun v hv => (Words.insert_mem hv).elim (fun e => e ▸ hy) (h.news v)) ?_
  have := insert_length y s.news
  have := h.news'
  omega

/-! ### Event -/

/-- The ends of the intervals fit. -/
theorem band_safe (S : Small σ B C n) {l : List (Option Band × Option Jump)} (h : ∀ o ∈ l, ∀ b, o.1 = some b → |b.r1| ≤ Far σ ∧ ∀ c, b.r0 = some c → |c| ≤ Far σ) : O3.bandMarks.Safe σ l := by
  have p := far_pos (σ := σ)
  refine ⟨fun l => ∀ o ∈ l, ∀ b, o.1 = some b → |b.r1| ≤ Far σ ∧ ∀ c, b.r0 = some c → |c| ≤ Far σ, h, fun l h => ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro x xs rfl o ho; exact h o (List.mem_cons_of_mem _ ho)
  · rintro x xs rfl b hb _; have := (h x List.mem_cons_self b hb).1; exact S.fit (by rw [abs_le] at *; omega)
  · rintro x xs rfl b hb _ _; have := (h x List.mem_cons_self b hb).1; exact S.fit (by rw [abs_le] at *; omega)
  · rintro x xs rfl b hb c hc; have := (h x List.mem_cons_self b hb).2 c hc; exact S.fit (by rw [abs_le] at *; omega)

theorem band_length : ∀ l : List (Option Band × Option Jump), (O3.bandMarks l).val.length ≤ 2 * l.length
  | [] => le_rfl
  | o :: l => by
    have := band_length l
    simp only [O3.bandMarks, val_bind]
    split
    · simp only [val_pure, List.length_cons]; omega
    · split <;> simp only [val_pure, List.length_cons] <;> omega

theorem long_event (S : Small σ B C n) (hd : Reads B d) {z : Point} {add : Bool} {s : Layer γ RowTree} (h : LayerFine σ O D1 D2 B C n s) (ask : D3 s.front.legs z add)
    (legs : LegFine σ O D1 D2 C (O.event s.front.legs z add).val.2.1) (few : (O.event s.front.legs z add).val.2.2.length ≤ n)
    (near : ∀ o ∈ (O.event s.front.legs z add).val.2.2, ∀ b, o.1 = some b → |b.r1| ≤ Far σ ∧ ∀ c, b.r0 = some c → |c| ≤ Far σ) :
    O3.event.Safe σ γ RowTree O treeOps d z add s D0 D1 D2 D3 σ.At (fun e cs rows => O1.build.Safe σ e cs rows σ.At) σ.At (fun e tie t j => O1.ask.Safe σ e tie t j σ.At) σ.At
      (fun e cs ms t => O1.repair.Safe σ e cs ms t σ.At) σ.Half := by
  have h1 := S.sum; have h2 := S.legs; have h3 := S.base
  have build : ∀ {e}, O1.build.Safe σ e [s.numA] s.news σ.At := tree_build S (Words.arr1 h.numA) (size1 h.numA') h.news (by have := h.news'; omega)
  have new : ∀ ms, FrontFine σ O D1 D2 B C n ⟨(O.event s.front.legs z add).val.2.1, s.front.ps, (treeOps.repair (O3.firstE O d (O.event s.front.legs z add).val.2.1 s.front.ps) [s.numA] ms s.front.t1).val,
      (treeOps.build (O3.firstE O d (O.event s.front.legs z add).val.2.1 s.front.ps) [s.numA] s.news).val⟩ := fun _ =>
    ⟨legs, h.front.piv, h.front.few, Words.repair_row S.base (Words.arr1 h.numA) _ h.front.t1, Words.build_row S.base (Words.arr1 h.numA) h.news⟩
  refine ⟨ask, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl; exact band_safe S near
  · rintro _ rfl _ rfl
    refine lenL_safe σ (le_trans (upto_le (σ := σ) ?_) (far_upto σ))
    have := band_length (O.event s.front.legs z add).val.2.2
    omega
  · rintro _ rfl _ _ _ _ _ _ _ _ h'; exact firstE_safe S hd legs h'.1
  · rintro _ rfl _ _ _ _ _ _; exact tree_repair S (Words.arr1 h.numA) (size1 h.numA') h.front.t1
  · rintro _ rfl _ _ _ _ _ _ _ _ h'; exact firstE_safe S hd legs h'.1
  · rintro _ rfl; exact build
  · rintro _ rfl _ _ _ _ _ _ _ rfl _ rfl _ _ _ _ _ _ _ _ _
    exact secondE_safe S hd (new _)
  · rintro _ rfl _ _ _ _ _ _ _ _ _ _
    exact tree_build S (Words.arr2 h.base h.newA) (size2 h.base' h.newA') h.nums h.nums'
  · rintro _ rfl; exact mapL_safe σ fun _ _ => trivial

/-! ### Build -/

theorem count_safe (S : Small σ B C n) {m : ℕ} (hm : m ≤ n) : O3.upto.Safe σ m 0 := by
  have h1 := S.sum; have h2 := S.legs; have h3 := S.base
  refine ⟨fun a i => 0 ≤ i ∧ i + a ≤ n, ⟨le_rfl, by omega⟩, fun a i h => ⟨?_, ?_⟩⟩
  · rintro x rfl; push_cast at h; omega
  · rintro x rfl; push_cast at h; exact S.fit (by rw [abs_le]; omega)

theorem count_length : ∀ (m : ℕ) (i : ℤ), (O3.upto m i).val.length = m
  | 0, _ => rfl
  | m + 1, i => by simp only [O3.upto, val_bind, val_pure, List.length_cons, count_length m]

theorem long_build (S : Small σ B C n) (hB : (n : ℤ) ≤ B) (hd : Reads B d) {w : Win} {pts ps : List Point} {vals : List ℤ} (ask : D0 w pts ps) (legs : LegFine σ O D1 D2 C (O.build w pts ps).val)
    (hp : ∀ p ∈ ps, Words.pt B p) (lp : ps.length ≤ n) (hv : ∀ v ∈ vals, |v| ≤ B) (lv : vals.length ≤ n) :
    O3.build.Safe σ γ RowTree O treeOps d w pts vals ps D0 D1 D2 D3 σ.At (fun e cs rows => O1.build.Safe σ e cs rows σ.At) σ.At (fun e tie t j => O1.ask.Safe σ e tie t j σ.At) σ.At
      (fun e cs ms t => O1.repair.Safe σ e cs ms t σ.At) σ.Half := by
  have h3 := S.base
  have sz : ps.toArray.size ≤ n := lp
  have nums : ∀ v ∈ (O3.upto ps.toArray.size 0).val, |v| ≤ B := fun v h => by have := Words.mem_upto h; exact abs_le.2 ⟨by omega, by omega⟩
  have len := count_length ps.toArray.size 0
  have len' : ((O3.upto ps.toArray.size 0).val.length : ℤ) ≤ 4 * (B + n + 1) := by rw [len]; omega
  have none' : ∀ v ∈ (#[] : Array ℤ), |v| ≤ B := fun v h => absurd h (Array.not_mem_empty v)
  have cols := Words.arr1 (Words.toArr nums)
  have cols' : ∀ x ∈ [(O3.upto ps.toArray.size 0).val.toArray], (x.size : ℤ) ≤ 4 * (B + n + 1) := size1 (by rw [List.size_toArray, len]; omega)
  refine ⟨ask, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl; exact count_safe S sz
  · rintro _ rfl _ rfl _ _ _ _ _ _ _ _ h'; exact firstE_safe S hd legs h'.1
  · rintro _ rfl _ rfl _ rfl _ rfl; exact tree_build S cols cols' hv (by omega)
  · rintro _ rfl _ rfl _ _ _ _ _ _ _ _ h'; exact firstE_safe S hd legs h'.1
  · rintro _ rfl _ rfl _ rfl _ rfl; exact tree_build S cols cols' (fun v h => absurd h List.not_mem_nil) (by simp only [List.length_nil]; push_cast; omega)
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ _ _ _ _ _ _ _ _
    exact secondE_safe S hd ⟨legs, fun p h => hp p (List.mem_toArray.1 h), sz, Words.build_row S.base cols hv, Words.build_row S.base cols fun v h => absurd h List.not_mem_nil⟩
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ _ _ _
    exact tree_build S (Words.arr2 (Words.toArr hv) none') (size2 (by rw [List.size_toArray]; omega) (by change ((0 : ℕ) : ℤ) ≤ _; push_cast; omega)) nums len'

end RangeLIS.Machine.CubeSafe
