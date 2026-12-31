import RangeLIS.Machine.CubeSafeLayerOps

/-!
# The conditions of a short part, 1: the operations, for any short index

`ShortFine σ O D1 C g`: the short index `g` may be asked at all thresholds (`D1` is the condition of its read), and what it returns is at most `C`. `PartFine`: the numbers in the part are at most `B`, its lists and arrays
have at most `4 (B + n + 1)` elements, and its index may be read. Then the conditions of `probe`, `shift` and `admit` hold, for every reader of a profile with values up to `B`, also a wrong one. `event` and `build` make a new
index: what is needed of it is a hypothesis here. `Small`, `tree_build`, `tree_repair`: `CubeSafeLayer.lean`, `CubeSafeLayerOps.lean`.

NOT said here: that the short index of the program has these properties (`CubeSafePartReal.lean`), nor that a part stays `PartFine`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open BlocksSafe (Far far_pos)
open C.DynLIS.CubeOuter C.RangeLIS

variable {σ : Setting} {B C : ℤ} {n : ℕ} {γ : Type} {O : ShortOps γ} {D0 : Win → List Point → Prop} {D1 : γ → ℤ → ℤ → Prop} {D2 : γ → Point → Bool → Prop} {d d' : ℤ → Run ℤ}

/-- The short index `g` may be read, and what it returns is at most `C`. -/
structure ShortFine (O : ShortOps γ) (D1 : γ → ℤ → ℤ → Prop) (C : ℤ) (g : γ) : Prop where
  read : ∀ i j, D1 g i j
  near : ∀ i j, |(O.read g i j).val| ≤ C

structure PartFine (O : ShortOps γ) (D1 : γ → ℤ → ℤ → Prop) (B C : ℤ) (n : ℕ) (s : ShortPart γ RowTree) : Prop where
  index : ShortFine O D1 C s.s
  vals : ∀ v ∈ s.vals, |v| ≤ B
  base : ∀ v ∈ s.base, |v| ≤ B
  news : ∀ v ∈ s.news, |v| ≤ B
  newA : ∀ v ∈ s.newA, |v| ≤ B
  told : Words.rowTree B s.t
  tnew : Words.rowTree B s.n
  vals' : (s.vals.length : ℤ) ≤ 4 * (B + n + 1)
  base' : (s.base.size : ℤ) ≤ 4 * (B + n + 1)
  news' : (s.news.length : ℤ) + 1 ≤ 4 * (B + n + 1)
  newA' : (s.newA.size : ℤ) ≤ 4 * (B + n + 1)

/-! ### Entries -/

theorem entry_safe (S : Small σ B C n) (hd : Reads B d) {g : γ} (hg : ShortFine O D1 C g) {v j : ℤ} (hv : σ.Inner v) : O4.entryE.Safe σ γ O d g v j D0 D1 D2 σ.Half := by
  have h1 := (S.half _).1 hv.2
  have F : σ.fits (v - 1) = true := S.fit (h1.trans (by have := far_pos (σ := σ); omega))
  refine ⟨fun _ => F, fun _ => hv.2, fun _ => F, fun _ => hg.read _ _, ?_⟩
  rintro _ _ rfl _ rfl
  have := (abs_add_le (d (v - 1)).val (O.read g (v - 1) j).val).trans (add_le_add (hd _) (hg.near _ _))
  exact S.fit (this.trans (by have := S.sum; have := S.legs; have := S.base; omega))

theorem entry_near (hd : Reads B d) {g : γ} (hg : ShortFine O D1 C g) {v j x : ℤ} (h : (O4.entryE O d g v j).val = some x) : |x| ≤ B + C := by
  simp only [O4.entryE, val_bind, val_ite, val_pure] at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  exact (abs_add_le _ _).trans (add_le_add (hd _) (hg.near _ _))

/-- The rows in the answers fit. -/
theorem merge_safe' (S : Small σ B C n) {f : Found} {V : ℤ} {a b : Option (ℤ × ℤ)} (ha : Words.Hit B V a) (hb : Words.Hit B V b) : O4.merge.Safe σ f a b := by
  have F : ∀ {o : Option (ℤ × ℤ)}, Words.Hit B V o → ∀ x, o = some x → σ.fits (x.2 - 1) = true := fun h x e => by
    have := (S.half _).1 (S.inner (h x.1 x.2 e).2).2
    exact S.fit (this.trans (by have := far_pos (σ := σ); omega))
  exact ⟨fun x e _ _ _ => F ha x e, fun _ _ x e _ => F hb x e, fun x e _ _ _ _ => F ha x e, fun _ _ x e _ _ => F hb x e⟩

/-! ### Probe, shift, admit -/

theorem short_probe (S : Small σ B C n) (hd : Reads B d) {s : ShortPart γ RowTree} (h : PartFine O D1 B C n s) {j : ℤ} (hj : σ.Half j) :
    O4.probe.Safe σ γ RowTree O treeOps d s j D0 D1 D2 σ.At (fun e cs rows => O1.build.Safe σ e cs rows σ.At) σ.At (fun e tie t j => O1.ask.Safe σ e tie t j σ.At) σ.At
      (fun e cs ms t => O1.repair.Safe σ e cs ms t σ.At) σ.Half := by
  have E : ∀ {v j}, σ.At v j → O4.entryE.Safe σ γ O d s.s v j D0 D1 D2 σ.Half := fun h' => entry_safe S hd h.index h'.1
  have A : ∀ {r : RowTree}, Words.rowTree B r → ∀ tie, O1.ask.Safe σ (O4.entryE O d s.s) tie r j σ.At := fun hr _ => ask_safe fun v hv => ⟨S.inner (rows_near hr v hv), hj⟩
  have H : ∀ {r : RowTree}, Words.rowTree B r → ∀ tie, Words.Hit B (B + C) (treeOps.ask (O4.entryE O d s.s) tie r j).val := fun hr tie => Words.ask_hit hr (fun v x _ hx => entry_near hd h.index hx) tie
  refine ⟨hj, fun _ _ _ _ _ _ _ _ h' => E h', A h.told _, fun _ _ _ _ _ _ _ _ h' => E h', A h.told _, fun _ _ _ _ _ _ _ _ h' => E h', A h.tnew _, fun _ _ _ _ _ _ _ _ h' => E h', A h.tnew _, ?_, ?_⟩
  · rintro _ _ _ rfl _ rfl
    exact merge_safe' S (H h.told _) (H h.told _)
  · rintro _ _ _ _ _ _ _ rfl _ rfl
    exact merge_safe' S (H h.tnew _) (H h.tnew _)

theorem marks_safe' (S : Small σ B C n) {I : Jump} (hI : Words.jump B I) : O4.shiftMarks.Safe σ I := by
  obtain ⟨a, _ | b⟩ := I
  all_goals
    have h1 := S.sum; have h2 := S.legs; have h3 := S.base
    have F : ∀ {z : ℤ}, |z| ≤ B → σ.fits (z + 1) = true := fun h => S.fit (by rw [abs_le] at *; omega)
  · have no : ∀ {x : ℤ} {P : Prop}, (none : Option ℤ) = some x → P := fun e => absurd e (by simp)
    exact ⟨fun _ => F hI.1, fun _ e _ => no e, fun _ e _ => no e, fun _ e _ => no e, fun _ e _ => no e⟩
  · have b' : ∀ x, some b = some x → σ.fits (x + 1) = true := fun x e => Option.some.inj e ▸ F hI.2
    exact ⟨fun _ => F hI.1, fun _ _ _ => F hI.1, fun x e _ => b' x e, fun x e _ => b' x e, fun _ _ _ => F hI.1⟩

theorem short_shift (S : Small σ B C n) (hd' : Reads B d') {I : Jump} (hI : Words.jump B I) {s : ShortPart γ RowTree} (h : PartFine O D1 B C n s) :
    O4.shift.Safe σ γ RowTree O treeOps d d' I s D0 D1 D2 σ.At (fun e cs rows => O1.build.Safe σ e cs rows σ.At) σ.At (fun e tie t j => O1.ask.Safe σ e tie t j σ.At) σ.At
      (fun e cs ms t => O1.repair.Safe σ e cs ms t σ.At) σ.Half σ.Half :=
  ⟨fun _ _ _ _ _ _ _ _ h' => entry_safe S hd' h.index h'.1, marks_safe' S hI, tree_repair S (Words.arr2 h.base h.newA) (size2 h.base' h.newA') h.told,
    fun _ _ _ _ _ _ _ _ h' => entry_safe S hd' h.index h'.1, marks_safe' S hI, tree_repair S (Words.arr2 h.base h.newA) (size2 h.base' h.newA') h.tnew⟩

theorem insert_length' (y : ℤ) : ∀ l : List ℤ, (O4.insertS y l).val.length ≤ l.length + 1
  | [] => le_rfl
  | x :: l => by
    have := insert_length' y l
    simp only [O4.insertS, val_bind, val_ite, val_pure]
    split_ifs <;> simp only [List.length_cons] <;> omega

theorem short_admit (S : Small σ B C n) (hd : Reads B d) {y : ℤ} (hy : |y| ≤ B) {s : ShortPart γ RowTree} (h : PartFine O D1 B C n s) :
    O4.admit.Safe σ γ RowTree O treeOps d y s D0 D1 D2 σ.At (fun e cs rows => O1.build.Safe σ e cs rows σ.At) σ.At (fun e tie t j => O1.ask.Safe σ e tie t j σ.At) σ.At
      (fun e cs ms t => O1.repair.Safe σ e cs ms t σ.At) σ.Half := by
  have news : ∀ v ∈ (O4.insertS y s.news).val, |v| ≤ B := fun v hv => (Words.insert_mem' hv).elim (fun e => e ▸ hy) (h.news v)
  have len : ((O4.insertS y s.news).val.length : ℤ) ≤ 4 * (B + n + 1) := by
    have := insert_length' y s.news
    have := h.news'
    omega
  refine ⟨fun _ _ _ _ _ _ _ _ h' => entry_safe S hd h.index h'.1, ?_⟩
  rintro _ rfl _ rfl
  exact tree_build S (Words.arr2 h.base (Words.toArr news)) (size2 h.base' (by rw [List.size_toArray]; exact len)) news len

/-! ### Event -/

/-- The ends of the intervals fit. -/
theorem band_safe' (S : Small σ B C n) {l : List Band} (h : ∀ b ∈ l, |b.r1| ≤ Far σ ∧ ∀ c, b.r0 = some c → |c| ≤ Far σ) : O4.bandMarks.Safe σ l := by
  have p := far_pos (σ := σ)
  refine ⟨fun l => ∀ b ∈ l, |b.r1| ≤ Far σ ∧ ∀ c, b.r0 = some c → |c| ≤ Far σ, h, fun l h => ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro x xs rfl o ho; exact h o (List.mem_cons_of_mem _ ho)
  · rintro x xs rfl _; have := (h x List.mem_cons_self).1; exact S.fit (by rw [abs_le] at *; omega)
  · rintro x xs rfl _ _; have := (h x List.mem_cons_self).1; exact S.fit (by rw [abs_le] at *; omega)
  · rintro x xs rfl c hc; have := (h x List.mem_cons_self).2 c hc; exact S.fit (by rw [abs_le] at *; omega)

theorem band_length' : ∀ l : List Band, (O4.bandMarks l).val.length ≤ 2 * l.length
  | [] => le_rfl
  | b :: l => by
    have := band_length' l
    simp only [O4.bandMarks, val_bind]
    split <;> simp only [val_pure, List.length_cons] <;> omega

theorem short_event (S : Small σ B C n) (hd : Reads B d) {z : Point} {add : Bool} {s : ShortPart γ RowTree} (h : PartFine O D1 B C n s) (ask : D2 s.s z add)
    (index : ShortFine O D1 C (O.event s.s z add).val.2.1) (few : 2 * ((O.event s.s z add).val.2.2.length : ℤ) ≤ Far σ)
    (near : ∀ b ∈ (O.event s.s z add).val.2.2, |b.r1| ≤ Far σ ∧ ∀ c, b.r0 = some c → |c| ≤ Far σ) :
    O4.event.Safe σ γ RowTree O treeOps d z add s D0 D1 D2 σ.At (fun e cs rows => O1.build.Safe σ e cs rows σ.At) σ.At (fun e tie t j => O1.ask.Safe σ e tie t j σ.At) σ.At
      (fun e cs ms t => O1.repair.Safe σ e cs ms t σ.At) σ.Half := by
  have cols := Words.arr2 h.base h.newA
  have cols' := size2 h.base' h.newA'
  refine ⟨ask, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl; exact band_safe' S near
  · rintro _ rfl _ rfl
    refine ⟨lenL_safe σ (le_trans (upto_le (σ := σ) ?_) (far_upto σ)), fun _ _ _ _ _ _ _ _ _ _ _ h' => entry_safe S hd index h'.1, fun _ _ _ _ _ => tree_repair S cols cols' h.told,
      fun _ _ _ _ _ _ _ _ _ _ _ h' => entry_safe S hd index h'.1, fun _ _ _ => tree_build S cols cols' h.vals h.vals'⟩
    have := band_length' (O.event s.s z add).val.2.2
    omega
  · rintro _ rfl _ _ _ _ _ _ _ _ h'; exact entry_safe S hd index h'.1
  · rintro _ rfl; exact tree_build S cols cols' h.news (by have := h.news'; omega)

/-! ### Build -/

theorem short_build (S : Small σ B C n) (hd : Reads B d) {w : Win} {pts ps : List Point} {vals : List ℤ} (ask : D0 w pts) (index : ShortFine O D1 C (O.build w pts).val)
    (hv : ∀ v ∈ vals, |v| ≤ B) (lv : vals.length ≤ n) :
    O4.build.Safe σ γ RowTree O treeOps d w pts vals ps D0 D1 D2 σ.At (fun e cs rows => O1.build.Safe σ e cs rows σ.At) σ.At (fun e tie t j => O1.ask.Safe σ e tie t j σ.At) σ.At
      (fun e cs ms t => O1.repair.Safe σ e cs ms t σ.At) σ.Half := by
  have h3 := S.base
  have none' : ∀ v ∈ (#[] : Array ℤ), |v| ≤ B := fun v h => absurd h (Array.not_mem_empty v)
  have cols := Words.arr2 (Words.toArr hv) none'
  have cols' : ∀ x ∈ [vals.toArray, #[]], (x.size : ℤ) ≤ 4 * (B + n + 1) := size2 (by rw [List.size_toArray]; omega) (by change ((0 : ℕ) : ℤ) ≤ _; push_cast; omega)
  refine ⟨ask, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl _ _ _ _ _ _ _ _ h'; exact entry_safe S hd index h'.1
  · rintro _ rfl _ rfl _ rfl; exact tree_build S cols cols' hv (by omega)
  · rintro _ rfl _ _ _ _ _ _ _ _ h'; exact entry_safe S hd index h'.1
  · rintro _ rfl _ rfl _ rfl; exact tree_build S cols cols' (fun v h => absurd h List.not_mem_nil) (by simp only [List.length_nil]; push_cast; omega)

end RangeLIS.Machine.CubeSafe
