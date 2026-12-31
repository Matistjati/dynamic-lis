import RangeLIS.Machine.CubeSpot
import RangeLIS.Machine.CubeSafeRows
import RangeLIS.CubeOuter.SizeAsk

/-!
# The conditions of a layer of pivots, 1: entries, weights, and the two searches

For **any** leg index that may be read. `LegFine σ O D1 D2 C g`: the index `g` may be asked at all arguments up to `Far σ` (`D1`, `D2` are the conditions of its two reads), and what it returns is at most `C`.
`Small σ B C n`: on this machine a fixed multiple of `B + C + n` is at most `Far σ`. `FrontFine`: the numbers in the first two trees of a layer are at most `B`, and there are at most `n` pivots.

Shown for every reader `d` of a profile that never returns more than `B`, also a wrong one:

* `firstE_safe`, `secondE_safe`: the entries of the row trees may be asked at every row `v` with `σ.Inner v` and every column `j` with `σ.Half j`, so at all arguments at which the trees may ask them (`Setting.At`);
* `weight_safe`: the weight of any pivot number, also one that does not exist; `weight_near`: its value is at most `B + C`;
* `gains_safe`: the two binary searches over the pivots.

NOT said here: that a real leg index is `LegFine` (`CubeSafeLayerReal.lean`), and nothing says that an answer is right.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open BlocksSafe (Far half_in fit_far far_pos)
open C.DynLIS.CubeOuter

/-! ### Numbers -/

structure Small (σ : Setting) (B C : ℤ) (n : ℕ) : Prop where
  half : ∀ z, σ.Half z ↔ |z| ≤ Far σ
  base : 0 ≤ B
  legs : 0 ≤ C
  sum : 2 ^ 8 * (B + C + n + 1) ≤ Far σ

variable {σ : Setting} {B C : ℤ} {n : ℕ}

theorem Small.fit (_ : Small σ B C n) {z : ℤ} (h : |z| ≤ 4 * Far σ) : σ.fits z = true := fit_far (by have := far_pos (σ := σ); omega)

theorem far_upto (σ : Setting) : σ.Upto (2 ^ (σ.L / 2)) := Nat.pow_le_pow_right (by norm_num) (by have := σ.pos; omega)

/-- Lengths up to `Far σ` fit. -/
theorem upto_le {a : ℕ} (h : (a : ℤ) ≤ Far σ) : a ≤ 2 ^ (σ.L / 2) := by unfold Far at h; exact_mod_cast h

theorem Small.inner (S : Small σ B C n) {v : ℤ} (h : |v| ≤ B) : σ.Inner v := by
  have := S.sum; have := S.legs; have := S.base
  rw [abs_le] at h
  exact ⟨(S.half v).2 (by rw [abs_le]; omega), (S.half _).2 (by rw [abs_le]; omega)⟩

theorem Small.near (S : Small σ B C n) {j : ℤ} (h : |j| ≤ 4 * (B + n + 1)) : σ.Half j := (S.half j).2 (by have := S.sum; have := S.legs; have := S.base; omega)

/-- The rows of a tree are among its numbers. -/
theorem rows_near {t : RowTree} (h : Words.rowTree B t) : ∀ v ∈ t.rows, |v| ≤ B := by
  induction t with
  | nil => exact fun v hv => absurd hv List.not_mem_nil
  | leaf v => exact fun u hu => List.mem_singleton.1 hu ▸ h
  | node _ _ _ _ l r il ir =>
    obtain ⟨_, _, _, _, hl, hr⟩ := h
    exact fun v hv => (List.mem_append.1 hv).elim (il hl v) (ir hr v)

/-- Strictly increasing numbers up to `B` are few. -/
theorem few_of {l : List ℤ} (h : l.Pairwise (· < ·)) (hB : 0 ≤ B) (hl : ∀ v ∈ l, |v| ≤ B) : (l.length : ℤ) ≤ 2 * B + 1 := by
  have c := Finset.card_le_card (s := l.toFinset) (t := Finset.Icc (-B) B) fun v hv => Finset.mem_Icc.2 (abs_le.1 (hl v (List.mem_toFinset.1 hv)))
  rw [List.toFinset_card_of_nodup (h.imp fun h => h.ne), Int.card_Icc] at c
  omega

/-! ### What a layer needs from its parts -/

variable {γ : Type} {O : LegOps γ} {D0 : Win → List Point → List Point → Prop} {D1 D2 : γ → ℕ → ℤ → Prop} {D3 : γ → Point → Bool → Prop} {d : ℤ → Run ℤ}

/-- The leg index `g` may be read, and what it returns is at most `C`. -/
structure LegFine (σ : Setting) (O : LegOps γ) (D1 D2 : γ → ℕ → ℤ → Prop) (C : ℤ) (g : γ) : Prop where
  front : ∀ t i, D1 g t i
  back : ∀ (t : ℕ) i, (t : ℤ) ≤ Far σ → D2 g t i
  nearF : ∀ t i, |(O.readF g t i).val| ≤ C
  nearB : ∀ t i, |(O.readB g t i).val| ≤ C

/-- The pivots, and the first two trees. -/
structure FrontFine (σ : Setting) (O : LegOps γ) (D1 D2 : γ → ℕ → ℤ → Prop) (B C : ℤ) (n : ℕ) (f : Front γ RowTree) : Prop where
  legs : LegFine σ O D1 D2 C f.legs
  piv : ∀ p ∈ f.ps, Words.pt B p
  few : f.ps.size ≤ n
  t1 : Words.rowTree B f.t1
  n1 : Words.rowTree B f.n1

theorem FrontFine.nums {f : Front γ RowTree} (h : FrontFine σ O D1 D2 B C n f) {B' : ℤ} : Words.front B (Words.LegsSay O B' C) f := by
  obtain ⟨g, ps, t1, n1⟩ := f
  exact ⟨fun t i _ => ⟨h.legs.nearF t i, h.legs.nearB t i⟩, h.piv, h.t1, h.n1⟩

/-! ### Entries and weights -/

theorem firstE_safe (S : Small σ B C n) (hd : Reads B d) {g : γ} (hg : LegFine σ O D1 D2 C g) {ps : Array Point} {v t : ℤ} (hv : σ.Inner v) : O3.firstE.Safe σ γ O d g ps v t D0 D1 D2 D3 σ.Half := by
  have h1 := (S.half _).1 hv.2
  have F : σ.fits (v - 1) = true := S.fit (h1.trans (by have := far_pos (σ := σ); omega))
  refine ⟨fun _ _ _ => F, fun _ _ _ => hv.2, fun _ _ _ => F, fun _ _ _ => hg.front _ _, ?_⟩
  rintro _ _ _ _ rfl _ rfl
  have := (abs_add_le (d (v - 1)).val (O.readF g t.toNat (v - 1)).val).trans (add_le_add (hd _) (hg.nearF _ _))
  exact S.fit (this.trans (by have := S.sum; have := S.legs; have := S.base; omega))

/-- The condition of `O3.weight` over the real row trees, with their domains filled in. -/
abbrev WeightOk (σ : Setting) (O : LegOps γ) (d : ℤ → Run ℤ) (D0 : Win → List Point → List Point → Prop) (D1 D2 : γ → ℕ → ℤ → Prop) (D3 : γ → Point → Bool → Prop) (f : Front γ RowTree) (t : ℕ) : Prop :=
  O3.weight.Safe σ γ RowTree O treeOps d f t D0 D1 D2 D3 σ.At (fun e cs rows => O1.build.Safe σ e cs rows σ.At) σ.At (fun e tie t j => O1.ask.Safe σ e tie t j σ.At) σ.At
    (fun e cs ms t => O1.repair.Safe σ e cs ms t σ.At) σ.Half

/-- The same for `O3.secondE`. -/
abbrev SecondOk (σ : Setting) (O : LegOps γ) (d : ℤ → Run ℤ) (D0 : Win → List Point → List Point → Prop) (D1 D2 : γ → ℕ → ℤ → Prop) (D3 : γ → Point → Bool → Prop) (f : Front γ RowTree) (t j : ℤ) : Prop :=
  O3.secondE.Safe σ γ RowTree O treeOps d f t j D0 D1 D2 D3 σ.At (fun e cs rows => O1.build.Safe σ e cs rows σ.At) σ.At (fun e tie t j => O1.ask.Safe σ e tie t j σ.At) σ.At
    (fun e cs ms t => O1.repair.Safe σ e cs ms t σ.At) σ.Half

/-- The rows in the answers fit. -/
theorem merge_safe (S : Small σ B C n) {f : Found} {V : ℤ} {a b : Option (ℤ × ℤ)} (ha : Words.Hit B V a) (hb : Words.Hit B V b) : O3.merge.Safe σ f a b := by
  have F : ∀ {o : Option (ℤ × ℤ)}, Words.Hit B V o → ∀ x, o = some x → σ.fits (x.2 - 1) = true := fun h x e => by
    have := (S.half _).1 (S.inner (h x.1 x.2 e).2).2
    exact S.fit (this.trans (by have := far_pos (σ := σ); omega))
  exact ⟨fun x e _ _ _ => F ha x e, fun _ _ x e _ => F hb x e, fun x e _ _ _ _ => F ha x e, fun _ _ x e _ _ => F hb x e⟩

/-- **The weight of a pivot**, for any number `t`. -/
theorem weight_safe (S : Small σ B C n) (hd : Reads B d) {f : Front γ RowTree} (hf : FrontFine σ O D1 D2 B C n f) (t : ℕ) : WeightOk σ O d D0 D1 D2 D3 f t := by
  have ht : ∀ p, f.ps[t]? = some p → σ.Half (t : ℤ) := fun p hp => S.near (by
    have := (Array.getElem?_eq_some_iff.1 hp).1; have := hf.few; have := S.base
    rw [abs_of_nonneg (by positivity)]; omega)
  have E : ∀ x, True → ∀ y, σ.At x y → O3.firstE.Safe σ γ O d f.legs f.ps x y D0 D1 D2 D3 σ.Half := fun _ _ _ h => firstE_safe S hd hf.legs h.1
  have A : ∀ {r : RowTree}, Words.rowTree B r → ∀ tie p, f.ps[t]? = some p → O1.ask.Safe σ (O3.firstE O d f.legs f.ps) tie r (t : ℤ) σ.At := fun hr _ p hp =>
    ask_safe fun v hv => ⟨S.inner (rows_near hr v hv), ht p hp⟩
  have H : ∀ {r : RowTree}, Words.rowTree B r → ∀ tie, Words.Hit B (B + C) (treeOps.ask (O3.firstE O d f.legs f.ps) tie r t).val := fun hr tie =>
    Words.ask_hit hr (fun v x hv hx => Words.firstE_small (OL := O) hd (hf.nums (B' := B)).1 hv hx) tie
  refine ⟨fun p hp => ?_, fun _ _ _ _ _ x a _ _ y h => E x a y h, fun p hp => A hf.t1 _ p hp, fun _ _ _ _ _ x a _ _ y h => E x a y h, fun p hp => A hf.t1 _ p hp,
    fun _ _ _ _ _ x a _ _ y h => E x a y h, fun p hp => A hf.n1 _ p hp, fun _ _ _ _ _ x a _ _ y h => E x a y h, fun p hp => A hf.n1 _ p hp, ?_, ?_⟩
  · exact S.near ((hf.piv p (Array.mem_of_getElem? hp)).2.trans (by have := S.base; omega))
  · rintro p _ _ _ _ rfl _ rfl
    exact merge_safe S (H hf.t1 _) (H hf.t1 _)
  · rintro p _ _ _ _ _ _ _ _ rfl _ rfl
    exact merge_safe S (H hf.n1 _) (H hf.n1 _)

theorem weight_near (S : Small σ B C n) (hd : Reads B d) {f : Front γ RowTree} (hf : FrontFine σ O D1 D2 B C n f) (t : ℕ) : Words.foundFine B (B + C) (O3.weight O treeOps d f t).val :=
  Words.weight_small hd S.base S.base S.legs hf.nums t

theorem secondE_safe (S : Small σ B C n) (hd : Reads B d) {f : Front γ RowTree} (hf : FrontFine σ O D1 D2 B C n f) {t j : ℤ} : SecondOk σ O d D0 D1 D2 D3 f t j := by
  refine ⟨fun _ _ _ => weight_safe S hd hf _, fun p hp _ => hf.legs.back _ _ ?_, ?_⟩
  · have := (Array.getElem?_eq_some_iff.1 hp).1; have := hf.few; have := S.sum; have := S.legs; have := S.base
    omega
  · rintro _ _ _ _ rfl _ rfl
    have := (abs_add_le _ _).trans (add_le_add (weight_near S hd hf t.toNat).1 (hf.legs.nearB t.toNat j))
    exact S.fit (this.trans (by have := S.sum; have := S.legs; have := S.base; omega))

/-! ### The two searches -/

theorem gains_safe (S : Small σ B C n) (hd : Reads B d) {f : Front γ RowTree} (hf : FrontFine σ O D1 D2 B C n f) (I : Jump) :
    O3.gains.Safe σ γ RowTree O treeOps d f I D0 D1 D2 D3 σ.At (fun e cs rows => O1.build.Safe σ e cs rows σ.At) σ.At (fun e tie t j => O1.ask.Safe σ e tie t j σ.At) σ.At
      (fun e cs ms t => O1.repair.Safe σ e cs ms t σ.At) σ.Half := by
  have s := hf.few; have h1 := S.sum; have h2 := S.legs; have h3 := S.base
  have F : σ.fits ((f.ps.size : ℤ) - 1) = true := S.fit (by rw [abs_le]; omega)
  have U : 2 * f.ps.size + 2 ≤ 2 ^ (σ.L / 2) := upto_le (by push_cast; omega)
  exact ⟨F, first_index (far_upto σ) U fun i _ _ => weight_safe S hd hf _, fun _ _ => F, fun _ _ => first_index (far_upto σ) U fun i _ _ => weight_safe S hd hf _⟩

end RangeLIS.Machine.CubeSafe
