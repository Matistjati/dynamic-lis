import RangeLIS.Machine.BlocksSafeSnap

/-!
# The numbers of an operation fit: a new oracle for static scores

`snap_build`: the condition of the build, for at most `s` sources and `m` points with coordinates up to `C`, in any order and with repetitions. Reading is in `BlocksSafeSnap.lean`.

The gain of a new link is the sum of the gains of two old ones, on every level. That it stays at most the number of vertices is the invariant of `BelowHalf/SizeSnap.lean` (ranks of the vertices); here it is
carried through every step of a pass (`pass_safe`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS RangeLIS.Steps
open DynLIS.CubeBlock.K4 (EsOk ArrOk RefOk LinkOk through handed esOk_length)
open C.DynLIS.CubeBlock

variable {σ : Setting} {A B C Y : ℤ} {N : ℕ}

/-! ### One pass -/

theorem link_parts (hN : 2 * (N : ℤ) + 2 ≤ Top σ) {rk A' B' : List ℕ} {j m : ℕ} {arr : Array DynLIS.CubeBlock.K4.Cell} {r : DynLIS.CubeBlock.K4.Ref} (hj : j ≤ rk.length) (ha : ArrOk rk A' B' j arr) (h : RefOk rk j m r)
    (hm : m ≤ N) : K4.valAt.Safe σ arr r ∧ K4.loAt.Safe σ arr r ∧ K4.hiAt.Safe σ arr r := by
  obtain ⟨⟨v1, v2⟩, ⟨l1, l2, -⟩, ⟨i1, i2, -⟩⟩ := through hj ha h
  rcases r with ⟨_ | t, g⟩
  · exact ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e)⟩
  · simp only [DynLIS.CubeBlock.K4.valAt, DynLIS.CubeBlock.K4.loAt, DynLIS.CubeBlock.K4.hiAt] at v1 v2 l1 l2 i1 i2
    refine ⟨fun y e => ?_, fun y e => ?_, fun y e => ?_⟩ <;> · obtain rfl := Option.some.inj e; fits

theorem pass_safe (hN : 2 * (N : ℤ) + 2 ≤ Top σ) (p : WaveLIS.Point) {es : List DynLIS.CubeBlock.K4.Entry} {rk : List ℕ} (he : EsOk rk 0 es rk) (hr : ∀ m ∈ rk, m ≤ N) (hl : es.length ≤ N)
    {arr : Array DynLIS.CubeBlock.K4.Cell} (hs : arr.size = rk.length) (ha : ArrOk rk [] [] 0 arr) : K4.pass.Safe σ p es 0 0 0 arr := by
  refine ⟨fun _ es j a b arr => ∃ ms D A B : List ℕ, j = D.length ∧ a = A.length ∧ b = B.length ∧ arr.size = (D ++ ms).length ∧ EsOk (D ++ ms) D.length es ms ∧ ArrOk (D ++ ms) A B D.length arr ∧
    (∀ m ∈ D ++ ms, m ≤ N) ∧ D.length + es.length ≤ N ∧ A.length + es.length ≤ N ∧ B.length + es.length ≤ N, ⟨rk, [], [], [], rfl, rfl, rfl, hs, he, ha, hr, by simpa using hl, by simpa using hl, by simpa using hl⟩, ?_⟩
  rintro p es _ _ _ arr ⟨ms, D, A, B, rfl, rfl, rfl, hs, he, ha, hr, l1, l2, l3⟩
  have le : D.length ≤ (D ++ ms).length := by simp
  have hd : ∀ {e es'}, es = e :: es' → ∃ m ms', ms = m :: ms' := by
    rintro e es' rfl
    cases ms with
    | nil => exact he.elim
    | cons m ms => exact ⟨m, ms, rfl⟩
  have west : ∀ {e es'}, es = e :: es' → K4.valAt.Safe σ arr e.rW ∧ K4.loAt.Safe σ arr e.rW ∧ K4.hiAt.Safe σ arr e.rW := fun {e es'} h => by
    obtain ⟨m, ms, rfl⟩ := hd h; subst h; exact link_parts hN le ha he.1.1 (hr m (by simp))
  have down : ∀ {e es'}, es = e :: es' → K4.valAt.Safe σ arr e.rD ∧ K4.loAt.Safe σ arr e.rD ∧ K4.hiAt.Safe σ arr e.rD := fun {e es'} h => by
    obtain ⟨m, ms, rfl⟩ := hd h; subst h; exact link_parts hN le ha he.1.2 (hr m (by simp))
  have len : ∀ {e es'}, es = e :: es' → D.length + es'.length + 1 ≤ N ∧ A.length + es'.length + 1 ≤ N ∧ B.length + es'.length + 1 ≤ N := by rintro e es' rfl; simp only [List.length_cons] at l1 l2 l3; omega
  have own : ∀ (L : List ℕ) (m : ℕ), LinkOk (L ++ [m]) m (some L.length, 0) := fun L m => ⟨le_rfl, by positivity, fun t ht => by obtain rfl := Option.some.inj ht; exact ⟨m, by simp, by simp⟩⟩
  refine ⟨fun e es' h => ⟨(down h).1, (west h).1⟩, fun e es' h _ => (west h).2.1, fun e es' h _ => (down h).2.1, fun e es' h _ => (west h).1, fun e es' h _ => (west h).2.2, ?_,
    fun e es' h _ => by have := len h; push_cast; fits, fun e es' h _ => by have := len h; push_cast; fits, fun e es' h _ => (west h).2.2, fun e es' h _ => (down h).2.2, fun e es' h _ => (down h).1, fun e es' h _ => (down h).2.1, ?_,
    fun e es' h _ => by have := len h; push_cast; fits, fun e es' h _ => by have := len h; push_cast; fits⟩
  all_goals
    rintro e es' h _ _ rfl
    obtain ⟨m, ms, rfl⟩ := hd h
    have l := len h
    subst h
    have hj : D.length < arr.size := by rw [hs]; simp
    have hm : (D ++ m :: ms)[D.length]? = some m := by simp
    have eD : D ++ m :: ms = (D ++ [m]) ++ ms := by simp
    obtain ⟨w1, w2, w3⟩ := through le ha he.1.1
    obtain ⟨d1, d2, d3⟩ := through le ha he.1.2
    have he2 := he.2
    rw [val_writeA]
  · have a' : ArrOk _ (A ++ [m]) (B ++ []) _ _ := ha.set (c := ⟨DynLIS.CubeBlock.K4.valAt arr e.rW, (some A.length, 0), DynLIS.CubeBlock.K4.hiAt arr e.rW⟩) hj hm [m] [] ⟨w1, own A m, w3.grow []⟩
    rw [eD] at a' he2 hs hr
    rw [List.append_nil] at a'
    exact ⟨ms, D ++ [m], A ++ [m], B, by simp, by simp, rfl, by rw [Array.size_setIfInBounds, hs], by rw [List.length_append]; exact he2, by rw [List.length_append]; exact a', hr,
      by simp only [List.length_append, List.length_singleton]; omega, by simp only [List.length_append, List.length_singleton]; omega, by omega⟩
  · have a' : ArrOk _ (A ++ []) (B ++ [m]) _ _ := ha.set (c := ⟨DynLIS.CubeBlock.K4.valAt arr e.rD, DynLIS.CubeBlock.K4.loAt arr e.rD, (some B.length, 0)⟩) hj hm [] [m] ⟨d1, d2.grow [], own B m⟩
    rw [eD] at a' he2 hs hr
    rw [List.append_nil] at a'
    exact ⟨ms, D ++ [m], A, B ++ [m], by simp, rfl, by simp, by rw [Array.size_setIfInBounds, hs], by rw [List.length_append]; exact he2, by rw [List.length_append]; exact a', hr,
      by simp only [List.length_append, List.length_singleton]; omega, by omega, by simp only [List.length_append, List.length_singleton]; omega⟩

/-! ### All levels -/

theorem blank_get (k t : ℕ) : (List.replicate k (⟨0, (none, 0), (none, 0)⟩ : DynLIS.CubeBlock.K4.Cell)).toArray.getD t default = default := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_replicate]; split_ifs <;> rfl

theorem halve_safe (hN : 2 * (N : ℤ) + 2 ≤ Top σ) (src : Array WaveLIS.Point) {b : ℕ} (hb : b ≤ N) {es : List DynLIS.CubeBlock.K4.Entry} (hl : es.length ≤ N) {rk : List ℕ} (he : EsOk rk 0 es rk) (hr : ∀ m ∈ rk, m ≤ N) (a : ℕ) :
    K4.halve.Safe σ src a b es := by
  refine ⟨fun _ _ b es => b ≤ N ∧ es.length ≤ N ∧ ∃ rk, EsOk rk 0 es rk ∧ ∀ m ∈ rk, m ≤ N, ⟨hb, hl, rk, he, hr⟩, ?_⟩
  rintro src a b es ⟨hb, hl, rk, he, hr⟩
  have len := esOk_length he
  have small : ∀ n : ℕ, n ≤ N → n ≤ 2 ^ (σ.L - 1) := fun n h => by
    have : (n : ℤ) ≤ Top σ := by omega
    unfold Top at this; exact_mod_cast this
  have s0 : (List.replicate es.length (⟨0, (none, 0), (none, 0)⟩ : DynLIS.CubeBlock.K4.Cell)).toArray.size = rk.length := by simp [len]
  have a0 : ArrOk rk [] [] 0 (List.replicate es.length (⟨0, (none, 0), (none, 0)⟩ : DynLIS.CubeBlock.K4.Cell)).toArray := ⟨by simp, fun t _ => blank_get _ t⟩
  obtain ⟨A, B, h1, h2, -, h4⟩ := DynLIS.CubeBlock.K4.pass_ok (src.getD ((a + b) / 2) (0, 0)) es rk [] [] [] _ (by simpa using s0) he a0
  obtain ⟨-, l1, l2⟩ := DynLIS.CubeBlock.K4.pass_links (N := N) (src.getD ((a + b) / 2) (0, 0)) es 0 0 0 (List.replicate es.length (⟨0, (none, 0), (none, 0)⟩ : DynLIS.CubeBlock.K4.Cell)).toArray
    (fun t => by rw [blank_get]; exact ⟨fun u hu => (by cases hu), fun u hu => (by cases hu)⟩) (by omega) (by omega)
  refine ⟨fun _ => lenL_safe σ (small _ hl), fun _ => by push_cast; fits, ?_, ?_, fun _ => by push_cast; fits, ?_, fun _ => by push_cast; fits, fun _ => ?_, fun _ => by push_cast; fits⟩
  · rintro _ _ rfl _ rfl _ rfl
    simp only [val_lenL, val_replicateL, val_toArrayL]
    exact pass_safe hN _ he hr hl s0 a0
  · rintro _ _ rfl _ rfl _ rfl _ rfl
    simp only [val_lenL, val_replicateL, val_toArrayL]
    exact ⟨by omega, l1.trans hl, A, handed 0 h1, fun m hm => hr m (h4 m (.inl hm))⟩
  · rintro _ _ rfl _ rfl _ rfl _ rfl
    simp only [val_lenL, val_replicateL, val_toArrayL]
    exact ⟨hb, l2.trans hl, B, handed 0 h2, fun m hm => hr m (h4 m (.inr hm))⟩
  · have : (((a + b) / 2 + 1 : ℕ) : ℤ) ≤ N + 1 := by omega
    fits

/-! ### Links -/

theorem links_safe (hY : 2 * Y + 2 ≤ Top σ) (hN : 2 * (N : ℤ) + 3 ≤ Top σ) {V : Array DynLIS.CubeBlock.K4.Spot} (hV : V.size ≤ N) {ss : List DynLIS.CubeBlock.K4.Spot} (hs : ∀ s ∈ ss, s.Box Y) (hl : ss.length ≤ N) (q : WaveLIS.Point) :
    K4.links.Safe σ V 0 q ss := by
  refine ⟨fun V' j _ ss => V' = V ∧ j + ss.length ≤ N ∧ ∀ s ∈ ss, s.Box Y, ⟨rfl, by omega, hs⟩, ?_⟩
  rintro V j q ss ⟨rfl, hl, hs⟩
  have fd := fun x y => find_safe (σ := σ) (S := V) (by omega) x y
  refine ⟨?_, ?_, ?_⟩
  · rintro s ss' rfl
    obtain ⟨h1, h2, -, -⟩ := hs s List.mem_cons_self
    rw [abs_le] at h1 h2
    exact ⟨fun _ _ => by fits, fun _ _ => by fits, fun _ _ => fd _ _, fun _ _ => fd _ _⟩
  · rintro s ss' rfl
    exact ⟨rfl, by rw [List.length_cons] at hl; omega, fun x hx => hs x (List.mem_cons_of_mem _ hx)⟩
  · rintro s ss' rfl
    rw [List.length_cons] at hl; push_cast; fits

/-! ### The build -/

/-- The sorted vertices. -/
def Verts (n : ℕ) (src Z : List WaveLIS.Point) : List DynLIS.CubeBlock.K4.Spot :=
  (_root_.RangeLIS.msort DynLIS.CubeBlock.K4.spotLe (DynLIS.CubeBlock.K4.gather (2 * n + 1) (DynLIS.CubeBlock.K4.terminals src Z).val).val.length (DynLIS.CubeBlock.K4.gather (2 * n + 1) (DynLIS.CubeBlock.K4.terminals src Z).val).val).1

theorem verts_box {n : ℕ} {src Z : List WaveLIS.Point} (hn : (n : ℤ) ≤ C) (hb : ∀ p ∈ src ++ Z, Nums.pt C p) : (∀ s ∈ Verts n src Z, s.Box (2 * C + 2)) ∧ (Verts n src Z).length ≤ (src.length + 2 * Z.length) * (n + 2) := by
  have two : 2 * n + 2 < 2 ^ (n + 2) := by have := Nat.lt_two_pow_self (n := n + 1); rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; omega
  obtain ⟨b, s⟩ := DynLIS.CubeBlock.K4.build_box hn hb two
  have e : (DynLIS.CubeBlock.K4.build n src Z).val.spots = (Verts n src Z).toArray := by
    simp only [DynLIS.CubeBlock.K4.build, Verts, val_bind, val_pure, val_lenL, val_ofPair, val_toArrayL]
  rw [e] at s
  exact ⟨fun x hx => b.spots x (by rw [e]; simpa using hx), by simpa using s⟩

/-- **A new oracle**, for any sources and points. -/
theorem snap_build (R : Room σ B A) {n : ℕ} {src Z : List WaveLIS.Point} {m s : ℕ} (hC : 0 ≤ C) (hn : (n : ℤ) ≤ C) (hs : ∀ p ∈ src, Nums.pt C p) (hZ : ∀ z ∈ Z, Nums.pt C z) (l1 : src.length ≤ s) (l2 : Z.length ≤ m)
    (h1 : 2 * C + 2 ≤ B) (h2 : ((s + 2 * m : ℕ) : ℤ) * (n + 2) ≤ B) : Own.snapBuild σ n src Z := by
  have l := R.lin
  have t := far_top σ
  obtain ⟨box, few⟩ := verts_box (src := src) (Z := Z) hn fun p hp => (List.mem_append.1 hp).elim (hs p) (hZ p)
  have hB : (((s + 2 * m) * (n + 2) : ℕ) : ℤ) ≤ B := by push_cast at h2 ⊢; exact h2
  have few' : (Verts n src Z).length ≤ (s + 2 * m) * (n + 2) := few.trans (Nat.mul_le_mul_right _ (by omega))
  have src' : src.length ≤ (s + 2 * m) * (n + 2) := (l1.trans (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ (by omega))
  generalize (s + 2 * m) * (n + 2) = N at hB few' src'
  have hN : 2 * (N : ℤ) + 3 ≤ Top σ := by omega
  have small : ∀ n : ℕ, n ≤ N → n ≤ 2 ^ (σ.L - 1) := fun n h => by
    have : (n : ℤ) ≤ Top σ := by omega
    unfold Top at this; exact_mod_cast this
  have two : ∀ {S : List WaveLIS.Point}, (∀ p ∈ S, Nums.pt C p) → ∀ p ∈ S, (-B ≤ 2 * p.1 ∧ 2 * p.1 + 2 ≤ B) ∧ -B ≤ 2 * p.2 ∧ 2 * p.2 + 2 ≤ B := fun h p hp => by
    obtain ⟨a, b⟩ := h p hp; rw [abs_le] at a b; omega
  have ranks : ∀ m ∈ (List.range (Verts n src Z).length).map (· + 1), m ≤ N := fun m hm => by obtain ⟨t, h1, rfl⟩ := List.mem_map.1 hm; have := List.mem_range.1 h1; omega
  have es := DynLIS.CubeBlock.K4.links_ok ((List.range (Verts n src Z).length).map (· + 1)) (fun t k h => by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h; simpa using h2.symm) (Verts n src Z).toArray (Verts n src Z) 0 (-2, -2)
  rw [← List.range_eq_range'] at es
  rintro - -
  refine ⟨⟨mapL_safe σ fun p hp => ?_, mapL_safe σ fun p hp => ?_, mapL_safe σ fun p hp => ?_⟩, by fits, by fits, ?_, ?_, ?_, mapL_safe σ fun p hp => ?_, ?_, by fits, by fits⟩
  · have := two hs p hp; exact ⟨by fits, by fits⟩
  · have := two hZ p hp; exact ⟨by fits, by fits⟩
  · have := two hZ p hp; exact ⟨by fits, by fits, by fits, by fits⟩
  · rintro _ rfl
    refine ⟨fun top _ => top = 2 * (n : ℤ) + 1, rfl, ?_⟩
    rintro _ ts rfl
    exact ⟨fun _ _ _ => climb_safe (C := B + 1) (by omega) (by simp; omega) (abs_le.2 (by omega)) _, fun _ _ _ => rfl⟩
  · rintro _ rfl _ rfl
    refine lenL_safe σ (small _ ?_)
    unfold Verts at few'; rwa [_root_.RangeLIS.msort_length] at few'
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl
    simp only [val_lenL, val_ofPair, val_toArrayL]
    exact links_safe (Y := 2 * C + 2) (by omega) hN (V := (Verts n src Z).toArray) (by simpa using few') box few' _
  · have := two hs p hp; exact ⟨by fits, by fits⟩
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    simp only [val_lenL, val_ofPair, val_toArrayL]
    exact halve_safe (by omega) _ (by simpa using src') (by rw [DynLIS.CubeBlock.K4.links_length]; exact few') es ranks 0

end RangeLIS.Machine.BlocksSafe
