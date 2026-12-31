import RangeLIS.PaperText.HTiling
import RangeLIS.PaperText.HSizes
import RangeLIS.PaperText.FTimeFit

/-!
# `lem:tiling` as one theorem

* **`lem_tiling_text`**: the numbers of main and fine pieces, the pieces of a slot, the length of a path, `Π_c`, the case of a single source, and the time of the program `divideV` that makes the division, and of the test `onV`.
* `single_text`: the low rectangles have a program of their own for the single source in slot `0` (`singleT`); it returns the same path.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below
open RangeLIS.Steps
open RangeLIS.PaperText.Below.Trade (sizeR lem_sizes)
open DynLIS.CubeOuter (lg)

/-- `Π_c`: "the number of pairs of a source to the left of `c` and a piece of its path that contains `c` or lies to the right of `c`"; `A` are the slots of the sources. -/
def pairsW (path : ℤ → List (ℤ × ℤ)) (A : List ℤ) (c : ℤ) : ℕ := ((A.filter fun s => decide (s < c)).map fun s => ((path s).filter fun L => decide (c ≤ L.2)).length).sum

variable {f k : ℕ} {s P X : ℤ} {L : ℤ × ℤ}

/-- "There are at most `12R` main pieces", if `X ≤ kP`. -/
theorem main_count (hP : 0 < P) (h0 : 0 ≤ X) (hk : X ≤ k * P) {l : List (ℤ × ℤ)} (hl : l.Nodup) (h : ∀ L ∈ l, MainPiece P X L) : l.length ≤ k := by
  rw [← List.toFinset_card_of_nodup hl, ← Finset.card_range k]
  have key : ∀ L ∈ l, ∃ j : ℕ, L.1 = P * j ∧ j < k ∧ L.2 = min X (L.1 + P) := fun L hL => by
    obtain ⟨⟨a1, a2⟩, ⟨j, a3⟩, a4⟩ := (mainPiece_iff hP h0).1 (h L hL)
    have j0 : 0 ≤ j := by by_contra c; have := mul_neg_of_pos_of_neg hP (not_le.1 c); omega
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le j0
    refine ⟨j, a3, ?_, a4⟩
    have : P * (j : ℤ) < P * (k : ℤ) := by rw [← a3, mul_comm P (k : ℤ)]; omega
    exact_mod_cast lt_of_mul_lt_mul_left this hP.le
  refine Finset.card_le_card_of_injOn (fun L => (L.1 / P).toNat) (fun L hL => ?_) fun L hL M hM e => ?_
  · obtain ⟨j, e1, e2, -⟩ := key L (List.mem_toFinset.1 (Finset.mem_coe.1 hL))
    simp only [Finset.coe_range, Set.mem_Iio, e1, Int.mul_ediv_cancel_left _ hP.ne', Int.toNat_natCast]
    exact e2
  · obtain ⟨i, e1, -, e3⟩ := key L (List.mem_toFinset.1 (Finset.mem_coe.1 hL))
    obtain ⟨j, g1, -, g3⟩ := key M (List.mem_toFinset.1 (Finset.mem_coe.1 hM))
    simp only [e1, g1, Int.mul_ediv_cancel_left _ hP.ne', Int.toNat_natCast] at e
    have : L.1 = M.1 := by rw [e1, g1, e]
    exact Prod.ext this (by rw [e3, g3, this])

theorem pathW_len : (pathW f k P X s).length ≤ k + f := by
  unfold pathW
  split_ifs
  · exact Nat.zero_le _
  · exact mainsV_len.trans (Nat.le_add_right _ _)
  · rw [List.length_append]; have := fineW_len (f := f) (a := (homeW P X s).1) (b := (homeW P X s).2) (s := s); have := mainsV_len (P := P) (X := X) (k := k) (a := P * (s / P) + P); omega

/-- A piece of a path is a main piece or a fine piece of the source. -/
theorem pathW_mem (hP : 0 < P) (h0 : 0 ≤ X) (hk : X ≤ k * P) (hs : 0 ≤ s) (h : L ∈ pathW f k P X s) :
    MainPiece P X L ∨ (s ≠ X ∧ ¬ P ∣ s) ∧ L ∈ fineW f (homeW P X s).1 (homeW P X s).2 s := by
  unfold pathW at h
  split_ifs at h with c1 c2
  · exact absurd h List.not_mem_nil
  · exact .inl (mainsV_main hP h0 (by omega) hs c2 h)
  · have l0 : 0 ≤ P * (s / P) := mul_nonneg hP.le (Int.ediv_nonneg hs hP.le)
    rcases List.mem_append.1 h with h | h
    · exact .inr ⟨⟨c1, c2⟩, h⟩
    · exact .inl (mainsV_main hP h0 (by omega) (by omega) (dvd_add (Dvd.intro _ rfl) (dvd_refl P)) h)

/-- The time of the division. -/
theorem divide_price {r R f c : ℕ} (hR : 1 ≤ R) (h : c ≤ r + 12 * R + 3 + r * (3 * (f + 1) * (12 * R + r * (f + 1) + 2))) : c ≤ 60 * (f + 1) ^ 2 * ((r + 1) * (R + r)) := by
  have a1 : 12 * R + r * (f + 1) + 2 ≤ 14 * (f + 1) * (R + r) := by nlinarith [Nat.zero_le (f * R), Nat.zero_le (f * r)]
  have a2 : r * (3 * (f + 1) * (12 * R + r * (f + 1) + 2)) ≤ r * (3 * (f + 1) * (14 * (f + 1) * (R + r))) := by gcongr
  have a3 : r + 12 * R + 3 ≤ 15 * ((r + 1) * (R + r)) := by nlinarith [Nat.zero_le (r * R), Nat.zero_le (r * r)]
  have a4 : 15 * ((r + 1) * (R + r)) ≤ 15 * (f + 1) ^ 2 * ((r + 1) * (R + r)) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
  calc c ≤ 15 * (f + 1) ^ 2 * ((r + 1) * (R + r)) + r * (3 * (f + 1) * (14 * (f + 1) * (R + r))) := by omega
    _ = 15 * (f + 1) ^ 2 * ((r + 1) * (R + r)) + 42 * (f + 1) ^ 2 * (r * (R + r)) := by ring
    _ ≤ 15 * (f + 1) ^ 2 * ((r + 1) * (R + r)) + 42 * (f + 1) ^ 2 * ((r + 1) * (R + r)) := by gcongr; omega
    _ ≤ _ := by rw [← Nat.add_mul, ← Nat.add_mul]; gcongr; norm_num

/-- The division, for any numbers `P`, `R`, `f` that are large enough. -/
theorem tiling_core {R S f : ℕ} {P X : ℤ} (hP : 0 < P) (hS : P ≤ (S : ℤ) ^ 2) (R1 : 1 ≤ R) (hX0 : 0 ≤ X) (hk : X ≤ ((12 * R : ℕ) : ℤ) * P) (hf : X ≤ 2 ^ f) (A : List ℤ) (hA : ∀ s ∈ A, 0 ≤ s ∧ s ≤ X) :
    let r := A.length; let path := pathW f (12 * R) P X; let q := divideV f (12 * R) P X A
    (∃ Ma Fi : List (ℤ × ℤ), q.val.Perm (Ma ++ Fi) ∧ (Ma ++ Fi).Nodup ∧ (∀ L ∈ Ma, MainPiece P X L) ∧ Ma.length ≤ 12 * R ∧
      (∀ L ∈ Fi, ∃ s ∈ A, (s ≠ X ∧ ¬ P ∣ s) ∧ L ∈ fineW f (homeW P X s).1 (homeW P X s).2 s) ∧ Fi.length ≤ r * f) ∧
    (∀ L, L ∈ q.val ↔ ∃ s ∈ A, L ∈ path s) ∧
    (∀ c, (q.val.filter fun L => decide (L.1 < c ∧ c ≤ L.2)).length ≤ f + 1) ∧
    (∀ s ∈ A, PathOk S X s (path s) ∧ (path s).length ≤ 12 * R + f) ∧
    (∀ c, pairsW path A c ≤ r * (12 * R + f)) ∧
    (A = [0] → (∀ L ∈ q.val, MainPiece P X L) ∧ q.val.length ≤ 12 * R ∧ ∀ c, pairsW path A c ≤ 12 * R) ∧
    q.cost ≤ 60 * (f + 1) ^ 2 * ((r + 1) * (R + r)) ∧
    ∀ (i : ℕ) (hi : i < r), ∀ L ∈ q.val, (onV f P X A.toArray i L).val = decide (L ∈ path A[i]) ∧ (onV f P X A.toArray i L).cost ≤ f + 2 := by
  classical
  intro r path q
  have same : ∀ s ∈ A, pathV f (12 * R) P X s = path s := fun s hs => pathW_eq hP hf hk (hA s hs).1 (hA s hs).2
  obtain ⟨d, dc⟩ := divideV_spec (f := f) (k := 12 * R) hP hk hA hX0
  have mem : ∀ L, L ∈ q.val ↔ ∃ s ∈ A, L ∈ path s := fun L => (d.mem L).trans (exists_congr fun s => and_congr_right fun hs => by rw [same s hs])
  have okp : ∀ s ∈ A, PathOk S X s (path s) := fun s hs => by
    rw [← same s hs]; exact pathV_ok hP hS hf hk (hA s hs).1 (hA s hs).2
  have sum : ∀ (c : ℤ) (b : ℕ), (∀ s ∈ A, (path s).length ≤ b) → pairsW path A c ≤ r * b := fun c b h => by
    refine (List.sum_le_card_nsmul _ b fun x hx => ?_).trans ?_
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      exact (List.length_filter_le _ _).trans (h s (List.mem_of_mem_filter hs))
    · rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)
  refine ⟨⟨q.val.filter fun L => decide (MainPiece P X L), q.val.filter fun L => ! decide (MainPiece P X L), (List.filter_append_perm _ _).symm, (List.filter_append_perm _ _).symm.nodup_iff.1 d.nodup, fun L hL => ?_, ?_, fun L hL => ?_, ?_⟩,
    mem, fun c => ?_, fun s hs => ⟨okp s hs, pathW_len⟩, fun c => sum c _ fun s _ => pathW_len, ?_, divide_price R1 dc, fun i hi L hL => ?_⟩
  · exact of_decide_eq_true (List.mem_filter.1 hL).2
  · exact main_count hP hX0 hk (d.nodup.filter _) fun L hL => of_decide_eq_true (List.mem_filter.1 hL).2
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 hL
    obtain ⟨s, hs, h⟩ := (mem L).1 h1
    have nm : ¬ MainPiece P X L := by simpa using h2
    exact ⟨s, hs, (pathW_mem hP hX0 hk (hA s hs).1 h).resolve_left nm⟩
  · have sub : (q.val.filter fun L => ! decide (MainPiece P X L)) ⊆ A.flatMap fun s => fineW f (homeW P X s).1 (homeW P X s).2 s := fun L hL => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hL
      obtain ⟨s, hs, h⟩ := (mem L).1 h1
      have nm : ¬ MainPiece P X L := by simpa using h2
      exact List.mem_flatMap.2 ⟨s, hs, ((pathW_mem hP hX0 hk (hA s hs).1 h).resolve_left nm).2⟩
    refine ((d.nodup.filter _).subperm sub).length_le.trans ?_
    rw [List.length_flatMap]
    refine (List.sum_le_card_nsmul _ f fun x hx => ?_).trans (by rw [List.length_map, smul_eq_mul])
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    exact fineW_len
  · have sub : ∀ L ∈ q.val.filter (fun L => decide (L.1 < c ∧ c ≤ L.2)), L ∈ chainV f (leftV P (c - 1)) (min X (leftV P (c - 1) + P)) c := fun L hL => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hL
      obtain ⟨h2, h3⟩ := of_decide_eq_true h2
      obtain ⟨s, hs, h⟩ := (d.mem L).1 h1
      exact slotV_few hP hk (hA s hs).1 h h2 h3
    have := ((d.nodup.filter _).subperm sub).length_le
    rwa [chainV_len] at this
  · intro e
    have p0 : ∀ L ∈ path 0, MainPiece P X L := fun L hL => (pathW_mem hP hX0 hk le_rfl hL).resolve_right fun h => h.1.2 (dvd_zero P)
    have all : ∀ L ∈ q.val, MainPiece P X L := fun L hL => by
      obtain ⟨s, hs, h⟩ := (mem L).1 hL
      rw [e, List.mem_singleton] at hs
      rw [hs] at h; exact p0 L h
    refine ⟨all, main_count hP hX0 hk d.nodup all, fun c => (sum c (12 * R) fun s hs => ?_).trans (by change A.length * _ ≤ _; rw [e]; simp)⟩
    rw [e, List.mem_singleton] at hs
    rw [hs]
    change (pathW f (12 * R) P X 0).length ≤ _
    unfold pathW
    split_ifs with c1 c2
    · exact Nat.zero_le _
    · exact mainsV_len
    · exact absurd (dvd_zero P) c2
  · have hs := hA _ (List.getElem_mem hi)
    obtain ⟨s, hs', h⟩ := (mem L).1 hL
    have b := RouteData.pathOk_ge (okp s hs') L h
    have s0 := (hA s hs').1
    have g : A.toArray.getD i 0 = A[i] := by simp [Array.getD, show i < A.length from hi]
    have t := onV_spec (f := f) (k := 12 * R) (L := L) hP hk g hs.1 b.2.1 (by omega) (by omega)
    rwa [same _ (List.getElem_mem hi)] at t

/-- **`lem:tiling`.**  `2 ≤ S ≤ n`, `n³ ≤ S⁷`, `R = ⌈n/S²⌉`; `X ≤ 12n` slots; `A` are the slots of the `r = |A|` sources; `f = lg(64(n+2)) = Õ(1)`.  `q` is the run of the program that makes the division, `q.val` are its pieces, each one once.
1. "There are at most `12R` main pieces and `Õ(r)` fine pieces": the pieces are `Ma` and `Fi`, at most `12R` and at most `rf`.
2. "We build only those main and fine pieces that some source needs. A piece that several sources need is built once."
3. "each slot is in `Õ(1)` pieces": at most `f+1`.
4. "A path has `Õ(R)` pieces": at most `12R+f`; and it is a path for `lem:route` (`PathOk`: adjacent pieces of at most `S²` slots from the source to `X`).
5. "so `Π_c = Õ(rR)` for every slot `c`": at most `r(12R+f)`.
6. "For a single source in slot `0` there are only the at most `12R` main pieces, and `Π_c ≤ 12R`."
7. The time (the text has it in the build of the route): `60(f+1)²(r+1)(R+r)`, which is `Õ((R+r)S)` for `r ≤ S`.  And for a source and a piece the test whether the piece is on the path takes `f+2` steps.
Difference to the text: none. -/
theorem lem_tiling_text {n S : ℕ} (h2 : 2 ≤ S) (hn : S ≤ n) (hp : n ^ 3 ≤ S ^ 7) {X : ℤ} (hX0 : 0 ≤ X) (hX : X ≤ 12 * n) (A : List ℤ) (hA : ∀ s ∈ A, 0 ≤ s ∧ s ≤ X) :
    let R := sizeR n S; let P : ℤ := ((S * S : ℕ) : ℤ); let f := lg (64 * (n + 2)); let r := A.length
    let path := pathW f (12 * R) P X; let q := divideV f (12 * R) P X A
    (∃ Ma Fi : List (ℤ × ℤ), q.val.Perm (Ma ++ Fi) ∧ (Ma ++ Fi).Nodup ∧ (∀ L ∈ Ma, MainPiece P X L) ∧ Ma.length ≤ 12 * R ∧
      (∀ L ∈ Fi, ∃ s ∈ A, (s ≠ X ∧ ¬ P ∣ s) ∧ L ∈ fineW f (homeW P X s).1 (homeW P X s).2 s) ∧ Fi.length ≤ r * f) ∧
    (∀ L, L ∈ q.val ↔ ∃ s ∈ A, L ∈ path s) ∧
    (∀ c, (q.val.filter fun L => decide (L.1 < c ∧ c ≤ L.2)).length ≤ f + 1) ∧
    (∀ s ∈ A, PathOk S X s (path s) ∧ (path s).length ≤ 12 * R + f) ∧
    (∀ c, pairsW path A c ≤ r * (12 * R + f)) ∧
    (A = [0] → (∀ L ∈ q.val, MainPiece P X L) ∧ q.val.length ≤ 12 * R ∧ ∀ c, pairsW path A c ≤ 12 * R) ∧
    q.cost ≤ 60 * (f + 1) ^ 2 * ((r + 1) * (R + r)) ∧
    ∀ (i : ℕ) (hi : i < r), ∀ L ∈ q.val, (onV f P X A.toArray i L).val = decide (L ∈ path A[i]) ∧ (onV f P X A.toArray i L).cost ≤ f + 2 := by
  obtain ⟨⟨w, -, -⟩, -, -, -, -⟩ := lem_sizes h2 hn hp
  have hP : (0 : ℤ) < ((S * S : ℕ) : ℤ) := by have : 0 < S * S := Nat.mul_pos (by omega) (by omega); exact_mod_cast this
  have R1 : 1 ≤ sizeR n S := by
    by_contra h
    have e : sizeR n S = 0 := by omega
    rw [e, Nat.zero_mul] at w; omega
  have hk : X ≤ ((12 * sizeR n S : ℕ) : ℤ) * ((S * S : ℕ) : ℤ) := by
    have : 12 * n ≤ 12 * sizeR n S * (S * S) := by rw [Nat.mul_assoc, ← pow_two]; exact Nat.mul_le_mul_left _ w
    exact hX.trans (by exact_mod_cast this)
  have hf : X ≤ 2 ^ lg (64 * (n + 2)) := by
    have a := DynLIS.CubeBlock.K3.lt_two_pow_lg (64 * (n + 2))
    generalize lg (64 * (n + 2)) = f at a ⊢
    exact hX.trans (by exact_mod_cast (by omega : 12 * n ≤ 2 ^ f))
  exact tiling_core hP (by push_cast; rw [pow_two]) R1 hX0 hk hf A hA

/-! ### The low rectangles -/

/-- A path whose pieces end where a function `g` of their left ends says is determined by its first slot. -/
theorem path_unique {S : ℕ} {g : ℤ → ℤ} : ∀ {l l' : List (ℤ × ℤ)} {a : ℤ}, PathOk S X a l → PathOk S X a l' → (∀ L ∈ l, L.2 = g L.1) → (∀ L ∈ l', L.2 = g L.1) → l = l'
  | [], [], _, _, _, _, _ => rfl
  | [], L :: l', a, h, h', _, _ => by
    have := RouteData.pathOk_ge h' L List.mem_cons_self
    change a = X at h; omega
  | L :: l, [], a, h, h', _, _ => by
    have := RouteData.pathOk_ge h L List.mem_cons_self
    change a = X at h'; omega
  | L :: l, M :: l', a, ⟨h1, _, _, h4⟩, ⟨g1, _, _, g4⟩, e, e' => by
    have a1 : L.1 = M.1 := h1.trans g1.symm
    have a2 : L.2 = M.2 := by rw [e L List.mem_cons_self, e' M List.mem_cons_self, a1]
    rw [Prod.ext a1 a2, path_unique (g := g) h4 (by rw [a2]; exact g4) (fun L hL => e L (List.mem_cons_of_mem _ hL)) fun L hL => e' L (List.mem_cons_of_mem _ hL)]

/-- **The program for the two routes of a low rectangle** ("one source each", in slot `0`) returns the path of the text, the main pieces from west to east, in `70R³ ≤ 560S` steps.  Low rectangles exist only for `R ≥ 2`. -/
theorem single_text {n S : ℕ} (h2 : 2 ≤ S) (hn : S ≤ n) (hp : n ^ 3 ≤ S ^ 7) (hR : 2 ≤ sizeR n S) {X : ℤ} (hX0 : 0 ≤ X) (hX : X ≤ 12 * n) (f : ℕ) :
    let R := sizeR n S; (singleT R S X).val = pathW f (12 * R) ((S * S : ℕ) : ℤ) X 0 ∧ (singleT R S X).cost ≤ 70 * R ^ 3 ∧ 70 * R ^ 3 ≤ 560 * S := by
  intro R
  obtain ⟨⟨w, -, -⟩, -, ⟨-, cube, -, -⟩, -, -⟩ := lem_sizes h2 hn hp
  have hP : (0 : ℤ) < ((S * S : ℕ) : ℤ) := by have : 0 < S * S := Nat.mul_pos (by omega) (by omega); exact_mod_cast this
  have hX' : X ≤ 12 * ((R * S ^ 2 : ℕ) : ℤ) := hX.trans (by exact_mod_cast Nat.mul_le_mul_left 12 w)
  have hk : X ≤ ((12 * R : ℕ) : ℤ) * ((S * S : ℕ) : ℤ) := hX'.trans (le_of_eq (by push_cast; ring))
  obtain ⟨s1, s2⟩ := singleT_spec (R := R) (S := S) (X := X) (by omega) (by omega) hX0 hX'
  refine ⟨?_, s2, by have : R ^ 3 ≤ 8 * S := cube; omega⟩
  rw [s1]
  obtain ⟨-, -, t3, -, -⟩ := lem_tiling_single (R := R) (S := S) (X := X) (n := n) hR (by omega) w hX0 hX ⟨0, 0, X, S, fun _ => (0, 0), fun _ => divide R S X {0} 0⟩ rfl fun _ => rfl
  have k1 : PathOk S X 0 (divide R S X {0} 0) :=
    divide_path (by omega) hX0 (fun t ht => by rw [Finset.mem_singleton] at ht; subst ht; exact ⟨le_rfl, hX0⟩) (Finset.mem_singleton_self 0)
  have k2 : PathOk S X 0 (pathW f (12 * R) ((S * S : ℕ) : ℤ) X 0) := by
    unfold pathW
    split_ifs with c1 c2
    · exact c1
    · have := mainsV_ok (S := S) (X := X) hP (by push_cast; rw [pow_two]) (k := 12 * R) (a := 0) (by omega)
      rwa [min_eq_right hX0] at this
    · exact absurd (dvd_zero _) c2
  have last : ∀ L, MainPiece ((S * S : ℕ) : ℤ) X L → L.2 = min X (L.1 + ((S * S : ℕ) : ℤ)) := fun L h => ((mainPiece_iff hP hX0).1 h).2.2
  refine path_unique (g := fun a => min X (a + ((S * S : ℕ) : ℤ))) k1 k2 (fun L hL => last L ?_) fun L hL => last L ((pathW_mem hP hX0 hk le_rfl hL).resolve_right fun h => h.1.2 (dvd_zero _))
  obtain ⟨m1, m2, m3, m4⟩ := mem_slabs.1 (t3 L hL)
  -- the main cuts of the older division, for one source and `R ≥ 2`
  have cut : ∀ c, c ∈ mainCuts R S X {0} ↔ Cut ((S * S : ℕ) : ℤ) X c := fun c => by
    have e : ((S * S : ℕ) : ℤ) = (S : ℤ) ^ 2 := by push_cast; ring
    unfold mainCuts Cut
    rw [e]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ((h | h) | h)
      · tauto
      · rcases h.1.1.eq_or_lt with g | g
        · exact .inl g.symm
        · rcases h.1.2.eq_or_lt with g' | g'
          · exact .inr (.inl g')
          · exact .inr (.inr ⟨h.2, g, g'⟩)
      · exact .inl h.1
    · rintro (h | h | h)
      · exact .inl (.inl (.inl h))
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr ⟨⟨h.2.1.le, h.2.2.le⟩, h.1⟩)
  exact ⟨⟨(cut _).1 m1, (cut _).1 m2⟩, m3, fun c hc => m4 c ((cut c).2 hc)⟩

end RangeLIS.PaperText.Below
