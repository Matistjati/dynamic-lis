import RangeLIS.Short.AlongColumnGood
import RangeLIS.Short.Steep
import RangeLIS.PaperText.ESharedMain
import RangeLIS.Curve.LTextMaxima

/-!
# The short proof, §11.4: lem:one-column

"Let `p` run through `W` pivots, by increasing heights, and let `z` be a fixed end. If the old legs are read directly, then in `≲ 1+W` time one can build a structure with the following property. Let `x_1 ≤ … ≤ x_ℓ` be sites, and let `ΔA` and
`ΔC` be sums of `k` signed patches with services of the price `P`, with at most `P` flags. Then the largest `A(x_j,p) + C(p,z)` over all `p`, and the least `p` where it is attained, are found for all `j` in `≲ 1+ℓ+k+P` time."

| text | here |
|---|---|
| pivots, sites, `W` | `r₀ … r₁`, `h₀ … h₁`, `r₁ - r₀ + 1` |
| "the old legs are read directly" | `readA x p`, `readC p`: `A x p` and `C p z` in `L n ^ a` steps |
| the structure, its building | `Sel.Tree`, `buildCol` (the selector of lem:shared, one column) |
| a service of the price `P`, at most `P` flags | `Priced` |
| `≲` | a factor `L n ^ b`; `b` depends only on `a` |
| the requests | `oneColT` |

`lem_one_column`: for any ordered legs.  Only the new legs have to be ordered for the requests; that `ΔA` and `ΔC` are sums of `k` patches is used by the paper only for the price of the services, and it is contained in `Priced` here.
`lem_one_column_legs`: for the extended legs of an antichain (lem:steep), in two states with `k` events between them.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open WaveLIS
open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.Curve.Text (L Priced six_le one_le_pow pow_mono const_le unit_le)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf (Sel.Src Sel.Tree)
open RangeLIS.BelowHalf.Ord (Northwest)
open RangeLIS.BelowHalf.Sel (Marks)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (lg_le_of_lt)

/-- The frame of lem:shared: the rows are the pivots, `z` is the only column. -/
def colFrame (r₀ r₁ z : ℤ) : PaperText.E.Frame := ⟨r₀, r₁, z, z, fun _ => z⟩

/-- The input number `i` is the site `h₀ + i - 1`. -/
def colSrc (readA : ℤ → ℤ → Steps ℤ) (readC : ℤ → Steps ℤ) (h₀ r₀ z : ℤ) : Sel.Src where
  F i p := readA (h₀ + i - 1) p
  low _ := return r₀
  M p _ := readC p
  adm _ := return z

/-- **The structure is built.** -/
def buildCol (readA : ℤ → ℤ → Steps ℤ) (readC : ℤ → Steps ℤ) (h₀ h₁ r₀ r₁ z : ℤ) : Steps Sel.Tree :=
  Sel.Tree.build (colSrc readA readC h₀ r₀ z) (PaperText.E.selFrame (colFrame r₀ r₁ z) (h₁ - h₀ + 1)) (PaperText.E.allRows (colFrame r₀ r₁ z))

/-- A question: the old maximum over the pivots `u … v`, and the least best one. -/
def pickCol (readA : ℤ → ℤ → Steps ℤ) (readC : ℤ → Steps ℤ) (h₀ h₁ r₀ r₁ z : ℤ) (T : Sel.Tree) (x u v : ℤ) : Steps (ℤ × ℤ) := do
  let o ← T.read (colSrc readA readC h₀ r₀ z) (PaperText.E.selFrame (colFrame r₀ r₁ z) (h₁ - h₀ + 1)) (x - h₀ + 1) z u v
  return match o with
    | some (w, s, _) => (w, s)
    | none => (0, 0)

theorem delta_zero (r₀ r₁ z : ℤ) (σ : Mat) : PaperText.E.Delta (colFrame r₀ r₁ z) σ = 0 := by
  refine Finset.sum_eq_zero fun s _ => ?_
  have : sSup {d | ∃ x y, (colFrame r₀ r₁ z).Feas (s + 1) x ∧ (colFrame r₀ r₁ z).Feas (s + 1) y ∧ d = (σ s x - σ (s + 1) x) - (σ s y - σ (s + 1) y)} ≤ 0 := by
    rcases Set.eq_empty_or_nonempty {d | ∃ x y, (colFrame r₀ r₁ z).Feas (s + 1) x ∧ (colFrame r₀ r₁ z).Feas (s + 1) y ∧ d = (σ s x - σ (s + 1) x) - (σ s y - σ (s + 1) y)} with e | ne
    · rw [e]; simp
    · refine csSup_le ne ?_
      rintro d ⟨x, y, h1, h2, rfl⟩
      have h1 := h1.2.1
      have h2 := h2.2.1
      simp only [colFrame, PaperText.E.Frame.Col] at h1 h2
      obtain rfl : x = y := by omega
      omega
  exact Int.toNat_of_nonpos this

/-- **The structure of lem:one-column**: built in `≲ 1 + W` steps, a question costs `≲ 1`. -/
theorem col_build (a : ℕ) : ∃ b, ∀ (n : ℕ) (h₀ h₁ r₀ r₁ z : ℤ) (A : Mat) (C : ℤ → ℤ) (readA : ℤ → ℤ → Steps ℤ) (readC : ℤ → Steps ℤ), r₀ ≤ r₁ → r₁ - r₀ ≤ n → h₁ - h₀ ≤ n → Rising (full h₀ h₁ r₀ r₁) A →
    (∀ x p, h₀ ≤ x → x ≤ h₁ → r₀ ≤ p → p ≤ r₁ → (readA x p).val = A x p ∧ (readA x p).cost ≤ L n ^ a) → (∀ p, r₀ ≤ p → p ≤ r₁ → (readC p).val = C p ∧ (readC p).cost ≤ L n ^ a) →
    let T := buildCol readA readC h₀ h₁ r₀ r₁ z
    (T.cost : ℤ) ≤ L n ^ b * (1 + (r₁ - r₀ + 1)) ∧ ∀ x, h₀ ≤ x → x ≤ h₁ → Picks (pickCol readA readC h₀ h₁ r₀ r₁ z T.val x) (fun p => A x p + C p) (L n ^ b) r₀ r₁ := by
  obtain ⟨c, e, H⟩ := PaperText.lem_shared
  refine ⟨c + e + a + 1, fun n h₀ h₁ r₀ r₁ z A C readA readC hr hn hm hA rA rC => ?_⟩
  have rows : ∀ s, (colFrame r₀ r₁ z).Row s ↔ r₀ ≤ s ∧ s ≤ r₁ := fun s => Iff.rfl
  have feas : ∀ s j, (colFrame r₀ r₁ z).Feas s j ↔ (r₀ ≤ s ∧ s ≤ r₁) ∧ j = z := fun s j => by
    simp only [PaperText.E.Frame.Feas, PaperText.E.Frame.Row, PaperText.E.Frame.Col, colFrame]; omega
  obtain ⟨h1, h2⟩ := H (n + 1) (L n ^ a) (colFrame r₀ r₁ z) (fun p _ => C p) (h₁ - h₀ + 1) (fun _ => r₀) (fun i p => A (h₀ + i - 1) p) (colSrc readA readC h₀ r₀ z) (fun _ _ _ _ _ => le_rfl)
    (fun i i' j j' _ hj f f' => by have := ((feas _ _).1 f).2; have := ((feas _ _).1 f').2; omega)
    ⟨fun _ _ _ _ _ => le_rfl, fun i i' s s' i1 i2 i3 s1 s2 _ s3 => by
      have := rising_full.1 hA (h₀ + i - 1) (h₀ + i' - 1) s s' (by omega) (by omega) (by omega) ((rows s).1 s1).1 s3.le ((rows s').1 s2).2
      omega⟩
    ⟨fun i s i1 i2 s1 _ => rA _ _ (by omega) (by omega) ((rows s).1 s1).1 ((rows s).1 s1).2, fun s j f => rC s ((feas s j).1 f).1.1 ((feas s j).1 f).1.2, fun i _ _ => ⟨rfl, Nat.zero_le _⟩,
      fun s _ => ⟨by simp [colSrc, colFrame], Nat.zero_le _⟩⟩
    hr (by push_cast; omega) (by simp only [colFrame]; push_cast; omega) (by simp only [colFrame]; push_cast; omega)
  have unit : c * lg (n + 1) ^ e * (L n ^ a + 1) ≤ L n ^ (c + e + a + 1) := unit_le ⟨c, e⟩ (lg_le_of_lt (by have := Text.lt_L n; omega)) le_rfl
  refine ⟨?_, fun x x1 x2 u v u1 uv v1 => ?_⟩
  · refine h1.trans ?_
    rw [delta_zero]
    have : ((c * lg (n + 1) ^ e * (L n ^ a + 1) : ℕ) : ℤ) ≤ ((L n ^ (c + e + a + 1) : ℕ) : ℤ) := Int.ofNat_le.2 unit
    push_cast at this ⊢
    simp only [colFrame, add_zero]
    exact mul_le_mul_of_nonneg_right this (by omega)
  · obtain ⟨q1, q2, q3⟩ := h2 (x - h₀ + 1) z u v (by omega) (by omega) ⟨le_rfl, le_rfl⟩
    have ex : h₀ + (x - h₀ + 1) - 1 = x := by omega
    have cand : ∀ s, PaperText.E.Cand (colFrame r₀ r₁ z) (fun _ => r₀) (x - h₀ + 1) z u v s ↔ u ≤ s ∧ s ≤ v := fun s =>
      ⟨fun h => h.2.2, fun h => ⟨(feas _ _).2 ⟨⟨u1.trans h.1, h.2.trans v1⟩, rfl⟩, u1.trans h.1, h⟩⟩
    unfold pickCol buildCol
    simp only [val_bind, cost_bind, val_pure, cost_pure]
    refine ⟨?_, by exact q1.trans unit⟩
    rcases o : ((buildCol readA readC h₀ h₁ r₀ r₁ z).val.read (colSrc readA readC h₀ r₀ z) (PaperText.E.selFrame (colFrame r₀ r₁ z) (h₁ - h₀ + 1)) (x - h₀ + 1) z u v).val with _ | ⟨w, s, t⟩
    · exact absurd ((cand u).2 ⟨le_rfl, uv⟩) (q2.1 o u)
    · obtain ⟨g1, g2, -⟩ := q3 w s t o
      unfold buildCol at o
      rw [o]
      simp only
      have best : ∀ y, PaperText.E.BestIn (colFrame r₀ r₁ z) (fun p _ => C p) (fun _ => r₀) (fun i p => A (h₀ + i - 1) p) (x - h₀ + 1) z u v y ↔ High.Best u v (fun p => A x p + C p) y := fun y => by
        unfold PaperText.E.BestIn High.Best
        simp only [cand, ex]
        exact and_congr Iff.rfl ⟨fun h t t1 t2 => h t ⟨t1, t2⟩, fun h t ht => h t ht.1 ht.2⟩
      have b := (best s).1 g2.1
      refine ⟨⟨b, fun y hy => g2.2 ((best y).2 hy)⟩, ?_⟩
      obtain ⟨⟨r, r1, r2⟩, r3⟩ := g1
      rw [ex] at r2
      have r1 := (cand r).1 r1
      have := b.2 r r1.1 r1.2
      have := r3 ⟨s, (cand s).2 b.1, rfl⟩
      simp only [ex] at this
      simp only at *
      omega

/-- The price of the requests, rounded. -/
theorem oneC_le {Λ T d e κ φ ρ c N : ℕ} (h1 : 1 ≤ Λ) (hT : 1 ≤ T) (hd : d ≤ Λ) (he : e ≤ Λ) (hκ : κ ≤ Λ) (hc : c ≤ Λ) (hN : N ≤ T) (hφ : φ ≤ Λ * T) (hρ : ρ ≤ Λ * T) :
    d * (colC N e κ φ ρ c + 3 * N + 3) + d * d * N + N + 3 ≤ 256 * (Λ ^ 4 * T) := by
  have t1 : T ≤ Λ * T := Nat.le_mul_of_pos_left _ h1
  have lin : ∀ κ', κ' ≤ 2 * Λ → linesC e N κ' φ ρ ≤ 57 * (Λ ^ 3 * T) := fun κ' h => by
    refine (linesC_le (T := Λ * T) (by omega) hφ hρ (by omega)).trans ?_
    have : linesF e κ' ≤ 57 * (Λ * Λ) := by
      unfold linesF
      calc e * (10 * κ' + 32) + 4 * (e * e) + 1 ≤ Λ * (10 * (2 * Λ) + 32 * Λ) + 4 * (Λ * Λ) + Λ * Λ := by gcongr; exacts [Nat.le_mul_of_pos_right _ h1, Nat.mul_pos h1 h1]
        _ = 57 * (Λ * Λ) := by ring
    calc _ ≤ 57 * (Λ * Λ) * (Λ * T) := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have p3 : T ≤ Λ ^ 3 * T := Nat.le_mul_of_pos_left _ (Nat.pow_pos h1)
  have mid : (c + 2) * (2 * (e * (N + 2 * φ))) ≤ 18 * (Λ ^ 3 * T) := by
    calc _ ≤ (Λ + 2 * Λ) * (2 * (Λ * (Λ * T + 2 * (Λ * T)))) := by gcongr <;> omega
      _ = _ := by ring
  have col : colC N e κ φ ρ c + 3 * N + 3 ≤ 145 * (Λ ^ 3 * T) := by
    have := lin (κ + 1) (by omega)
    have := lin κ (by omega)
    unfold colC; omega
  have m1 : d * (colC N e κ φ ρ c + 3 * N + 3) ≤ 145 * (Λ ^ 4 * T) := (Nat.mul_le_mul hd col).trans (le_of_eq (by ring))
  have m2 : d * d * N ≤ Λ ^ 4 * T := by
    calc d * d * N ≤ Λ * Λ * (Λ * Λ * T) := by gcongr; exact hN.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos h1 h1))
      _ = _ := by ring
  have p4 : T ≤ Λ ^ 4 * T := Nat.le_mul_of_pos_left _ (Nat.pow_pos h1)
  omega

/-- **lem:one-column.** `d` is a number of depths: `2 ℓ ≤ 2 ^ d`. -/
theorem lem_one_column (a : ℕ) : ∃ b, ∀ (n : ℕ) (h₀ h₁ r₀ r₁ c₀ c₁ z : ℤ) (A C : Mat) (readA : ℤ → ℤ → Steps ℤ) (readC : ℤ → Steps ℤ), r₀ ≤ r₁ → r₁ - r₀ ≤ n → h₁ - h₀ ≤ n → c₀ ≤ z ∧ z ≤ c₁ →
    Rising (full h₀ h₁ r₀ r₁) A → (∀ x p, h₀ ≤ x → x ≤ h₁ → r₀ ≤ p → p ≤ r₁ → (readA x p).val = A x p ∧ (readA x p).cost ≤ L n ^ a) →
    (∀ p, r₀ ≤ p → p ≤ r₁ → (readC p).val = C p z ∧ (readC p).cost ≤ L n ^ a) →
    let T := buildCol readA readC h₀ h₁ r₀ r₁ z
    (T.cost : ℤ) ≤ L n ^ b * (1 + (r₁ - r₀ + 1)) ∧
      ∀ (k p d : ℕ) (A' C' : Mat) (QA QC : Screen) (xs : List ℤ), Rising (full h₀ h₁ r₀ r₁) A' → Priced QA (full h₀ h₁ r₀ r₁) (fun x p => A' x p - A x p) (L n ^ a) k p →
        Priced QC (full r₀ r₁ c₀ c₁) (fun p j => C' p j - C p j) (L n ^ a) k p → (∀ x ∈ xs, h₀ ≤ x ∧ x ≤ h₁) → xs.Pairwise (· ≤ ·) → 2 * xs.length ≤ 2 ^ d → d ≤ L n ^ a →
        let R := oneColT QA QC (pickCol readA readC h₀ h₁ r₀ r₁ z T.val) r₀ r₁ z d (L n) xs
        List.Forall₂ (Answer r₀ r₁ z A' C') xs R.val ∧ R.cost ≤ L n ^ b * (1 + xs.length + k + p) := by
  obtain ⟨b, H⟩ := col_build a
  set m := a + b + 1 with hm
  refine ⟨256 + 4 * m, fun n h₀ h₁ r₀ r₁ c₀ c₁ z A C readA readC hr hn hh hz hA rA rC => ?_⟩
  obtain ⟨g1, g2⟩ := H n h₀ h₁ r₀ r₁ z A (fun p => C p z) readA readC hr hn hh hA rA rC
  refine ⟨g1.trans (mul_le_mul_of_nonneg_right ?_ (by omega)), fun k p d A' C' QA QC xs hA' qA qC hx up hd hd' => ?_⟩
  · exact_mod_cast pow_mono n (show b ≤ 256 + 4 * m by omega)
  have K : Column h₀ h₁ r₀ r₁ c₀ c₁ z A A' C C' QA QC (pickCol readA readC h₀ h₁ r₀ r₁ z (buildCol readA readC h₀ h₁ r₀ r₁ z).val) (L n) (L n ^ a) (L n ^ a * (k + p)) (L n ^ a * p) (L n ^ b) :=
    ⟨hr, hz, hA', qA, qC, g2, by
      have : ((64 * (n + 2) : ℕ) : ℤ) ≤ ((2 ^ L n : ℕ) : ℤ) := Int.ofNat_le.2 (Text.lt_L n)
      push_cast at this; omega⟩
  obtain ⟨r1, r2⟩ := oneCol_spec K hx up hd
  refine ⟨r1, r2.trans ?_⟩
  have am := pow_mono n (show a ≤ m by omega)
  refine (oneC_le (Λ := L n ^ m) (T := 1 + xs.length + k + p) (one_le_pow n m) (by omega) (hd'.trans am) ?_ am (pow_mono n (by omega)) (by omega) (Nat.mul_le_mul am (by omega)) (Nat.mul_le_mul am (by omega))).trans ?_
  · calc L n = L n ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_mono n (by omega)
  · rw [← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    calc 256 * (L n ^ m) ^ 4 ≤ L n ^ 256 * (L n ^ m) ^ 4 := Nat.mul_le_mul_right _ (const_le n 256)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- **lem:one-column for the extended legs of lem:steep**: the state `Z` is old, the state `Z'` is `k` events later. Both states are sorted lists of points with different heights; `mk p`, for `p₀ ≤ p ≤ p₁`, are the pivots, by increasing heights. -/
theorem lem_one_column_legs (a : ℕ) : ∃ b, ∀ (n : ℕ) (Z : List Point) (s t Ω h₀ h₁ p₀ p₁ c₀ c₁ z : ℤ) (mk : ℤ → Point) (readA : ℤ → ℤ → Steps ℤ) (readC : ℤ → Steps ℤ), p₀ ≤ p₁ → p₁ - p₀ ≤ n → h₁ - h₀ ≤ n → c₀ ≤ z ∧ z ≤ c₁ →
    s ≤ t → Marks s t p₀ p₁ mk → 1 ≤ Ω → Sorted Z → (Z.map Prod.snd).Nodup →
    (∀ x p, h₀ ≤ x → x ≤ h₁ → p₀ ≤ p → p ≤ p₁ → (readA x p).val = legFirst Z s mk Ω x p ∧ (readA x p).cost ≤ L n ^ a) →
    (∀ p, p₀ ≤ p → p ≤ p₁ → (readC p).val = legSecond Z t mk Ω p z ∧ (readC p).cost ≤ L n ^ a) →
    let T := buildCol readA readC h₀ h₁ p₀ p₁ z
    (T.cost : ℤ) ≤ L n ^ b * (1 + (p₁ - p₀ + 1)) ∧
      ∀ (k p d : ℕ) (Z' : List Point) (QA QC : Screen) (xs : List ℤ), Dates k Z Z' → Priced QA (full h₀ h₁ p₀ p₁) (fun x p => legFirst Z' s mk Ω x p - legFirst Z s mk Ω x p) (L n ^ a) k p →
        Priced QC (full p₀ p₁ c₀ c₁) (fun p j => legSecond Z' t mk Ω p j - legSecond Z t mk Ω p j) (L n ^ a) k p → (∀ x ∈ xs, h₀ ≤ x ∧ x ≤ h₁) → xs.Pairwise (· ≤ ·) → 2 * xs.length ≤ 2 ^ d → d ≤ L n ^ a →
        let R := oneColT QA QC (pickCol readA readC h₀ h₁ p₀ p₁ z T.val) p₀ p₁ z d (L n) xs
        List.Forall₂ (Answer p₀ p₁ z (legFirst Z' s mk Ω) (legSecond Z' t mk Ω)) xs R.val ∧ R.cost ≤ L n ^ b * (1 + xs.length + k + p) := by
  obtain ⟨b, H⟩ := lem_one_column a
  refine ⟨b, fun n Z s t Ω h₀ h₁ p₀ p₁ c₀ c₁ z mk readA readC hp hn hh hz st hm hΩ hZ nd rA rC => ?_⟩
  obtain ⟨g1, g2⟩ := H n h₀ h₁ p₀ p₁ c₀ c₁ z _ _ readA readC hp hn hh hz (steep_a_order hZ nd hΩ h₀ h₁ c₀ c₁ st hm).2.1 rA rC
  exact ⟨g1, fun k p d Z' QA QC xs D qA qC => g2 k p d _ _ QA QC xs (steep_a_path D hΩ h₀ h₁ c₀ c₁ st hm).2.1.rising.2 qA qC⟩

end RangeLIS.Short
