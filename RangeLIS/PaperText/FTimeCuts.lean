import RangeLIS.PaperText.FTimeOn

/-!
# The division of `lem:tiling` as a counted program

`divideT`: from the slots of the sources, in increasing order, the array of the main cuts and the list of the pieces, by their right ends.  Lists are merged by plain insertion: there are only `O(R)` main cuts
and `O(R³)` pieces, so this takes `O(R⁴)` steps.  `divideT_spec`: the main cuts and the pieces are those of the text.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps

variable {R S : ℕ} {X s c : ℤ} {T K : Finset ℤ} {p : ℤ × ℤ}

/-- `x` into an increasing list, if it is not there. -/
def insT (x : ℤ) : List ℤ → Steps (List ℤ)
  | [] => do tick; return [x]
  | y :: l => do
    tick
    if x < y then return x :: y :: l
    else if x = y then return y :: l
    else
      let r ← insT x l
      return y :: r

def insAllT : List ℤ → List ℤ → Steps (List ℤ)
  | [], l => do tick; return l
  | x :: xs, l => do
    tick
    let r ← insT x l
    insAllT xs r

/-- `0, q, …, (k-1)q` in front of `l`. -/
def multsT (q : ℤ) : ℕ → List ℤ → Steps (List ℤ)
  | 0, l => do tick; return l
  | k + 1, l => do tick; multsT q k (k * q :: l)

/-- "every `k`-th source, counted from the left"; `i` sources were already counted. -/
def everyT (k : ℕ) : ℕ → List ℤ → Steps (List ℤ)
  | _, [] => do tick; return []
  | i, x :: l => do
    tick
    let r ← everyT k (i + 1) l
    if (i + 1) % k = 0 then return x :: r else return r

/-- "The *main cuts* are `0`, `X`, the multiples of `S²` between them, and the slots of every `R²`-th source". -/
def mainT (R S : ℕ) (X : ℤ) (V : List ℤ) : Steps (List ℤ) := do
  let m ← multsT ((S : ℤ) * S) ((X / ((S : ℤ) * S)).toNat + 1) []
  let e ← everyT (R * R) 0 V
  let a ← insAllT e m
  insT X a

theorem mainT_eq (R S : ℕ) (X : ℤ) (V : List ℤ) : mainT R S X V = (do
    let m ← multsT ((S : ℤ) ^ 2) ((X / (S : ℤ) ^ 2).toNat + 1) []
    let e ← everyT (R ^ 2) 0 V
    let a ← insAllT e m
    insT X a) := by
  unfold mainT; rw [pow_two, pow_two]

/-- The slabs between neighbours. -/
def pairsT : List ℤ → Steps (List (ℤ × ℤ))
  | a :: b :: l => do
    tick
    let r ← pairsT (b :: l)
    return (a, b) :: r
  | _ => do tick; return []

def hasT (x : ℤ) : List ℤ → Steps Bool
  | [] => do tick; return false
  | y :: l => do tick; if x = y then return true else hasT x l

/-- The slabs that do not begin at a main cut. -/
def freshT (M : List ℤ) : List (ℤ × ℤ) → Steps (List (ℤ × ℤ))
  | [] => do tick; return []
  | L :: Ls => do
    tick
    let b ← hasT L.1 M
    let r ← freshT M Ls
    return if b then r else L :: r

/-- `L` into a list of slabs with increasing right ends. -/
def putP (L : ℤ × ℤ) : List (ℤ × ℤ) → Steps (List (ℤ × ℤ))
  | [] => do tick; return [L]
  | M :: Ms => do
    tick
    if L.2 ≤ M.2 then return L :: M :: Ms
    else
      let r ← putP L Ms
      return M :: r

def putAllP : List (ℤ × ℤ) → List (ℤ × ℤ) → Steps (List (ℤ × ℤ))
  | [], l => do tick; return l
  | L :: Ls, l => do
    tick
    let r ← putP L l
    putAllP Ls r

/-- **The division.**  `V` are the slots of the sources.  Main pieces to the left of all sources are left out: they are on no path. -/
def divideT (R S : ℕ) (X : ℤ) (V : List ℤ) : Steps (Array ℤ × List (ℤ × ℤ)) := do
  let M ← mainT R S X V
  let A ← toArrayL M
  match V with
  | [] => return (A, [])
  | s :: V' => do
    let K ← insAllT M (s :: V')
    let p ← pairsT M
    let p ← filterL (fun L => decide (s ≤ L.1)) p
    let q ← pairsT K
    let q ← freshT M q
    let Ps ← putAllP p q
    return (A, Ps)

/-! ### Lists of cuts -/

theorem insT_spec (x : ℤ) : ∀ {l : List ℤ}, l.Pairwise (· < ·) → (insT x l).val.Pairwise (· < ·) ∧ (∀ y, y ∈ (insT x l).val ↔ y = x ∨ y ∈ l) ∧
    (insT x l).val.length ≤ l.length + 1 ∧ (insT x l).cost ≤ l.length + 1
  | [], _ => by simp [insT]
  | y :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    simp only [insT, val_bind, cost_bind, cost_tick]
    split_ifs with a b
    · refine ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, h⟩, fun z => by simp, by simp, by simp⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact a
      · exact a.trans (h1 z hz)
    · subst b
      exact ⟨h, fun z => by simp, by simp, by simp⟩
    · obtain ⟨g1, g2, g3, g4⟩ := insT_spec x h2
      simp only [val_bind, val_pure, cost_bind, cost_pure, List.length_cons]
      refine ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, g1⟩, fun z => ?_, by omega, by omega⟩
      · rcases (g2 z).1 hz with rfl | hz
        · omega
        · exact h1 z hz
      · rw [List.mem_cons, g2, List.mem_cons]; tauto

theorem insAllT_spec : ∀ {xs l : List ℤ}, l.Pairwise (· < ·) → (insAllT xs l).val.Pairwise (· < ·) ∧ (∀ y, y ∈ (insAllT xs l).val ↔ y ∈ xs ∨ y ∈ l) ∧
    (insAllT xs l).val.length ≤ xs.length + l.length ∧ (insAllT xs l).cost ≤ 1 + xs.length * (xs.length + l.length + 2)
  | [], l, h => by simp [insAllT, h]
  | x :: xs, l, h => by
    obtain ⟨a1, a2, a3, a4⟩ := insT_spec x h
    obtain ⟨b1, b2, b3, b4⟩ := insAllT_spec (xs := xs) a1
    simp only [insAllT, val_bind, cost_bind, cost_tick, List.length_cons]
    refine ⟨b1, fun y => ?_, by omega, ?_⟩
    · rw [b2, a2, List.mem_cons]; tauto
    · have := Nat.mul_le_mul_left xs.length (show xs.length + (insT x l).val.length + 2 ≤ xs.length + l.length + 3 by omega)
      nlinarith

theorem multsT_spec (q : ℤ) : ∀ (k : ℕ) (l : List ℤ), (multsT q k l).val = (List.range k).map (fun j : ℕ => (j : ℤ) * q) ++ l ∧ (multsT q k l).cost = k + 1
  | 0, l => by simp [multsT]
  | k + 1, l => by
    obtain ⟨a, b⟩ := multsT_spec q k (k * q :: l)
    simp only [multsT, val_bind, cost_bind, cost_tick, a, b, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
    exact ⟨trivial, by omega⟩

theorem everyT_spec {k : ℕ} (hk : 1 ≤ k) : ∀ {l : List ℤ} (i : ℕ), l.Pairwise (· < ·) →
    (∀ t, t ∈ (everyT k i l).val ↔ t ∈ l ∧ k ∣ i + rk l.toFinset t) ∧ (everyT k i l).val.length * k ≤ i % k + l.length ∧ (everyT k i l).cost = l.length + 1
  | [], i, _ => by simp [everyT]
  | x :: l, i, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨g1, g2, g3⟩ := everyT_spec hk (i + 1) h2
    have nx : x ∉ l := fun hx => lt_irrefl _ (h1 x hx)
    have rx : rk (x :: l).toFinset x = 1 := by
      unfold rk
      rw [card_eq_one]
      refine ⟨x, ?_⟩
      ext t
      rw [mem_filter, List.mem_toFinset, List.mem_cons, mem_singleton]
      exact ⟨fun ⟨a, b⟩ => a.elim id fun a => by have := h1 t a; omega, fun e => ⟨.inl e, e.le⟩⟩
    have rl : ∀ t ∈ l, rk (x :: l).toFinset t = rk l.toFinset t + 1 := fun t ht => by
      unfold rk
      rw [List.toFinset_cons, filter_insert, ite_eq_left (h1 t ht).le, card_insert_of_notMem]
      rw [mem_filter, List.mem_toFinset]; exact fun h => nx h.1
    have md : ∀ t, (t ∈ x :: l ∧ k ∣ i + rk (x :: l).toFinset t) ↔ (t = x ∧ k ∣ i + 1) ∨ (t ∈ l ∧ k ∣ i + 1 + rk l.toFinset t) := fun t => by
      constructor
      · rintro ⟨a, b⟩
        rcases List.mem_cons.1 a with rfl | a
        · rw [rx] at b; exact .inl ⟨rfl, b⟩
        · rw [rl t a] at b; exact .inr ⟨a, by rwa [show i + 1 + rk l.toFinset t = i + (rk l.toFinset t + 1) by omega]⟩
      · rintro (⟨rfl, b⟩ | ⟨a, b⟩)
        · exact ⟨List.mem_cons_self, by rwa [rx]⟩
        · exact ⟨List.mem_cons_of_mem _ a, by rwa [rl t a, show i + (rk l.toFinset t + 1) = i + 1 + rk l.toFinset t by omega]⟩
    have mm := Nat.mod_lt i hk
    simp only [everyT, ← Nat.dvd_iff_mod_eq_zero, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, List.length_cons]
    split_ifs with c
    · have c' : (i + 1) % k = 0 := Nat.mod_eq_zero_of_dvd c
      have : i % k + 1 = k := by
        have := Nat.add_mod i 1 k
        rcases Nat.lt_or_ge (i % k + 1) k with u | u
        · exfalso
          rcases Nat.lt_or_ge 1 k with v | v
          · rw [Nat.mod_eq_of_lt v, Nat.mod_eq_of_lt u] at this; omega
          · omega
        · omega
      refine ⟨fun t => ?_, ?_, by omega⟩
      · rw [md, List.mem_cons, g1]; simp only [c, and_true]
      · rw [List.length_cons, Nat.succ_mul]; omega
    · have c' : (i + 1) % k ≤ i % k + 1 := by
        rw [Nat.add_mod]; exact (Nat.mod_le _ _).trans (Nat.add_le_add_left (Nat.mod_le _ _) _)
      refine ⟨fun t => ?_, by omega, by omega⟩
      rw [md, g1]; simp only [c, and_false, false_or]

/-- An increasing list is the sorted list of its elements. -/
theorem eq_sort {l : List ℤ} (h : l.Pairwise (· < ·)) (hm : ∀ y, y ∈ l ↔ y ∈ K) : l = K.sort (· ≤ ·) := by
  have p : l.Perm (K.sort (· ≤ ·)) := (List.perm_ext_iff_of_nodup (h.imp fun h => h.ne) (sort_nodup _ _)).2 fun y => by rw [hm, mem_sort]
  exact p.eq_of_pairwise (fun a b _ _ h h' => absurd (h.trans h') (lt_irrefl _)) h (sort_lt K)

/-- **The main cuts**: `O(X/S² + R)` of them. -/
theorem mainT_spec (hR : 1 ≤ R) (hS : 1 ≤ S) (hX : 0 ≤ X) (hn : X ≤ 12 * (R * S ^ 2 : ℕ)) (hr : T.card ≤ R ^ 3) :
    (mainT R S X (T.sort (· ≤ ·))).val = (mainCuts R S X T).sort (· ≤ ·) ∧ (mainCuts R S X T).card ≤ 15 * R ∧ (mainT R S X (T.sort (· ≤ ·))).cost ≤ 50 * R ^ 3 := by
  have hq : (0 : ℤ) < (S : ℤ) ^ 2 := by positivity
  have hR2 : 1 ≤ R ^ 2 := Nat.one_le_pow _ _ hR
  set q : ℤ := (S : ℤ) ^ 2
  set k := (X / q).toNat + 1
  have xq : 0 ≤ X / q := Int.ediv_nonneg hX hq.le
  have xq' : X / q ≤ 12 * R := by
    refine Int.ediv_le_of_le_mul hq (hn.trans (le_of_eq ?_))
    push_cast; ring
  obtain ⟨m1, m2⟩ := multsT_spec q k []
  obtain ⟨e1, e2, e3⟩ := everyT_spec hR2 0 (sort_lt T)
  rw [List.append_nil] at m1
  have ms : (multsT q k []).val.Pairwise (· < ·) := by
    rw [m1, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => mul_lt_mul_of_pos_right (by exact_mod_cast h) hq
  have ml : (multsT q k []).val.length = k := by rw [m1, List.length_map, List.length_range]
  obtain ⟨a1, a2, a3, a4⟩ := insAllT_spec (xs := (everyT (R ^ 2) 0 (T.sort (· ≤ ·))).val) ms
  obtain ⟨b1, b2, b3, b4⟩ := insT_spec X a1
  have ev : (mainT R S X (T.sort (· ≤ ·))).val = (insT X (insAllT (everyT (R ^ 2) 0 (T.sort (· ≤ ·))).val (multsT q k []).val).val).val := by rw [mainT_eq]; simp only [val_bind, q, k]
  have ec : (mainT R S X (T.sort (· ≤ ·))).cost = (multsT q k []).cost + ((everyT (R ^ 2) 0 (T.sort (· ≤ ·))).cost + ((insAllT (everyT (R ^ 2) 0 (T.sort (· ≤ ·))).val (multsT q k []).val).cost +
      (insT X (insAllT (everyT (R ^ 2) 0 (T.sort (· ≤ ·))).val (multsT q k []).val).val).cost)) := by rw [mainT_eq]; simp only [cost_bind, q, k]
  rw [sort_toFinset] at e1
  rw [length_sort] at e2 e3
  rw [Nat.zero_mod, Nat.zero_add] at e2
  have el : (everyT (R ^ 2) 0 (T.sort (· ≤ ·))).val.length ≤ R := by
    refine Nat.le_of_mul_le_mul_right ((e2.trans hr).trans (le_of_eq ?_)) hR2; ring
  have mem : ∀ y, y ∈ (mainT R S X (T.sort (· ≤ ·))).val ↔ y ∈ mainCuts R S X T := fun y => by
    rw [ev, b2, a2, e1, m1, List.mem_map, mem_sort, mem_mainCuts, Nat.zero_add]
    constructor
    · rintro (h | h | ⟨j, hj, rfl⟩)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr h))
      · refine .inr (.inr (.inl ⟨by positivity, ?_, Dvd.intro_left _ rfl⟩))
        rw [List.mem_range] at hj
        calc (j : ℤ) * q ≤ X / q * q := mul_le_mul_of_nonneg_right (by omega) hq.le
          _ ≤ X := Int.ediv_mul_le _ hq.ne'
    · rintro (rfl | h | ⟨h1, h2, j, rfl⟩ | h)
      · exact .inr (.inr ⟨0, List.mem_range.2 (by omega), by simp⟩)
      · exact .inl h
      · have j0 : 0 ≤ j := by by_contra hj; nlinarith
        refine .inr (.inr ⟨j.toNat, List.mem_range.2 ?_, by rw [Int.toNat_of_nonneg j0, mul_comm]⟩)
        have : j ≤ X / q := (Int.le_ediv_iff_mul_le hq).2 (by rw [mul_comm]; exact h2)
        omega
      · exact .inr (.inl h)
  have es := eq_sort (ev ▸ b1) mem
  refine ⟨es, ?_, ?_⟩
  · rw [← length_sort (· ≤ ·), ← es, ev]; omega
  · rw [ec]
    have R23 : R ^ 2 ≤ R ^ 3 := Nat.pow_le_pow_right hR (by norm_num)
    have R13 : R ≤ R ^ 2 := by nlinarith
    have t : (everyT (R ^ 2) 0 (T.sort (· ≤ ·))).val.length * ((everyT (R ^ 2) 0 (T.sort (· ≤ ·))).val.length + (multsT q k []).val.length + 2) ≤ R * (17 * R) := Nat.mul_le_mul el (by omega)
    have t' : R * (17 * R) = 17 * R ^ 2 := by ring
    omega

end RangeLIS.PaperText.Below
