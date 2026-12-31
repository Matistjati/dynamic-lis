import RangeLIS.Short.AlongColumn

/-!
# The short proof, §11.4: one column (lem:one-column), the program is right, and its time

`Column`: what lem:one-column assumes, for a structure that is already built (`pick`).  `oneCol_spec`: the answers and the time, without rounding.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)

/-- Sites `h₀ … h₁`, pivots `r₀ … r₁`, ends `c₀ … c₁`, one fixed end `z`; old legs `A`, `C`, present legs `A'`, `C'`. `κ`, `φ`, `ρ`: the price of the services and the number of their flags; `c`: the time of a question to the old structure. -/
structure Column (h₀ h₁ r₀ r₁ c₀ c₁ z : ℤ) (A A' C C' : Mat) (QA QC : Screen) (pick : ℤ → ℤ → ℤ → Steps (ℤ × ℤ)) (e κ φ ρ c : ℕ) : Prop where
  rows : r₀ ≤ r₁
  col : c₀ ≤ z ∧ z ≤ c₁
  new : Rising (full h₀ h₁ r₀ r₁) A'
  qa : QA.Good (full h₀ h₁ r₀ r₁) (fun x p => A' x p - A x p) κ φ ρ
  qc : QC.Good (full r₀ r₁ c₀ c₁) (fun p j => C' p j - C p j) κ φ ρ
  pick : ∀ x, h₀ ≤ x → x ≤ h₁ → Picks (pick x) (fun p => A x p + C p z) c r₀ r₁
  deep : 2 * (r₁ - r₀) + 2 ≤ 2 ^ e

/-- **The answer of lem:one-column** for the site `x`: "the largest `A(x,p) + C(p,z)` over all `p`, and the least `p` where it is attained", in the present state. -/
def Answer (r₀ r₁ z : ℤ) (A' C' : Mat) (x : ℤ) (u : ℤ × ℤ) : Prop :=
  High.First r₀ r₁ (fun p => A' x p + C' p z) u.2 ∧ u.1 = A' x u.2 + C' u.2 z

section
variable {h₀ h₁ r₀ r₁ c₀ c₁ z : ℤ} {A A' C C' : Mat} {QA QC : Screen} {pick : ℤ → ℤ → ℤ → Steps (ℤ × ℤ)} {e κ φ ρ c : ℕ}

/-- "The least best pivots do not decrease with `j`." -/
theorem first_up (h : Rising (full h₀ h₁ r₀ r₁) A') {x y s t : ℤ} (hx : h₀ ≤ x) (hxy : x ≤ y) (hy : y ≤ h₁) (a : High.First r₀ r₁ (fun p => A' x p + C' p z) s)
    (b : High.First r₀ r₁ (fun p => A' y p + C' p z) t) : s ≤ t := by
  by_contra k
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := a
  obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := b
  have m := rising_full.1 h x y t s hx hxy hy t1 (by omega) s2
  have m1 := t3 s s1 s2
  simp only at m1
  exact k (s4 t ⟨⟨t1, t2⟩, fun u u1 u2 => by have := s3 u u1 u2; simp only at this ⊢; omega⟩)

/-- The present intervals of requests: in order, short, and with the least best pivots inside. -/
structure ColInv (h₀ h₁ r₀ r₁ z : ℤ) (A' C' : Mat) (X : Array ℤ) (N d : ℕ) (L : List Ask) : Prop where
  names : ∀ t ∈ L, t.a ≤ t.b ∧ t.b < X.size
  rows : ∀ t ∈ L, r₀ ≤ t.l ∧ t.l ≤ t.r ∧ t.r ≤ r₁
  inside : ∀ t ∈ L, ∀ j, t.a ≤ j → j ≤ t.b → ∀ s, High.First r₀ r₁ (fun p => A' (X.getD j 0) p + C' p z) s → t.l ≤ s ∧ s ≤ t.r
  short : ∀ t ∈ L, 2 * (t.b - t.a) + 2 ≤ 2 ^ d
  ord : L.Pairwise fun t t' => t.b < t'.a ∧ t.r ≤ t'.l
  size : (L.map fun t => t.b + 1 - t.a).sum ≤ N

/-- The answers of an interval of requests. -/
def AskOk (r₀ r₁ z : ℤ) (A' C' : Mat) (X : Array ℤ) (t : Ask) (B : List (ℤ × ℤ)) : Prop :=
  List.Forall₂ (fun j u => Answer r₀ r₁ z A' C' (X.getD j 0) u) (List.range' t.a (t.b + 1 - t.a)) B

theorem length_le_sum : ∀ (L : List Ask), (∀ t ∈ L, t.a ≤ t.b) → L.length ≤ (L.map fun t => t.b + 1 - t.a).sum
  | [], _ => le_rfl
  | t :: L, h => by
    have := length_le_sum L fun t ht => h t (List.mem_cons_of_mem _ ht)
    have := h t List.mem_cons_self
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem ColInv.length {X : Array ℤ} {N d : ℕ} {L : List Ask} (H : ColInv h₀ h₁ r₀ r₁ z A' C' X N d L) : L.length ≤ N :=
  (length_le_sum L fun t ht => (H.names t ht).1).trans H.size

theorem Ask.mid_mem {t : Ask} (h : t.a ≤ t.b) : t.a ≤ t.mid ∧ t.mid ≤ t.b := by unfold Ask.mid; omega

/-- The price of one depth for at most `N` intervals. -/
def colC (N e κ φ ρ c : ℕ) : ℕ := linesC e N (κ + 1) φ ρ + linesC e N κ φ ρ + (c + 2) * (2 * (e * (N + 2 * φ))) + 4 * N + 3

theorem linesC_mono {e N N' κ φ ρ : ℕ} (h : N ≤ N') : linesC e N κ φ ρ ≤ linesC e N' κ φ ρ := by unfold linesC; gcongr

variable (K : Column h₀ h₁ r₀ r₁ c₀ c₁ z A A' C C' QA QC pick e κ φ ρ c) {X : Array ℤ} (hX : ∀ j, j < X.size → h₀ ≤ X.getD j 0 ∧ X.getD j 0 ≤ h₁)
  (up : ∀ i j, i ≤ j → j < X.size → X.getD i 0 ≤ X.getD j 0)
include K hX up

theorem col_step {N d : ℕ} {L : List Ask} (H : ColInv h₀ h₁ r₀ r₁ z A' C' X N (d + 1) L) :
    (List.Forall₂ (Fits (AskOk r₀ r₁ z A' C' X) fun _ => appendL) L (colStep QA QC pick z e X L).val ∧ ColInv h₀ h₁ r₀ r₁ z A' C' X N d (kids (colStep QA QC pick z e X L).val)) ∧
      ((colStep QA QC pick z e X L).cost ≤ colC N e κ φ ρ c ∧ (colStep QA QC pick z e X L).val.length ≤ N ∧ own (colStep QA QC pick z e X L).val ≤ N) := by
  have site : ∀ t ∈ L, h₀ ≤ X.getD t.mid 0 ∧ X.getD t.mid 0 ≤ h₁ := fun t ht => hX _ (by have := H.names t ht; have := Ask.mid_mem this.1; omega)
  have len := H.length
  obtain ⟨a1, a2, a3⟩ := linesT_spec (turn_good K.qa) (d := e) (L := L.map fun t : Ask => (⟨t.l, t.r, X.getD t.mid 0⟩ : Line)) (fun s hs => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      have rw := H.rows t ht
      have := site t ht
      refine ⟨⟨rw.2.1, le_rfl⟩, fun p x f => ?_⟩
      simp only [Box.Has, Line.box] at f
      exact feas_full.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩) (fun s hs => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      have := H.rows t ht
      have := K.deep
      simp only; omega) (by
      unfold Ordered; rw [List.map_map]
      refine List.pairwise_map.2 (H.ord.imp_of_mem fun {t t'} ht ht' h => ⟨h.2, ?_⟩)
      have := H.names t ht
      have := H.names t' ht'
      have := Ask.mid_mem (H.names t ht).1
      have := Ask.mid_mem (H.names t' ht').1
      exact up _ _ (by omega) (by omega))
  obtain ⟨b1, b2, b3⟩ := linesT_spec K.qc (d := e) (L := L.map fun t : Ask => (⟨t.l, t.r, z⟩ : Line)) (fun s hs => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      have := H.rows t ht
      have := K.col
      refine ⟨⟨by simp only [Line.box]; omega, le_rfl⟩, fun p x f => ?_⟩
      simp only [Box.Has, Line.box] at f
      exact feas_full.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩) (fun s hs => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      have := H.rows t ht
      have := K.deep
      simp only; omega) (by
      unfold Ordered; rw [List.map_map]
      exact List.pairwise_map.2 (H.ord.imp fun h => ⟨h.2, le_rfl⟩))
  obtain ⟨m1, m2⟩ := askTurn_spec (pick := pick) (X := X) (G := fun j p => A (X.getD j 0) p + C p z) (DA := fun j p => A' (X.getD j 0) p - A (X.getD j 0) p) (DC := fun _ p => C' p z - C p z) (c := c)
    (L := L) (fun t ht => ⟨(H.rows t ht).2.1, fun u v h1 h2 h3 => K.pick _ (site t ht).1 (site t ht).2 u v ((H.rows t ht).1.trans h1) h2 (h3.trans (H.rows t ht).2.2)⟩)
    (List.forall₂_map_left_iff.1 a1) (List.forall₂_map_left_iff.1 b1)
  rw [List.length_map] at a2 a3 b2 b3
  have val : (colStep QA QC pick z e X L).val = (askTurnT pick X L (linesT QA.turn e (L.map fun t : Ask => (⟨t.l, t.r, X.getD t.mid 0⟩ : Line))).val (linesT QC e (L.map fun t : Ask => (⟨t.l, t.r, z⟩ : Line))).val).val := by
    simp only [colStep, val_bind, val_mapL]
  -- the answer of the middle is the answer for all rows
  have mid : List.Forall₂ (fun t T => t ∈ L ∧ ∃ u, T = t.turn u ∧ Answer r₀ r₁ z A' C' (X.getD t.mid 0) u) L (colStep QA QC pick z e X L).val := by
    rw [val]
    refine (forall₂_mem m1).imp fun t T ⟨ht, u, e1, e2, e3⟩ => ⟨ht, u, e1, ?_⟩
    have e2 : High.First t.l t.r (fun p => A' (X.getD t.mid 0) p + C' p z) u.2 := e2.congr fun p _ _ => by ring
    obtain ⟨s, hs⟩ := High.exists_first K.rows fun p => A' (X.getD t.mid 0) p + C' p z
    have q := Ask.mid_mem (H.names t ht).1
    have i := H.inside t ht _ q.1 q.2 s hs
    have r := H.rows t ht
    have : High.First t.l t.r (fun p => A' (X.getD t.mid 0) p + C' p z) s :=
      ⟨⟨i, fun y y1 y2 => hs.1.2 y (r.1.trans y1) (y2.trans r.2.2)⟩, fun y hy => hs.2 y ⟨⟨r.1.trans hy.1.1, hy.1.2.trans r.2.2⟩, fun w w1 w2 => (hs.1.2 w w1 w2).trans (hy.2 s i.1 i.2)⟩⟩
    have eq := e2.unique this
    refine ⟨eq ▸ hs, ?_⟩
    rw [e3]; ring
  have len2 := mid.length_eq
  have split : ∀ x y g, Turn.split x y g ∈ (colStep QA QC pick z e X L).val → ∃ t ∈ L, ∃ u, t.a < t.b ∧ x = ⟨t.a, t.mid, t.l, u⟩ ∧ y = ⟨t.mid + 1, t.b, u, t.r⟩ ∧
      High.First r₀ r₁ (fun p => A' (X.getD t.mid 0) p + C' p z) u := by
    intro x y g h
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 h
    obtain ⟨ht, u, e1, e2, e3⟩ := mid.get (i := i) (by omega) hi
    simp only [List.get_eq_getElem] at ht e1 e2
    rw [he] at e1
    unfold Ask.turn at e1
    split_ifs at e1 with k
    obtain ⟨rfl, rfl, -⟩ := Turn.split.inj e1
    exact ⟨_, ht, u.2, by have := (H.names _ ht).1; omega, rfl, rfl, e2⟩
  have cut : ∀ t ∈ L, ∀ u, High.First r₀ r₁ (fun p => A' (X.getD t.mid 0) p + C' p z) u → t.l ≤ u ∧ u ≤ t.r := fun t ht u hu =>
    H.inside t ht _ (Ask.mid_mem (H.names t ht).1).1 (Ask.mid_mem (H.names t ht).1).2 u hu
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- the answers are put together
    refine mid.imp fun {t T} h => ?_
    obtain ⟨ht, u, e1, e2⟩ := h
    have nm := H.names t ht
    rw [e1]; unfold Ask.turn
    split_ifs with k
    · have q : t.mid = t.a := by unfold Ask.mid; omega
      rw [q] at e2
      simp only [Fits, AskOk, k, Nat.add_sub_cancel_left, List.range'_one]
      exact List.Forall₂.cons (k ▸ e2) List.Forall₂.nil
    · intro b b' hb hb'
      have m := Ask.mid_mem nm.1
      simp only [AskOk, val_appendL] at hb hb' ⊢
      have r : List.range' t.a (t.b + 1 - t.a) = List.range' t.a (t.mid + 1 - t.a) ++ List.range' (t.mid + 1) (t.b + 1 - (t.mid + 1)) := by
        have := List.range'_append_1 (s := t.a) (m := t.mid + 1 - t.a) (n := t.b + 1 - (t.mid + 1))
        rw [show t.a + (t.mid + 1 - t.a) = t.mid + 1 by omega, show t.mid + 1 - t.a + (t.b + 1 - (t.mid + 1)) = t.b + 1 - t.a by omega] at this
        exact this.symm
      rw [r]
      exact List.rel_append hb hb'
  · refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, kids_pairwise H.ord (mid.imp fun {t T} h => ?_), ?_⟩
    · obtain ⟨x, y, g, h1, h2⟩ := mem_kids hw
      obtain ⟨t, ht, u, lt, rfl, rfl, hu⟩ := split x y g h1
      have := H.names t ht
      rcases h2 with rfl | rfl <;> simp only [Ask.mid] <;> omega
    · obtain ⟨x, y, g, h1, h2⟩ := mem_kids hw
      obtain ⟨t, ht, u, lt, rfl, rfl, hu⟩ := split x y g h1
      have := H.rows t ht
      have := cut t ht u hu
      rcases h2 with rfl | rfl <;> simp only <;> omega
    · obtain ⟨x, y, g, h1, h2⟩ := mem_kids hw
      obtain ⟨t, ht, u, lt, rfl, rfl, hu⟩ := split x y g h1
      have nm := H.names t ht
      have m := Ask.mid_mem nm.1
      rcases h2 with rfl | rfl <;> intro j j1 j2 s hs <;> simp only at j1 j2 ⊢
      · exact ⟨(H.inside t ht j j1 (by omega) s hs).1, first_up K.new (hX j (by omega)).1 (up _ _ j2 (by omega)) (hX _ (by omega)).2 hs hu⟩
      · exact ⟨first_up K.new (hX t.mid (by omega)).1 (up _ _ (by omega) (by omega)) (hX j (by omega)).2 hu hs, (H.inside t ht j (by omega) j2 s hs).2⟩
    · obtain ⟨x, y, g, h1, h2⟩ := mem_kids hw
      obtain ⟨t, ht, u, lt, rfl, rfl, hu⟩ := split x y g h1
      have := H.short t ht
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have : d = 0 ∨ 2 ∣ 2 ^ d := by rcases d with _ | d; exacts [Or.inl rfl, Or.inr ⟨2 ^ d, by ring⟩]
      have : d = 0 → 2 ^ d = 1 := fun h => by rw [h]; rfl
      rcases h2 with rfl | rfl <;> simp only [Ask.mid] <;> omega
    · obtain ⟨ht, u, e1, e2⟩ := h
      intro x y g e3
      unfold Ask.turn at e1
      split_ifs at e1 with k
      · rw [e1] at e3; cases e3
      rw [e1] at e3
      obtain ⟨rfl, rfl, -⟩ := Turn.split.inj e3
      have nm := H.names t ht
      have m := Ask.mid_mem nm.1
      have r := H.rows t ht
      have q := cut t ht u.2 e2.1
      simp only
      exact ⟨⟨by omega, le_rfl⟩, fun w h => ⟨⟨h.1, h.2⟩, by omega, by omega⟩, fun w h => ⟨⟨by omega, by omega⟩, h.1, h.2⟩⟩
    · -- the sizes
      have key : ∀ {L : List Ask} {R : List (Turn Ask (List (ℤ × ℤ)) Unit)}, List.Forall₂ (fun t T => t.a ≤ t.b ∧ ∃ u, T = t.turn u) L R →
          ((kids R).map fun t => t.b + 1 - t.a).sum ≤ (L.map fun t => t.b + 1 - t.a).sum := by
        intro L R h
        induction h with
        | nil => simp [kids]
        | @cons t T L R h _ ih =>
          obtain ⟨le, u, rfl⟩ := h
          have m := Ask.mid_mem le
          unfold Ask.turn
          split_ifs with k
          · simp only [kids, List.map_cons, List.sum_cons]; omega
          · simp only [kids, List.map_cons, List.sum_cons]; omega
      exact (key (mid.imp fun t T ⟨ht, u, e1, _⟩ => ⟨(H.names t ht).1, u, e1⟩)).trans H.size
  · simp only [colStep, val_bind, cost_bind, val_mapL, cost_mapL]
    have l1 := a3.trans (linesC_mono len)
    have l2 := b3.trans (linesC_mono len)
    have g1 : e * (L.length + 2 * φ) ≤ e * (N + 2 * φ) := Nat.mul_le_mul_left _ (by omega)
    have g2 := Nat.mul_le_mul_left (c + 2) (show _ + _ ≤ 2 * (e * (N + 2 * φ)) by have := Nat.add_le_add (a2.trans g1) (b2.trans g1); rw [← two_mul] at this; exact this)
    unfold colC
    omega
  · omega
  · refine (own_le_length _ 1 fun T hT b hb => ?_).trans (by omega)
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hT
    obtain ⟨ht, u, e1, -⟩ := mid.get (i := i) (by omega) hi
    simp only [List.get_eq_getElem] at e1
    rw [he, hb] at e1
    unfold Ask.turn at e1
    split_ifs at e1
    rw [Turn.done.inj e1]; rfl

end

/-- **lem:one-column, the requests**, from an old structure that answers in `c` steps. -/
theorem oneCol_spec {h₀ h₁ r₀ r₁ c₀ c₁ z : ℤ} {A A' C C' : Mat} {QA QC : Screen} {pick : ℤ → ℤ → ℤ → Steps (ℤ × ℤ)} {e κ φ ρ c : ℕ} (K : Column h₀ h₁ r₀ r₁ c₀ c₁ z A A' C C' QA QC pick e κ φ ρ c)
    {xs : List ℤ} {d : ℕ} (hx : ∀ x ∈ xs, h₀ ≤ x ∧ x ≤ h₁) (up : xs.Pairwise (· ≤ ·)) (hd : 2 * xs.length ≤ 2 ^ d) :
    List.Forall₂ (Answer r₀ r₁ z A' C') xs (oneColT QA QC pick r₀ r₁ z d e xs).val ∧
      (oneColT QA QC pick r₀ r₁ z d e xs).cost ≤ d * (colC xs.length e κ φ ρ c + 3 * xs.length + 3) + d * d * xs.length + xs.length + 3 := by
  have sz : xs.toArray.size = xs.length := by simp
  have gt : ∀ j (h : j < xs.length), xs.toArray.getD j 0 = xs[j] := fun j h => by simp [Array.getD, h]
  unfold oneColT
  simp only [val_bind, cost_bind, val_toArrayL, cost_toArrayL, cost_tick, val_ite, cost_ite, sz]
  split_ifs with k
  · rw [List.length_eq_zero_iff.1 k]
    exact ⟨List.Forall₂.nil, by simp⟩
  have hX : ∀ j, j < xs.toArray.size → h₀ ≤ xs.toArray.getD j 0 ∧ xs.toArray.getD j 0 ≤ h₁ := fun j h => by
    rw [sz] at h; rw [gt j h]; exact hx _ (List.getElem_mem h)
  have mono : ∀ i j, i ≤ j → j < xs.toArray.size → xs.toArray.getD i 0 ≤ xs.toArray.getD j 0 := fun i j h h' => by
    rw [sz] at h'
    rw [gt i (by omega), gt j h']
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact List.pairwise_iff_getElem.1 up i j _ _ h
  have start : ColInv h₀ h₁ r₀ r₁ z A' C' xs.toArray xs.length d [⟨0, xs.length - 1, r₀, r₁⟩] :=
    ⟨fun t ht => by rw [List.mem_singleton.1 ht]; simp only [sz]; omega, fun t ht => by rw [List.mem_singleton.1 ht]; exact ⟨le_rfl, K.rows, le_rfl⟩,
      fun t ht j _ _ s hs => by rw [List.mem_singleton.1 ht]; exact hs.1.1, fun t ht => by rw [List.mem_singleton.1 ht]; simp only; omega, List.pairwise_singleton _ _, by simp; omega⟩
  have ok := batch_ok (turn := colStep QA QC pick z e xs.toArray) (glue := fun _ => appendL) (Ok := AskOk r₀ r₁ z A' C' xs.toArray) (Inv := ColInv h₀ h₁ r₀ r₁ z A' C' xs.toArray xs.length)
    (fun M h => by
      match M, h with
      | [], _ => rfl
      | t :: M, h => have := h.short t List.mem_cons_self; rw [pow_zero] at this; omega) (fun d M _ h => (col_step K hX mono h).1) d _ start
  have price := (batch_cost (turn := colStep QA QC pick z e xs.toArray) (Inv := ColInv h₀ h₁ r₀ r₁ z A' C' xs.toArray xs.length) (C := colC xs.length e κ φ ρ c) (N := xs.length) (Z := xs.length)
    (fun d M _ h => ⟨(col_step K hX mono h).2, (col_step K hX mono h).1.2⟩) d _ start).2
  simp only [val_pure, cost_pure]
  refine ⟨?_, by omega⟩
  generalize (batchT (colStep QA QC pick z e xs.toArray) (fun _ => appendL) d [⟨0, xs.length - 1, r₀, r₁⟩]).val = Z at ok
  obtain _ | ⟨a, b⟩ := ok
  simp only [AskOk, Nat.sub_zero, show xs.length - 1 + 1 = xs.length by omega] at a
  have e : xs = (List.range' 0 xs.length).map fun j => xs.toArray.getD j 0 := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range', gt _ (by omega)]; simp
  simp only [List.headD_cons]
  conv => lhs; rw [e]
  exact List.forall₂_map_left_iff.2 a

end RangeLIS.Short
