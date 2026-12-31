import RangeLIS.PaperText.CTimeFind

/-! # Time, 25: a whole local event on the stored copy (`thm:block`, the part about `Local`)

`Local`: put `k*` into `𝒦` (step 1, if it is new), change the scores (step 2), find the interval of change. `localS_spec`: if the stored copy is right before the event, then it is
right after it, the returned interval is `{z : f̂(z) changes}`, and the steps are `O((Q+1) log M · λ²(λ+τ) · (B + N + M/S + S))`: "`Õ(S+M/S)`". -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q τ b1 lam B N : ℕ} {b2 : ℕ → ℕ → ℕ} {C : View Q} {K0 : Finset ℕ} {ag ag1 ag2 : ℕ} {c : ℕ × ℕ} {P' : Finset (ℕ × ℕ)}

/-- **`Local`** on the stored copy `G`. `new`: `k*` is not in `𝒦`. `up`: the point `c` appears. `N` is the cap for the rounds of the walk. The result is the new copy and the interval. -/
def localS {S M Y : ℕ} (Sc : Scores S M Y τ b1 b2) (rf : ℕ → Steps ℤ) (N : ℕ) (c : ℕ × ℕ) (new up : Bool) (G : List (Array (Win Q Sc.σ1 Sc.σ2))) :
    Steps (List (Array (Win Q Sc.σ1 Sc.σ2)) × Option (ℕ × ℕ)) := do
  let G1 ← (if new then keyCopy Sc.rt Sc.ra rf c.2 G else pure G)
  let G2 ← locCopy Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c G1
  let Gl := if up then G1 else G2
  let Gu := if up then G2 else G1
  let I ← findJ Sc.rb (probeS Sc.rt Sc.ra Sc.rb rf Gl) (probeS Sc.rt Sc.ra Sc.rb rf Gu) Gl G2 S Y c.2 N
  return (G2, I)

theorem IsCopy.congrK {Sc : Scores C.S C.M C.Y τ b1 b2} {G : List (Array (Win Q Sc.σ1 Sc.σ2))} {K' : Finset ℕ} (h : IsCopy C Sc ag K0 lam G) (e : C.K = K') :
    IsCopy { C with K := K' } Sc ag K0 lam G := by subst e; exact h

theorem IsCopy.congrP {Sc : Scores C.S C.M C.Y τ b1 b2} {G : List (Array (Win Q Sc.σ1 Sc.σ2))} (h : IsCopy C Sc ag K0 lam G) (e : C.P = P') : IsCopy (C.pts P') Sc ag K0 lam G := by
  subst e; exact h

/-- What is known at a local event, before step 1. -/
structure EventOk (C : View Q) (K0 : Finset ℕ) (P' : Finset (ℕ × ℕ)) (c : ℕ × ℕ) (new up : Bool) (N : ℕ) : Prop where
  old : IsView C
  next : IsView ((C.key c.2).pts P')
  dir : if up then c ∉ C.P ∧ P' = insert c C.P else c ∉ P' ∧ C.P = insert c P'
  new : new = true ↔ c.2 ∉ C.K
  age : #(C.P \ C.P0) ≤ C.S
  age' : #(P' \ C.P0) ≤ C.S
  keys : #(insert c.2 C.K \ K0) ≤ C.S
  cov : Covered C.S C.M C.Y C.P0 C.χ C.P
  cov' : Covered C.S C.M C.Y C.P0 C.χ P'
  cap : cap C ≤ N

/-- Step 1 and step 2: two right copies with the same rows, one for each state, with their steps. -/
theorem local_copies {Sc : Scores C.S C.M C.Y τ b1 b2} {new up : Bool} (h : EventOk C K0 P' c new up N) {G : List (Array (Win Q Sc.σ1 Sc.σ2))} (hG : IsCopy C Sc ag K0 lam G) {rf : ℕ → Steps ℤ} (hrf : RdF C rf τ) (hag : ag < C.S)
    (hl : 1 ≤ lam) (hlam : C.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B) (hB : ∀ D r, IsScale C.S C.M D → 2 * C.S ≤ D → r * D ≤ C.M → b2 D r ≤ B) :
    let G1 := if new then keyCopy Sc.rt Sc.ra rf c.2 G else pure G
    let G2 := locCopy Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c G1.val
    IsCopy (C.key c.2) Sc ag K0 lam G1.val ∧ IsCopy ((C.key c.2).pts P') Sc (ag+1) K0 lam G2.val ∧
    (∀ a ∈ G2.val, ∃ D, IsScale C.S C.M D ∧ IsRow' (C.key c.2) Sc ag K0 lam P' c.2 D a) ∧
    G1.cost + G2.cost ≤ 3140 * ((Q + 1) * ((B + C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) * (Nat.log 2 C.M + 1)) := by
  dsimp only
  have hC := h.old
  have hCk := hC.key c.2
  have keys0 : #(C.K \ K0) ≤ C.S := (card_le_card fun _ hx => mem_sdiff.2 ⟨mem_insert_of_mem (mem_sdiff.1 hx).1, (mem_sdiff.1 hx).2⟩).trans h.keys
  have tog : Toggle c C.P P' := by
    have := h.dir; cases up with
    | true => exact Or.inl this
    | false => exact Or.inr this
  have a1 : IsCopy (C.key c.2) Sc ag K0 lam (if new then keyCopy Sc.rt Sc.ra rf c.2 G else pure G).val ∧ (if new then keyCopy Sc.rt Sc.ra rf c.2 G else pure G).cost ≤
      729 * ((Q + 1) * ((B + C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) * (Nat.log 2 C.M + 1)) := by
    cases hn : new with
    | true =>
      rw [ite_eq_left rfl]
      obtain ⟨u1, u2⟩ := keyCopy_spec (k := c.2) hC hG keys0 hrf hl hlam
      refine ⟨u1, u2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_))))⟩
      generalize C.M / C.S = g; omega
    | false =>
      have hk' : c.2 ∈ C.K := by by_contra hc; have := h.new.2 hc; rw [hn] at this; exact Bool.false_ne_true this
      rw [ite_eq_right Bool.false_ne_true]; exact ⟨hG.congrK (insert_eq_of_mem hk').symm, Nat.zero_le _⟩
  generalize (if new then keyCopy Sc.rt Sc.ra rf c.2 G else pure G) = G1 at *
  obtain ⟨v1, v2, v3⟩ := locCopy_spec (C := C.key c.2) (B := B) (P' := P') (c := c) (rf := rf) ⟨hCk, h.next, tog, h.age, h.age', h.keys⟩ a1.1 hrf hag hl hlam hB1 hB
  refine ⟨a1.1, v1, v2, ?_⟩
  have := a1.2
  change (locCopy Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c G1.val).cost ≤ 2411 * ((Q + 1) * ((B + C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) * (Nat.log 2 C.M + 1)) at v3
  omega

/-- **A local event on the stored copy** (`thm:block`, `Local`): the invariant, the interval, and the steps. -/
theorem localS_spec {Sc : Scores C.S C.M C.Y τ b1 b2} {new up : Bool} (h : EventOk C K0 P' c new up N) {G : List (Array (Win Q Sc.σ1 Sc.σ2))} (hG : IsCopy C Sc ag K0 lam G) {rf : ℕ → Steps ℤ} (hrf : RdF C rf τ) (hag : ag < C.S)
    (hl : 1 ≤ lam) (hlam : C.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B) (hB : ∀ D r, IsScale C.S C.M D → 2 * C.S ≤ D → r * D ≤ C.M → b2 D r ≤ B) :
    IsCopy ((C.key c.2).pts P') Sc (ag+1) K0 lam (localS Sc rf N c new up G).val.1 ∧
    (∀ a b, (localS Sc rf N c new up G).val.2 = some (a, b) → a ≤ b ∧ b ≤ C.Y) ∧
    (∀ z ≤ C.Y, InI (localS Sc rf N c new up G).val.2 z ↔ fo C.M P' C.f z ≠ fo C.M C.P C.f z) ∧
    (localS Sc rf N c new up G).cost ≤ 12200 * ((Q + 1) * (Nat.log 2 C.M + 1) * (lam ^ 2 * (lam + 2 * τ)) * (B + N + C.M / C.S + C.S + 2)) := by
  have hC := h.old
  have hCk := hC.key c.2
  obtain ⟨c1, c2, c3, c4⟩ := local_copies (B := B) h hG hrf hag hl hlam hB1 hB
  unfold localS
  simp only [val_bind, cost_bind, val_pure, cost_pure, add_zero]
  generalize (if new then keyCopy Sc.rt Sc.ra rf c.2 G else pure G) = G1 at *
  generalize locCopy Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c G1.val = G2 at *
  have fin : ∀ r : Steps (Option (ℕ × ℕ)), r.cost ≤ 4500 * ((b1 + N + 1) * ((lam + 1) * ((Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1)))) →
      G1.cost + (G2.cost + r.cost) ≤ 12200 * ((Q + 1) * (Nat.log 2 C.M + 1) * (lam ^ 2 * (lam + 2 * τ)) * (B + N + C.M / C.S + C.S + 2)) := fun r hr => by
    generalize C.M / C.S = g at *
    generalize Nat.log 2 C.M + 1 = L at *
    have p1 : lam + 1 ≤ 2 * lam ^ 2 := by nlinarith
    have m1 : (b1 + N + 1) * ((lam + 1) * ((Q + 1) * (lam + 2 * τ) * L)) ≤ (B + N + g + C.S + 2) * ((2 * lam ^ 2) * ((Q + 1) * (lam + 2 * τ) * L)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ p1)
    have m2 : (B + N + g + C.S + 2) * ((2 * lam ^ 2) * ((Q + 1) * (lam + 2 * τ) * L)) = 2 * ((Q + 1) * L * (lam ^ 2 * (lam + 2 * τ)) * (B + N + g + C.S + 2)) := by ring
    have m3 : (Q + 1) * ((B + g + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) * L ≤ (Q + 1) * ((B + N + g + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) * L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
    have m4 : (Q + 1) * ((B + N + g + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) * L = (Q + 1) * L * (lam ^ 2 * (lam + 2 * τ)) * (B + N + g + C.S + 2) := by ring
    rw [m2] at m1; rw [m4] at m3
    omega
  have conv : ∀ {Pl : Finset (ℕ × ℕ)}, (∀ x, x ∈ C.P ∪ P' ↔ x ∈ insert c Pl) → C.P ∩ P' = Pl → (∀ W R I, F2b C.M C.P P' W R I → F2b C.M Pl (insert c Pl) W R I) →
      KeptN ((C.key c.2).pts Pl) c b1 G2.val := fun {Pl} h1 h2 h3 a ha i hi k1 k2 => by
    obtain ⟨D, -, hr⟩ := c3 a ha
    have := hr.kept i hi k1 k2
    rcases hB' : a[i]!.B with ⟨t, s, bs⟩ | l <;> rw [hB'] at this
    · have e : C.P ∪ P' = insert c Pl := Finset.ext h1
      change F1b C.M (C.P ∪ P') (C.P ∩ P') _ _ _ ∧ _ at this
      rw [e, h2] at this; exact this
    · exact fun e he => h3 _ _ _ (this e he)
  have hdir := h.dir
  cases up with
  | true =>
    rw [ite_eq_left rfl] at hdir ⊢
    obtain ⟨hc, e⟩ := hdir
    subst e
    have pair : IsPair (C.key c.2) c := ⟨hCk, h.next, hc, h.cov, h.cov'⟩
    have kept := conv (Pl := C.P) (fun x => by simp only [mem_union, mem_insert]; tauto) (inter_eq_left.2 (subset_insert _ _)) fun _ _ _ h => h
    obtain ⟨r1, r2, r3⟩ := findJ_spec (N := N) pair (PN := insert c C.P) h.next c1 c2 c2 kept hrf hl hlam h.cap
    refine ⟨c2, r1, fun z hz => (r2 z hz).trans ?_, fin _ r3⟩
    have := fo_insert (M := C.M) (P := C.P) (c := c) (f := C.f) z
    change fo C.M C.P C.f z < fo C.M (insert c C.P) C.f z ↔ _; omega
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at hdir ⊢
    obtain ⟨hc, e⟩ := hdir
    have e1 : ((C.key c.2).pts P').add c = C.key c.2 := by unfold View.add View.pts View.key; dsimp only; rw [← e]
    have pair : IsPair ((C.key c.2).pts P') c := ⟨h.next, by rw [e1]; exact hCk, hc, h.cov', by have := h.cov; rw [e] at this; exact this⟩
    have kept := conv (Pl := P') (fun x => by rw [e]; simp only [mem_union, mem_insert]; tauto) (by rw [e]; exact inter_eq_right.2 (subset_insert _ _)) fun W R I h => by
      rw [e] at h; exact ⟨h.1, fun i hi z z1 z2 => ne_comm.trans (h.2 i hi z z1 z2)⟩
    obtain ⟨r1, r2, r3⟩ := findJ_spec (N := N) pair (PN := P') h.next c2 (IsCopy.congrP (C := C.key c.2) c1 e) c2 kept hrf hl hlam h.cap
    refine ⟨c2, r1, fun z hz => (r2 z hz).trans ?_, fin _ r3⟩
    have := fo_insert (M := C.M) (P := P') (c := c) (f := C.f) z
    rw [e]
    change fo C.M P' C.f z < fo C.M (insert c P') C.f z ↔ _; omega

end RangeLIS.PaperText.Cube
