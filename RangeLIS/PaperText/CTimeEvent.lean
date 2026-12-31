import RangeLIS.PaperText.CTimeLoop

/-! # Time, 28: the procedure `Event` on the stored state: the program, and its local event

`eventT` is `Event` of §"The chain of blocks", line by line: change the array, `Local` in the block of the position, the loop, and the build of a new copy after `⌊S/2⌋` local
events. `event_ok`: the point that the program computes from the array is the point that appears or disappears, and all hypotheses of `localS_spec` are true for it. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {c : Par} {Q τ b1 lam β : ℕ} {b2 : ℕ → ℕ → ℕ} {A : Arr} {χ : Fin Q → ℕ}

/-- The stored array: cell `h` for the position `h`; cell `0` is not used. -/
def Cells (c : Par) (A : Arr) (a : Array (Option ℤ)) : Prop := a.size = c.n + 1 ∧ ∀ h, 1 ≤ h → h ≤ c.n → a[h]! = A h

/-- **Black box: the build of a copy.** From the array and the tree of the tails before block `k` it makes all trees and structures of a new copy, and the search tree of its keys, in at most
`β` steps. In the text `β = Õ(M)`: "each block is built in `Õ(M)` time". -/
structure Builder (c : Par) (Q : ℕ) (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) (lam β : ℕ) where
  build : (Fin Q → ℕ) → Array (Option ℤ) → ℕ → Dc.δ → Steps (Cp Q Sc × Dc.δ)
  ok : ∀ {χ : Fin Q → ℕ} {A : Arr} {a k t}, Small c.n c.U A → Cells c A a → 1 ≤ k → k ≤ c.n' → Dc.rep (c.tails A (k-1)) t →
    IsCopy (viewOf c.S c.M c.Y χ [blk c.M (pts c.n c.U A) k] (blk c.M (pts c.n c.U A) k) (cnt (c.tails A (k-1)))) Sc 0 (Hist.keys0 [blk c.M (pts c.n c.U A) k]) lam
      (build χ a k t).val.1 ∧ Dc.rep (Hist.keys [blk c.M (pts c.n c.U A) k]) (build χ a k t).val.2 ∧ (build χ a k t).cost ≤ β

/-- The state of the algorithm: the array, the trees of the tails at the boundaries `0, …, n'`, the blocks `1, …, n'` (slot `0` is not used). -/
structure TSt (c : Par) (Q : ℕ) (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) where
  A : Array (Option ℤ)
  tl : Array Dc.δ
  cp : Array (Slot Q Sc Dc)

/-- **The invariant**: every stored object has the value from the definitions, for the skeleton `s` (array, point sets since the builds) and the true tails. -/
structure RepT (c : Par) (χ : Fin Q → ℕ) (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) (lam : ℕ) (s : Skel) (T : TSt c Q Sc Dc) : Prop where
  cells : Cells c s.A T.A
  tls : T.tl.size = c.n' + 1
  cps : T.cp.size = c.n' + 1
  tl : ∀ j ≤ c.n', Dc.rep (c.tails s.A j) T.tl[j]!
  cp : ∀ j, 1 ≤ j → j ≤ c.n' → Stored c χ Sc Dc lam (s.cop j) (cnt (c.tails s.A (j-1))) T.cp[j]!

/-- The point of an event at position `h`, with the coordinates of its block: `w` is the new content if the point appears, and the old one if it disappears. -/
def evPt (c : Par) (h : ℕ) (w : Option ℤ) : ℕ × ℕ := (h - (c.blockOf h - 1) * c.M, key c.n c.U h (w.getD 0))

/-- **The procedure `Event`.** The position `h` gets the content `v`; `up`: a point appears. `N` is the cap for the rounds of the walk. -/
def eventT (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) (Bd : Builder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (N h : ℕ) (v : Option ℤ) (up : Bool) (T : TSt c Q Sc Dc) :
    Steps (TSt c Q Sc Dc) := do
  tick
  let k := c.blockOf h
  let p := evPt c h (if up then v else T.A[h]!)
  let A' ← writeA T.A h v
  let old ← Dc.mem T.cp[k]!.ks p.2
  let r ← localS Sc (Dc.rank T.tl[k-1]!) N p (!old) up T.cp[k]!.G
  let ks' ← Dc.ins T.cp[k]!.ks p.2
  let ag := T.cp[k]!.age + 1
  let cp' ← writeA T.cp k ⟨r.1, ks', ag⟩
  let o ← loopT c Sc Dc up (c.n' + 1) k r.2 T.tl cp'
  if ag = c.S / 2 then
    let b ← Bd.build χ A' k o.1[k-1]!
    let cp2 ← writeA o.2 k ⟨b.1, b.2, 0⟩
    return ⟨A', o.1, cp2⟩
  else return ⟨A', o.1, o.2⟩

/-- The point of the program is the point of the event. -/
theorem Legal.evPt {h : ℕ} {v : Option ℤ} {up : Bool} (hS : 1 ≤ c.S) (hl : Legal c.n c.U A h v up) :
    let p := Cube.evPt c h (if up then v else A h)
    let P := blk c.M (pts c.n c.U A) (c.blockOf h); let P' := blk c.M (pts c.n c.U (Function.update A h v)) (c.blockOf h)
    if up then p ∉ P ∧ P' = insert p P else p ∉ P' ∧ P = insert p P' := by
  classical
  obtain ⟨-, -, b1, b2⟩ := Par.blockOf_spec c hS hl.1 hl.2.1
  obtain ⟨d, hd, h1, h2⟩ := hl.points
  intro p P P'
  cases up with
  | true =>
    obtain ⟨h3, h4⟩ := h1 rfl
    have hm : d ∈ pts c.n c.U (Function.update A h v) := by rw [h4]; exact mem_insert_self _ _
    have e : p = (d.1 - (c.blockOf h - 1) * c.M, d.2) := by
      have := (mem_pts.1 hm).2.2.2; rw [hd, Function.update_self] at this
      simp only [p, Cube.evPt, ite_true]; rw [this, hd]
    obtain ⟨-, e2, e3⟩ := blk_insert h3 (by rw [hd]; exact b1) (by rw [hd]; exact b2)
    rw [ite_eq_left rfl]; simp only [P, P']; rw [h4, e]; exact ⟨e3, e2⟩
  | false =>
    obtain ⟨h3, h4⟩ := h2 rfl
    have hm : d ∈ pts c.n c.U A := by rw [h4]; exact mem_insert_self _ _
    have e : p = (d.1 - (c.blockOf h - 1) * c.M, d.2) := by
      have := (mem_pts.1 hm).2.2.2; rw [hd] at this
      simp only [p, Cube.evPt, Bool.false_eq_true, ite_false]; rw [this, hd]
    obtain ⟨-, e2, e3⟩ := blk_insert h3 (by rw [hd]; exact b1) (by rw [hd]; exact b2)
    rw [ite_eq_right Bool.false_ne_true]; simp only [P, P']; rw [h4, e]; exact ⟨e3, e2⟩

/-- "`𝒦` is the set of the keys of all points that have been in the block since the build": the event adds the key of its point. -/
theorem keys_cons {P P' : Finset (ℕ × ℕ)} {r : Hist} {p : ℕ × ℕ} {up : Bool} (h : if up then p ∉ P ∧ P' = insert p P else p ∉ P' ∧ P = insert p P') :
    insert p.2 (Hist.keys (P :: r)) = Hist.keys (P' :: P :: r) := by
  classical
  have m0 : ∀ {d}, d ∈ P → d.2 ∈ Hist.keys (P :: r) := fun hd => mem_keys (by simp) hd
  have hs : ∀ x ∈ Hist.keys (P :: r), x ∈ Hist.keys (P' :: P :: r) := fun x hx => by
    obtain ⟨R, hR, hx⟩ := mem_biUnion.1 hx
    exact mem_biUnion.2 ⟨R, List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_toFinset.1 hR)), hx⟩
  ext x; rw [mem_insert]
  constructor
  · rintro (rfl | hx)
    · cases up with
      | true => rw [ite_eq_left rfl] at h; exact mem_keys (P := P') (by simp) (by rw [h.2]; exact mem_insert_self _ _)
      | false => rw [ite_eq_right Bool.false_ne_true] at h; exact mem_keys (P := P) (by simp) (by rw [h.2]; exact mem_insert_self _ _)
    · exact hs x hx
  · intro hx
    obtain ⟨R, hR, hx⟩ := mem_biUnion.1 hx
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
    rcases List.mem_cons.1 (List.mem_toFinset.1 hR) with rfl | hR
    · cases up with
      | true =>
        rw [ite_eq_left rfl] at h; rw [h.2] at hd
        rcases mem_insert.1 hd with rfl | hd
        · exact Or.inl rfl
        · exact Or.inr (m0 hd)
      | false => rw [ite_eq_right Bool.false_ne_true] at h; exact Or.inr (m0 (by rw [h.2]; exact mem_insert_of_mem hd))
    · exact Or.inr (mem_keys hR hd)

/-- The cap for the walk in natural numbers, for `M = S²`. -/
theorem cap_nat {C : View Q} (hC : IsView C) (hM : C.M = C.S ^ 2) : cap C ≤ 4 * C.S * Q + C.S + 2 := by
  have h := cap_le hC
  have s0 : (0 : ℝ) < C.S := by exact_mod_cast hC.hS
  have e : (C.M : ℝ) = (C.S : ℝ) * C.S := by rw [hM]; push_cast; ring
  have d1 : (4 * C.M * Q / C.S : ℝ) = 4 * C.S * Q := by rw [e]; field_simp
  have d3 : (C.M / (400 * C.S) : ℝ) = C.S / 400 := by rw [e]; field_simp
  rw [d1, d3] at h
  have : (cap C : ℝ) ≤ ((4 * C.S * Q + C.S + 2 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- The view after the event. -/
theorem view_next {S M Y : ℕ} {P P' : Finset (ℕ × ℕ)} {r : Hist} {p : ℕ × ℕ} {up : Bool} {f : ℕ → ℕ} (h : if up then p ∉ P ∧ P' = insert p P else p ∉ P' ∧ P = insert p P') :
    ((viewOf S M Y χ (P :: r) P f).key p.2).pts P' = viewOf S M Y χ (P' :: P :: r) P' f := by
  unfold viewOf View.key View.pts; dsimp only
  rw [keys_cons h]; rfl

/-- **All hypotheses of `localS_spec` are true at a local event.** -/
theorem event_ok (hS : 2 ≤ c.S) {P P' : Finset (ℕ × ℕ)} {r : Hist} {p : ℕ × ℕ} {up new : Bool} {f : ℕ → ℕ} (hf : IsProf c.Y f)
    (g1 : GoodHist c.S c.M c.Y χ (P :: r)) (g0 : GoodHist c.S c.M c.Y χ (P' :: P :: r)) (h : if up then p ∉ P ∧ P' = insert p P else p ∉ P' ∧ P = insert p P')
    (hnew : new = true ↔ p.2 ∉ Hist.keys (P :: r)) :
    EventOk (viewOf c.S c.M c.Y χ (P :: r) P f) (Hist.keys0 (P :: r)) P' p new up (4 * c.S * Q + c.S + 2) := by
  have hS1 : 1 ≤ c.S := by omega
  have hSM : c.S ≤ c.M := by unfold Par.M; rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hY : 1 ≤ c.Y := Nat.mul_pos (by omega) (Nat.succ_pos _)
  obtain ⟨n1, n2⟩ := g0.near
  have v1 := g1.view hS1 hSM hY (P := P) (by simp) hf
  refine ⟨v1, by rw [view_next h]; exact g0.view hS1 hSM hY (by simp) hf, h, hnew, n2, n1, ?_, g1.cov P (by simp), ?_, cap_nat v1 rfl⟩
  · change #(insert p.2 (Hist.keys (P :: r)) \ Hist.keys0 (P' :: P :: r)) ≤ c.S
    rw [keys_cons h]
    exact (card_newKeys _ g0.ev).trans (by have := g0.age; omega)
  · exact g0.cov P' (by simp)

end RangeLIS.PaperText.Cube
