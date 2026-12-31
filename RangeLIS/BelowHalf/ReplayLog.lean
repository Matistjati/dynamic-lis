module

public import RangeLIS.BelowHalf.RouteStrand

/-!
# Part 9: the capture and the replay of a log for one start

A *moment* is the row of pieces and the function `q` at one time. `Logged l hi Es M M'`: the entries `Es`, the last phase first, lead from the moment `M` to `M'`; every ticket starts
at the version that the entries before it reached. In particular no piece is installed anew inside a log.

* **`play_spec`**: one phase for one private copy: the input wave through the old pieces, then the ticket at its piece and the output wave downstream.
* **`replay_spec`**: the whole log, for one start `i`, from the copy for `i` at the moment `M`.
* **`sweep_spec`**: the capture has one copy for each level of `q`; the copy for the start `i` has number `q(l) - q(i)`.
* `replay_exact`: the last vector of the copy is `H(i, j)`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open DynLIS.CubeBlock.K3 (first first_iff first_edge first_cost_le Up)
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Point → List Point → Prop} {n T κ : ℕ}

/-- The pieces and `q` at one time. -/
structure Moment (γ : Type) where
  segs : List (Seg γ)
  q : ℤ → ℤ

/-- **One phase**: `q` changes as the entry says, and one piece goes to the next version, that of the ticket. -/
structure Entry.Leads (V : KitInv ρ γ τ ν) (lo l hi : ℤ) (E : Entry γ τ) (M M' : Moment γ) : Prop where
  falls : Falls M.q l hi ∧ Falls M'.q l hi
  dq : ∀ t, l ≤ t → t ≤ hi → M'.q t = M.q t + E.dq.at t
  live : ∀ s ∈ M.segs, Live V lo hi s
  piece : ∃ A s B Z', (M.segs = A ++ s :: B ∧ M'.segs = A ++ ⟨s.a, s.b, E.ver, Z'⟩ :: B) ∧ ((∀ a ∈ A, a.b < E.x) ∧ E.x ≤ s.b) ∧
    V.tick E.tkt s.ver s.Z E.ver Z' ∧ Live V lo hi ⟨s.a, s.b, E.ver, Z'⟩

/-- **A log**, the last phase first. -/
def Logged (V : KitInv ρ γ τ ν) (lo l hi : ℤ) : List (Entry γ τ) → Moment γ → Moment γ → Prop
  | [], M, M' => M = M'
  | E :: Es, M, M' => ∃ M₁, Logged V lo l hi Es M M₁ ∧ E.Leads V lo l hi M₁ M'

/-- The copy `s` is right for the start `i` at the moment `M`. -/
def Copy (V : KitInv ρ γ τ ν) (l hi : ℤ) (M : Moment γ) (i : ℤ) (s : Strand ρ γ ν) : Prop := Carries V l hi M.segs (level M.q (M.q i)) s.cells s.out

theorem Entry.Leads.length {lo l hi : ℤ} {E : Entry γ τ} {M M' : Moment γ} (h : E.Leads V lo l hi M M') : M'.segs.length = M.segs.length := by
  obtain ⟨A, s, B, Z', ⟨h1, h2⟩, -⟩ := h.piece
  rw [h1, h2]; simp

theorem Logged.length {lo l hi : ℤ} : ∀ {Es : List (Entry γ τ)} {M M' : Moment γ}, Logged V lo l hi Es M M' → M'.segs.length = M.segs.length
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, _, h => by obtain ⟨M₁, h1, h2⟩ := h; rw [h2.length, h1.length]

/-- **One logged phase for one private copy.** -/
theorem play_spec (G : K.Good V cov n T κ) {lo l hi i : ℤ} {E : Entry γ τ} {M M' : Moment γ} (H : E.Leads V lo l hi M M') (i1 : l ≤ i) (i2 : i ≤ hi) {s : Strand ρ γ ν}
    (hs : Copy V l hi M i s) : let r := E.play K l i s; Copy V l hi M' i r.val ∧ r.cost ≤ (4 * κ + 2) * (M.segs.length + 1) := by
  obtain ⟨A, p, B, Z', ⟨e1, e2⟩, ⟨x1, x2⟩, ht, hl⟩ := H.piece
  have hL := carries_length hs
  obtain ⟨a1, -, a3⟩ := wave_spec G M.segs _ s.cells s.out (turned l i E.dq) H.live hs
  have a1' := carries_congr G H.live (fun t t1 t2 => (level_turned H.falls.1 H.falls.2 H.dq i1 i2 t1 t2).symm) a1
  have hL' := carries_length a1'
  have hl' := H.live
  rw [e1] at a1' hl'
  obtain ⟨b1, -, b3⟩ := editAt_spec G (s := p) (B := B) x2 ht hl A _ _ _ x1 hl' a1'
  refine ⟨?_, ?_⟩
  · simp only [Entry.play, val_bind, val_pure, Copy, e2]; exact b1
  · rw [hL'] at b3; rw [hL] at a3
    simp only [Entry.play, cost_bind, cost_pure]
    nlinarith

/-- **The replay of a log for one start.** -/
theorem replay_spec (G : K.Good V cov n T κ) {lo l hi i : ℤ} (i1 : l ≤ i) (i2 : i ≤ hi) {s : Strand ρ γ ν} : ∀ {Es : List (Entry γ τ)} {M M' : Moment γ},
    Logged V lo l hi Es M M' → Copy V l hi M i s → let r := replay K l i Es s
    Copy V l hi M' i r.val ∧ r.cost ≤ ((4 * κ + 2) * (M.segs.length + 1) + 1) * Es.length + 1
  | [], M, M', h, hs => by cases h; exact ⟨hs, by simp [replay]⟩
  | E :: Es, M, M', h, hs => by
    obtain ⟨M₁, h1, h2⟩ := h
    obtain ⟨a1, a2⟩ := replay_spec G i1 i2 h1 hs
    obtain ⟨b1, b2⟩ := play_spec G h2 i1 i2 a1
    rw [h1.length] at b2
    refine ⟨by simpa only [replay, val_bind] using b1, ?_⟩
    simp only [replay, cost_bind, cost_tick, List.length_cons]
    generalize (4 * κ + 2) * (M.segs.length + 1) = c at *
    rw [Nat.mul_succ]; omega

/-- **The answer**: the last vector of the copy for `i`, if the row of pieces covers the columns `x … X` of the grid `Z` and `q t = H(min(t, c), c)`. -/
theorem replay_exact (G : K.Good V cov n T κ) {Z : List Point} (hZ : Sorted Z) {lo l c hi x X i j : ℤ} (hl : lo ≤ l) (i1 : l ≤ i) (i2 : i ≤ c) (j1 : c ≤ j) (j2 : j ≤ hi)
    {M : Moment γ} (hne : M.segs ≠ []) (hR : Row Z lo hi x M.segs X) (hq : ∀ t, l ≤ t → t ≤ hi → M.q t = strip Z x X (min t c) c) {s : Strand ρ γ ν}
    (hs : Copy V l hi M i s) : (K.rd s.out j).val = strip Z x X i j ∧ (K.rd s.out j).cost ≤ κ := by
  have hv : ∀ {ss : List (Seg γ)} {w : ℤ → ℤ} {cs : List (Cell ρ γ ν)} {o : ρ}, Carries V l hi ss w cs o → V.vec o l hi (last l ss w) := fun {ss} => by
    induction ss with
    | nil => intro w cs o h; exact h.2
    | cons s ss ih => intro w cs o h; obtain ⟨c, cs', -, -, -, -, h⟩ := h; exact ih h
  obtain ⟨h1, h2⟩ := G.rd (hv hs) (i1.trans (i2.trans j1)) j2
  refine ⟨h1.trans ?_, h2⟩
  obtain ⟨p, ss, e⟩ := List.exists_cons_of_ne_nil hne
  have hx := hR.le
  rw [e] at hR ⊢
  rw [last_row hZ hl ss p x X _ hR j j2 (i1.trans (i2.trans j1))]
  exact level_exact hZ hx i1 i2 j1 fun t t1 t2 => hq t t1 (t2.trans j2)

/-- **The capture**: from the copy of the level `k` one copy for each level `k`, …, `0`. -/
theorem sweep_spec (G : K.Good V cov n T κ) {lo l c hi : ℤ} {q : ℤ → ℤ} {qr : ℤ → Steps ℤ} {κ' : ℕ} (hlc : l ≤ c) (hch : c ≤ hi) (hn : c - l ≤ n) (hq : Falls q l hi)
    (h0 : ∀ t, c ≤ t → t ≤ hi → q t = 0) (hr : ∀ t, l ≤ t → t ≤ c → (qr t).val = q t ∧ (qr t).cost ≤ κ') {ss : List (Seg γ)} (L : ∀ s ∈ ss, Live V lo hi s) :
    ∀ (k : ℕ) (s : Strand ρ γ ν), Carries V l hi ss (level q k) s.cells s.out → let r := sweep K qr l c k s
    (r.val.length = k + 1 ∧ ∀ m : ℕ, m ≤ k → ∃ s', r.val[m]? = some s' ∧ Carries V l hi ss (level q ((k - m : ℕ) : ℤ)) s'.cells s'.out) ∧
      r.cost ≤ ((2 * κ + 1) * (ss.length + 1) + lg n * (κ' + 1) + 2) * (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    refine ⟨⟨rfl, fun m hm => ⟨s, ?_, ?_⟩⟩, ?_⟩
    · rw [Nat.le_zero.1 hm]; rfl
    · rw [Nat.zero_sub]; exact hs
    · simp only [sweep, cost_bind, cost_tick, cost_pure]; omega
  | succ k ih =>
    intro s hs
    generalize hp : (fun t => do let v ← qr t; return decide (v ≤ k) : ℤ → Steps Bool) = p
    have pv : ∀ t, l ≤ t → t ≤ c → ((p t).val = true ↔ q t ≤ k) := fun t t1 t2 => by
      rw [← hp]; simp only [val_bind, val_pure, decide_eq_true_eq, (hr t t1 t2).1]
    have hu : Up l c p := fun i j i1 ij jc h => (pv j (i1.trans ij) jc).2 ((hq i j i1 ij (jc.trans hch)).trans ((pv i i1 (ij.trans jc)).1 h))
    have hc := first_cost_le (p := p) (κ := κ') hn fun i i1 i2 => by
      rw [← hp]; simp only [cost_bind, cost_pure, add_zero]; exact (hr i i1 i2).2
    generalize hx : (first l c p).val = x at *
    have hxc : x ≤ c := by rw [← hx]; exact (first_iff hu hlc le_rfl).1 ((pv c hlc le_rfl).2 (by rw [h0 c le_rfl hch]; positivity))
    have hit : ∀ t, l ≤ t → t ≤ hi → (x ≤ t ↔ q t ≤ k) := fun t t1 t2 => by
      rcases le_total t c with h | h
      · rw [← hx, ← first_iff hu t1 h, pv t t1 h]
      · have := h0 t h t2; constructor <;> intro <;> omega
    obtain ⟨a1, -, a3⟩ := wave_spec G ss _ s.cells s.out ⟨false, l, x - 1⟩ L hs
    have a1' := carries_congr G L (fun t t1 t2 => by have := level_drop hit t1 t2; push_cast at this ⊢; exact this.symm) a1
    obtain ⟨⟨b1, b2⟩, b3⟩ := ih _ a1'
    rw [carries_length hs] at a3
    simp only [sweep, val_bind, val_pure, cost_bind, cost_tick, cost_pure, hp, hx]
    refine ⟨⟨by simp only [List.length_cons, b1], fun m hm => ?_⟩, ?_⟩
    · cases m with
      | zero => exact ⟨s, rfl, by rw [Nat.sub_zero]; exact hs⟩
      | succ m =>
        obtain ⟨s', c1, c2⟩ := b2 m (by omega)
        exact ⟨s', by simpa using c1, by rw [show k + 1 - (m + 1) = k - m by omega]; exact c2⟩
    · rw [Nat.mul_succ]; omega

/-- The copy with the number `q(l) - q(i)` is the one for the start `i`. -/
theorem copy_of_sweep {l hi i : ℤ} {q : ℤ → ℤ} {k : ℕ} {ss : List (Seg γ)} (hk : q l = k) (hq : Falls q l hi) (h0 : 0 ≤ q i) (i1 : l ≤ i) (i2 : i ≤ hi) {ls : List (Strand ρ γ ν)}
    (h : ∀ m : ℕ, m ≤ k → ∃ s', ls[m]? = some s' ∧ Carries V l hi ss (level q ((k - m : ℕ) : ℤ)) s'.cells s'.out) :
    ∃ s', ls[(q l - q i).toNat]? = some s' ∧ Copy V l hi ⟨ss, q⟩ i s' := by
  have h1 := hq l i le_rfl i1 i2
  obtain ⟨s', a, b⟩ := h (q l - q i).toNat (by omega)
  refine ⟨s', a, ?_⟩
  rw [show ((k - (q l - q i).toNat : ℕ) : ℤ) = q i by omega] at b
  exact b

end RangeLIS.BelowHalf.Route
