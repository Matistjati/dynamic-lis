import RangeLIS.PaperText.FSmallRoute

/-!
# The size of the numbers in a route of `textS`: rebuilding, a whole event, a wave through a saved state

* `rebuild_small`, `renew_small`: pieces are built again (after `S` events in `Route`, after `S/2` events in `Save`).
* **`event_small`**: one event, from `k` to `k + 1`.
* `wave_small`: a wave through a saved state.  `drops_small`: the saved states of `Save`, one change more for each drop of `q`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit Wave Shelf Frame Start Meter Waves Fits InBox Fair none_near fill_fair)
open RangeLIS.BelowHalf.Dual (first_near)

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {m k r₀ : ℕ} {H b : ℤ}

theorem cell_small (x a c : ℤ) : ∀ cs : List (TCell ρ γ ν), (∀ d ∈ cs, CellS P N G H k d) → ∀ w, (cellT x a c cs).val = some w → P k w
  | [], _, w, h => by simp [cellT] at h
  | d :: cs, hc, w, h => by
    simp only [cellT, val_bind, val_ite] at h
    split_ifs at h
    · obtain rfl := Option.some.inj h; exact (hc d List.mem_cons_self).2.2.1
    · exact cell_small x a c cs (fun d hd => hc d (List.mem_cons_of_mem _ hd)) w h

theorem swap_small (x : ℤ) {c' : TCell ρ γ ν} (h' : CellS P N G H k c') : ∀ cs : List (TCell ρ γ ν), (∀ d ∈ cs, CellS P N G H k d) → ∀ d ∈ (swapT x c' cs).val, CellS P N G H k d
  | [], _ => by simp [swapT]
  | d :: cs, hc => by
    have ih := swap_small x h' cs fun d hd => hc d (List.mem_cons_of_mem _ hd)
    simp only [swapT, val_bind, val_ite]
    split_ifs <;> intro y hy <;> rcases List.mem_cons.1 hy with rfl | hy
    · exact h'
    · exact hc y (List.mem_cons_of_mem _ hy)
    · exact hc _ List.mem_cons_self
    · exact ih y hy

theorem lookR_small (x : ℤ) (L : ℤ × ℤ) (l : TLine ρ γ ν) (w : ρ) (hl : LineS P N G H r₀ k l) (h : (lookR x L l).val = some w) : P k w := by
  unfold lookR at h
  split_ifs at h
  · exact cell_small x _ _ l.cells hl.2.2.1 w h

theorem putR_small (M : Meter K P N G T H r₀ m) (x : ℤ) {L : ℤ × ℤ} (hL : -H ≤ L.1 ∧ L.1 ≤ L.2 ∧ L.2 ≤ H) (g : γ) (l : TLine ρ γ ν) (w : ρ) (y : ν) (hg : G k g) (hl : LineS P N G H r₀ k l) (hw : P k w) (hy : N 0 y) :
    LineS P N G H r₀ k (putR x L g l w y).val := by
  simp only [putR, val_bind, val_pure]
  exact ⟨hl.1, hl.2.1, swap_small x ⟨⟨by rw [abs_le]; dsimp only; omega, by rw [abs_le]; dsimp only; omega⟩, hg, hw, M.moreN (Nat.zero_le k) hy⟩ l.cells hl.2.2.1, hl.2.2.2⟩

variable (M : Meter K P N G T H r₀ m)
include M

/-- One piece of a route is built again from its search tree. -/
theorem again_small (hk : k ≤ m) {lo hi : ℤ} (hlo : |lo| ≤ H) (hhi : |hi| ≤ H) (x : ℤ) {p : TPiece γ} (hp : PieceS G H k p) {ls : List (TLine ρ γ ν)} (hl : ls.length ≤ r₀) (h : ∀ l ∈ ls, LineS P N G H r₀ k l) :
    let q := makeT K lo hi (p.a, p.b) (lookR x (p.a, p.b)) (putR x (p.a, p.b)) p.pts.list.val ls
    PieceS G H k q.val.1 ∧ q.val.2.length = ls.length ∧ ∀ l ∈ q.val.2, LineS P N G H r₀ k l :=
  make_small M hk hlo hhi (L := (p.a, p.b)) hp.1 (lookR_small x _) (putR_small M x hp.1) (hp.2.2.2.list hp.1.2.1) hl h

theorem rebuild_small (hk : k ≤ m) {lo hi : ℤ} (hlo : |lo| ≤ H) (hhi : |hi| ≤ H) (S : ℕ) (x : ℤ) : ∀ (ps : List (TPiece γ)) (ls : List (TLine ρ γ ν)), (∀ p ∈ ps, PieceS G H k p) → ls.length ≤ r₀ → (∀ l ∈ ls, LineS P N G H r₀ k l) →
    let q := rebuildT K S lo hi x ps ls; (∀ p ∈ q.val.1, PieceS G H k p) ∧ q.val.2.length = ls.length ∧ ∀ l ∈ q.val.2, LineS P N G H r₀ k l
  | [], ls, _, _, h => ⟨by simp [rebuildT], rfl, h⟩
  | p :: ps, ls, hp, hl, h => by
    obtain ⟨i1, i2, i3⟩ := rebuild_small hk hlo hhi S x ps ls (fun p h => hp p (List.mem_cons_of_mem _ h)) hl h
    have h0 := hp p List.mem_cons_self
    obtain ⟨a1, a2, a3⟩ := again_small M hk hlo hhi x h0 (i2.trans_le hl) i3
    intro q
    simp only [q, rebuildT, val_bind, val_ite]
    split_ifs
    · exact ⟨fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ a1) (i1 y), a2.trans i2, a3⟩
    · exact ⟨fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h0) (i1 y), i2, i3⟩

theorem renew_small (hk : k ≤ m) {lo hi : ℤ} (hlo : |lo| ≤ H) (hhi : |hi| ≤ H) (S : ℕ) : ∀ (ps : List (TPiece γ)) (ls : List (TLine ρ γ ν)), (∀ p ∈ ps, PieceS G H k p) → ls.length ≤ r₀ → (∀ l ∈ ls, LineS P N G H r₀ k l) →
    let q := renewT K S lo hi ps ls; (∀ p ∈ q.val.1, PieceS G H k p) ∧ q.val.2.length = ls.length ∧ ∀ l ∈ q.val.2, LineS P N G H r₀ k l
  | [], ls, _, _, h => ⟨by simp [renewT], rfl, h⟩
  | p :: ps, ls, hp, hl, h => by
    obtain ⟨i1, i2, i3⟩ := renew_small hk hlo hhi S ps ls (fun p h => hp p (List.mem_cons_of_mem _ h)) hl h
    have h0 := hp p List.mem_cons_self
    obtain ⟨a1, a2, a3⟩ := again_small M hk hlo hhi p.b h0 (i2.trans_le hl) i3
    intro q
    simp only [q, renewT, val_bind, val_ite]
    split_ifs
    · exact ⟨fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ a1) (i1 y), a2.trans i2, a3⟩
    · exact ⟨fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h0) (i1 y), i2, i3⟩

/-- **One event at a route**: `Route(c*,±)`, for any point with a height in the grid. -/
theorem event_small (hk : k + 1 ≤ m) {lo hi : ℤ} (hlo : |lo| ≤ H) (hhi : |hi| ≤ H) (S : ℕ) {R : TRoute ρ γ ν} (hR : RouteS P N G H r₀ k R) {z : Pt} (hz : |z.2| ≤ H) (up : Bool) :
    RouteS P N G H r₀ (k + 1) (eventT K S lo hi R z up).val.1 := by
  obtain ⟨t1, t2⟩ := tickets_small M hz up R.pieces hR.pieces
  obtain ⟨p1, p2⟩ := passes_small M z.1 t2 R.lines hR.lines
  obtain ⟨r1, r2, r3⟩ := rebuild_small M hk hlo hhi S z.1 _ _ t1 (p1.trans_le hR.few) p2
  simp only [eventT, val_bind, val_ite]
  split_ifs
  · exact ⟨r1, r3, (r2.trans p1).trans_le hR.few⟩
  · exact hR.more M (Nat.le_succ k)

/-- The intervals of the changes at `X`. -/
theorem event_waves (A : Waves K N G T b k) {lo hi : ℤ} (S : ℕ) {R : TRoute ρ γ ν} (hR : RouteS P N G H r₀ k R) {z : Pt} (hz : |z.2| ≤ H) (up : Bool) : ∀ w ∈ (eventT K S lo hi R z up).val.2.1, w.Near b := by
  obtain ⟨-, t2⟩ := tickets_small M hz up R.pieces hR.pieces
  simp only [eventT, val_bind, val_ite]
  split_ifs
  · exact passes_near A z.1 t2 R.lines hR.lines
  · simp

/-! ### Saved states -/

omit M in
/-- **A saved state after at most `k` changes.** -/
def StateS (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (H : ℤ) (k : ℕ) (s : TState ρ γ ν) : Prop := (∀ c ∈ s.cells, CellS P N G H k c) ∧ P k s.out

theorem StateS.more {k' : ℕ} (h : k ≤ k') {s : TState ρ γ ν} (hs : StateS P N G H k s) : StateS P N G H k' s := ⟨fun c hc => (hs.1 c hc).more M h, M.moreP h hs.2⟩

theorem send_small (w : Wave) : ∀ cs : List (TCell ρ γ ν), (∀ c ∈ cs, CellS P N G H k c) → ∀ c ∈ (sendT K w cs).val.1, CellS P N G H (k + 1) c
  | [], _ => by simp [sendT]
  | c :: cs, h => by
    have ih := send_small w cs fun c hc => h c (List.mem_cons_of_mem _ hc)
    have h0 := h c List.mem_cons_self
    simp only [sendT, val_bind, val_ite]
    split_ifs <;> intro y hy <;> rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨h0.1, M.moreG (Nat.le_succ k) h0.2.1, M.fix _ h0.2.2.1, M.shift _ h0.2.1 h0.2.2.2⟩
    · exact ih y hy
    · exact h0.more M (Nat.le_succ k)
    · exact ih y hy

theorem wave_small (w : Wave) {s : TState ρ γ ν} (h : StateS P N G H k s) : StateS P N G H (k + 1) (waveT K w s).val := by
  simp only [waveT, val_bind, val_pure]
  exact ⟨send_small M w s.cells h.1, M.fix _ h.2⟩

/-- **The states that `Save` makes**: one change more for each drop of `q`; their numbers are between `x₁` and `μ`. -/
theorem drops_small (q : ℤ → Steps ℤ) {x₁ μ : ℤ} (h1 : |x₁| ≤ H) (h2 : |μ| ≤ H) : ∀ (v k : ℕ) (x₀ : ℤ) (s : TState ρ γ ν), x₁ ≤ x₀ → StateS P N G H k s → ∀ p ∈ (dropsT K q x₁ μ v x₀ s).val, |p.1| ≤ H ∧ StateS P N G H (k + v) p.2
  | 0, k, x₀, s, _, _ => by simp [dropsT]
  | v + 1, k, x₀, s, h0, hs => by
    have r := first_near (fun t => do let a ← q t; return decide (a ≤ v)) (x₀ + 1) (μ - 1)
    simp only [dropsT, val_bind, val_ite]
    split_ifs with h
    · have new := wave_small M ⟨false, x₁, (DynLIS.CubeBlock.K3.first (x₀ + 1) (μ - 1) fun t => do let a ← q t; return decide (a ≤ v)).val - 1⟩ hs
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · refine ⟨?_, new.more M (by omega)⟩
        rw [abs_le] at h1 h2 ⊢; dsimp only; omega
      · have := drops_small q h1 h2 v (k + 1) _ _ (by omega) new p hp
        rwa [show k + 1 + v = k + (v + 1) by omega] at this
    · simp

end RangeLIS.PaperText.Below
