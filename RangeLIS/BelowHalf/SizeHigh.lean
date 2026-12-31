module

public import RangeLIS.BelowHalf.SizeDuo
public import RangeLIS.BelowHalf.SizeHighKit

/-!
# The size of the numbers in a high term of the final program

**`HighK … r k T X Y A`**: the state `A` of a high term with the grid `X`, `Y`, after `k` phases: all its families are as `DuoK` says (`SizeDuo.lean`).

* **`high_new`**, **`high_push`**: the birth gives it with `k = 0`, one phase raises `k` by one, for any small pieces that satisfy `Meter`.
* `high_ask`: a reading is at most twice the bound for a vector.
* For the high terms of `rangeLisS` see `SizeHighMain.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν σ : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {Tk : ℕ → τ → Prop} {m k r₀ T : ℕ} {H X Y lo hi : ℤ}

/-- **A high term after `k` phases.** -/
structure HighK (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (H : ℤ) (r₀ k T : ℕ) (X Y : ℤ) (A : High ρ γ ν) : Prop where
  X : A.X = X
  Y : A.Y = Y
  layers : ∀ L ∈ A.layers, DuoK P N G H r₀ k T L.fwd ∧ DuoK P N G H r₀ k T L.rot

/-- What the first vectors of a family are asked, for any oracle that a layer orders: at most `r₀` sources and `r₀` points. -/
def Starts (P : ℕ → ρ → Prop) (H : ℤ) (r₀ : ℕ) (S : Start σ ρ) : Prop := ∀ (ps Z : List Point) (hi : ℤ), |hi| ≤ H → Heads H r₀ ps → Heads H r₀ Z → Fresh P H ps.length ps (S.root hi (S.build ps Z).val)

/-- The marks of a layer: at most `r₀`, by falling column, in the span. -/
structure Marked (H X Y : ℤ) (r₀ : ℕ) (ps : List Point) : Prop where
  falls : ps.Pairwise fun p q => q.1 < p.1
  heads : Heads H r₀ ps
  turned : ∀ p ∈ ps, |X - p.1| ≤ H ∧ |Y - p.2| ≤ H

theorem without_sub (k : ℕ) : ∀ ps Z : List Point, ps.length + Z.length ≤ k → (without ps Z).val.Sublist Z := by
  induction k with
  | zero =>
    intro ps Z h
    obtain rfl : Z = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases ps <;> simp [without]
  | succ k ih =>
    intro ps Z h
    cases Z with
    | nil => cases ps <;> simp [without]
    | cons z Z =>
      cases ps with
      | nil => simp [without]
      | cons p ps =>
        simp only [List.length_cons] at h
        rw [without]
        simp only [val_bind, val_ite, val_pure]
        split_ifs
        · exact ih ps (z :: Z) (by simp only [List.length_cons]; omega)
        · exact (ih ps Z (by omega)).trans (List.sublist_cons_self _ _)
        · exact (ih (p :: ps) Z (by simp only [List.length_cons]; omega)).cons₂ z

variable (M : Meter K P N G Tk H r₀ m)
include M

/-- **The birth of a layer.** -/
theorem layer_new {S : Start σ ρ} (hS : Starts P H r₀ S) (hT : 0 < T) (R : ℕ) (d : ℤ) {Z : List Point} (hZ : Site H X Y Z) (hX : X + 1 ≤ H) (hl : Z.length ≤ r₀) (h1 : |lo| ≤ H) (h2 : |hi| ≤ H) (h3 : |Y - lo| ≤ H)
    (h4 : |Y - hi| ≤ H) {ps : List Point} (hp : Marked H X Y r₀ ps) : let L := (Layer.build K S R d X Y lo hi Z ps).val; DuoK P N G H r₀ 0 T L.fwd ∧ DuoK P N G H r₀ 0 T L.rot := by
  have H0 := hZ.pos
  have eb : (back ps []).val = ps.reverse := by rw [(back_spec ps []).1, List.append_nil]
  have coords : ∀ {a b : ℤ} {Z : List Point}, 0 ≤ a → b ≤ H → InBox H a b Z → ∀ z ∈ Z, |z.1| ≤ H ∧ |z.2| ≤ H := fun ha hb h z hz => by
    obtain ⟨z1, z2, z3⟩ := h.2 z hz; exact ⟨by rw [abs_le]; omega, z3⟩
  have sub := without_sub _ ps.reverse Z le_rfl
  have tb := turn_box hZ.box hZ.turned
  have tl : (turnS X Y Z).val.length = Z.length := by rw [(turnS_spec X Y Z).1]; simp [turn]
  have tc : ∀ z ∈ (turnS X Y Z).val, |z.1| ≤ H ∧ |z.2| ≤ H := fun z hz => by
    refine ⟨?_, (tb.2 z hz).2.2⟩
    rw [(turnS_spec X Y Z).1] at hz
    simp only [turn, List.mem_reverse, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have := hZ.box.2 w hw; have := hZ.le
    simp only [turnP]; rw [abs_le]; omega
  have o := hS ps (without ps.reverse Z).val hi h2 hp.heads ⟨sub.length_le.trans hl, fun z hz => coords le_rfl hZ.le hZ.box z (sub.subset hz)⟩
  have pr : Heads H r₀ (ps.reverse.map (turnV X Y)) := ⟨by simpa using hp.heads.1, fun p h => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h; exact hp.turned q (List.mem_reverse.1 hq)⟩
  have o' := hS (ps.reverse.map (turnV X Y)) (turnS X Y Z).val (Y - lo) h3 pr ⟨tl.trans_le hl, tc⟩
  simp only [Layer.build, val_bind, val_pure, val_mapL, eb]
  refine ⟨duo_new M hT o hp.heads (List.pairwise_reverse.2 hp.falls) (by simp) (fun q h => List.mem_reverse.1 h) h1 h2 hZ.le H0 hZ.box d _,
    duo_new M hT o' pr (List.pairwise_map.2 (hp.falls.imp fun h => by simp only [turnV]; omega)) (by simp) (fun q h => ?_) h4 h3 hZ.le H0 tb d _⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  exact List.mem_map_of_mem (List.mem_reverse.2 hp)

/-- **The birth**, with the layers `Ls`. -/
theorem high_new {S : Start σ ρ} (hS : Starts P H r₀ S) (hT : 0 < T) (R : ℕ) (d : ℤ) {Z : List Point} (hZ : Site H X Y Z) (hX : X + 1 ≤ H) (hl : Z.length ≤ r₀) (h1 : |lo| ≤ H) (h2 : |hi| ≤ H) (h3 : |Y - lo| ≤ H)
    (h4 : |Y - hi| ≤ H) {Ls : List (List Point)} (hp : ∀ ps ∈ Ls, Marked H X Y r₀ ps) : HighK P N G H r₀ 0 T X Y (High.build K S R d X Y lo hi Z Ls).val := by
  refine ⟨rfl, rfl, fun L hL => ?_⟩
  simp only [High.build, val_bind, val_pure, val_traverseL, List.mem_map] at hL
  obtain ⟨ps, h, rfl⟩ := hL
  exact layer_new M hS hT R d hZ hX hl h1 h2 h3 h4 (hp ps h)

/-- **One phase.** -/
theorem high_push (hT : 0 < T) {A : High ρ γ ν} (h : HighK P N G H r₀ k T X Y A) (hk : k + 1 ≤ m) {z : Point} (hz : Fine H X Y z) (up : Bool) :
    HighK P N G H r₀ (k + 1) T X Y (A.push K T z up).val := by
  refine ⟨h.X, h.Y, fun L hL => ?_⟩
  simp only [High.push, val_bind, val_pure, val_traverseL, List.mem_map] at hL
  obtain ⟨L, h0, rfl⟩ := hL
  exact ⟨duo_push M hT (h.layers L h0).1 hk hz.1 up, duo_push M hT (h.layers L h0).2 hk (by rw [h.X, h.Y]; exact hz.2) up⟩

omit M

/-! ### Readings -/

theorem askLines_size {V : ℤ} (hV : ∀ {r} t, P k r → |(K.rd r t).val| ≤ V) (i i' j : ℤ) : ∀ (Fs Bs : List (Line ρ γ ν)) (b : ℤ), (∀ L ∈ Fs, P k L.run.out) → (∀ L ∈ Bs, P k L.run.out) → |b| ≤ 2 * V →
    |(askLines K i i' j Fs Bs b).val| ≤ 2 * V
  | [], Bs, b, _, _, hb => by cases Bs <;> simpa [askLines] using hb
  | F :: Fs, [], b, _, _, hb => by simpa [askLines] using hb
  | F :: Fs, B :: Bs, b, hF, hB, hb => by
    have ih := fun b => askLines_size hV i i' j Fs Bs b (fun L h => hF L (List.mem_cons_of_mem _ h)) (fun L h => hB L (List.mem_cons_of_mem _ h))
    have x := hV i' (hB B List.mem_cons_self)
    have y := hV j (hF F List.mem_cons_self)
    simp only [askLines, val_bind, val_ite]
    split_ifs
    · refine ih _ ?_
      rcases max_choice b ((K.rd B.run.out i').val + (K.rd F.run.out j).val) with e | e <;> rw [e]
      · exact hb
      · simp only [abs_le] at *; omega
    · exact ih b hb

/-- **A reading**, for a bound `V` of the values of the vectors. -/
theorem high_ask {V : ℤ} (hV : ∀ {r} t, P k r → |(K.rd r t).val| ≤ V) (h0 : 0 ≤ V) {A : High ρ γ ν} (h : HighK P N G H r₀ k T X Y A) (i j : ℤ) : |(A.ask K i j).val| ≤ 2 * V := by
  have key : ∀ (Ls : List (Layer ρ γ ν)) (b : ℤ), (∀ L ∈ Ls, DuoK P N G H r₀ k T L.fwd ∧ DuoK P N G H r₀ k T L.rot) → |b| ≤ 2 * V → |(askLayers K A.Y i j Ls b).val| ≤ 2 * V := by
    intro Ls
    induction Ls with
    | nil => intro b _ hb; simpa [askLayers] using hb
    | cons L Ls ih =>
      intro b hL hb
      obtain ⟨f, r⟩ := hL L List.mem_cons_self
      simp only [askLayers, val_bind]
      refine ih _ (fun L h => hL L (List.mem_cons_of_mem _ h)) (askLines_size hV i _ j _ _ b (fun L h => (f.main.lines L h).1.2) (fun L h => (r.main.lines L ?_).1.2) hb)
      rw [(back_spec _ _).1, List.append_nil] at h
      exact List.mem_reverse.1 h
  exact key A.layers 0 h.layers (by simpa using h0)

end RangeLIS.BelowHalf.Route
