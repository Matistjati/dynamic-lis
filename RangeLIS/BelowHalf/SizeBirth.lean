module

public import RangeLIS.BelowHalf.FinalDefs
public import RangeLIS.BelowHalf.SizeLow

/-!
# The size of the numbers in low terms, from their birth on

* `install_count`: a new family has no changes, if the first vectors have none.
* **`low_life`**: a low term, built on points of the grid and then changed by at most `m` phases at points of the grid, has vectors and names with at most as many changes as there were phases.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS

variable {ρ γ τ ν σ : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {m k Y r₀ : ℕ} {H : ℤ}

/-! ### A new family -/

/-- The sources of a family: at most `r₀`, with coordinates between `-H` and `H`. -/
def Heads (H : ℤ) (r₀ : ℕ) (ps : List Point) : Prop := ps.length ≤ r₀ ∧ ∀ p ∈ ps, |p.1| ≤ H ∧ |p.2| ≤ H

/-- The first vectors, for the sources `ps` with numbers below `r₁` and columns between `-H` and `H`, have no changes. -/
def Fresh (P : ℕ → ρ → Prop) (H : ℤ) (r₁ : ℕ) (ps : List Point) (mk : ℕ → Point → ℤ → Steps ρ) : Prop := ∀ i p x, i < r₁ → p ∈ ps → |x| ≤ H → P 0 (mk i p x).val

variable {r₁ : ℕ}

theorem Fresh.tail {p : Point} {ps : List Point} {mk : ℕ → Point → ℤ → Steps ρ} (h : Fresh P H r₁ (p :: ps) mk) : Fresh P H r₁ ps mk := fun i q x hi hq => h i q x hi (List.mem_cons_of_mem _ hq)

theorem feeds_count {mk : ℕ → Point → ℤ → Steps ρ} {x : ℤ} (hx : |x| ≤ H) : ∀ (ps : List Point) (i : ℕ), Fresh P H r₁ ps mk → i + ps.length ≤ r₁ → (∀ p ∈ ps, |p.1| ≤ H ∧ |p.2| ≤ H) →
    (feeds mk x i ps).val.length ≤ ps.length ∧ ∀ q ∈ (feeds mk x i ps).val, |q.1| ≤ H ∧ P 0 q.2
  | [], i, _, _, _ => ⟨le_rfl, fun q h => by simp [feeds] at h⟩
  | p :: ps, i, h0, hi, hp => by
    rw [List.length_cons] at hi
    have v := h0 i p x (by omega) List.mem_cons_self hx
    obtain ⟨l, ih⟩ := feeds_count hx ps (i + 1) h0.tail (by omega) fun p h => hp p (List.mem_cons_of_mem _ h)
    simp only [feeds, val_bind, val_ite]
    split_ifs
    · refine ⟨by simp only [val_bind, val_pure, List.length_cons]; omega, fun q h => ?_⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨(hp p List.mem_cons_self).2, v⟩
      · exact ih q h
    · exact ⟨l.trans (Nat.le_succ _), ih⟩

theorem ends_count {mk : ℕ → Point → ℤ → Steps ρ} {x : ℤ} (hx : |x| ≤ H) : ∀ (ps : List Point) (i : ℕ), Fresh P H r₁ ps mk → i + ps.length ≤ r₁ → (∀ p ∈ ps, |p.1| ≤ H ∧ |p.2| ≤ H) →
    (ends (γ := γ) (ν := ν) mk x i ps).val.length = ps.length ∧ ∀ L ∈ (ends (γ := γ) (ν := ν) mk x i ps).val, LineK P N G H 0 L
  | [], i, _, _, _ => ⟨rfl, fun L h => by simp [ends] at h⟩
  | p :: ps, i, h0, hi, hp => by
    rw [List.length_cons] at hi
    have v := h0 i p x (by omega) List.mem_cons_self hx
    obtain ⟨l, ih⟩ := ends_count hx ps (i + 1) h0.tail (by omega) fun p h => hp p (List.mem_cons_of_mem _ h)
    simp only [ends, val_bind, val_pure]
    refine ⟨by simp only [List.length_cons, l], fun L h => ?_⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨⟨by simp, v⟩, hp p List.mem_cons_self⟩
    · exact ih L h

theorem front_count (x : ℤ) {b : ℤ} (hb : |b| ≤ H) {g : γ} (hg : G 0 g) : ∀ (Ls : List (Line ρ γ ν)) (is : List (ℤ × ρ)) (ys : List ν), (∀ q ∈ is, P 0 q.2) → (∀ y ∈ ys, N 0 y) →
    (∀ L ∈ Ls, LineK P N G H 0 L) → (front x b g is ys Ls).val.length = Ls.length ∧ ∀ L ∈ (front x b g is ys Ls).val, LineK P N G H 0 L
  | [], is, ys, _, _, h => by cases is <;> cases ys <;> exact ⟨rfl, h⟩
  | L₀ :: Ls, [], ys, _, _, h => ⟨rfl, h⟩
  | L₀ :: Ls, i :: is, [], _, _, h => ⟨rfl, h⟩
  | L₀ :: Ls, i :: is, y :: ys, hi, hy, h => by
    have h' : ∀ L ∈ Ls, LineK P N G H 0 L := fun L hL => h L (List.mem_cons_of_mem _ hL)
    obtain ⟨h0, h1⟩ := h L₀ List.mem_cons_self
    simp only [front, val_bind, val_ite]
    split_ifs
    · obtain ⟨l, ih⟩ := front_count x hb hg Ls is ys (fun q h => hi q (List.mem_cons_of_mem _ h)) (fun y h => hy y (List.mem_cons_of_mem _ h)) h'
      refine ⟨by simp only [val_bind, val_pure, List.length_cons, l], fun L hL => ?_⟩
      rcases List.mem_cons.1 hL with rfl | hL
      · refine ⟨⟨fun c hc => ?_, h0.2⟩, h1⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨hi i List.mem_cons_self, hy y List.mem_cons_self, hg, hb⟩
        · exact h0.1 c hc
      · exact ih L hL
    · obtain ⟨l, ih⟩ := front_count x hb hg Ls (i :: is) (y :: ys) hi hy h'
      refine ⟨by simp only [val_bind, val_pure, List.length_cons, l], fun L hL => ?_⟩
      rcases List.mem_cons.1 hL with rfl | hL
      · exact ⟨h0, h1⟩
      · exact ih L hL

variable (M : Meter K P N G T H r₀ m)
include M

theorem install_count {mk : ℕ → Point → ℤ → Steps ρ} {ps : List Point} (h0 : Fresh P H r₁ ps mk) (hr : ps.length ≤ r₁) {lo hi : ℤ} (hlo : |lo| ≤ H) (hhi : |hi| ≤ H) (hp : Heads H r₀ ps) {X : ℤ} :
    ∀ (cuts : List ℤ) (x : ℤ) (Z : List Point), -H ≤ x → x ≤ H → CutsIn H x cuts → InBox H x X Z →
      let r := (install K mk lo hi ps x cuts Z).val; (∀ s ∈ r.1, SlabK (G 0) H s) ∧ r.2.length = ps.length ∧ ∀ L ∈ r.2, LineK P N G H 0 L
  | [], x, Z, hx, hx', _, _ => ⟨by simp [install], ends_count (abs_le.2 ⟨hx, hx'⟩) ps 0 h0 (by omega) hp.2⟩
  | b :: bs, x, Z, hx, hx', hc, hZ => by
    have xb : x < b := List.rel_of_pairwise_cons hc.1 List.mem_cons_self
    have bH : b ≤ H := hc.2 b List.mem_cons_self
    have u := (upTo_spec b (Z := Z) hZ.1).1
    have front : InBox H x b (upTo b Z).val.1 := by
      rw [u]
      refine ⟨(hZ.sub List.filter_sublist).1, fun z hz => ?_⟩
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hz
      exact ⟨(hZ.2 z h1).1, by simpa using h2, (hZ.2 z h1).2.2⟩
    have rest : InBox H b X (upTo b Z).val.2 := by
      rw [u]
      refine ⟨(hZ.sub List.filter_sublist).1, fun z hz => ?_⟩
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hz
      exact ⟨(by simpa using h2 : b < z.1).le, (hZ.2 z h1).2⟩
    obtain ⟨r1, rl, r2⟩ := install_count h0 hr hlo hhi hp bs b (upTo b Z).val.2 (by omega) bH ⟨hc.1.of_cons, fun c h => hc.2 c (List.mem_cons_of_mem _ h)⟩ rest
    obtain ⟨fl, f⟩ := feeds_count (abs_le.2 ⟨hx, hx'⟩) ps 0 h0 (by omega) hp.2
    obtain ⟨g1, g2⟩ := M.build ⟨x, b, lo, hi⟩ (feeds mk x 0 ps).val (upTo b Z).val.1 ⟨hx, bH, hlo, hhi, front, xb.le⟩ (fl.trans hp.1) fun q hq => ⟨(f q hq).1, M.moreP (Nat.zero_le m) (f q hq).2⟩
    obtain ⟨l, e⟩ := front_count x (abs_le.2 ⟨by omega, bH⟩) g1 _ _ _ (fun q hq => (f q hq).2) g2 r2
    simp only [install, val_bind, val_pure]
    refine ⟨fun s hs => ?_, l.trans rl, e⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨g1, hx, xb.le, bH, fill_fair _ fun z hz => (front.2 z hz).2.2⟩
    · exact r1 s hs

/-- **A new family** has no changes. -/
theorem family_count {mk : ℕ → Point → ℤ → Steps ρ} {ps : List Point} (h0 : Fresh P H ps.length ps mk) {lo hi : ℤ} (hlo : |lo| ≤ H) (hhi : |hi| ≤ H) {x X : ℤ} (hx : |x| ≤ H)
    {cuts : List ℤ} (hc : CutsIn H x cuts) (hp : Heads H r₀ ps) {Z : List Point} (hZ : InBox H x X Z) : FamK P N G H r₀ 0 (Family.build K mk lo hi x cuts ps Z).val :=
  have h := install_count M h0 le_rfl hlo hhi hp cuts x Z (abs_le.1 hx).1 (abs_le.1 hx).2 hc hZ
  ⟨h.2.2, h.2.1.trans_le hp.1, h.1, hlo, hhi⟩

omit M in
/-- The turned points of `Z`, by column. -/
theorem turn_box {X Y : ℤ} {Z : List Point} (h : InBox H 0 X Z) (hY : ∀ z ∈ Z, |Y + 1 - z.2| ≤ H) : InBox H 0 (X + 1) (turnS X Y Z).val := by
  rw [(turnS_spec X Y Z).1]
  refine ⟨?_, fun z hz => ?_⟩
  · rw [turn, List.pairwise_reverse, List.pairwise_map]
    exact h.1.imp fun h => by simp only [turnP]; omega
  · simp only [turn, List.mem_reverse, List.mem_map] at hz
    obtain ⟨z, h1, rfl⟩ := hz
    have := h.2 z h1
    exact ⟨by simp only [turnP]; omega, by simp only [turnP]; omega, hY z h1⟩

/-- A point whose height is within the bounds, also after the turn: what every phase has. -/
def Fine (H X Y : ℤ) (z : Point) : Prop := |z.2| ≤ H ∧ |(turnP X Y z).2| ≤ H

/-- What is asked of the grid of a term and its points: all coordinates between `-H` and `H`, columns from 0 on. -/
structure Site (H X Y : ℤ) (Z : List Point) : Prop where
  le : X ≤ H
  pos : 0 ≤ H
  box : InBox H 0 X Z
  turned : ∀ z ∈ Z, |Y + 1 - z.2| ≤ H

omit M in
theorem cuts_in {X : ℤ} (h : X ≤ H) (d : ℤ) (cs : List ℤ) : CutsIn H 0 (cutsOf d X 0 cs).val := ⟨(cutsOf_bounds d X 0 cs).1, fun b hb => ((cutsOf_bounds d X 0 cs).2 b hb).trans h⟩

/-! ### Low terms -/

/-- The first vectors of a low term, from its two oracles, have no changes. -/
def LowStart (P : ℕ → ρ → Prop) (H : ℤ) (S : Start σ ρ) (X Y l c w : ℤ) (Z : List Point) : Prop :=
  let Z' := Z.filter fun z => decide (z.2 ≤ c)
  Fresh P H 1 [(0, l)] (S.root w (S.build [(0, l)] Z).val) ∧ Fresh P H 1 [(0, Y - c)] (S.root (Y - l) (S.build [(0, Y - c)] (turnS X Y Z').val).val)

variable (hY : ∀ {r} t, P m r → (K.rd r t).val ≤ Y)
include hY

omit M hY in
theorem capture_grid (d : ℕ) (L : Low ρ γ τ ν) : (L.capture K d).val.X = L.X ∧ (L.capture K d).val.Y = L.Y := by
  simp only [Low.capture, val_bind]
  split <;> exact ⟨rfl, rfl⟩

omit M hY in
theorem push_grid (d D : ℕ) (L : Low ρ γ τ ν) (z : Point) (up : Bool) : (L.push K d D z up).val.X = L.X ∧ (L.push K d D z up).val.Y = L.Y := by
  have rest : ∀ b : Family ρ γ ν × List Wave, let R := (do
      let f ← L.fwd.edit K z up []
      match f.2.1 with
      | none => return L
      | some e =>
        let L' := { L with fwd := f.1, rot := b.1, log := ⟨Low.turnsW L.Y L.l L.c b.2, z.1, e.1, e.2⟩ :: L.log, count := L.count + 1 }
        if D ≤ L.count + 1 then L'.capture K d else return L' : Steps (Low ρ γ τ ν)).val; R.X = L.X ∧ R.Y = L.Y := by
    intro b
    simp only [val_bind]
    cases (L.fwd.edit K z up []).val.2.1 with
    | none => exact ⟨rfl, rfl⟩
    | some e =>
      simp only [val_ite]
      split_ifs
      · exact capture_grid d _
      · exact ⟨rfl, rfl⟩
  unfold Low.push
  by_cases hc : z.2 ≤ L.c
  · rw [if_pos hc]; exact rest _
  · rw [if_neg hc]; exact rest (L.rot, [])

/-- **The life of a low term**: at most `m` phases, at any points of the grid. -/
theorem low_life {S : Start σ ρ} (d D : ℕ) (δ : ℤ) {X Y₀ l c w : ℤ} {Z : List Point} (h0 : LowStart P H S X Y₀ l c w Z) (hZ : Site H X Y₀ Z) (hl : |l| ≤ H) (hw : |w| ≤ H)
    (hc : |Y₀ - c| ≤ H) (hl' : |Y₀ - l| ≤ H) (hr : 1 ≤ r₀) (hX : -H ≤ X) : ∀ zs : List (Point × Bool), (∀ z ∈ zs, Fine H X Y₀ z.1) → zs.length ≤ m →
      let L := zs.foldr (fun z L => (Low.push K d D L z.1 z.2).val) (Low.build K S d δ X Y₀ l c w Z).val
      LowK P N G T H r₀ Y m zs.length L ∧ L.X = X ∧ L.Y = Y₀
  | [], _, _ => by
    have h00 : |(0 : ℤ)| ≤ H := by simpa using hZ.pos
    have f := family_count M (ps := [(0, l)]) h0.1 hl hw h00 (cuts_in hZ.le δ []) ⟨hr, by simpa using ⟨h00, hl⟩⟩ hZ.box
    have b := family_count M (X := X + 1) (ps := [(0, Y₀ - c)]) h0.2 hc hl' h00 (cuts_in hZ.le δ []) ⟨hr, by simpa using ⟨h00, hc⟩⟩
      (turn_box (Z := Z.filter fun z => decide (z.2 ≤ c)) (hZ.box.sub List.filter_sublist) fun z hz => hZ.turned z (List.mem_filter.1 hz).1)
    simp only [List.foldr_nil, Low.build, val_bind, val_filterL]
    refine ⟨capture_low M hY (Nat.zero_le m) d ⟨f, b, M.moreP (Nat.zero_le m) (h0.2 0 _ X one_pos (by simp) (abs_le.2 ⟨by omega, hZ.le⟩)), fun i s hs => by simp at hs, by simp, Nat.zero_le _⟩, ?_⟩
    exact capture_grid ..
  | z :: zs, hf, h => by
    obtain ⟨a, gx, gy⟩ := low_life d D δ h0 hZ hl hw hc hl' hr hX zs (fun z hz => hf z (List.mem_cons_of_mem _ hz)) (Nat.le_of_succ_le h)
    have g := hf z List.mem_cons_self
    refine ⟨push_low M hY h d D a g.1 (by rw [gx, gy]; exact g.2) z.2, ?_⟩
    have := push_grid (K := K) d D (zs.foldr (fun z L => (Low.push K d D L z.1 z.2).val) (Low.build K S d δ X Y₀ l c w Z).val) z.1 z.2
    exact ⟨this.1.trans gx, this.2.trans gy⟩

end RangeLIS.BelowHalf.Route
