import RangeLIS.PaperText.FSmallEvent

/-!
# The size of the numbers in a route of `textS`: the birth

* `divide_in`, `single_in`: the pieces of the division lie in `0 … X`, for any sources in `0 … X` from east to west, also if there are more sources than `lem:tiling` allows.
* **`build_small`**, **`side_small`**: a new route.  `StartS`: what is asked of the static scores.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit Wave Shelf Frame Start Meter Waves Fits InBox Fair back back_spec)

/-! ### The division -/

/-- A piece between `0` and `X`. -/
def SlabIn (X : ℤ) (L : ℤ × ℤ) : Prop := 0 ≤ L.1 ∧ L.1 ≤ L.2 ∧ L.2 ≤ X

/-- Cuts from left to right between `0` and `X`. -/
def Cuts (X : ℤ) (l : List ℤ) : Prop := l.Pairwise (· < ·) ∧ ∀ y ∈ l, 0 ≤ y ∧ y ≤ X

theorem every_sub (q : ℕ) : ∀ (i : ℕ) (l : List ℤ), ∀ y ∈ (everyT q i l).val, y ∈ l
  | _, [], y, h => by simp [everyT] at h
  | i, x :: l, y, h => by
    have ih := every_sub q (i + 1) l
    simp only [everyT, val_bind, val_ite] at h
    split_ifs at h
    · exact (List.mem_cons.1 h).elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (ih y h)
    · exact List.mem_cons_of_mem _ (ih y h)

theorem insAll_cuts {X : ℤ} {xs l : List ℤ} (h : Cuts X l) (hx : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ X) : Cuts X (insAllT xs l).val :=
  have s := insAllT_spec (xs := xs) h.1
  ⟨s.1, fun y hy => ((s.2.1 y).1 hy).elim (hx y) (h.2 y)⟩

theorem main_cuts {R S : ℕ} {X : ℤ} {V : List ℤ} (hS : 1 ≤ S) (hX : 0 ≤ X) (hV : ∀ v ∈ V, 0 ≤ v ∧ v ≤ X) : Cuts X (mainT R S X V).val := by
  have q : (0 : ℤ) < (S : ℤ) * S := by positivity
  have m : Cuts X (multsT ((S : ℤ) * S) ((X / ((S : ℤ) * S)).toNat + 1) []).val := by
    rw [(multsT_spec _ _ _).1, List.append_nil]
    refine ⟨?_, fun y hy => ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun h => mul_lt_mul_of_pos_right (by exact_mod_cast h) q
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      have hj := List.mem_range.1 hj
      have d : 0 ≤ X / ((S : ℤ) * S) := Int.ediv_nonneg hX q.le
      exact ⟨by positivity, (mul_le_mul_of_nonneg_right (show (j : ℤ) ≤ X / ((S : ℤ) * S) by omega) q.le).trans (Int.ediv_mul_le X q.ne')⟩
  have a := insAll_cuts m (xs := (everyT (R * R) 0 V).val) fun y hy => hV y (every_sub _ _ _ y hy)
  simp only [mainT, val_bind]
  have s := insT_spec X a.1
  exact ⟨s.1, fun y hy => ((s.2.1 y).1 hy).elim (fun e => ⟨e ▸ hX, e.le⟩) (a.2 y)⟩

theorem pairs_in {X : ℤ} : ∀ {l : List ℤ}, Cuts X l → ∀ L ∈ (pairsT l).val, SlabIn X L
  | [], _, L, h => by simp [pairsT] at h
  | [_], _, L, h => by simp [pairsT] at h
  | a :: b :: l, hc, L, h => by
    simp only [pairsT, val_bind, val_pure] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨(hc.2 a (by simp)).1, (List.rel_of_pairwise_cons hc.1 List.mem_cons_self).le, (hc.2 b (by simp)).2⟩
    · exact pairs_in ⟨hc.1.of_cons, fun y hy => hc.2 y (List.mem_cons_of_mem _ hy)⟩ L h

theorem fresh_sub (M : List ℤ) : ∀ Ls : List (ℤ × ℤ), ∀ L ∈ (freshT M Ls).val, L ∈ Ls
  | [], L, h => by simp [freshT] at h
  | K :: Ls, L, h => by
    have ih := fresh_sub M Ls
    simp only [freshT, val_bind, val_pure] at h
    split_ifs at h
    · exact List.mem_cons_of_mem _ (ih L h)
    · exact (List.mem_cons.1 h).elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (ih L h)

theorem put_sub (K : ℤ × ℤ) : ∀ Ls : List (ℤ × ℤ), ∀ L ∈ (putP K Ls).val, L = K ∨ L ∈ Ls
  | [], L, h => by simpa [putP] using h
  | M :: Ls, L, h => by
    have ih := put_sub K Ls
    simp only [putP, val_bind, val_ite] at h
    split_ifs at h
    · exact List.mem_cons.1 h
    · exact (List.mem_cons.1 h).elim (fun e => .inr (e ▸ List.mem_cons_self)) fun h => (ih L h).imp id (List.mem_cons_of_mem _)

theorem putAll_sub : ∀ Ks Ls : List (ℤ × ℤ), ∀ L ∈ (putAllP Ks Ls).val, L ∈ Ks ∨ L ∈ Ls
  | [], Ls, L, h => .inr (by simpa [putAllP] using h)
  | K :: Ks, Ls, L, h => by
    simp only [putAllP, val_bind] at h
    rcases putAll_sub Ks _ L h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · exact (put_sub K Ls L h).imp (fun e => List.mem_cons.2 (.inl e)) id

/-- **The pieces of a division** lie between `0` and `X`. -/
theorem divide_in {R S : ℕ} {X : ℤ} {V : List ℤ} (hS : 1 ≤ S) (hX : 0 ≤ X) (hs : V.Pairwise (· < ·)) (hV : ∀ v ∈ V, 0 ≤ v ∧ v ≤ X) : ∀ L ∈ (divideT R S X V).val.2, SlabIn X L := by
  have m := main_cuts (R := R) hS hX hV
  cases V with
  | nil => simp [divideT]
  | cons s V =>
    simp only [divideT, val_bind, val_pure, val_filterL]
    intro L hL
    rcases putAll_sub _ _ L hL with h | h
    · exact pairs_in m L (List.mem_of_mem_filter h)
    · exact pairs_in (insAll_cuts ⟨hs, hV⟩ m.2) L (fresh_sub _ _ L h)

theorem single_in {R S : ℕ} {X : ℤ} (hS : 1 ≤ S) (hX : 0 ≤ X) : ∀ L ∈ (singleT R S X).val, SlabIn X L := by
  simp only [singleT, val_bind]
  exact pairs_in (main_cuts hS hX fun v hv => by obtain rfl := List.mem_singleton.1 hv; exact ⟨le_rfl, hX⟩)

/-! ### The birth -/

variable {ρ γ τ ν σ : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {m k r₀ : ℕ} {H : ℤ}

/-- **What is asked of the static scores**: the first profiles have the condition, for at most `r₀` sources and points between `-H` and `H`. -/
def StartS (P : ℕ → ρ → Prop) (H : ℤ) (r₀ : ℕ) (W : Start σ ρ) : Prop := ∀ (hi : ℤ) (ps Z : List Pt), |hi| ≤ H → (ps.length ≤ r₀ ∧ ∀ p ∈ ps, |p.1| ≤ H ∧ |p.2| ≤ H) → (Z.length ≤ r₀ ∧ ∀ p ∈ Z, |p.1| ≤ H ∧ |p.2| ≤ H) →
  ∀ (i : ℕ) (p : Pt) (x : ℤ), i < r₀ → |p.2| ≤ H → |x| ≤ H → P 0 (W.root hi (W.build ps Z).val i p x).val

theorem lines_small {mk : ℕ → Pt → ℤ → Steps ρ} {X : ℤ} (hmk : ∀ (i : ℕ) (p : Pt), i < r₀ → |p.2| ≤ H → P 0 (mk i p X).val) : ∀ vs : List (ℕ × Pt), (∀ v ∈ vs, v.1 < r₀ ∧ |v.2.1| ≤ H ∧ |v.2.2| ≤ H) →
    (linesT (γ := γ) (ν := ν) mk X vs).val.length = vs.length ∧ ∀ l ∈ (linesT (γ := γ) (ν := ν) mk X vs).val, LineS P N G H r₀ 0 l
  | [], _ => by simp [linesT]
  | v :: vs, h => by
    obtain ⟨i1, i2⟩ := lines_small hmk vs fun v hv => h v (List.mem_cons_of_mem _ hv)
    obtain ⟨a, b, c⟩ := h v List.mem_cons_self
    simp only [linesT, val_bind, val_pure]
    refine ⟨by simp only [List.length_cons, i1], fun l hl => ?_⟩
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨a, ⟨b, c⟩, by simp, hmk _ _ a c⟩
    · exact i2 l hl

variable (M : Meter K P N G T H r₀ m)
include M

theorem pieces_small {X lo hi : ℤ} (hX : X ≤ H) (hlo : |lo| ≤ H) (hhi : |hi| ≤ H) (on : ℕ → ℤ × ℤ → Steps Bool) {mk : ℕ → Pt → ℤ → Steps ρ} (hmk : ∀ (i : ℕ) (p : Pt) (x : ℤ), i < r₀ → |p.2| ≤ H → |x| ≤ H → P 0 (mk i p x).val)
    {Z : List Pt} {b : ℤ} (hZ : InBox H 0 b Z) : ∀ (Ls : List (ℤ × ℤ)) (ls : List (TLine ρ γ ν)), (∀ L ∈ Ls, SlabIn X L) → ls.length ≤ r₀ → (∀ l ∈ ls, LineS P N G H r₀ 0 l) → let q := piecesT K lo hi on mk Z.toArray Ls ls
    (∀ p ∈ q.val.1, PieceS G H 0 p) ∧ q.val.2.length = ls.length ∧ ∀ l ∈ q.val.2, LineS P N G H r₀ 0 l
  | [], ls, _, _, h => ⟨by simp [piecesT], rfl, h⟩
  | L :: Ls, ls, hL, hl, h => by
    obtain ⟨l1, l2, l3⟩ := hL L List.mem_cons_self
    have h1 : |L.1| ≤ H := by rw [abs_le]; omega
    have h2 : |L.2| ≤ H := by rw [abs_le]; omega
    have cut : InBox H L.1 L.2 (sliceT Z.toArray L).val := by
      rw [(sliceT_spec (n := Z.length) hZ.1 le_rfl L).1]
      refine ⟨hZ.1.sublist List.filter_sublist, fun z hz => ?_⟩
      obtain ⟨a, b⟩ := List.mem_filter.1 hz
      have b := of_decide_eq_true b
      exact ⟨b.1.le, b.2, (hZ.2 z a).2.2⟩
    obtain ⟨a1, a2, a3⟩ := make_small M (k := 0) (Nat.zero_le m) hlo hhi (L := L) ⟨by omega, l2, by omega⟩ (look := lookB on mk L) (put := putB L)
      (fun l w hl hw => by
        simp only [lookB, val_bind] at hw
        split_ifs at hw
        obtain rfl := Option.some.inj hw
        exact hmk _ _ _ hl.1 hl.2.1.2 h1)
      (fun g l w y hg hl hw hy => ⟨hl.1, hl.2.1, fun c hc => (List.mem_cons.1 hc).elim (fun e => e ▸ ⟨⟨h1, h2⟩, hg, hw, hy⟩) (hl.2.2.1 c), hl.2.2.2⟩) cut hl h
    obtain ⟨i1, i2, i3⟩ := pieces_small hX hlo hhi on hmk hZ Ls _ (fun L h => hL L (List.mem_cons_of_mem _ h)) (a2.trans_le hl) a3
    intro q
    simp only [q, piecesT, val_bind, val_pure]
    exact ⟨fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ a1) (i1 p), i2.trans a2, i3⟩

/-- **The birth of a route**, for any pieces between `0` and `X`, any test `on`, any random numbers. -/
theorem build_small {W : Start σ ρ} (hW : StartS P H r₀ W) (on : ℕ → ℤ × ℤ → Steps Bool) {X lo hi b : ℤ} (hX : 0 ≤ X ∧ X ≤ H) (hlo : |lo| ≤ H) (hhi : |hi| ≤ H) {Ps : List (ℤ × ℤ)} (hP : ∀ L ∈ Ps, SlabIn X L) {vs : List (ℕ × Pt)}
    (hv : vs.length ≤ r₀ ∧ ∀ v ∈ vs, v.1 < r₀ ∧ |v.2.1| ≤ H ∧ |v.2.2| ≤ H) {Z : List Pt} (hZ : InBox H 0 b Z) (hb : b ≤ H) (hl : Z.length ≤ r₀) : RouteS P N G H r₀ 0 (buildT K W on lo hi X Ps vs Z).val := by
  have new := hW hi (vs.map Prod.snd) Z hhi ⟨by rw [List.length_map]; exact hv.1, fun p hp => by obtain ⟨v, h, rfl⟩ := List.mem_map.1 hp; exact (hv.2 v h).2⟩
    ⟨hl, fun z hz => by obtain ⟨a, b, c⟩ := hZ.2 z hz; exact ⟨by rw [abs_le]; omega, c⟩⟩
  obtain ⟨a1, a2⟩ := lines_small (γ := γ) (N := N) (G := G) (X := X) (mk := fun i p x => W.root hi (W.build (vs.map Prod.snd) Z).val i p x) (fun i p h1 h2 => new i p X h1 h2 (by rw [abs_le]; omega)) vs hv.2
  obtain ⟨b1, b2, b3⟩ := pieces_small M hX.2 hlo hhi on new hZ Ps _ hP (a1.trans_le hv.1) a2
  simp only [buildT, val_bind, val_mapL, val_toArrayL, val_pure]
  exact ⟨b1, b3, (b2.trans a1).trans_le hv.1⟩

/-- **The birth of a route from its sources**, with the division. -/
theorem side_small {W : Start σ ρ} (hW : StartS P H r₀ W) {R S : ℕ} (hS : 1 ≤ S) {X lo hi b : ℤ} (hX : 0 ≤ X ∧ X ≤ H) (hlo : |lo| ≤ H) (hhi : |hi| ≤ H) {vs : List Pt} (hs : vs.Pairwise fun p q => q.1 < p.1)
    (hv : vs.length ≤ r₀ ∧ ∀ v ∈ vs, (0 ≤ v.1 ∧ v.1 ≤ X) ∧ |v.2| ≤ H)
    {Z : List Pt} (hZ : InBox H 0 b Z) (hb : b ≤ H) (hl : Z.length ≤ r₀) : RouteS P N G H r₀ 0 (sideT K W R S lo hi X vs Z).val := by
  obtain ⟨n1, -⟩ := numT_spec 0 vs
  simp only [sideT, val_bind, val_mapL, val_toArrayL, n1]
  refine build_small M hW _ hX hlo hhi (divide_in hS hX.1 (by rw [(back_spec _ _).1, List.append_nil, List.pairwise_reverse, List.pairwise_map]; exact hs) fun v h => ?_) ⟨by simpa using hv.1, fun v h => ?_⟩ hZ hb hl
  · rw [(back_spec _ _).1, List.append_nil, List.mem_reverse] at h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
    exact (hv.2 u hu).1
  · obtain ⟨⟨u, i⟩, hu, rfl⟩ := List.mem_map.1 h
    have i1 := List.snd_lt_of_mem_zipIdx hu
    obtain ⟨a, b⟩ := hv.2 u (List.fst_mem_of_mem_zipIdx hu)
    exact ⟨by dsimp only [Prod.swap]; have := hv.1; omega, by dsimp only [Prod.swap]; rw [abs_le]; omega, b⟩

end RangeLIS.PaperText.Below
