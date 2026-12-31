import RangeLIS.Curve.KSizeFindSel

/-!
# The size of the stored numbers, the versions of the small terms (2): one event

**Paper:** `sec:formal`, "The size of the numbers".

`lay_new`, `lay_step`: a version of a layer of a high term; `ord_step`: one of an ordinary term; `sel_new`, `sel_step`: the selector of a layer.  For any points and events.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.BelowHalf.Piece (winOf rects rectOne rectTwo rects_mem rectOne_in rectTwo_in)
open RangeLIS.BelowHalf.Sel (build_in build_thin upto upto_in)
open RangeLIS.Curve.Little
open DynLIS.CubeBlock.K3 (first last first_range last_range)

variable {σs σl : Type} {V Y C : ℤ} {K : Kit σs σl} {q : Site} {m k : ℕ} {S : ℕ → σs → Prop} {G : ℕ → σl → Prop}

/-- What does not change in a layer, with the number of its pivots. -/
def layOk (Y : ℤ) (l : Lay) : Prop := layIn Y l ∧ (l.ps.size : ℤ) + 1 ≤ Y

theorem layOk.last {l : Lay} (h : layOk Y l) : |l.last| ≤ Y := by
  have := h.2; unfold Lay.last; rw [abs_le]; omega

theorem ver_in {t : BelowHalf.Term} (ht : tmIn Y t) {l : Lay} (hl : layOk Y l) (hV : 2 * Y + 3 ≤ V) {st : σl} (hs : G k st) {VA VC : List Shift} (h1 : shiftsIn V VA) (h2 : shiftsIn V VC) {A C : Option RectIndex}
    (h3 : ∀ I, A = some I → Sized V (indexN I)) (h4 : ∀ I, C = some I → Sized V (indexN I)) (K : Kit σs σl) (q : Site) : layVerIn V (G k) (layVerT K q t l st VA VC A C).val := by
  have hp := hl.last
  obtain ⟨ps, x₀, x₁, z₀, z₁, fx⟩ := l
  obtain ⟨⟨-, a1, a2, a3, a4⟩, -⟩ := hl
  obtain ⟨kd, tl, th, tv, tw⟩ := t
  obtain ⟨t1, t2, t3, t4⟩ := ht
  have y0 : 0 ≤ Y := (abs_nonneg _).trans a1
  have z : |(-0 : ℤ)| ≤ Y := by simpa using y0
  have n : ∀ {x : ℤ}, |x| ≤ Y → |-x| ≤ Y := fun h => by rwa [abs_neg]
  simp only [layVerT, edgeOf, val_bind, val_pure, val_ite]
  exact ⟨hs, ⟨h1, h2⟩, ⟨h3, h4⟩, edge_in ⟨⟨a1, hp⟩, t3, t4⟩ hV _ _, edge_in ⟨⟨a2, hp⟩, t3, t4⟩ hV _ _, edge_in ⟨⟨n a3, z⟩, n t2, n t1⟩ hV _ _, edge_in ⟨⟨n a4, z⟩, n t2, n t1⟩ hV _ _⟩

theorem shifts_nil (hV : 0 ≤ V) : shiftsIn V [] := ⟨by simpa using hV, by simp⟩

/-- What the birth asks of a term: its box and its points. -/
def entIn (C : ℤ) (e : Item) : Prop := tmIn C e.term ∧ ∀ z ∈ e.pts, PtIn C z

/-- **A layer at the birth.** -/
theorem lay_new (hK : KitIn K q C m S G) (hCY : C ≤ Y) (hmY : (m : ℤ) + 1 ≤ Y) (hV : 14 * Y + 5 ≤ V) {e : Item} (he : entIn C e) (hl : e.pts.length ≤ m) (j : ℕ) {P : List Point} (hP : ∀ z ∈ P, PtIn C z) (hn : P.length ≤ m) :
    layOk Y (layBuildT K q e j P).val.1 ∧ layVerIn V (G 0) (layBuildT K q e j P).val.2 := by
  have up : ∀ {x : ℤ}, |x| ≤ C → |x| ≤ Y := fun h => h.trans hCY
  have ok : layOk Y (layBuildT K q e j P).val.1 := ⟨lay_in K q e j (fun z hz => ⟨up (hP z hz).1, up (hP z hz).2⟩) (by omega), by
    show ((P.toArray.size : ℕ) : ℤ) + 1 ≤ Y
    rw [List.size_toArray]; omega⟩
  obtain ⟨t1, t2, t3, t4⟩ := he.1
  exact ⟨ok, ver_in ⟨up t1, up t2, up t3, up t4⟩ ok (by omega) (hK.leg_new _ _ _ he.2 hP hl hn) (shifts_nil (by omega)) (shifts_nil (by omega)) (by simp) (by simp) K q⟩

/-- **A layer at an event on the span.** -/
theorem lay_step (hK : KitIn K q C m S G) (hmY : (m : ℤ) + 1 ≤ Y) (hV : 14 * Y + 5 ≤ V) {t : BelowHalf.Term} (ht : tmIn Y t) {l : Lay} (hl : layOk Y l) (up : Bool) (z : Point) {v : LayVer σl} (hv : layVerIn V (G k) v) :
    layVerIn V (G (k + 1)) (layEventT K q t up z l v).val := by
  obtain ⟨g, len⟩ := hK.leg_event z up hv.1
  have hp := hl.last
  have ht' := id ht
  obtain ⟨kd, tl, th, tv, tw⟩ := t
  obtain ⟨t1, t2, t3, t4⟩ := ht'
  have y0 : 0 ≤ Y := (abs_nonneg _).trans t1
  have z0 : |(0 : ℤ)| ≤ Y := by simpa using y0
  set xs := ((K.legs q.spot).event v.st z up).val.2.2 with hxs
  have rA := rectOne_in (Y := Y) (V := Y + 1) (t := ⟨kd, tl, th, tv, tw⟩) ⟨t1, t2, t3, t4⟩ le_rfl l.ps xs (by omega)
  have rC := rectTwo_in (Y := Y) (V := Y + 1) (t := ⟨kd, tl, th, tv, tw⟩) ⟨t1, t2, t3, t4⟩ le_rfl l.ps xs (by omega)
  have nA := rects_len (fun p o => return rectOne ⟨kd, tl, th, tv, tw⟩ l.ps p o) xs 0
  have nC := rects_len (fun p o => return rectTwo ⟨kd, tl, th, tv, tw⟩ l.ps p o) xs 0
  have sg := sign_in up
  simp only [layEventT, rectsA, rectsC, val_bind, val_mapL, ← hxs]
  refine ver_in ht hl (by omega) g ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ K q
  · simp only [List.length_map]; omega
  · intro x hx
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, b, u, w⟩ := rA R hR
    simp only [abs_le] at a b u w ⊢
    rw [abs_le] at sg
    refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> omega
  · simp only [List.length_map]; omega
  · intro x hx
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, b, u, w⟩ := rC R hR
    simp only [abs_le] at a b u w ⊢
    rw [abs_le] at sg
    refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> omega
  · intro I hI
    cases hI
    refine index_of ⟨⟨t1, t2⟩, z0, hp⟩ hV (by simp only [List.length_map]; omega) fun x hx => ?_
    simp only [List.map_map, List.mem_map, Function.comp] at hx
    obtain ⟨R, -, rfl⟩ := hx
    exact sg
  · intro I hI
    cases hI
    refine index_of ⟨⟨z0, hp⟩, t3, t4⟩ hV (by simp only [List.length_map]; omega) fun x hx => ?_
    simp only [List.map_map, List.mem_map, Function.comp] at hx
    obtain ⟨R, -, rfl⟩ := hx
    exact sg

/-! ### The selector -/

variable {D : ℕ}

theorem min_in : ∀ (L : List (ℤ × ℤ)) (c : ℤ), |c| ≤ V → (∀ p ∈ L, |p.1| ≤ V) → (Rates.minT c L).val.length = L.length ∧ ∀ x ∈ (Rates.minT c L).val, |x| ≤ V
  | [], c, _, _ => by simp [Rates.minT]
  | p :: L, c, hc, h => by
    have hp := h p List.mem_cons_self
    have c' : |if p.1 ≤ p.2 then min c p.1 else c| ≤ V := by split_ifs <;> [exact abs_min_le_max_abs_abs.trans (max_le hc hp); exact hc]
    obtain ⟨a, b⟩ := min_in L _ c' fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [Rates.minT, val_bind, val_pure, List.length_cons]
    exact ⟨by rw [a], fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ c') (b x)⟩

theorem max_in {b : ℤ} (hb : |b| ≤ V) : ∀ (L : List (ℤ × ℤ)), (∀ p ∈ L, |p.2| ≤ V) → (Rates.maxT b L).val.1.length = L.length ∧ (∀ x ∈ (Rates.maxT b L).val.1, |x| ≤ V) ∧ |(Rates.maxT b L).val.2| ≤ V
  | [], _ => by simpa [Rates.maxT] using hb
  | p :: L, h => by
    have hp := h p List.mem_cons_self
    obtain ⟨a, c, d⟩ := max_in hb L fun x hx => h x (List.mem_cons_of_mem _ hx)
    have c' : |if p.1 ≤ p.2 then max (Rates.maxT b L).val.2 p.2 else (Rates.maxT b L).val.2| ≤ V := by split_ifs <;> [exact abs_max_le_max_abs_abs.trans (max_le d hp); exact d]
    simp only [Rates.maxT, val_bind, val_pure, List.length_cons]
    exact ⟨by rw [a], fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ c') (c x), c'⟩

theorem ends_in {u v : ℤ} (hu : |u| + 1 ≤ V) (hv : |v| + 1 ≤ V) {L : List (ℤ × ℤ)} (hl : (L.length : ℤ) ≤ V) (h : ∀ p ∈ L, |p.1| ≤ V ∧ |p.2| ≤ V) : endsIn V (Rates.endsT u v L).val := by
  have u1 : |u - 1| ≤ V := (abs_sub _ _).trans (by simpa using hu)
  have v1 : |v + 1| ≤ V := (abs_add_le _ _).trans (by simpa using hv)
  obtain ⟨a, b⟩ := min_in L (v + 1) v1 fun p hp => (h p hp).1
  obtain ⟨c, d, -⟩ := max_in u1 L fun p hp => (h p hp).2
  simp only [Rates.endsT, val_bind, val_pure, val_toArrayL]
  exact ⟨⟨by simpa [a] using hl, by simpa [c] using hl⟩, by simpa using b, by simpa using d⟩

/-- The numbers of a layer as the selector gets them. -/
def geoIn (Y : ℤ) (g : Rates.Geo) : Prop := (|g.x0| ≤ Y ∧ |g.x1| ≤ Y) ∧ (|g.z0| ≤ Y ∧ |g.z1| ≤ Y) ∧ 0 ≤ g.r ∧ g.r + 1 ≤ Y

theorem geo_in {t : BelowHalf.Term} (ht : tmIn Y t) {l : Lay} (hl : layOk Y l) : geoIn Y (Few.geoOf t l) := by
  obtain ⟨kd, tl, th, tv, tw⟩ := t
  exact ⟨⟨ht.1, ht.2.1⟩, ⟨ht.2.2.1, ht.2.2.2⟩, Int.natCast_nonneg _, hl.2⟩

/-- **The build of a selector**, at the birth and at every `D`-th event. -/
theorem sel_new (R : Rates.Legs) {g : Rates.Geo} (hg : geoIn Y g) (hV : 2 * Y + 3 ≤ V) : selIn V D (Rates.buildT D R g).val := by
  obtain ⟨⟨x0, x1⟩, ⟨z0, z1⟩, r0, r1⟩ := hg
  have n : ∀ {x : ℤ}, |x| ≤ Y → |-x| ≤ Y := fun h => by rwa [abs_neg]
  have one : |(1 : ℤ)| ≤ Y := by rw [abs_one]; omega
  simp only [Rates.buildT, val_bind, val_ite]
  split_ifs with h
  · exact ⟨by simp only [val_pure, abs_zero]; omega, ⟨by simp, by simp⟩, by simp, rfl, Nat.zero_le _⟩
  · simp only [val_bind, val_pure]
    have mr := last_range (fun k => do let t ← R.h k; return decide (t < g.mu)) (show (1 : ℤ) ≤ g.r + 1 by omega)
    set m := (last 1 g.r fun k => do let t ← R.h k; return decide (t < g.mu)).val with hm
    refine ⟨by change |m| ≤ V; rw [abs_le]; omega, ⟨fun T hT => ?_, fun T hT => ?_⟩, by simp, rfl, Nat.zero_le _⟩
    · simp only [Rates.lowT, val_bind, val_ite] at hT
      split_ifs at hT with hc
      · simp only [val_bind, val_pure, Option.some.injEq] at hT
        subst hT
        refine tree_of (Y := Y) ⟨x0, x1, one, by change |m| ≤ Y; rw [abs_le]; omega, z1, fun _ _ => z0.trans (by omega)⟩ hV fun y hy => ?_
        have := upto_in m _ 2 le_rfl y hy
        rw [abs_le]; omega
    · simp only [Rates.upT, val_bind, val_ite] at hT
      split_ifs at hT with hc
      · simp only [val_bind, val_pure, Option.some.injEq] at hT
        subst hT
        refine tree_of (Y := Y) ⟨n z1, n z0, by change |-g.r| ≤ Y; rw [abs_le]; omega, by change |-(m + 1)| ≤ Y; rw [abs_le]; omega, n x0, fun _ _ => (n x1).trans (by omega)⟩ hV fun y hy => ?_
        have := upto_in (-(m + 1)) _ (-g.r + 1) le_rfl y hy
        rw [abs_le]; omega

/-- **One event on the span.** -/
theorem sel_step (R : Rates.Legs) {g : Rates.Geo} (hg : geoIn Y g) (hV : 2 * Y + 3 ≤ V) {s : Rates.Selector} (hs : selIn V D s) {a c : List (ℤ × ℤ)} (ha : (a.length : ℤ) ≤ V ∧ ∀ p ∈ a, |p.1| ≤ V ∧ |p.2| ≤ V)
    (hc : (c.length : ℤ) ≤ V ∧ ∀ p ∈ c, |p.1| ≤ V ∧ |p.2| ≤ V) : selIn V D (Rates.eventT D R g s a c).val := by
  have y0 : 0 ≤ Y := (abs_nonneg _).trans hg.1.1
  simp only [Rates.eventT, val_bind, val_ite]
  split_ifs with h1 h2
  · exact hs
  · exact sel_new R hg hV
  · obtain ⟨p, tr, lg, len, k⟩ := hs
    simp only [val_bind, val_pure]
    refine ⟨p, tr, fun e he => ?_, by simp only [List.length_cons, len], by simp only; omega⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨ends_in (by have := hg.1.1; omega) (by have := hg.1.2; omega) ha.1 ha.2, ends_in (by have := hg.2.1.1; omega) (by have := hg.2.1.2; omega) hc.1 hc.2⟩
    · exact lg e he

theorem spread_in (hV : 1 ≤ V) : ∀ (n : ℕ) (p : ℤ) (L : List Shift), (∀ x ∈ L, |x.2.1| ≤ V ∧ |x.2.2.1| ≤ V) → (Few.spreadT n p L).val.length = n ∧ ∀ x ∈ (Few.spreadT n p L).val, |x.1| ≤ V ∧ |x.2| ≤ V
  | 0, _, _, _ => by simp [Few.spreadT]
  | n + 1, p, [], h => by
    obtain ⟨a, b⟩ := spread_in hV n (p + 1) [] h
    simp only [Few.spreadT, val_bind, val_pure, List.length_cons]
    exact ⟨by rw [a], fun x hx => (List.mem_cons.1 hx).elim (fun e => by subst e; simp; omega) (b x)⟩
  | n + 1, p, v :: L, h => by
    simp only [Few.spreadT, val_bind, val_ite]
    split_ifs
    · obtain ⟨a, b⟩ := spread_in hV n (p + 1) L fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [val_bind, val_pure, List.length_cons]
      exact ⟨by rw [a], fun x hx => (List.mem_cons.1 hx).elim (fun e => by subst e; exact h v List.mem_cons_self) (b x)⟩
    · obtain ⟨a, b⟩ := spread_in hV n (p + 1) (v :: L) h
      simp only [val_bind, val_pure, List.length_cons]
      exact ⟨by rw [a], fun x hx => (List.mem_cons.1 hx).elim (fun e => by subst e; simp; omega) (b x)⟩

end RangeLIS.Curve.Size
