module

public import RangeLIS.BelowHalf.RouteGood

/-!
# Part 8: one edit of a route family

* `editSlabs_spec`: the piece `(s.a, s.b]` of the point gets the next version; the pieces before and after it keep points and version.
* `editLines_spec`: all lines are right for the new row of pieces: those that have begun at `s.a` by the ticket, those that begin strictly inside the piece by the given waves `es`
  (`Changes`), and for the others nothing changes.
* **`Family.edit_spec`**, `Edited`: both together, with the change of the last vectors and the number of steps, `≤ 4 κ (T + (r + 1) (g + 1))`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open Piece (Turns)
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Point → List Point → Prop} {n T κ : ℕ}
  {x₀ X lo hi : ℤ} {N N' : Past} {𝓕 : Set Frame} {ps Z Z' : List Point} {z : Point} {up : Bool}

theorem Slab.Is.other {s : Slab γ} (h : s.Is V n T lo hi N 𝓕 Z) (e : (s.frame lo hi).box Z' = (s.frame lo hi).box Z) (hN : Passes 𝓕 z N N')
    (hz : ¬ (s.frame lo hi).Has z) : s.Is V n T lo hi N' 𝓕 Z' where
  frame := h.frame
  geo := by rw [e]; exact h.geo
  base := hN.off _ h.frame hz _ _ h.base
  pts := by rw [e]; exact h.pts

theorem match_imp {α β : Type} {R S : α → β → Prop} : ∀ {l : List α} {l' : List β}, Match R l l' → (∀ a b, a ∈ l → R a b → S a b) → Match S l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, H => .cons (H _ _ (by simp) h) (match_imp t fun a b ha => H a b (by simp [ha]))

/-- The frame of a piece in a path is good. -/
theorem World.piece (W : World cov n T x₀ X lo hi N 𝓕 Z) {s : Slab γ} (h : x₀ ≤ s.a ∧ s.a < s.b ∧ s.b ≤ X) : (s.frame lo hi).Good n ((s.frame lo hi).box Z) :=
  box_good W.good ⟨h.2.1.le, h.1, h.2.2⟩ ⟨rfl, rfl⟩

theorem editSlabs_spec (G : K.Good V cov n T κ) (W : World cov n T x₀ X lo hi N 𝓕 Z) (W' : World cov n T x₀ X lo hi N' 𝓕 Z') (hN : Passes 𝓕 z N N') (hκ : 2 * lg n + 3 ≤ κ) (ht : Turns up z Z Z')
    (hy : lo < z.2 ∧ z.2 ≤ hi) (hX : z.1 ≤ X) : ∀ (ss : List (Slab γ)) (x : ℤ), x₀ ≤ x → Path x ss X → (∀ s ∈ ss, s.Is V n T lo hi N 𝓕 Z) → (∀ s ∈ ss, s.age < T) → x < z.1 →
    ∃ (A : List (Slab γ)) (s : Slab γ) (B : List (Slab γ)) (g : γ) (t : τ) (S : Shelf), (ss = A ++ s :: B ∧ (∀ a ∈ A, a.b < z.1) ∧ s.a < z.1 ∧ z.1 ≤ s.b) ∧
      (editSlabs K z up ss).val = (A ++ ⟨s.a, s.b, g, s.age + 1, S⟩ :: B, some ((s.a, s.b), g, t)) ∧ Slab.Is V n T lo hi N' 𝓕 Z' ⟨s.a, s.b, g, s.age + 1, S⟩ ∧
      V.tick t s.ver ((s.frame lo hi).box Z) g ((s.frame lo hi).box Z') ∧ (editSlabs K z up ss).cost ≤ ss.length + κ * (T + 1) := by
  intro ss
  induction ss with
  | nil => intro x _ h _ _ hx; exact absurd h (by simp only [Path]; omega)
  | cons s ss ih =>
    intro x h0 h hs hT hx
    by_cases c : s.b < z.1
    · obtain ⟨A, s', B, g, t, S, ⟨rfl, a1, a2⟩, a3, a4, a5, a6⟩ := ih s.b (by have := h.1; omega) h.2 (fun s hs' => hs s (by simp [hs'])) (fun s hs' => hT s (by simp [hs'])) c
      refine ⟨s :: A, s', B, g, t, S, ⟨rfl, fun a ha => ?_, a2⟩, ?_, a4, a5, ?_⟩
      · rcases List.mem_cons.1 ha with rfl | ha
        exacts [c, a1 a ha]
      · simp only [editSlabs, c, ↓reduceIte, val_bind, val_pure, a3, List.cons_append]
      · simp only [editSlabs, c, ↓reduceIte, cost_bind, cost_tick, cost_pure, List.length_cons]; omega
    · have hb := h.between s (by simp)
      have hf : (s.frame lo hi).x₀ < z.1 ∧ z.1 ≤ (s.frame lo hi).x₁ := ⟨by have := h.1.1; change s.a < z.1; omega, by change z.1 ≤ s.b; omega⟩
      have H := hs s (by simp)
      have ht' := turns_box (s.frame lo hi) ht hf hy
      have g1 := W.piece (s := s) ⟨h0.trans hb.1, hb.2⟩
      have g2 := W'.piece (s := s) ⟨h0.trans hb.1, hb.2⟩
      have hB := hN.here _ H.frame ⟨hf, hy⟩ _ _ H.base
      obtain ⟨⟨b1, b2, b3⟩, b4⟩ := G.edit z up H.geo (hT s (by simp)) ht' g2 (W'.sure _ H.frame _ _ (hT s (by simp)) hB)
      obtain ⟨k, k1, k2⟩ := H.pts
      obtain ⟨p1, p2⟩ := Shelf.put_spec g1.cols.2 k1 ht' g1.sorted g2.sorted ⟨hf.1.le, hf.2⟩
      refine ⟨[], s, ss, _, _, (s.pts.put z up).val, ⟨rfl, by simp, hf⟩, ?_, ⟨H.frame, b1, by change N' (s.frame lo hi) (s.age + 1) _; rw [b2]; exact hB, k + 1, p1, by change _ ≤ _ + (s.age + 1); omega⟩, b3, ?_⟩
      · simp only [editSlabs, c, ↓reduceIte, val_bind, val_pure, List.nil_append]
      · simp only [editSlabs, c, ↓reduceIte, cost_bind, cost_tick, cost_pure, List.length_cons]
        rw [Nat.mul_succ]; omega

/-- Columns without the point of the phase keep their scores. -/
theorem Turns.strip_off (h : Turns up z Z Z') {u v : ℤ} (hx : z.1 ≤ u ∨ v < z.1) (i j : ℤ) : strip Z' u v i j = strip Z u v i j := by
  have a := strip_box ⟨u, v, i, j⟩ Z' (i := i) (j := j) le_rfl le_rfl
  have b := strip_box ⟨u, v, i, j⟩ Z (i := i) (j := j) le_rfl le_rfl
  rw [turns_box_off ⟨u, v, i, j⟩ h hx] at a
  exact a.symm.trans b

/-- **The ticket for all lines**, and the given waves `es` for those that begin inside the piece. `s'` is the piece `s` after the edit. -/
theorem editLines_spec (G : K.Good V cov n T κ) {A B : List (Slab γ)} {s s' : Slab γ} {x : ℤ} {t : τ} (hP : Path x₀ (A ++ s :: B) X) (hab : s'.a = s.a ∧ s'.b = s.b)
    (hA : ∀ a ∈ A, a.b < x) (hs : s.a < x ∧ x ≤ s.b) (off : ∀ u v, x ≤ u ∨ v < x → ∀ i j, strip Z' u v i j = strip Z u v i j)
    (oA : ∀ a ∈ A, (a.frame lo hi).box Z' = (a.frame lo hi).box Z) (oB : ∀ a ∈ B, (a.frame lo hi).box Z' = (a.frame lo hi).box Z)
    (L : ∀ p ∈ A ++ s :: B, p.Is V n T lo hi N 𝓕 Z) (L' : s'.Is V n T lo hi N' 𝓕 Z') (ht : V.tick t s.ver ((s.frame lo hi).box Z) s'.ver ((s.frame lo hi).box Z')) :
    ∀ (Ls : List (Line ρ γ ν)) (es : List Wave), (∀ l ∈ Ls, l.Is V X lo hi Z (A ++ s :: B)) → Changes hi s.b Z Z' (inside s.a s.b (Ls.map Line.src)) es →
      let r := editLines K x s.a s.b s'.ver t es Ls
      (r.val.1.map Line.src = Ls.map Line.src ∧ ∀ l ∈ r.val.1, l.Is V X lo hi Z' (A ++ s' :: B)) ∧
      Match (fun (l : Line ρ γ ν) (e : Wave) => ∀ j, l.src.2 ≤ j → j ≤ hi →
        last l.src.2 (after lo hi Z' (A ++ s' :: B) l.src.1) (strip Z' l.src.1 (entry (A ++ s' :: B) X l.src.1) l.src.2) j =
          last l.src.2 (after lo hi Z (A ++ s :: B) l.src.1) (strip Z l.src.1 (entry (A ++ s :: B) X l.src.1) l.src.2) j + e.at j) Ls r.val.2 ∧
      r.cost ≤ ((2 * κ + 1) * ((A ++ s :: B).length + 1) + 1) * Ls.length + 1 := by
  have segA : ∀ y, after lo hi Z' A y = after lo hi Z A y := fun y => List.map_congr_left fun a ha => by simp only [Slab.seg, oA a (List.mem_filter.1 ha).1]
  have segB : ∀ y, after lo hi Z' B y = after lo hi Z B y := fun y => List.map_congr_left fun a ha => by simp only [Slab.seg, oB a (List.mem_filter.1 ha).1]
  have hf : s'.frame lo hi = s.frame lo hi := by simp only [Slab.frame, hab.1, hab.2]
  have hseg : s'.seg lo hi Z' = ⟨(s.seg lo hi Z).a, (s.seg lo hi Z).b, s'.ver, (s.frame lo hi).box Z'⟩ := by simp only [Slab.seg, hf, hab.1, hab.2]
  obtain ⟨p1, p2, p3⟩ := hP.split
  intro Ls
  induction Ls with
  | nil => intro es _ _; exact ⟨⟨rfl, by simp [editLines]⟩, .nil, by simp [editLines]⟩
  | cons l Ls ih =>
    intro es h he
    have ih := fun es => ih es fun l hl => h l (by simp [hl])
    have hl := h l (by simp)
    have hlen := carries_length hl
    have hle := after_length (lo := lo) (hi := hi) (x := l.src.1) (Z := Z) (A ++ s :: B)
    have hcost : (2 * κ + 1) * (l.run.cells.length + 1) ≤ (2 * κ + 1) * ((A ++ s :: B).length + 1) := Nat.mul_le_mul_left _ (by omega)
    by_cases c : l.src.1 ≤ s.a
    · have he' : inside s.a s.b ((l :: Ls).map Line.src) = inside s.a s.b (Ls.map Line.src) := by
        rw [List.map_cons, inside, List.filter_cons_of_neg (by simp; omega)]; rfl
      rw [he'] at he
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ih es he
      have hw : ∀ i, strip Z' l.src.1 (entry (A ++ s :: B) X l.src.1) l.src.2 i = strip Z l.src.1 (entry (A ++ s :: B) X l.src.1) l.src.2 i :=
        off _ _ (Or.inr ((entry_le hP s (by simp) c).trans_lt hs.1)) _
      have hl' := hl
      rw [Line.Is, after_append, if_pos c] at hl'
      have hlive : ∀ p ∈ after lo hi Z A l.src.1 ++ s.seg lo hi Z :: after lo hi Z B l.src.1, Live V lo hi p := by
        have := after_live (x := l.src.1) L
        rwa [after_append, if_pos c] at this
      obtain ⟨b1, b2, b3⟩ := editAt_spec G (s := s.seg lo hi Z) (g' := s'.ver) (Z' := (s.frame lo hi).box Z') (x := x) hs.2 ht (by rw [← hseg]; exact L'.live) _ _ _ _
        (fun a ha => by obtain ⟨p, p1, rfl⟩ := after_mem ha; exact hA p p1) hlive hl'
      rw [← hseg] at b1 b2
      have hlive' : ∀ p ∈ after lo hi Z A l.src.1 ++ s'.seg lo hi Z' :: after lo hi Z B l.src.1, Live V lo hi p := fun p hp => by
        rcases List.mem_append.1 hp with hp | hp
        · exact hlive p (by simp [hp])
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact L'.live
          · exact hlive p (by simp [hp])
      simp only [editLines, c, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.map_cons, List.length_cons]
      refine ⟨⟨by rw [a1], fun m hm => ?_⟩, .cons (fun j j1 j2 => ?_) a3, ?_⟩
      · rcases List.mem_cons.1 hm with rfl | hm
        · rw [Line.Is, after_append, if_pos (by rw [hab.1]; exact c), segA, segB, entry_swap hab.1]
          exact carries_congr G hlive' (fun i _ _ => (hw i).symm) b1
        · exact a2 m hm
      · rw [after_append, after_append, if_pos (by rw [hab.1]; exact c), if_pos c, segA, segB, entry_swap hab.1, ← b2 j j1 j2]
        exact last_congr _ (fun i _ _ => hw i) j j1 j2
      · rw [Nat.mul_succ]; omega
    · have hsame : after lo hi Z' (A ++ s' :: B) l.src.1 = after lo hi Z (A ++ s :: B) l.src.1 := by
        rw [after_append, after_append, if_neg (by rw [hab.1]; exact c), if_neg c, segA, segB]
      have hlive := after_live (x := l.src.1) L
      by_cases d : l.src.1 < s.b
      · have he' : inside s.a s.b ((l :: Ls).map Line.src) = l.src :: inside s.a s.b (Ls.map Line.src) := by
          rw [List.map_cons, inside, List.filter_cons_of_pos (by simp; omega)]; rfl
        rw [he'] at he
        cases he with
        | @cons _ e _ es he1 he2 =>
          obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ih es he2
          have hen : entry (A ++ s :: B) X l.src.1 = s.b := by
            rw [entry_skip fun a ha => by have := p1.between a ha; omega, entry, if_neg c]; exact entry_first p3 d.le
          have hl' := hl
          rw [Line.Is, hen] at hl'
          obtain ⟨b1, b2, b3⟩ := wave_spec G _ _ _ _ e hlive hl'
          simp only [editLines, c, d, headW, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.map_cons, List.length_cons]
          refine ⟨⟨by rw [a1], fun m hm => ?_⟩, .cons (fun j j1 j2 => ?_) a3, ?_⟩
          · rcases List.mem_cons.1 hm with rfl | hm
            · rw [Line.Is, hsame, entry_swap hab.1, hen]
              exact carries_congr G hlive (fun i i1 i2 => (he1 i i1 i2).symm) b1
            · exact a2 m hm
          · rw [hsame, entry_swap hab.1, hen, ← b2 j j1 j2]
            exact last_congr _ (fun i i1 i2 => he1 i i1 i2) j j1 j2
          · rw [Nat.mul_succ]; omega
      · have he' : inside s.a s.b ((l :: Ls).map Line.src) = inside s.a s.b (Ls.map Line.src) := by
          rw [List.map_cons, inside, List.filter_cons_of_neg (by simp; omega)]; rfl
        rw [he'] at he
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ih es he
        have hw : ∀ i, strip Z' l.src.1 (entry (A ++ s :: B) X l.src.1) l.src.2 i = strip Z l.src.1 (entry (A ++ s :: B) X l.src.1) l.src.2 i := off _ _ (Or.inl (by omega)) _
        simp only [editLines, c, d, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.map_cons, List.length_cons]
        refine ⟨⟨by rw [a1], fun m hm => ?_⟩, .cons (fun j j1 j2 => ?_) a3, ?_⟩
        · rcases List.mem_cons.1 hm with rfl | hm
          · rw [Line.Is, hsame, entry_swap hab.1]; exact carries_congr G hlive (fun i _ _ => (hw i).symm) hl
          · exact a2 m hm
        · rw [hsame, entry_swap hab.1, at_none, add_zero]; exact last_congr _ (fun i _ _ => hw i) j j1 j2
        · rw [Nat.mul_succ]; omega

/-- What one edit does to a family: the pieces `A`, `s`, `B` become `A`, `s'`, `B`, by the ticket `t`. -/
structure Edited (V : KitInv ρ γ τ ν) (n T : ℕ) (x₀ X lo hi : ℤ) (N' : Past) (𝓕 : Set Frame) (ps : List Point) (z : Point) (Z Z' : List Point) (R : Family ρ γ ν)
    (r : Family ρ γ ν × Option (γ × τ) × List Wave) (A : List (Slab γ)) (s s' : Slab γ) (B : List (Slab γ)) (t : τ) : Prop where
  old : R.slabs = A ++ s :: B
  new : r.1.slabs = A ++ s' :: B
  ticket : r.2.1 = some (s'.ver, t)
  before : ∀ a ∈ A, a.b < z.1
  here : s.a < z.1 ∧ z.1 ≤ s.b
  same : s'.a = s.a ∧ s'.b = s.b ∧ s'.age = s.age + 1
  tick : V.tick t s.ver ((s.frame lo hi).box Z) s'.ver ((s.frame lo hi).box Z')
  others : ∀ a, a ∈ A ∨ a ∈ B → (a.frame lo hi).box Z' = (a.frame lo hi).box Z
  good : r.1.Is V n T x₀ X lo hi N' 𝓕 ps Z'
  waves : Changes hi X Z Z' ps r.2.2

/-- **One edit of a route family.** -/
theorem Family.edit_spec (G : K.Good V cov n T κ) (W : World cov n T x₀ X lo hi N 𝓕 Z) (W' : World cov n T x₀ X lo hi N' 𝓕 Z') (hN : Passes 𝓕 z N N')
    (hκ : 2 * lg n + 3 ≤ κ) {R : Family ρ γ ν} (H : R.Is V n T x₀ X lo hi N 𝓕 ps Z)
    (hT : ∀ s ∈ R.slabs, s.age < T) (ht : Turns up z Z Z') (hx : x₀ < z.1 ∧ z.1 ≤ X) (hy : lo < z.2 ∧ z.2 ≤ hi)
    {es : List Wave} (he : ∀ s ∈ R.slabs, s.a < z.1 → z.1 ≤ s.b → Changes hi s.b Z Z' (inside s.a s.b ps) es) :
    ∃ A s s' B t, Edited V n T x₀ X lo hi N' 𝓕 ps z Z Z' R (R.edit K z up es).val A s s' B t ∧ (R.edit K z up es).cost ≤ 4 * κ * (T + (R.lines.length + 1) * (R.slabs.length + 1)) := by
  obtain ⟨A, s, B, g, t, S, ⟨a1, a2, a3⟩, a4, a5, a6, a7⟩ := editSlabs_spec G W W' hN hκ ht hy hx.2 R.slabs x₀ le_rfl H.path H.slabs hT hx.1
  have hP := H.path
  rw [a1] at hP
  obtain ⟨p1, p2, p3⟩ := hP.split
  have oA : ∀ a ∈ A, (a.frame lo hi).box Z' = (a.frame lo hi).box Z := fun a ha => turns_box_off _ ht (Or.inr (a2 a ha))
  have oB : ∀ a ∈ B, (a.frame lo hi).box Z' = (a.frame lo hi).box Z := fun a ha => turns_box_off _ ht (Or.inl (a3.2.trans (p3.between a ha).1))
  have off : ∀ a, a ∈ A ∨ a ∈ B → ¬ (a.frame lo hi).Has z := fun a ha h => by
    have h1 : a.a < z.1 ∧ z.1 ≤ a.b := h.1
    rcases ha with ha | ha
    · have := a2 a ha; omega
    · have := (p3.between a ha).1; omega
  have hL := H.lines
  have hS := H.slabs
  rw [a1] at hL hS
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := editLines_spec G (s := s) (s' := ⟨s.a, s.b, g, s.age + 1, S⟩) (x := z.1) hP ⟨rfl, rfl⟩ a2 a3 (fun _ _ => Turns.strip_off ht) oA oB hS a5 a6 R.lines es hL
    (by rw [H.srcs]; exact he s (by rw [a1]; simp) a3.1 a3.2)
  have hr : (R.edit K z up es).val = (⟨R.lo, R.hi, A ++ ⟨s.a, s.b, g, s.age + 1, S⟩ :: B, (editLines K z.1 s.a s.b g t es R.lines).val.1⟩, some (g, t), (editLines K z.1 s.a s.b g t es R.lines).val.2) := by
    simp only [Family.edit, val_bind, a4, val_pure]
  have hI : (R.edit K z up es).val.1.Is V n T x₀ X lo hi N' 𝓕 ps Z' := by
    rw [hr]
    refine ⟨H.axes, Path.swap (s := s) rfl rfl hP, fun a ha => ?_, H.sources, b1.trans H.srcs, b2⟩
    · rcases List.mem_append.1 ha with ha | ha
      · exact (hS a (by simp [ha])).other (oA a ha) hN (off a (Or.inl ha))
      · rcases List.mem_cons.1 ha with rfl | ha
        · exact a5
        · exact (hS a (by simp [ha])).other (oB a ha) hN (off a (Or.inr ha))
  refine ⟨A, s, ⟨s.a, s.b, g, s.age + 1, S⟩, B, t, ⟨a1, by rw [hr], by rw [hr], a2, a3, ⟨rfl, rfl, rfl⟩, a6, fun a ha => ha.elim (oA a) (oB a), hI, ?_⟩, ?_⟩
  · have hsrc := H.srcs
    have e : (R.edit K z up es).val.2.2 = (editLines K z.1 s.a s.b g t es R.lines).val.2 := by rw [hr]
    have e' : (R.edit K z up es).val.1.slabs = A ++ ⟨s.a, s.b, g, s.age + 1, S⟩ :: B := by rw [hr]
    rw [e, ← hsrc]
    refine List.forall₂_map_left_iff.2 ?_
    refine match_imp b3 fun l e hl h j j1 j2 => ?_
    have hp : l.src ∈ ps := by rw [← hsrc]; exact List.mem_map_of_mem hl
    have h1 := hI.last W'.good.sorted hp j1 j2
    have h2 := H.last W.good.sorted hp j1 j2
    rw [e'] at h1; rw [a1] at h2
    rw [← h1, ← h2]; exact h j j1 j2
  · rw [← a1] at b4
    simp only [Family.edit, val_bind, cost_bind, a4, cost_pure, add_zero]
    have h1 := G.pos.1
    generalize R.lines.length = r at *
    generalize R.slabs.length = g' at *
    nlinarith [Nat.zero_le (r * g'), Nat.mul_le_mul h1 (Nat.zero_le (r * g')), Nat.mul_le_mul h1 (le_refl (r * g')), Nat.mul_le_mul h1 (le_refl r), Nat.mul_le_mul h1 (le_refl g'), Nat.mul_le_mul_left κ G.pos.2]

end RangeLIS.BelowHalf.Route
