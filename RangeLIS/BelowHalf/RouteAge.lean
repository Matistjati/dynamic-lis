module

public import RangeLIS.BelowHalf.RouteRefresh

/-!
# Part 8: ages, new installations, and the cost of an ordinary family

`Refreshed`: what `refresh m` does: the family stays right for the same points, all pieces are younger than `m`, columns and sources stay.

**Cost.** One new installation takes at most `C = fresh κ T r g = 12 κ (T² + (r + 1) (g + 1))` steps, and the piece has made `m` edits of its own since the last one. So with the sum of
the ages as potential, `m · steps + C · ages after ≤ m (g + 1) + C · ages before` (`refresh_spec`), and one edit adds one to the ages.

* **`Family.refresh_spec`**, **`Family.push_spec`**: the same for a family; `push` is one edit of an ordinary family, whose pieces live for `T` edits.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open Piece (Turns)
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Point → List Point → Prop} {n T κ : ℕ}
  {x₀ X lo hi : ℤ} {N N' : Past} {𝓕 : Set Frame} {ps Z Z' : List Point}

/-- The ages of all pieces together. -/
def ages (ss : List (Slab γ)) : ℕ := (ss.map Slab.age).sum

/-- One new installation of a piece, with at most `r` lines through at most `g` pieces. -/
def fresh (κ T r g : ℕ) : ℕ := 12 * κ * (T ^ 2 + (r + 1) * (g + 1))

theorem fresh_bound {κ T r g a m i b f w L : ℕ} (hκ : 1 ≤ κ) (hT : 1 ≤ T) (hL : 2 * L + 3 ≤ κ) (hz : m ≤ 2 * T ^ 2) (ha : a ≤ T) (h1 : i ≤ (2 * L + 2) * (2 * T ^ 2 + a) + 1)
    (h2 : b ≤ (g + 2) * r + 1) (h3 : f ≤ κ * (m + T)) (h4 : w ≤ (L + 3) * (m + 1)) : i + b + f + w + ((g + 2) * r + 1) ≤ fresh κ T r g := by
  have e1 : (2 * L + 2) * (2 * T ^ 2 + a) ≤ κ * (2 * T ^ 2 + T) := Nat.mul_le_mul (by omega) (by omega)
  have e2 : (L + 3) * (m + 1) ≤ 2 * κ * (2 * T ^ 2 + 1) := Nat.mul_le_mul (by omega) (by omega)
  have e3 : κ * (m + T) ≤ κ * (2 * T ^ 2 + T) := Nat.mul_le_mul_left _ (by omega)
  have e4 : T ≤ T ^ 2 := by nlinarith
  have e5 : κ * T ≤ κ * T ^ 2 := Nat.mul_le_mul_left _ e4
  have e6 : (g + 2) * r ≤ 2 * κ * ((r + 1) * (g + 1)) := by nlinarith [Nat.zero_le (r * g), Nat.mul_le_mul hκ (le_refl (r * g)), Nat.mul_le_mul hκ (le_refl r), Nat.mul_le_mul hκ (le_refl g)]
  have e7 : κ ≤ κ * ((r + 1) * (g + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
  unfold fresh
  nlinarith

theorem refresh_spec (G : K.Good V cov n T κ) (W : World cov n T x₀ X lo hi N 𝓕 Z) (hκ : 2 * lg n + 3 ≤ κ) {m g : ℕ} (hm : 1 ≤ m) :
    ∀ (ss A : List (Slab γ)) (Ls : List (Line ρ γ ν)), Path x₀ (A ++ ss) X → (∀ s ∈ A ++ ss, s.Is V n T lo hi N 𝓕 Z) → Sources lo hi x₀ X (Ls.map Line.src) →
    (∀ l ∈ Ls, l.Is V X lo hi Z (A ++ ss)) → (∀ s ∈ ss, s.age ≤ T) → Ls.length ≤ T → (A ++ ss).length ≤ g → let r := refresh K lo hi m ss Ls
    (Path x₀ (A ++ r.val.1) X ∧ ∀ s ∈ A ++ r.val.1, s.Is V n T lo hi N 𝓕 Z) ∧
    (r.val.2.map Line.src = Ls.map Line.src ∧ ∀ l ∈ r.val.2, l.Is V X lo hi Z (A ++ r.val.1)) ∧ (∀ s ∈ r.val.1, s.age < m) ∧ r.val.1.length = ss.length ∧
    r.cost * m + fresh κ T Ls.length g * ages r.val.1 ≤ (ss.length + 1) * m + fresh κ T Ls.length g * ages ss := by
  intro ss
  induction ss with
  | nil => intro A Ls hP hs hS hL _ _ _; exact ⟨⟨hP, hs⟩, ⟨rfl, hL⟩, by simp [refresh], rfl, by simp [refresh]⟩
  | cons s ss ih =>
    intro A Ls hP hs hS hL hT hr hg
    have e : ∀ B : List (Slab γ), A ++ s :: B = (A ++ [s]) ++ B := fun B => by simp
    rw [e] at hP hs hg
    replace hL : ∀ l ∈ Ls, l.Is V X lo hi Z ((A ++ [s]) ++ ss) := fun l hl => by rw [← e]; exact hL l hl
    obtain ⟨⟨a1, a2⟩, ⟨a4, a5⟩, a6, a7, a8⟩ := ih (A ++ [s]) Ls hP hs hS hL (fun s hs => hT s (by simp [hs])) hr hg
    generalize hR : refresh K lo hi m ss Ls = R at *
    rw [← e] at a1 a2
    replace a5 : ∀ l ∈ R.val.2, l.Is V X lo hi Z (A ++ s :: R.val.1) := fun l hl => by rw [e]; exact a5 l hl
    have hlen : (A ++ s :: R.val.1).length ≤ g := by simp only [List.length_append, List.length_cons, List.length_nil, a7] at hg ⊢; omega
    have hLs : R.val.2.length = Ls.length := by have := congrArg List.length a4; simpa using this
    by_cases c : m ≤ s.age
    · have hsZ := W.good.sorted
      have hb := a1.between s (by simp)
      have H := a2 s (by simp)
      have hg1 := W.piece (s := s) hb
      have hz := W.small _ H.frame
      obtain ⟨k, k1, k2⟩ := H.pts
      obtain ⟨l1, l2⟩ := Shelf.list_spec hb.2.1.le k1 hg1.sorted fun z hz => (hg1.inside z hz).1
      have hcut : ∀ l ∈ R.val.2, lo ≤ l.src.2 := fun l hl => (hS.heights _ (by rw [← a4]; exact List.mem_map_of_mem hl)).1
      obtain ⟨i1, i2⟩ := inputsAt_spec G hsZ a1 R.val.2 a5 hcut
      generalize hI : inputsAt s.a s.b R.val.2 = I at *
      have hbeg : ∀ p ∈ begun s.a (Ls.map Line.src), p ∈ Ls.map Line.src ∧ p.1 ≤ s.a := fun p hp => by simpa [begun] using hp
      have hfd := feeds_ok (lo := lo) (hi := hi) hsZ (b := s.b) (hS.chain.filter _) (fun p hp => hS.heights p (hbeg p hp).1) fun p hp => (hbeg p hp).2
      rw [a4] at i1
      have hIl : I.val.length ≤ T := by
        rw [i1.length_eq]; exact (List.length_filter_le _ _).trans (by simpa using hr)
      obtain ⟨⟨b1, b2, b3⟩, b4⟩ := G.build (F := s.frame lo hi) hg1 hz hIl (W.sure _ H.frame 0 _ (Nat.zero_le _) (W.now _ H.frame)) hfd (List.forall₂_map_right_iff.2 i1)
      generalize hB : K.build (s.frame lo hi) I.val ((s.frame lo hi).box Z) = Bd at *
      obtain ⟨f1, f2⟩ := Shelf.fill_spec hb.2.1.le hg1.cols.2 hg1.sorted fun z hz => (hg1.inside z hz).1
      generalize hF : Shelf.fill s.a s.b ((s.frame lo hi).box Z) = Fl at *
      have hB' : ∀ p ∈ R.val.1, p.Is V n T lo hi N 𝓕 Z := fun p hp => a2 p (by simp [hp])
      obtain ⟨⟨r1, r2⟩, r3⟩ := renew_spec (s' := ⟨s.a, s.b, Bd.val.1, 0, Fl.val⟩) G hsZ a1 ⟨rfl, rfl⟩ hB' R.val.2 Bd.val.2 a5 hcut
        (by rw [a4]; exact List.forall₂_map_right_iff.1 b3) fun h1 h2 => G.name_congr b1 h1 h2
      have hB1 : K.build ⟨s.a, s.b, lo, hi⟩ I.val ((s.frame lo hi).box Z) = Bd := hB
      have hval : (refresh K lo hi m (s :: ss) Ls).val = (⟨s.a, s.b, Bd.val.1, 0, Fl.val⟩ :: R.val.1, (renew s.a s.b Bd.val.1 Bd.val.2 R.val.2).val) := by
        simp only [refresh, hR, c, ↓reduceIte, val_bind, val_pure, l1, hI, hB1, hF]
      have hcost : (refresh K lo hi m (s :: ss) Ls).cost = 1 + (R.cost + (s.pts.list.cost + (I.cost + (Bd.cost + (Fl.cost + (renew s.a s.b Bd.val.1 Bd.val.2 R.val.2).cost))))) := by
        simp only [refresh, hR, c, ↓reduceIte, cost_bind, cost_tick, cost_pure, l1, hI, hB1, hF, add_zero]
      have hC := fresh_bound (r := Ls.length) (g := g) (m := ((s.frame lo hi).box Z).length) G.pos.1 G.pos.2 hκ hz (hT s (by simp))
        (l2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ k2) 1)) (i2.trans (by rw [hLs]; gcongr)) b4 (f2.trans (by gcongr))
      have hrc : (renew s.a s.b Bd.val.1 Bd.val.2 R.val.2).cost ≤ (g + 2) * Ls.length + 1 := r3.trans (by rw [hLs]; gcongr)
      simp only [hval, hcost]
      refine ⟨⟨Path.swap (s := s) rfl rfl a1, fun p hp => ?_⟩, ⟨r1.trans a4, r2⟩, fun p hp => ?_, by simp only [List.length_cons, a7], ?_⟩
      · rcases List.mem_append.1 hp with hp | hp
        · exact a2 p (by simp [hp])
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨H.frame, b1, by change N (s.frame lo hi) 0 _; rw [b2]; exact W.now _ H.frame, _, f1, by change _ ≤ _ + 0; omega⟩
          · exact hB' p hp
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact hm
        · exact a6 p hp
      · have hst : s.pts.list.cost + (I.cost + (Bd.cost + (Fl.cost + (renew s.a s.b Bd.val.1 Bd.val.2 R.val.2).cost))) ≤ fresh κ T Ls.length g := by omega
        have h1 := Nat.mul_le_mul hst c
        simp only [ages, List.map_cons, List.sum_cons, List.length_cons] at a8 ⊢
        generalize s.pts.list.cost + (I.cost + (Bd.cost + (Fl.cost + (renew s.a s.b Bd.val.1 Bd.val.2 R.val.2).cost))) = q at *
        nlinarith
    · have hval : (refresh K lo hi m (s :: ss) Ls).val = (s :: R.val.1, R.val.2) := by simp only [refresh, hR, c, ↓reduceIte, val_bind, val_pure]
      have hcost : (refresh K lo hi m (s :: ss) Ls).cost = 1 + R.cost := by simp only [refresh, hR, c, ↓reduceIte, cost_bind, cost_tick, cost_pure, add_zero]
      simp only [hval, hcost]
      refine ⟨⟨a1, a2⟩, ⟨a4, a5⟩, fun p hp => ?_, by simp only [List.length_cons, a7], ?_⟩
      · rcases List.mem_cons.1 hp with rfl | hp
        · omega
        · exact a6 p hp
      · simp only [ages, List.map_cons, List.sum_cons, List.length_cons] at a8 ⊢
        nlinarith

/-- **New installations of all pieces of age `m` or more.** -/
theorem Family.refresh_spec (G : K.Good V cov n T κ) (W : World cov n T x₀ X lo hi N 𝓕 Z) (hκ : 2 * lg n + 3 ≤ κ) {m : ℕ} (hm : 1 ≤ m) {R : Family ρ γ ν}
    (H : R.Is V n T x₀ X lo hi N 𝓕 ps Z) (hT : ∀ s ∈ R.slabs, s.age ≤ T) (hr : ps.length ≤ T) : let r := R.refresh K m
    r.val.Is V n T x₀ X lo hi N 𝓕 ps Z ∧ (∀ s ∈ r.val.slabs, s.age < m) ∧ r.val.slabs.length = R.slabs.length ∧
      r.cost * m + fresh κ T ps.length R.slabs.length * ages r.val.slabs ≤ (R.slabs.length + 1) * m + fresh κ T ps.length R.slabs.length * ages R.slabs := by
  have hl : R.lines.length = ps.length := by rw [← H.srcs, List.length_map]
  obtain ⟨⟨a1, a2⟩, ⟨a4, a5⟩, a6, a7, a8⟩ := Route.refresh_spec G W hκ hm R.slabs [] R.lines H.path H.slabs (by rw [H.srcs]; exact H.sources) H.lines hT
    (by omega) (g := R.slabs.length) le_rfl
  rw [hl] at a8
  rw [H.srcs] at a4
  simp only [Family.refresh, val_bind, val_pure, cost_bind, cost_pure, add_zero, H.axes.1, H.axes.2]
  exact ⟨⟨⟨rfl, rfl⟩, a1, a2, H.sources, a4, a5⟩, a6, a7, a8⟩

theorem ages_append (A : List (Slab γ)) (s : Slab γ) (B : List (Slab γ)) : ages (A ++ s :: B) = ages A + s.age + ages B := by
  simp [ages]; omega

theorem Edited.ages {z : Point} {R : Family ρ γ ν} {r : Family ρ γ ν × Option (γ × τ) × List Wave} {A : List (Slab γ)} {s s' : Slab γ} {B : List (Slab γ)} {t : τ}
    (h : Edited V n T x₀ X lo hi N' 𝓕 ps z Z Z' R r A s s' B t) : Route.ages r.1.slabs = Route.ages R.slabs + 1 ∧ r.1.slabs.length = R.slabs.length ∧
      ∀ k, (∀ p ∈ R.slabs, p.age < k) → ∀ p ∈ r.1.slabs, p.age ≤ k := by
  rw [h.old, h.new, ages_append, ages_append, h.same.2.2]
  refine ⟨by omega, by simp, fun k hk p hp => ?_⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact (hk p (by simp [hp])).le
  · rcases List.mem_cons.1 hp with rfl | hp
    · rw [h.same.2.2]; exact hk s (by simp)
    · exact (hk p (by simp [hp])).le

/-- **One edit of an ordinary family**: right, all pieces younger than `T` before and after, and the steps with the ages as potential. -/
theorem Family.push_spec (G : K.Good V cov n T κ) {z : Point} {up : Bool} (W : World cov n T x₀ X lo hi N 𝓕 Z) (W' : World cov n T x₀ X lo hi N' 𝓕 Z') (hN : Passes 𝓕 z N N')
    (hκ : 2 * lg n + 3 ≤ κ) {R : Family ρ γ ν}
    (H : R.Is V n T x₀ X lo hi N 𝓕 ps Z) (hT : ∀ s ∈ R.slabs, s.age < T) (hr : ps.length ≤ T) (ht : Turns up z Z Z') (hx : x₀ < z.1 ∧ z.1 ≤ X)
    (hy : lo < z.2 ∧ z.2 ≤ hi) {es : List Wave} (he : ∀ s ∈ R.slabs, s.a < z.1 → z.1 ≤ s.b → Changes hi s.b Z Z' (inside s.a s.b ps) es) : let r := R.push K T z up es
    r.val.1.Is V n T x₀ X lo hi N' 𝓕 ps Z' ∧ (∀ s ∈ r.val.1.slabs, s.age < T) ∧ r.val.1.slabs.length = R.slabs.length ∧
      Changes hi X Z Z' ps r.val.2 ∧
      r.cost * T + fresh κ T ps.length R.slabs.length * ages r.val.1.slabs ≤
        5 * κ * (T + (ps.length + 1) * (R.slabs.length + 1)) * T + fresh κ T ps.length R.slabs.length * (ages R.slabs + 1) := by
  have hl : R.lines.length = ps.length := by rw [← H.srcs, List.length_map]
  obtain ⟨A, s, s', B, t, hE, hc⟩ := Family.edit_spec G W W' hN hκ H hT ht hx hy he
  obtain ⟨g1, g2, g3⟩ := hE.ages
  obtain ⟨a1, a2, a3, a4⟩ := Family.refresh_spec G W' hκ G.pos.2 hE.good (g3 T hT) hr
  rw [g1, g2] at a4
  rw [hl] at hc
  simp only [Family.push, val_bind, val_pure, cost_bind, cost_pure, add_zero]
  refine ⟨a1, a2, a3.trans g2, hE.waves, ?_⟩
  have h1 : R.slabs.length + 1 ≤ κ * (T + (ps.length + 1) * (R.slabs.length + 1)) := by
    have := G.pos.1; nlinarith [Nat.zero_le (ps.length * R.slabs.length), Nat.mul_le_mul this (le_refl ((ps.length + 1) * (R.slabs.length + 1)))]
  nlinarith [Nat.mul_le_mul_right T hc, Nat.mul_le_mul_right T h1]

end RangeLIS.BelowHalf.Route
