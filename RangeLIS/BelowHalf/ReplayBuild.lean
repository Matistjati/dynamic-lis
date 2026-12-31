module

public import RangeLIS.BelowHalf.ReplayPush
public import RangeLIS.BelowHalf.RouteCuts
public import RangeLIS.BelowHalf.RouteChunks

/-!
# Part 9: the construction of a low term

**`Low.build_spec`**: both families from the static oracle, then the first capture. For `m` points and at most `g'` pieces it takes `40 κ (m + (g' + 1) (T + 2))` steps and those of a
capture, and the potential is `0`. `Rooted`: what `Start.Good` gives for one source on the left border.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν σ : Type} {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Point → List Point → Prop} {n T D Q κ g' : ℕ}
  {d X Y l c w lo hi : ℤ} {N M : Past} {𝓕 𝓕' : Set Frame} {Z : List Point}

theorem Next.between : ∀ {bs : List ℤ} {x a b : ℤ}, Grows x bs X → Next x bs a b → x ≤ a ∧ a < b ∧ b ≤ X
  | _ :: _, _, _, _, h, Or.inl ⟨h1, h2⟩ => by subst h1 h2; exact ⟨le_rfl, h.1, h.2.le⟩
  | _ :: _, _, _, _, h, Or.inr h' => by have := Next.between h.2 h'; have := h.1; omega

/-- Nothing is due. -/
theorem refresh_idle {m : ℕ} (Ls : List (Line ρ γ ν)) : ∀ (ss : List (Slab γ)), (∀ s ∈ ss, s.age < m) → (refresh K lo hi m ss Ls).val = (ss, Ls)
  | [], _ => rfl
  | s :: ss, h => by
    have h1 := h s (by simp)
    simp only [refresh, val_bind, refresh_idle Ls ss fun s hs => h s (by simp [hs]), if_neg (not_le.2 h1), val_pure]

theorem ages_zero {ss : List (Slab γ)} (h : ∀ s ∈ ss, s.age = 0) : ages ss = 0 := by
  unfold ages; rw [List.sum_eq_zero_iff]; intro x hx; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx; exact h s hs

/-- **First vectors of one source on the left border.** -/
theorem rooted_one {S : Start σ ρ} (hS : S.Good V.vec n κ) {l' : ℤ} (hG : (Frame.mk 0 X l' hi).Good n Z) (h : l' ≤ hi) : (S.build [(0, l')] Z).cost ≤ κ * (Z.length + 2) ∧
    Rooted V κ hi X Z [(0, l')] (S.root hi (S.build [(0, l')] Z).val) := by
  have hc := hG.cols; have hh := hG.heights
  simp only at hc hh
  obtain ⟨a, b⟩ := hS [(0, l')] Z hG.sorted hG.apart (List.pairwise_singleton _ _) (fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · have := hG.inside z hz; simp only at this; omega
    · rw [List.mem_singleton.1 hz]; simp only; omega) fun z hz p hp => by
      have := hG.inside z hz; simp only at this
      rw [List.mem_singleton.1 hp]; simp only; omega
  refine ⟨a.trans (le_of_eq (by simp only [List.length_singleton]; ring)), fun i p x hp h1 h2 => ?_⟩
  have hp' : p ∈ [((0 : ℤ), l')] := List.mem_of_getElem? hp
  have e : p = (0, l') := List.mem_singleton.1 hp'
  exact b i p x hi hp h1 (by omega) (by rw [e]; exact h) (by omega)

theorem build_sum {κ z T g' g S c₁ s₁ f₁ c₂ c₃ s₂ f₂ q p : ℕ} (hκ : 1 ≤ κ) (hT : 1 ≤ T) (hg : g ≤ g') (h1 : c₁ ≤ g' + 1) (h2 : s₁ ≤ κ * (z + 2))
    (h3 : f₁ ≤ 6 * κ * (z + (g' + 1) * (T + 2))) (h4 : c₂ ≤ z + 1) (h5 : c₃ ≤ 2 * z + 2) (h6 : s₂ ≤ κ * (z + 2)) (h7 : f₂ ≤ 6 * κ * (z + (g' + 1) * (T + 2))) (h8 : q ≤ κ)
    (h9 : p ≤ S + g + κ + 2) : c₁ + s₁ + f₁ + c₂ + c₃ + s₂ + f₂ + q + 1 + p ≤ 40 * κ * (z + (g' + 1) * (T + 2)) + S := by
  have a1 : 3 * (g' + 1) ≤ (g' + 1) * (T + 2) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  generalize (g' + 1) * (T + 2) = P at *
  have a2 : z ≤ κ * z := Nat.le_mul_of_pos_left _ hκ
  have a3 : P ≤ κ * P := Nat.le_mul_of_pos_left _ hκ
  have a4 : 3 * κ ≤ κ * P := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  rw [show κ * (z + 2) = κ * z + 2 * κ by ring] at h2 h6
  rw [show 6 * κ * (z + P) = 6 * (κ * z) + 6 * (κ * P) by ring] at h3 h7
  rw [show 40 * κ * (z + P) = 40 * (κ * z) + 40 * (κ * P) by ring]
  generalize κ * z = A at *
  generalize κ * P = B at *
  omega

theorem Low.build_spec {S : Start σ ρ} (G : K.Good V cov n T κ) (hS : S.Good V.vec n κ) (F : Low.Fits n T D κ X Y l c w) (W : Low.Day cov n T Q X Y l c w N M 𝓕 𝓕' Z)
    (hd : 0 < d) (hX : X ≤ d * g') (hF : ∀ a b, 0 ≤ a → a < b → b ≤ X → b - a ≤ d → Frame.mk a b l w ∈ 𝓕 ∧ Frame.mk a b (Y - c) (Y - l) ∈ 𝓕') :
    let r := Low.build K S T d X Y l c w Z
    ∃ g ≤ g', r.val.Is V n T D X Y l c w N M 𝓕 𝓕' Z ∧ (r.val.fwd.slabs.length = g ∧ r.val.rot.slabs.length = g) ∧ (∀ s, r.val.pot κ T g s = 0) ∧
      r.cost ≤ 40 * κ * (Z.length + (g' + 1) * (T + 2)) + sweepCost κ n g Q := by
  obtain ⟨⟨hX0, hXn⟩, ⟨hl, hlc⟩, hcw, hwY, hYn⟩ := F.axes
  have T1 := G.pos.2
  have k1 := G.pos.1
  -- the cuts
  obtain ⟨⟨c1, c2, -, c3⟩, c4⟩ := cutsOf_spec (cs := []) hd hX0.le List.Pairwise.nil (by simp) hX
  simp only [List.length_nil, Nat.cast_zero, add_zero, Nat.mul_zero] at c3 c4
  -- the reflected points
  have e1 : (Z.filter fun z => decide (z.2 ≤ c)) = (Frame.mk 0 X l c).box Z := List.filter_congr fun z hz => by
    have := W.fwd.good.inside z hz
    simp only at this
    rw [Bool.eq_iff_iff]; simp only [WaveLIS.interior, decide_eq_true_eq]; omega
  obtain ⟨t1, t2⟩ := turnS_spec X Y ((Frame.mk 0 X l c).box Z)
  have t3 : (lowTurn X Y l c Z).length ≤ Z.length := by
    unfold lowTurn turn; rw [List.length_reverse, List.length_map]; exact List.length_filter_le _ _
  have t4 : ((Frame.mk 0 X l c).box Z).length ≤ Z.length := List.length_filter_le _ _
  -- the two families
  obtain ⟨s1, s2⟩ := rooted_one hS W.fwd.good (hlc.trans hcw)
  obtain ⟨s3, s4⟩ := rooted_one hS W.rot.good (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Family.build_spec G W.fwd F.log s2 (by simpa using T1) (List.pairwise_singleton _ _) (by simp; omega) c1
    (fun a b h => by obtain ⟨x, y, z⟩ := Next.between c1 h; exact (hF a b x y z (c2 a b h)).1) (by simpa using hX0.le)
  obtain ⟨b1, b2, b3, b4⟩ := Family.build_spec G W.rot F.log s4 (by simpa using T1) (List.pairwise_singleton _ _) (by simp; omega) c1
    (fun a b h => by obtain ⟨x, y, z⟩ := Next.between c1 h; exact (hF a b x y z (c2 a b h)).2) (by simpa using hX0.le)
  obtain ⟨-, q2⟩ := s4 0 (0, Y - c) X rfl hX0.le le_rfl
  generalize hcuts : cutsOf d X 0 [] = cs at *
  have hgl : cs.val.length ≤ g' := by exact_mod_cast c3
  have half : ∀ A q₀, Low.Half V n T X Y l c w N M 𝓕 𝓕' Z ⟨Y, X, l, c, (Family.build K (S.root w (S.build [(0, l)] Z).val) l w 0 cs.val [(0, l)] Z).val,
      (Family.build K (S.root (Y - l) (S.build [(0, Y - c)] (lowTurn X Y l c Z)).val) (Y - c) (Y - l) 0 cs.val [(0, Y - c)] (lowTurn X Y l c Z)).val, A, q₀, [], 0⟩ :=
    fun A q₀ => ⟨⟨rfl, rfl, rfl, rfl⟩, f1, b1, fun s hs => by rw [b2 s hs]; exact T1⟩
  have cap := fun A q₀ => Low.capture_spec (g := cs.val.length) G F W (half A q₀) (fun s hs => by rw [f2 s hs]; exact Nat.zero_le _) f3
  refine ⟨cs.val.length, hgl, ?_⟩
  simp only [Low.build, hcuts, val_bind, cost_bind, val_toArrayL, cost_toArrayL, List.length_nil, val_filterL, e1, t1, ← show lowTurn X Y l c Z = turn X Y ((Frame.mk 0 X l c).box Z) from rfl]
  obtain ⟨p1, ⟨p2, p3, p4, p5⟩, p6⟩ := cap #[] (S.root (Y - l) (S.build [(0, Y - c)] (lowTurn X Y l c Z)).val 0 (0, Y - c) X).val
  refine ⟨p1, ⟨p3, by rw [p4]; exact b3⟩, fun s => ?_, ?_⟩
  · have z1 := ages_zero f2
    have z2 := ages_zero b2
    have m1 : 1 ≤ (T + 1) / 2 := by omega
    simp only [Low.pot, p2, p4, p5, Family.refresh, val_bind, val_pure, refresh_idle _ _ fun s hs => (f2 s hs).trans_lt m1, z1, z2, Nat.mul_zero, Nat.zero_div, Nat.zero_mul]
  · have z1 := ages_zero f2
    simp only [z1, Nat.mul_zero, Nat.zero_div, Nat.zero_add] at p6
    have fl := cost_filterL (fun z : Point => decide (z.2 ≤ c)) Z
    simp only [List.length_singleton] at f4 b4
    have g1 : (cs.val.length + 1) * (T + 1 + 1) ≤ (g' + 1) * (T + 2) := Nat.mul_le_mul (by omega) (by omega)
    have sum := build_sum (S := sweepCost κ n cs.val.length Q) (g := cs.val.length) k1 T1 hgl c4 s1 (f4.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left g1 _)))
      (le_of_eq fl) (t2.le.trans (by omega : _ ≤ 2 * Z.length + 2)) (s3.trans (Nat.mul_le_mul_left κ (Nat.add_le_add_right t3 2)))
      (b4.trans (Nat.mul_le_mul_left (6 * κ) (Nat.add_le_add t3 g1))) q2 ((Nat.le_add_right _ _).trans p6)
    refine le_trans (le_of_eq ?_) sum
    ring

end RangeLIS.BelowHalf.Route
