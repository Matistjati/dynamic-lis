module

public import RangeLIS.BelowHalf.RouteMath

/-!
# Parts 8 and 9: one name through a row of pieces

`Carries V l hi ss w cs o`: the cells `cs` and the last vector `o` are right for the pieces `ss`, the start `l` and the weights `w` at the first cut. The weights of each piece are
the outputs of the one before. Nothing is asked of `w`, so this covers actual routes and private copies.

* **`wave_spec`**: a change of `w` by one on an interval, sent through all pieces.
* **`editAt_spec`**: one ticket at its piece, and the change of the output through the later ones. The weights in the pieces before do not change.
* `last_row`, `last_source`: the last vector, if the pieces are neighbours and belong to one grid.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Point → List Point → Prop} {n T κ : ℕ}

/-- One piece at one time: columns `(a, b]`, version, points. -/
structure Seg (γ : Type) where
  a : ℤ
  b : ℤ
  ver : γ
  Z : List Point

def Seg.mat (s : Seg γ) : ℤ → ℤ → ℤ := strip s.Z s.a s.b

def Seg.frame (s : Seg γ) (lo hi : ℤ) : Frame := ⟨s.a, s.b, lo, hi⟩

/-- The version belongs to the points. -/
def Live (V : KitInv ρ γ τ ν) (lo hi : ℤ) (s : Seg γ) : Prop := ∃ k, V.geo s.ver (s.frame lo hi) s.Z k

def Carries (V : KitInv ρ γ τ ν) (l hi : ℤ) : List (Seg γ) → (ℤ → ℤ) → List (Cell ρ γ ν) → ρ → Prop
  | [], w, cs, o => cs = [] ∧ V.vec o l hi w
  | s :: ss, w, cs, o => ∃ c cs', cs = c :: cs' ∧ (c.b = s.b ∧ c.ver = s.ver) ∧ V.vec c.inp l hi w ∧ V.name s.ver s.Z c.name l w ∧ Carries V l hi ss (thru s.mat l w) cs' o

/-- The vector at the last cut. -/
def last (l : ℤ) : List (Seg γ) → (ℤ → ℤ) → ℤ → ℤ
  | [], w => w
  | s :: ss, w => last l ss (thru s.mat l w)

theorem carries_length {l hi : ℤ} : ∀ {ss : List (Seg γ)} {w : ℤ → ℤ} {cs : List (Cell ρ γ ν)} {o : ρ}, Carries V l hi ss w cs o → cs.length = ss.length
  | [], _, _, _, h => by rw [h.1]; rfl
  | _ :: _, _, _, _, h => by obtain ⟨c, cs', rfl, -, -, -, h⟩ := h; simp [carries_length h]

theorem last_congr {l hi : ℤ} : ∀ (ss : List (Seg γ)) {w w' : ℤ → ℤ}, (∀ t, l ≤ t → t ≤ hi → w t = w' t) → ∀ j, l ≤ j → j ≤ hi → last l ss w j = last l ss w' j
  | [], _, _, h => h
  | s :: ss, _, _, h => last_congr ss fun _ _ h2 => thru_congr h (fun _ _ _ _ _ => rfl) h2

theorem carries_congr (G : K.Good V cov n T κ) {lo hi l : ℤ} : ∀ {ss : List (Seg γ)} {w w' : ℤ → ℤ} {cs : List (Cell ρ γ ν)} {o : ρ}, (∀ s ∈ ss, Live V lo hi s) →
    (∀ t, l ≤ t → t ≤ hi → w t = w' t) → Carries V l hi ss w cs o → Carries V l hi ss w' cs o
  | [], _, _, _, _, _, e, h => ⟨h.1, G.vec_congr h.2 e⟩
  | s :: ss, _, _, _, _, L, e, h => by
    obtain ⟨c, cs', rfl, h1, h2, h3, h4⟩ := h
    obtain ⟨k, hk⟩ := L s (by simp)
    exact ⟨c, cs', rfl, h1, G.vec_congr h2 e, G.name_congr hk h3 e,
      carries_congr G (fun s hs => L s (by simp [hs])) (fun t _ t2 => thru_congr e (fun _ _ _ _ _ => rfl) t2) h4⟩

/-- **A change of the weights, through all pieces.** -/
theorem wave_spec (G : K.Good V cov n T κ) {lo hi l : ℤ} : ∀ (ss : List (Seg γ)) (w : ℤ → ℤ) (cs : List (Cell ρ γ ν)) (o : ρ) (e : Wave), (∀ s ∈ ss, Live V lo hi s) →
    Carries V l hi ss w cs o → let r := wave K e cs o
    Carries V l hi ss (fun t => w t + e.at t) r.val.1.cells r.val.1.out ∧
      (∀ j, l ≤ j → j ≤ hi → last l ss (fun t => w t + e.at t) j = last l ss w j + r.val.2.at j) ∧ r.cost ≤ (2 * κ + 1) * (cs.length + 1) := by
  intro ss
  induction ss with
  | nil =>
    intro w cs o e _ h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := G.fix e h
    refine ⟨⟨rfl, h1⟩, fun j _ _ => rfl, ?_⟩
    simp only [wave, cost_bind, cost_tick, cost_pure, List.length_nil]; omega
  | cons s ss ih =>
    intro w cs o e L h
    obtain ⟨c, cs', rfl, ⟨h0, h1⟩, h2, h3, h4⟩ := h
    obtain ⟨k, hk⟩ := L s (by simp)
    have L' : ∀ s ∈ ss, Live V lo hi s := fun s hs => L s (by simp [hs])
    by_cases he : e.lo ≤ e.hi
    · obtain ⟨a1, a2⟩ := G.fix e h2
      obtain ⟨⟨b1, b2⟩, b3⟩ := G.shift e hk h3
      rw [← h1] at b1 b2 b3
      obtain ⟨c1, c2, c3⟩ := ih (thru s.mat l w) cs' o (K.shift c.ver c.name e).val.2 L' h4
      have hc : ∀ t, l ≤ t → t ≤ hi → thru s.mat l w t + (K.shift c.ver c.name e).val.2.at t = thru s.mat l (fun t => w t + e.at t) t := fun t t1 t2 => (b2 t t1 t2).symm
      simp only [wave, he, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons]
      refine ⟨⟨_, _, rfl, ⟨h0, h1⟩, a1, by rw [← h1]; exact b1, carries_congr G L' hc c1⟩, fun j j1 j2 => ?_, ?_⟩
      · rw [last, last, ← c2 j j1 j2]; exact (last_congr ss hc j j1 j2).symm
      · rw [Nat.mul_succ]; omega
    · have h0' : ∀ t, e.at t = 0 := at_empty (not_le.1 he)
      simp only [wave, he, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons, h0', add_zero]
      refine ⟨⟨c, cs', rfl, ⟨h0, h1⟩, h2, h3, h4⟩, fun j _ _ => trivial, ?_⟩
      nlinarith

/-- **One ticket.** The piece `s` gets the version `g'` for the points `Z'`; the weights at the first cut stay. -/
theorem editAt_spec (G : K.Good V cov n T κ) {lo hi l x : ℤ} {s : Seg γ} {B : List (Seg γ)} {g' : γ} {Z' : List Point} {t : τ} (hs : x ≤ s.b) (ht : V.tick t s.ver s.Z g' Z')
    (hg : Live V lo hi ⟨s.a, s.b, g', Z'⟩) : ∀ (A : List (Seg γ)) (w : ℤ → ℤ) (cs : List (Cell ρ γ ν)) (o : ρ), (∀ a ∈ A, a.b < x) → (∀ p ∈ A ++ s :: B, Live V lo hi p) →
    Carries V l hi (A ++ s :: B) w cs o → let r := editAt K x g' t cs o
    Carries V l hi (A ++ ⟨s.a, s.b, g', Z'⟩ :: B) w r.val.1.cells r.val.1.out ∧
      (∀ j, l ≤ j → j ≤ hi → last l (A ++ ⟨s.a, s.b, g', Z'⟩ :: B) w j = last l (A ++ s :: B) w j + r.val.2.at j) ∧ r.cost ≤ (2 * κ + 1) * (cs.length + 1) := by
  intro A
  induction A with
  | nil =>
    intro w cs o _ L h
    obtain ⟨c, cs', rfl, ⟨h0, h1⟩, h2, h3, h4⟩ := h
    obtain ⟨k, hk⟩ := L s (by simp)
    obtain ⟨k', hk'⟩ := hg
    have L' : ∀ s ∈ B, Live V lo hi s := fun s hs => L s (by simp [hs])
    obtain ⟨⟨b1, b2⟩, b3⟩ := G.apply hk hk' ht h3
    obtain ⟨c1, c2, c3⟩ := wave_spec G B (thru s.mat l w) cs' o (K.apply t c.name).val.2 L' h4
    have hc : ∀ j, l ≤ j → j ≤ hi → thru s.mat l w j + (K.apply t c.name).val.2.at j = thru (Seg.mat ⟨s.a, s.b, g', Z'⟩) l w j := fun j t1 t2 => (b2 j t1 t2).symm
    have hx : ¬ c.b < x := by omega
    simp only [editAt, hx, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons, List.nil_append]
    refine ⟨⟨_, _, rfl, ⟨h0, rfl⟩, h2, b1, carries_congr G L' hc c1⟩, fun j j1 j2 => ?_, ?_⟩
    · rw [last, last, ← c2 j j1 j2]; exact (last_congr B hc j j1 j2).symm
    · rw [Nat.mul_succ]; omega
  | cons a A ih =>
    intro w cs o hA L h
    obtain ⟨c, cs', rfl, ⟨h0, h1⟩, h2, h3, h4⟩ := h
    obtain ⟨c1, c2, c3⟩ := ih (thru a.mat l w) cs' o (fun a ha => hA a (by simp [ha])) (fun s hs => L s (by simp only [List.cons_append, List.mem_cons]; exact Or.inr hs)) h4
    have hx : c.b < x := by rw [h0]; exact hA a (by simp)
    simp only [editAt, hx, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons, List.cons_append]
    refine ⟨⟨_, _, rfl, ⟨h0, h1⟩, h2, h3, c1⟩, fun j j1 j2 => c2 j j1 j2, ?_⟩
    rw [Nat.mul_succ]; omega

/-! ### Neighbouring pieces of one grid -/

/-- The pieces go from column `x` to column `X`, and their points are those of `Z`. -/
def Row (Z : List Point) (lo hi : ℤ) : ℤ → List (Seg γ) → ℤ → Prop
  | x, [], X => x = X
  | x, s :: ss, X => (s.a = x ∧ s.a ≤ s.b ∧ s.Z = (s.frame lo hi).box Z) ∧ Row Z lo hi s.b ss X

theorem Row.le {Z : List Point} {lo hi : ℤ} : ∀ {ss : List (Seg γ)} {x X : ℤ}, Row Z lo hi x ss X → x ≤ X
  | [], _, _, h => le_of_eq h
  | _ :: _, _, _, h => h.1.1 ▸ h.1.2.1.trans h.2.le

theorem strip_box (F : Frame) (Z : List Point) {i j : ℤ} (hi : F.a ≤ i) (hj : j ≤ F.b) : strip (F.box Z) F.x₀ F.x₁ i j = strip Z F.x₀ F.x₁ i j :=
  score_box ⟨le_rfl, hi⟩ ⟨le_rfl, hj⟩

theorem mat_eq {Z : List Point} {lo hi : ℤ} {s : Seg γ} (h : s.Z = (s.frame lo hi).box Z) {i j : ℤ} (h1 : lo ≤ i) (h2 : j ≤ hi) : s.mat i j = strip Z s.a s.b i j := by
  rw [Seg.mat, h]; exact strip_box (s.frame lo hi) Z h1 h2

theorem last_row {Z : List Point} (hZ : Sorted Z) {lo hi l : ℤ} (hl : lo ≤ l) : ∀ (ss : List (Seg γ)) (s : Seg γ) (x X : ℤ) (w : ℤ → ℤ), Row Z lo hi x (s :: ss) X →
    ∀ j, j ≤ hi → l ≤ j → last l (s :: ss) w j = thru (strip Z x X) l w j := by
  intro ss
  induction ss with
  | nil =>
    rintro s x X w ⟨⟨h1, h2, h3⟩, h4⟩ j hj _
    cases h1; cases h4
    exact thru_congr (fun _ _ _ => rfl) (fun i j i1 _ j1 => mat_eq h3 (hl.trans i1) j1) hj
  | cons s' ss ih =>
    rintro s x X w ⟨⟨h1, h2, h3⟩, h4⟩ j hj hj'
    have hb : s.b ≤ X := h4.le
    cases h1
    rw [last, ih s' s.b X (thru s.mat l w) h4 j hj hj', ← thru_join hZ h2 hb]
    exact thru_congr (fun t _ t2 => thru_congr (fun _ _ _ => rfl) (fun i j i1 _ j1 => mat_eq h3 (hl.trans i1) j1) t2) (fun _ _ _ _ _ => rfl) hj

/-- The vectors of a source at `(x₀, l)` are its scores. -/
theorem source_step {Z : List Point} (hZ : Sorted Z) {x₀ a b l j : ℤ} (h1 : x₀ ≤ a) (h2 : a ≤ b) (h : l ≤ j) : thru (strip Z a b) l (strip Z x₀ a l) j = strip Z x₀ b l j := by
  obtain ⟨h3, t, t1, t2, t3⟩ := strip_join hZ h1 h2 h
  exact thru_eq t1 t2 t3.symm fun s s1 s2 => h3 s s1 s2

theorem last_source {Z : List Point} (hZ : Sorted Z) {lo hi l x₀ : ℤ} (hl : lo ≤ l) : ∀ (ss : List (Seg γ)) (x X : ℤ), x₀ ≤ x → Row Z lo hi x ss X →
    ∀ j, l ≤ j → j ≤ hi → last l ss (strip Z x₀ x l) j = strip Z x₀ X l j := by
  intro ss
  induction ss with
  | nil => rintro x X _ h j _ _; cases h; rfl
  | cons s ss ih =>
    rintro x X hx ⟨⟨h1, h2, h3⟩, h4⟩ j j1 j2
    cases h1
    rw [last, ← ih s.b X (hx.trans h2) h4 j j1 j2]
    refine last_congr ss (fun t t1 t2 => ?_) j j1 j2
    rw [← source_step hZ hx h2 t1]
    exact thru_congr (fun _ _ _ => rfl) (fun i j i1 _ j1 => mat_eq h3 (hl.trans i1) j1) t2

end RangeLIS.BelowHalf.Route
