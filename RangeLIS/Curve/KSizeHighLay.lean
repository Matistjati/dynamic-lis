import RangeLIS.Curve.KSizeHighPass
import RangeLIS.Curve.KSizeHighTree
import RangeLIS.Curve.KBirthLegs
import RangeLIS.Curve.KAdoptPart

/-!
# The size of the stored numbers, high cells 7: an event and an adoption of a layer

**Paper:** `sec:formal`, "The size of the numbers".

`Room n B`: `B ≥ 1000 (n+2)^5`.  `LayKept`: what is stored in a layer; `lay_hit`, `lay_adopt`: both steps keep it, as long as the invariant `Layer.Good` holds before them.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size.High

open Steps
open RangeLIS.PaperText.Below (bits Ev)
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Tall
open RangeLIS.Curve.Little (Log)

variable {A : Maker} {L : Tall.Layer A} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ b κ D K v t : ℕ} {T : ℕ → ℕ} {N N' : Ind.Num} {I : Ind.Place} {q : Plot} {B : ℤ}

/-- The bound is large enough. -/
def Room (n : ℕ) (B : ℤ) : Prop := 1000 * ((n : ℤ) + 2) ^ 5 ≤ B

/-- The weights that one adoption can add to one entry. -/
def grow (n : ℕ) : ℤ := (n : ℤ) * (((n + 1 : ℕ) : ℤ) * n)

theorem Room.facts {n : ℕ} (h : Room n B) : 100 * ((n : ℤ) + 2) ≤ B ∧ 2 * (n : ℤ) + 2 * (n * grow n) + 3 ≤ B ∧ 2 * ((n : ℤ) + 2) + 4 * grow n + 8 * (n * ((n : ℤ) + 1)) + 5 ≤ B := by
  unfold Room at h
  unfold grow
  push_cast
  have n0 : (0 : ℤ) ≤ n := by positivity
  generalize (n : ℤ) = x at *
  have e : (x + 2) ^ 5 = x ^ 5 + 10 * x ^ 4 + 40 * x ^ 3 + 80 * x ^ 2 + 80 * x + 32 := by ring
  have h2 : 0 ≤ x ^ 2 := by positivity
  have h3 : 0 ≤ x ^ 3 := by positivity
  have h4 : 0 ≤ x ^ 4 := by positivity
  have h5 : 0 ≤ x ^ 5 := by positivity
  refine ⟨by nlinarith, ?_, ?_⟩
  · have : 2 * x + 2 * (x * (x * ((x + 1) * x))) + 3 = 2 * x + 2 * x ^ 4 + 2 * x ^ 3 + 3 := by ring
    rw [this]; linarith
  · have : 2 * (x + 2) + 4 * (x * ((x + 1) * x)) + 8 * (x * (x + 1)) + 5 = 4 * x ^ 3 + 12 * x ^ 2 + 10 * x + 9 := by ring
    rw [this]; linarith

/-- **What is stored in a layer.** -/
structure LayKept (B : ℤ) (n t : ℕ) (L : Tall.Layer A) : Prop where
  lay : layIn B L.lay
  ends : ∀ a s, |L.lay.end_ a s| ≤ n + 1
  one : Kept B n (grow n) t L.one
  two : Kept B n (grow n) t L.two
  trees : LogIn' B t L.trees.size (treesIn B) L.trees

theorem LayKept.later {n t' : ℕ} (h : LayKept B n t L) (ht : t ≤ t') : LayKept B n t' L := ⟨h.lay, h.ends, h.one.later ht, h.two.later ht, h.trees.mono ht le_rfl⟩

theorem ids_in {F : Flank A} {fan : ℕ} (g : F.Good Z W p k κ₀ b fan T D) : ∀ r ∈ F.net.roles, (r.id : ℤ) ≤ F.kids.hi := fun r hr => by
  obtain ⟨_, _, _, h⟩ := g.kids; exact (h r hr).1.2

/-- **An event at a layer.** -/
theorem lay_hit (R : Room W.n B) (h : LayKept B W.n t L) (g : L.Good Z W p k κ₀ b κ I q T v) (hW : W.Ok b) (hS : Site W I N q D) (hF : q.fx.N.F ≤ W.n) (hD : D ≤ t) {e : Ev} (he : |e.c.1| ≤ 12 * W.n) : LayKept B W.n t (L.hitT q.fx D e).val := by
  obtain ⟨r1, -, -⟩ := R.facts
  have fb : q.fx.b = bits W.n := by rw [hS.fix]
  have eX : (q.fx.sd.X : ℤ) = W.X := by rw [hS.fix]; rfl
  have big := Tall.two_bits W.n
  have hX := hW.pos.2
  have sub : ∀ two c, ∀ r ∈ ((L.side two).net.atT q.fx.b c).val, r ∈ (L.side two).net.roles := fun two c r hr => by
    obtain ⟨g1, -⟩ := g.legs two
    exact (((Pass.at_spec (by rw [fb]; omega) (L.side two).net g1.tree g1.below.1 g1.below.2 (by rw [fb]; have := g1.sizes.2; omega) c).2.1 r).1 hr).1
  have a := abs_le.1 he
  refine ⟨h.lay, h.ends, hit_kept h.one hD ?_ (sub false _) (ids_in (g.legs false).1), hit_kept h.two hD (by omega) (sub true _) (ids_in (g.legs true).1), h.trees⟩
  show |(q.fx.sd.X : ℤ) + 1 - e.c.1| ≤ B
  rw [eX, abs_le]; omega

/-- **An adoption of a layer.** -/
theorem lay_adopt (R : Room W.n B) (h : LayKept B W.n t L) (g : L.Good Z W p k κ₀ b κ I q T D) (hW : W.Ok b) (hn : W.n = p.n) (H : Ind.Holds b p N' k κ₀ K A Z) (hS : Site W I N q v) (hD : D ≤ t) (hs : L.two.log.size + 1 ≤ W.n) : LayKept B W.n t (L.adoptT q.fx q.dom D).val := by
  obtain ⟨r1, r2, r3⟩ := R.facts
  have fb : q.fx.b = bits W.n := by rw [hS.fix]
  have en : (q.fx.sd.n : ℤ) = W.n := by rw [hS.fix]; rfl
  have lab : 0 ≤ q.dom.r₁ ∧ q.dom.r₁ ≤ q.dom.c₂ ∧ q.dom.c₂ ≤ W.n := (home_ok hS).labels
  have box := hS.box.1
  have few := g.lay.few
  have last : L.lay.last = (L.lay.ps.size : ℤ) - 1 := rfl
  have some := g.lay.some
  obtain ⟨⟨-, ⟨a1, a2⟩, ⟨a3, a4⟩, -⟩, ⟨-, ⟨b1, b2⟩, ⟨b3, b4⟩, -⟩⟩ := g.linked
  -- one leg
  have leg : ∀ two, let F := L.side two; ∀ (f : ℤ → Piece → Shift) (ix : List Shift → Steps RectIndex), Kept B W.n (grow W.n) t F →
      (∀ i (q : Piece), F.n₀ ≤ i → i ≤ F.n₁ → (F.c₀ ≤ q.1 ∧ q.1 ≤ F.c₁) → (F.c₀ ≤ q.2.1 ∧ q.2.1 ≤ F.c₁) → |(f i q).1| ≤ W.n ∧ |(f i q).2.1| ≤ W.n ∧ |(f i q).2.2.1| ≤ W.n ∧ (f i q).2.2.2 = q.2.2) →
      (∀ V : List Shift, linesIn W.n W.n V → Sized (2 * W.n + 4 * (V.length * W.n) + 8 * V.length + 5) (indexN (ix V).val)) → Kept B W.n (grow W.n) t (F.adoptT q.fx.b D f ix).val := by
    intro two F f ix hk hf hix
    obtain ⟨g1, o1⟩ := g.legs two
    obtain ⟨ver, lo⟩ := g1.log
    have size : F.log.size = L.two.log.size := by cases two <;> [exact g.size; rfl]
    have names : (F.n₁ + 1 - F.n₀).toNat ≤ W.n := by have := (g.sides hS two).2.2.2.1; rw [this]; exact few
    have w0 : (0 : ℤ) ≤ ((W.n + 1 : ℕ) : ℤ) * W.n := by positivity
    refine adopt_kept hk hD lo (by rw [size]; exact hs) (g.sides hS two).2.2.2.2 (w := W.n) (M := W.n) (ℓ := W.n + 1) ⟨by positivity, by positivity⟩
      (fun i i1 i2 => pass_small g1 hW hn H fb ⟨i1, i2⟩ (o1.ways i i1 i2).1) ?_ r2 ⟨by omega, by omega⟩ hf (fun V hV hl => (hix V hl).mono ?_) (ids_in g1)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast names) w0
    · have c1 : (V.length : ℤ) ≤ W.n * (W.n + 1) := by exact_mod_cast hV.trans (Nat.mul_le_mul_right _ names)
      have c2 : (V.length : ℤ) * W.n ≤ grow W.n := by
        have := mul_le_mul_of_nonneg_right c1 (show (0 : ℤ) ≤ W.n by positivity)
        refine this.trans (le_of_eq ?_); unfold grow; push_cast; ring
      omega
  have ab : ∀ x : ℤ, 0 ≤ x → x ≤ W.n → |x| ≤ W.n := fun x h1 h2 => by rw [abs_le]; omega
  have k1 := leg false (fun i P => (-i, q.fx.sd.n - P.2.1, q.fx.sd.n - P.1, P.2.2)) (fun V => do
      let R ← Little.rectsA V
      rectsT q.dom.r₁ q.dom.r₂ 0 L.lay.last R) h.one (fun i P h1 h2 h3 h4 => by
      change L.one.n₀ ≤ i at h1; change i ≤ L.one.n₁ at h2; change L.one.c₀ ≤ P.1 ∧ P.1 ≤ L.one.c₁ at h3; change L.one.c₀ ≤ P.2.1 ∧ P.2.1 ≤ L.one.c₁ at h4
      exact ⟨ab (-i) (by omega) (by omega), ab (q.fx.sd.n - P.2.1) (by omega) (by omega), ab (q.fx.sd.n - P.1) (by omega) (by omega), rfl⟩)
    fun V hV => index_one ⟨⟨ab _ (by omega) (by omega), ab _ (by omega) (by omega)⟩, ab _ (by omega) (by omega), ab _ (by omega) (by omega)⟩ hV
  have k2 := leg true (fun i P => (i, P)) (fun V => do
      let R ← Little.rectsC V
      rectsT 0 L.lay.last q.dom.c₁ q.dom.c₂ R) h.two (fun i P h1 h2 h3 h4 => by
      change L.two.n₀ ≤ i at h1; change i ≤ L.two.n₁ at h2; change L.two.c₀ ≤ P.1 ∧ P.1 ≤ L.two.c₁ at h3; change L.two.c₀ ≤ P.2.1 ∧ P.2.1 ≤ L.two.c₁ at h4
      exact ⟨ab i (by omega) (by omega), ab P.1 (by omega) (by omega), ab P.2.1 (by omega) (by omega), rfl⟩)
    fun V hV => index_two ⟨⟨ab _ (by omega) (by omega), ab _ (by omega) (by omega)⟩, ab _ (by omega) (by omega), ab _ (by omega) (by omega)⟩ hV
  refine ⟨h.lay, h.ends, k1, k2, h.trees.push hD (trees_in ?_ (fun a s => ?_) ?_)⟩
  · have := ab q.dom.r₁ (by omega) (by omega); have := ab q.dom.r₂ (by omega) (by omega); have := ab q.dom.c₁ (by omega) (by omega); have := ab q.dom.c₂ (by omega) (by omega)
    exact ⟨by omega, by omega, by omega, by omega⟩
  · have := h.ends a s; omega
  · have := ab L.lay.last (by omega) (by omega); omega

end RangeLIS.Curve.Size.High
