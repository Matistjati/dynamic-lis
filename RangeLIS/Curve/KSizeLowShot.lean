import RangeLIS.Curve.KSizeLowTook
import RangeLIS.Curve.USLentIs

/-!
# The size of the stored numbers, openings 8: `CaptureSized` and `OpenSized`

**Paper:** `sec:formal`, "The size of the numbers".

| here | says |
|---|---|
| `stand_zero` | the pivots of every layer in the state of a group have the numbers `0, 1, …` |
| `terms_named` | the terms in use have small names and boxes: they are in the state (`GroupIn`) |
| **`took_sized`** | the capture of a group at any date `t` of its life is `tookIn (X^b)` |
| `opens_from` | every entry of `opens` is a command `open_` of the parent |
| **`capture_sized`**, **`open_sized`** | `CaptureSized B P`, `OpenSized B P` for every `P` with the predicates for low crossings (`OpenKind`) |

Not covered: the readers inside a capture, see `KSizeLowTook.lean`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Comp
open RangeLIS.PaperText.Below (bits)
open DynLIS.CubeOuter (lg)

/-- The predicates for openings. -/
structure OpenKind (P : InnerIn) : Prop where
  opens : ∀ (M : ℤ) (C : Took) (V : Low.Versions Low.Ver), tookIn M C → VersIn M V → P.opens M (C, V)
  vers : ∀ (M : ℤ) (V : Low.Versions Low.Ver), P.vers M V → VersIn M V
  block : ∀ (M : ℤ) (C : Took), tookIn M C → P.block M (blockT C)

/-! ### The state -/

theorem zero_mapIdx {α : Type} (f : ℕ → α → StandLayer) (hf : ∀ γ a, (f γ a).p₀ = 0) (L : List α) : ∀ l ∈ L.mapIdx f, l.p₀ = 0 := fun l hl => by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hl
  exact hf _ _

theorem stand_zero {b : ℕ} {A A' : Maker} (s : GroupSt (theTools b) A A') (C : Term) : ∀ l ∈ s.kit.stand C, l.p₀ = 0 := by
  intro l hl
  change l ∈ ((s.hi C).map (highKit (theTools b) A).stand).getD [] at hl
  rcases h : s.hi C with _ | x
  · rw [h] at hl; exact absurd hl List.not_mem_nil
  · rw [h] at hl
    rcases x with x | x
    · exact zero_mapIdx _ (fun _ _ => rfl) _ l hl
    · exact zero_mapIdx _ (fun _ _ => rfl) _ l hl

section
variable {T : Tools} {A A' : Maker} {W : Truth} {N : Ind.Num} {B K K₂ k D : ℕ} {r : Script (composeMake T B N A A')} {Y : Spec (composeMake T B N A A')} {S κ₀ : ℕ}

/-- A generation in use is in the state. -/
theorem gen_in (hr : r.Right Y W S κ₀) (hF : Comp.Fresh T A A' W r.I N r.now K) (hK : Comp.Known T W r.I N r.now r.Z (Comp.mkOf W r) K K₂ (Comp.meaning W r).G)
    (hk : r.Upto k D) {s : ℕ} (hs : s ≤ r.I.loc W D) {g : Gen} (hg : g ∈ (Comp.meaning W r).G.V s) : ∃ b ∈ Comp.bases (r.play W.seed k), b.g = g := by
  obtain ⟨-, hD, hn⟩ := hk.le
  have hm : r.I.loc W D ≤ r.I.loc W r.now := Ind.Place.loc_mono hD hn
  obtain ⟨H, h⟩ := Comp.track_run hr hF hK.logs k hk.le.1
  rw [Comp.upto_clock hr hk] at h
  obtain ⟨E, e1, e2⟩ := h.entry hK.logs hm hs (by rw [hK.V hr.span.1 hm hs]; exact hg)
  exact ⟨E.b, List.mem_of_getElem? (by rw [h.inv.base, e1]; rfl), e2⟩

/-- **Where the openings come from.** -/
theorem opens_from (r : Script (composeMake T B N A A')) (sd : Seed) : ∀ k, ∀ o ∈ (GroupSt.opens (r.play sd k)).toList, ∃ j : ℕ, r.cs[j]? = some (o.1, .open_ o.2.1 o.2.2)
  | 0 => fun o ho => by
    have e : GroupSt.opens (r.play sd 0) = #[] := Honest.birth_opens N sd r.I r.Z
    rw [e] at ho; exact absurd ho List.not_mem_nil
  | k + 1 => fun o ho => by
    have ih := opens_from r sd k
    rw [Script.play] at ho
    split at ho
    · next c h =>
      obtain ⟨D, c⟩ := c
      cases c with
      | event v => exact ih o (by rw [← (same_event (r.Q (k + 1)) D v (r.play sd k)).2]; exact ho)
      | expose L => exact ih o (by rw [← (exposeT_named (r.Q (k + 1)) D L (r.play sd k)).2.2.2.2.2.2.2]; exact ho)
      | open_ C V =>
        have ho : o ∈ ((GroupSt.opens (r.play sd k)).push (D, C, V)).toList := ho
        rw [Array.toList_push] at ho
        rcases List.mem_append.1 ho with ho | ho
        · exact ih o ho
        · rw [List.mem_singleton.1 ho]; exact ⟨k, h⟩
    · exact ih o ho
end

/-- The terms of a generation in the state. -/
theorem terms_named {b : ℕ} {A A' : Maker} {M : ℤ} {now : ℕ} {s : GroupSt (theTools b) A A'} (h : GroupIn (T₀ := theTools b) (Kt := PaperText.Below.innerT) M now s) {β : Base} (hβ : β ∈ Comp.bases s) :
    ∀ C ∈ β.g.terms, Sized M (termN C) := by
  have h := h.1
  obtain ⟨fx, clock, logs, gens, cells, fam, opens⟩ := s
  have h1 := (sized_append.1 (sized_append.1 (sized_cons.1 (sized_append.1 h).2).2).2).1
  obtain ⟨⟨b', tri, names⟩, hy, rfl⟩ := List.mem_map.1 hβ
  have h2 := sized_flat.1 h1 _ hy
  obtain ⟨⟨name, dom, birth, terms⟩, P, D, o, m⟩ := b'
  intro C hC
  exact sized_flat.1 (sized_append.1 (sized_cons.1 (sized_cons.1 (sized_append.1 h2).1).2).2).2 C hC

/-! ### The capture -/

theorem draws_in {W : Truth} {B c : ℕ} {X : ℤ} (hW : W.Ok B) (hc : c = 16 * (3 * B + 20)) (bn : ((bits W.n : ℕ) : ℤ) ≤ X) (hX : 2 ≤ X) : (W.Q : ℤ) ≤ X ^ (c + 5) := by
  have cX : (c : ℤ) ≤ X ^ c := by
    have a : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
    calc (c : ℤ) ≤ ((2 ^ c : ℕ) : ℤ) := by exact_mod_cast a
      _ = (2 : ℤ) ^ c := by push_cast; rfl
      _ ≤ X ^ c := pow_le_pow_left₀ (by norm_num) hX c
  have e : W.Q = c * bits W.n ^ 5 := by rw [hW.layers, hc]; rfl
  have h5 : ((bits W.n : ℕ) : ℤ) ^ 5 ≤ X ^ 5 := pow_le_pow_left₀ (Int.natCast_nonneg _) bn 5
  have X0 : (0 : ℤ) ≤ X ^ c := pow_nonneg (by omega) c
  rw [e, Nat.cast_mul, Nat.cast_pow, pow_add]
  exact mul_le_mul cX h5 (pow_nonneg (Int.natCast_nonneg _) 5) X0

set_option maxHeartbeats 800000 in
/-- **The capture of a group is small**, after any number of commands, at any date of its life. -/
theorem took_sized (B : ℕ) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K₁ K' : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (composeMake (theTools B) B st.N A A')) (k D t : ℕ) (X : ℤ),
    Big B b p st κ₀ K₁ K' → K ≤ K₁ → Kids B p st κ₀ K Z Z' → Setting B p st κ₀ ((Comp.sense (theTools B) B).of st.N Z Z') W r → r.Upto k D → r.I.D₀ ≤ t → t ≤ D → Wide W ⟨st.N, W.seed, bits W.n, r.I⟩ r.now X →
      tookIn (X ^ b) (Comp.composeMake (theTools B) B st.N A A' |>.capture (r.play W.seed k) t).val := by
  have P := the_parts (Quest.lent_layer_is (B := B))
  obtain ⟨b₀, h0⟩ := group_in B
  obtain ⟨b₁, h1⟩ := P.frame
  obtain ⟨b₂, h2⟩ := P.small
  obtain ⟨b₃, h3⟩ := P.high
  obtain ⟨b₄, h4⟩ := P.low
  obtain ⟨c, hc⟩ : ∃ c, c = 16 * (3 * B + 20) := ⟨_, rfl⟩
  refine ⟨b₀ + b₁ + b₂ + b₃ + b₄ + c + 8, fun p st κ₀ K K₀ K' A A' Z Z' W r k D t X big hK₀ kids hs hk t1 t2 wide => ?_⟩
  obtain ⟨s, qs⟩ : ∃ s, s = b₀ + b₁ + b₂ + b₃ + b₄ + c + 8 := ⟨_, rfl⟩
  rw [← qs] at big ⊢
  -- the constants of the four parts
  have L1 : 1 ≤ 2 * bits p.n := by have := Logs.seven_le_bits p.n; omega
  have K1 : 1 ≤ K₀ := (Nat.one_le_pow _ _ L1).trans (big.read.1.trans big.read.2)
  have K2 : K₀ ≤ K' := ((Nat.le_self_pow (by omega) K₀).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos L1))).trans big.up
  obtain ⟨K₂, e2⟩ : ∃ x, x = (2 * bits p.n) ^ s * K' ^ s := ⟨_, rfl⟩
  have big' : Big B s p st κ₀ K' K₂ := ⟨big.par, big.deep, big.place, ⟨big.read.1, big.read.2.trans K2⟩, e2.ge⟩
  have le2 : K' ≤ K₂ := by rw [e2]; exact (Nat.le_self_pow (by omega) K').trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos L1))
  have big₂ : Big B s p st κ₀ K₀ K₂ := ⟨big.par, big.deep, big.place, big.read, big.up.trans le2⟩
  have f₁ := h1 p st κ₀ K K₀ K' A A' Z Z' W r (bigLess big (by omega)) hK₀ kids hs trivial
  have f₂ := h1 p st κ₀ K K₀ K₂ A A' Z Z' W r (bigLess big₂ (by omega)) hK₀ kids hs trivial
  have body : Body (Comp.sense (theTools B) B) st.N K₂ Z Z' W r := ⟨f₂, h2 p st κ₀ K' K₂ A A' Z Z' W r (bigLess big' (by omega)) hs f₁,
    h3 p st κ₀ K K' K₂ A A' Z Z' W r (bigLess big' (by omega)) (hK₀.trans K2) kids hs f₁, h4 p st κ₀ K K' K₂ A A' Z Z' W r (bigLess big' (by omega)) (hK₀.trans K2) kids hs f₁⟩
  obtain ⟨hW, hn⟩ := hs.truth
  have hr := hs.right
  have Sh := shot_of hW hr.place body hk t1 t2
  have hL := ((f₂.log k D hk).all t t1 t2).1
  obtain ⟨g, hF, -, K₃, hKn⟩ := h0 p st κ₀ K₀ K' A A' _ W r k X (bigLess big (by omega)) hW hn hr hk.le.1 wide
  -- the numbers
  have X5 := wide.large
  have dts := wide.dates
  have bn : ((bits W.n : ℕ) : ℤ) ≤ X := (le_abs_self _).trans (wide.fix _ (by simp [fixN]))
  have b1 : 1 ≤ bits W.n := one_le_bits _
  have ln : (lg W.n : ℤ) ≤ X := le_trans (by exact_mod_cast lg_le_bits W.n) bn
  have QX : (W.Q : ℤ) ≤ X ^ (c + 5) := draws_in hW hc bn (by omega)
  have up : ∀ {i : ℕ}, i ≤ s → X ^ i ≤ X ^ s := fun h => pow_le_pow_right₀ (by omega) h
  have X6 : 2 * (540 * X ^ 4) + 1 ≤ X ^ s := by
    refine le_trans ?_ (up (show 6 ≤ s by omega))
    have e : X ^ 6 = X ^ 4 * (X * X) := by ring
    have i1 : 1081 ≤ X * X := by nlinarith
    have i2 : 1 ≤ X ^ 4 := one_le_pow₀ (by omega)
    rw [e]; nlinarith
  have hQ : 1 ≤ W.Q := by rw [hW.layers]; exact Nat.mul_pos (by omega) (Nat.pow_pos b1)
  have X4 : X ≤ X ^ 4 := le_self_pow₀ (by omega) (by omega)
  have sz : (GroupSt.fx (r.play W.seed k)).sd.n = W.n := size_compose (T := theTools B) (B := B) (N := st.N) (A := A) (A' := A') r W.seed k
  change tookIn (X ^ s) (captureT (GroupSt.fx (r.play W.seed k)).sd.n _ _ t).val
  rw [sz]
  have n3 : (W.n : ℤ) + 3 ≤ 540 * X ^ 4 := by omega
  have l3 : (lg W.n : ℤ) + 1 ≤ X ^ s := by omega
  have x3 : 1 ≤ 540 * X ^ 4 := by omega
  refine capture_in (q := W.Q) (X := 540 * X ^ 4) hL x3 n3 (fun g' hg C hC => ?_) ?_ hQ (fun g' hg C hC hf => ?_) X6 ?_ l3
  · obtain ⟨β, hβ, rfl⟩ := gen_in hr hF hKn hk (Ind.Place.loc_mono t1 t2) hg
    exact terms_named g hβ C hC
  · have hl := hr.place.labels
    exact Ind.terms_few Sh.good _ (n := W.n) (by rw [Sh.same.1, Sh.same.2]; exact ⟨hl.1, hl.2.2⟩)
  · have H := Sh.high g' hg C hC hf
    obtain ⟨_, stn⟩ := H.stand
    refine ⟨H.few.1.1.le, fun l hl => ?_⟩
    have z := stand_zero (b := B) (A := A) (A' := A') (r.play W.seed k) C l hl
    obtain ⟨⟨-, a2, -⟩, -, -, a3⟩ := stn.axes l hl
    exact ⟨z, by rw [z] at a2; change l.p₁ ≤ ((W.n : ℕ) : ℤ); omega, a3⟩
  · change ((W.n : ℤ) + 1) ^ 2 * W.Q ≤ X ^ s
    refine le_trans ?_ (up (show c + 7 ≤ s by omega))
    have e : X ^ (c + 7) = X ^ 2 * X ^ (c + 5) := by ring
    rw [e]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by omega) 2) QX (by positivity) (by positivity)

/-! ### The two statements -/

/-- **Part 2, the direct data of a group.** -/
theorem capture_sized (B : ℕ) {P : InnerIn} (hP : OpenKind P) : CaptureSized B P := by
  obtain ⟨b, h⟩ := took_sized B
  exact ⟨b, fun p st κ₀ K K₁ K' A A' Z Z' W r t X big le kids hs wide t1 t2 => hP.block _ _ (h p st κ₀ K K₁ K' A A' Z Z' W r _ _ t X big le kids hs (upto_all hs.right) t1 t2 wide)⟩

/-- **Part 2, openings**: the capture and the versions. -/
theorem open_sized (B : ℕ) {P : InnerIn} (hP : OpenKind P) : OpenSized B P := by
  obtain ⟨b, h⟩ := took_sized B
  refine ⟨b + 1, fun p st κ₀ K K₁ K' A A' Z Z' W r k D X big le kids hs _ wide said _ o ho => ?_⟩
  have X5 := wide.large
  obtain ⟨j, hj⟩ := opens_from r W.seed k o ho
  obtain ⟨D', C, V⟩ := o
  have u := Honest.upto_cmd (Z := (Comp.sense (theTools B) B).of st.N Z Z') hs.right hj rfl
  obtain ⟨m, m1, m2⟩ := (said _ (List.mem_of_getElem? hj)).1 C V rfl
  obtain ⟨-, e, -⟩ := hs.right.opened j D' C V hj
  have a := h p st κ₀ K K₁ K' A A' Z Z' W r j D' D' X (bigLess big (by omega)) le kids hs u u.le.2.1 le_rfl wide
  replace a : tookIn (X ^ b) C := by rw [e]; exact a
  refine hP.opens _ _ _ (a.mono (pow_le_pow_right₀ (by omega) (Nat.le_succ b))) ((hP.vers _ _ m2).mono (m1.trans (le_self_pow₀ (by omega) (by omega))))

end RangeLIS.Curve.Size
