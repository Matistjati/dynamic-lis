module

public import DynLIS.Cube.DirectStorage
public import DynLIS.Cube.DirectShared

/-!
# Reuse low bits across scales

Draw R independent uniform integers in the largest rank alphabet. At
a smaller scale read the corresponding low bits of each integer. All
windows, block copies and periods reuse the same R integers. This gives
a quadratic logarithmic bit bound for fixed polynomial horizons.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS

/-- Zero-based raw choices are read as one-based sampled ranks. -/
def decode (p x : ℕ) : ℕ := x % p + 1

theorem missed_residues {p Q : ℕ} (dv : p ∣ Q)
    {A : Finset ℕ} (sub : A ⊆ Finset.Icc 1 p) (mass : p ≤ 32 * A.card) :
    ((Finset.range Q).filter (fun x => decode p x ∉ A)).card * 32 ≤ Q * 31 := by
  obtain ⟨m,rfl⟩ := dv
  let f (z : ℕ × ℕ) := p*z.1 + (z.2-1)
  have read (z : ℕ × ℕ) (h : z.2 ∈ A) : decode p (f z) = z.2 := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (sub h)
    unfold f decode
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  let S := (Finset.range m) ×ˢ A
  let hit := (Finset.range (p*m)).filter (fun x => decode p x ∈ A)
  have into : Set.MapsTo f S hit := by
    intro z hz
    obtain ⟨n,h⟩ := Finset.mem_product.mp hz
    have le := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (Finset.mem_range.mp n))
    rw [Nat.mul_succ] at le
    have dim := Finset.mem_Icc.mp (sub h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,by rw [read z h]; exact h⟩
    unfold f
    omega
  have inj : Set.InjOn f S := by
    intro z hz w hw h
    have a := (Finset.mem_product.mp hz).2
    have b := (Finset.mem_product.mp hw).2
    have e : z.2 = w.2 := by rw [← read z a, h, read w b]
    have pos : 0 < p := by have := Finset.mem_Icc.mp (sub a); omega
    unfold f at h
    rw [e] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel h)) e
  have n := Finset.card_le_card_of_injOn f into inj
  rw [show S = _ from rfl,Finset.card_product, Finset.card_range] at n
  have covered : p*m ≤ 32*hit.card := calc
    _ ≤ 32*A.card*m := Nat.mul_le_mul_right m mass
    _ = 32*(m*A.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ n
  have total := Finset.card_filter_add_card_filter_not (s := Finset.range (p*m))
    (fun x => decode p x ∈ A)
  rw [Finset.card_range] at total
  unfold hit at covered
  omega

section

variable {κ : Type} {R Q : ℕ} {P : κ → ℕ} {top : κ}

def raw (Q R : ℕ) : Finset (Fin R → ℕ) :=
  Fintype.piFinset (fun _ => Finset.range Q)

def expand (P : κ → ℕ) (f : Fin R → ℕ) : Tape κ R := fun t r => decode (P t) (f r)

noncomputable def tapes (P : κ → ℕ) (Q R : ℕ) : Finset (Tape κ R) := by
  classical
  exact (raw Q R).image (expand P)

theorem tapes_size (h : P top = Q) (R : ℕ) : (tapes P Q R).card = Q^R := by
  classical
  have restore (f : Fin R → ℕ) (m : f ∈ raw Q R) (r : Fin R) :
      expand P f top r = f r + 1 := by
    have lt := Finset.mem_range.mp (Fintype.mem_piFinset.mp m r)
    rw [expand,decode,h,Nat.mod_eq_of_lt lt]
  have inj : Set.InjOn (expand (R := R) P) (raw Q R) := by
    intro f mf g mg e
    funext r
    have k : expand P f top r = expand P g top r := by rw [e]
    rw [restore f mf,restore g mg] at k
    exact Nat.add_right_cancel k
  rw [tapes,Finset.card_image_of_injOn inj]
  simp [raw,Fintype.card_piFinset]

theorem low_bits (h : P top = Q) (dv : ∀ t, P t ∣ Q) (R : ℕ) :
    Sampling P (tapes P Q R) := by
  classical
  intro t A sub mass
  let miss := (Finset.range Q).filter (fun x => decode (P t) x ∉ A)
  let allMiss := Fintype.piFinset (fun _ : Fin R => miss)
  have covers : event (tapes P Q R) (fun ω => ∀ r, ω t r ∉ A) ⊆
      allMiss.image (expand P) := by
    intro ω m
    obtain ⟨u,bad⟩ := mem_event.mp m
    obtain ⟨f,mf,rfl⟩ := Finset.mem_image.mp u
    exact Finset.mem_image.mpr ⟨f,Fintype.mem_piFinset.mpr (fun r =>
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp mf r,bad r⟩),rfl⟩
  have num : allMiss.card = miss.card ^ R := by simp [allMiss,Fintype.card_piFinset]
  rw [tapes_size h]
  apply le_trans (Nat.mul_le_mul_right _
    ((Finset.card_le_card covers).trans (Finset.card_image_le.trans num.le)))
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (missed_residues (dv t) sub mass) _

end

namespace Shared

def largest (M : ℕ) : Scale M := ⟨Nat.log 2 M, by omega⟩

def width (T M : ℕ) : ℕ := Nat.clog 2 (800 * (T * 2^(Nat.log 2 M)))

theorem divides (T M : ℕ) (k : Scale M) : P T M k ∣ 2 ^ width T M := by
  have a : 2^k.val ≤ (2:ℕ) ^ Nat.log 2 M :=
    Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ k.isLt)
  unfold P alphabet width
  exact pow_dvd_pow _ (Nat.clog_mono_right _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)))

theorem tight_law (T M R : ℕ) :
    Sampling (P T M) (tapes (P T M) (2 ^ width T M) R) :=
  low_bits (P := P T M) (Q := 2 ^ width T M) (top := largest M) rfl (divides T M) R

theorem tight_size (T M R : ℕ) :
    (tapes (P T M) (2 ^ width T M) R).card = 2 ^ (width T M * R) := by
  rw [tapes_size (top := largest M) (show P T M (largest M) = 2 ^ width T M from rfl),pow_mul]

end Shared

end DirectLIS
