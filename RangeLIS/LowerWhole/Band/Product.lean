module

public import RangeLIS.LowerWhole.Band.Score

/-!
# Whole-array lower bound, combinatorial core 14: a Boolean product from whole-array lengths

`Block`: a Boolean matrix with rows `1..C` and columns `(a, r)`, `1 ≤ a ≤ A`, `1 ≤ r ≤ B`.
`Block.data v`: the array state for the vector `v`, a row and a line. `target j`: the length for a
line without a hit in row `j`. `score`, `parity`: the LIS is `target j` or one less, and it is one
less if and only if the line has a hit. `product_iff`: row `j` of the product is one if and only
if for some line the LIS and `target j` differ in parity.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole
open RangeLIS

structure Block where
  C : ℤ
  A : ℤ
  B : ℤ
  M : ℤ → ℤ → ℤ → Bool
  cp : 1 ≤ C
  ap : 1 ≤ A
  bp : 1 ≤ B

abbrev Vector := ℤ → ℤ → Bool
def asInt (x : Bool) : ℤ := if x then 1 else 0
theorem bool_bounds (x : Bool) : 0 ≤ asInt x ∧ asInt x ≤ 1 := by cases x <;> decide

namespace Block
variable (b : Block) (v : Vector) {j a z ℓ : ℤ}

def w := b.B+b.A*b.C
def col (a z : ℤ) := (z-a*(2*b.C+1))/2
def real (a r : ℤ) := 1 ≤ a ∧ a ≤ b.A ∧ 1 ≤ r ∧ r ≤ b.B
instance (a r : ℤ) : Decidable (b.real a r) := by unfold real; infer_instance

def get (x : Vector) (a z : ℤ) :=
  if b.real a (b.col a z) then asInt (x a (b.col a z)) else 0

def row (j : ℤ) := 1 ≤ j ∧ j ≤ b.C
def group (ℓ : ℤ) := 1 ≤ ℓ ∧ ℓ ≤ b.w

def data (hj : b.row j) (hl : b.group ℓ) : Data where
  C := b.C
  A := b.A
  w := b.w
  j := j
  ell := ℓ
  M h := b.get (b.M h)
  V := b.get v
  ja := hj.1
  jb := hj.2
  Ap := b.ap
  ea := hl.1
  eb := hl.2
  mb := by intro h a z; unfold get; split <;> [exact bool_bounds _; exact ⟨le_refl 0, zero_le_one⟩]
  vb := by intro a z; unfold get; split <;> [exact bool_bounds _; exact ⟨le_refl 0, zero_le_one⟩]

def target (j : ℤ) := (b.A+1)*(8*(b.C+1-j)*(b.C+1-j)) +
    (8*j+4)*(2*b.w+(b.A+1)*(2*b.C+1)+b.A+2)-2*j*b.A+b.A+2

def hit (j ℓ : ℤ) := ∃ a r, b.real a r ∧ ℓ = r+a*j ∧ b.M j a r ∧ v a r
def product (j : ℤ) := ∃ a r, b.real a r ∧ b.M j a r ∧ v a r

theorem col_on (a ℓ j : ℤ) :
    b.col a (2*ℓ+a*(2*b.C+1-2*j)) = ℓ-a*j := by
  unfold col
  rw [show 2*ℓ+a*(2*b.C+1-2*j)-a*(2*b.C+1) = 2*(ℓ-a*j) by ring]
  omega

theorem padded (hj : b.row j) (hl : b.group ℓ) : (b.data v hj hl).padded := by
  intro a ha _
  change b.get v a (2+a*(2*b.C+1-2*j)) = 0
  have hh := b.col_on a 1 j
  rw [Int.mul_one] at hh
  have hp := Int.mul_le_mul_of_nonneg_right ha (by have := hj.1; omega : 0 ≤ j)
  have := hj.1
  rw [Int.one_mul] at hp
  unfold get
  rw [hh, ite_eq_right (by unfold real; omega)]

theorem group_good (hj : b.row j) (hl : b.group ℓ) (ha : 1 ≤ a) :
    let d := b.data v hj hl
    d.good a (d.line a) ↔ ¬ (b.real a (ℓ-a*j) ∧ b.M j a (ℓ-a*j) ∧ v a (ℓ-a*j)) := by
  have hn : a ≠ 0 := by omega
  simp only [Data.good, Data.bit, hn, ite_false, Data.line, Data.gap, data, get, col_on]
  by_cases r : b.real a (ℓ-a*j)
  · cases b.M j a (ℓ-a*j) <;> cases v a (ℓ-a*j) <;> simp [r,asInt]
  · simp [r]

theorem clear_eq (hj : b.row j) (hl : b.group ℓ) :
    (b.data v hj hl).clear ↔ ¬b.hit v j ℓ := by
  constructor
  · intro c h
    obtain ⟨a,r,hr,hℓ,x,y⟩ := h
    have e : ℓ-a*j = r := by omega
    apply (b.group_good v hj hl hr.1).mp (c a hr.1 hr.2.1)
    rw [e]
    exact ⟨hr,x,y⟩
  · intro c a ha _
    apply (b.group_good v hj hl ha).mpr
    rintro ⟨r,x,y⟩
    exact c ⟨a,_,r,by omega,x,y⟩

theorem target_eq (hj : b.row j) (hl : b.group ℓ) :
    (b.data v hj hl).top+1 = b.target j := by
  have := hj.2
  simp only [target, Data.top, Data.base, Data.origin, Data.jump, Data.total, Data.Z,
    Data.price, stair, data, max_eq_right (by omega : 0 ≤ b.C+1-j)]
  ring

theorem score (hj : b.row j) (hl : b.group ℓ) :
    let ans := (lis (b.data v hj hl).array : ℤ)
    (b.hit v j ℓ ∧ ans = b.target j-1) ∨ (¬b.hit v j ℓ ∧ ans = b.target j) := by
  have eq := b.target_eq v hj hl
  have hh := b.clear_eq v hj hl
  rcases (b.data v hj hl).two_scores rfl (b.padded v hj hl) with ⟨c,e⟩ | ⟨c,e⟩
  · exact .inr ⟨hh.mp c,e.trans eq⟩
  · exact .inl ⟨by by_contra x; exact c (hh.mpr x),by omega⟩

theorem parity (hj : b.row j) (hl : b.group ℓ) :
    b.hit v j ℓ ↔ (lis (b.data v hj hl).array : ℤ) % 2 ≠ b.target j % 2 := by
  rcases b.score v hj hl with ⟨h,e⟩ | ⟨h,e⟩
  · exact iff_of_true h (by omega)
  · exact iff_of_false h (by omega)

theorem product_iff (hj : b.row j) :
    b.product v j ↔ ∃ (ℓ : ℤ) (hl : b.group ℓ),
      (lis (b.data v hj hl).array : ℤ) % 2 ≠ b.target j % 2 := by
  constructor
  · rintro ⟨a,r,hr,x,y⟩
    have := hj.1
    have := hj.2
    have hp := Int.mul_nonneg (by have := hr.1; omega : 0 ≤ a) (by omega : 0 ≤ j)
    have := Int.mul_le_mul_of_nonneg_left hj.2 (by have := hr.1; omega : 0 ≤ a)
    have := Int.mul_le_mul_of_nonneg_right hr.2.1 (by omega : 0 ≤ b.C)
    have hg : b.group (r+a*j) := by
      unfold group w
      unfold real at hr
      omega
    exact ⟨_,hg,(b.parity v hj hg).mp ⟨a,r,hr,rfl,x,y⟩⟩
  · rintro ⟨ℓ,hl,h⟩
    obtain ⟨a,r,hr,_,x,y⟩ := (b.parity v hj hl).mpr h
    exact ⟨a,r,hr,x,y⟩

end Block
end RangeLIS.Lower.Whole
