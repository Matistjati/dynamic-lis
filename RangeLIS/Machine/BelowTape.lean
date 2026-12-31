import RangeLIS.Machine.BelowTop

/-!
# The start of the n^(4/9) structure reads its random bits from the tape

`rangeLisS` gets its random bits as a list. Here a program makes this list from the tape of the machine (instruction 9), and computes how many bits it needs: `numBits a c n`, for an array of `n` numbers.

* `Tape`: the bits on the tape. The machine keeps nothing for it (its code is the number 0); the type `Tape.ty` says that the tape of the setting has these bits at its first cells.
* `readBits T i []`: the first `i` bits (`readBits_val`), if the tape has so many.
* `tapeG`: the length of the array, the number of bits, the bits, then `startG` (`BelowTop.lean`). **`tapeG_val`**: it returns what `rangeLisS` returns for the first `numBits a c n` bits of the tape.
  **`tapeG_cost`**: the steps for this are the steps of `rangeLisS` plus `n + numBits a c n` and a logarithm.

Not here: that the bits are random; and the conditions `Safe` of `tapeG`, that is the sizes of a few numbers and that the tape is long enough.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

namespace RangeLIS.BelowHalf.Frame.Layers

open Steps
open SqrtIndel (digitsS digitsS_spec)
open Odds (numBits numDraws wordBits size_eq)

/-- The bits on the tape. -/
structure Tape where
  bits : List Bool

/-- Bit `i`, by one instruction. -/
def tapeBit (T : Tape) (i : ℕ) : Bool := T.bits.getD i false

def lenS : List ℤ → ℕ → Steps ℕ
  | [], k => do tick; return k
  | _ :: l, k => do tick; lenS l (k + 1)

/-- The first `i` bits, before `acc`. -/
def readBits (T : Tape) : ℕ → List Bool → Steps (List Bool)
  | 0, acc => do tick; return acc
  | i + 1, acc => do tick; readBits T i (tapeBit T i :: acc)

/-- **The start, with the tape of the machine.** -/
def tapeG (K e a c : ℕ) (T : Tape) (A : List ℤ) : Steps (File × GFrame) := do
  tick
  let n ← lenS A 0
  let b ← digitsS (64 * n + 127)
  let bits ← readBits T (8 * ((2 * a + c + 12) * b) * b) []
  startG K e a c bits A

theorem lenS_spec : ∀ (A : List ℤ) (k : ℕ), (lenS A k).val = k + A.length ∧ (lenS A k).cost = A.length + 1
  | [], k => ⟨rfl, rfl⟩
  | _ :: l, k => by
    have h := lenS_spec l (k + 1)
    simp only [lenS, val_bind, cost_bind, cost_tick, h.1, h.2, List.length_cons]
    omega

theorem readBits_val (T : Tape) : ∀ (i : ℕ) (acc : List Bool), i ≤ T.bits.length → (readBits T i acc).val = T.bits.take i ++ acc
  | 0, _, _ => rfl
  | i + 1, acc, h => by
    have h' : i < T.bits.length := h
    simp only [readBits, val_bind, readBits_val T i _ h'.le, tapeBit]
    rw [List.take_add_one, List.getElem?_eq_getElem h', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h']
    simp only [Option.toList_some, Option.getD_some, List.append_assoc, List.singleton_append]

theorem readBits_cost (T : Tape) : ∀ (i : ℕ) (acc : List Bool), (readBits T i acc).cost = i + 1
  | 0, _ => rfl
  | i + 1, acc => by simp only [readBits, cost_bind, cost_tick, readBits_cost T i]; omega

variable (K e a c : ℕ) (T : Tape) (A : List ℤ)

theorem bits_eq (n : ℕ) : 8 * ((2 * a + c + 12) * wordBits n) * wordBits n = numBits a c n := rfl

theorem tapeG_val (h : numBits a c A.length ≤ T.bits.length) : (tapeG K e a c T A).val = ((rangeLisS K e a c).start (T.bits.take (numBits a c A.length)) A).val := by
  simp only [tapeG, val_bind, (lenS_spec A 0).1, (digitsS_spec _).1, Nat.zero_add, size_eq, bits_eq]
  rw [readBits_val T _ _ h, List.append_nil]; rfl

theorem tapeG_cost (h : numBits a c A.length ≤ T.bits.length) :
    (tapeG K e a c T A).cost = ((rangeLisS K e a c).start (T.bits.take (numBits a c A.length)) A).cost + A.length + numBits a c A.length + (digitsS (64 * A.length + 127)).cost + 3 := by
  simp only [tapeG, cost_bind, cost_tick, (lenS_spec A 0).1, (lenS_spec A 0).2, (digitsS_spec _).1, Nat.zero_add, size_eq, bits_eq, readBits_cost]
  rw [readBits_val T _ _ h, List.append_nil]
  change 1 + (A.length + 1 + ((digitsS _).cost + (numBits a c A.length + 1 + ((rangeLisS K e a c).start _ A).cost))) = _
  omega

end RangeLIS.BelowHalf.Frame.Layers

namespace RangeLIS.Machine.Below

open V RangeLIS.BelowHalf.Frame.Layers

/-- The tape of the setting begins with these bits. The machine keeps nothing for it. -/
@[cert_ty] def Tape.ty (σ : Setting) : Ty Tape :=
  ⟨fun _ T v => v = int 0 ∧ ∀ i (h : i < T.bits.length), σ.tape i = some (if T.bits[i] then 1 else 0), fun _ h => h, fun _ => 0⟩
instance {σ : Setting} : Free (Tape.ty σ) := ⟨fun _ => rfl⟩
instance {σ : Setting} : Flat (Tape.ty σ) := ⟨id⟩

variable {σ : Setting} {n K i k₁ k₂ : ℕ} {ρ c₁ c₂ : V} {T : Tape}

@[cert] theorem tapeBitRule (h₁ : Cert σ n K ρ T c₁ (Tape.ty σ) k₁) (h₂ : Cert σ n K ρ i c₂ (Ty.nat σ) k₂) (long : i < T.bits.length) :
    Cert σ n K ρ (tapeBit T i) (seq (both c₁ c₂) (seq snd (prim 9))) Ty.bool (k₁ + k₂ + 10) := Cert.of_free fun hn => by
  obtain ⟨_, ⟨rfl, ht⟩, e₁⟩ := h₁.free hn
  obtain ⟨_, ⟨rfl, _⟩, e₂⟩ := h₂.free hn
  have r : op σ 9 (int i) = some (int (if T.bits[i] then 1 else 0)) := by
    change (σ.tape (i : ℤ).toNat).map int = _
    rw [Int.toNat_natCast, ht i long]; rfl
  refine ⟨int (if T.bits[i] then 1 else 0), ?_, ((e₁.both e₂).seq (Ev.snd.seq (Ev.prim r))).mono (by tb σ)⟩
  change int _ = int (if T.bits.getD i false then 1 else 0)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem long]; rfl

end RangeLIS.Machine.Below

open RangeLIS.BelowHalf.Frame.Layers

keeps_functions tapeG
auto lenS
auto readBits
auto tapeG
