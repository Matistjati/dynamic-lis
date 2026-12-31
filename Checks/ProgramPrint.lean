import RangeLIS.Machine.RcMain
import RangeLIS.Machine.RcTab
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import RangeLIS.Machine.RamMain
import RangeLIS.Machine.RamMainWhole

/-!
# The fingerprint of a RAM program that is made from a table

`V` reads a program as the digits of a number in base `X`, modulo the prime `P = 2 ^ 127 - 1`; the digit of an instruction contains its kind, its registers and its number (`num`). `V_ram`: the value for `ram t.heap c p two`, from a
computation over the table `t`.
-/

set_option autoImplicit false

open RangeLIS.Ram RangeLIS.Ram.Rc RangeLIS.Final

namespace RangeLIS.Checks.ProgramPrint

def P : ℕ := 2 ^ 127 - 1
def X : ℕ := 71828182845904523536028747135266249775

def key (k d a b : ℕ) : ℕ := k + 16 * (d + 32 * (a + 32 * b))
/-- An instruction as a number; two instructions have different numbers. -/
def num : Instr → ℕ
  | .const d n => key 1 d.val 0 0 + 2 ^ 19 * n
  | .move d a => key 2 d.val a.val 0
  | .add d a b => key 3 d.val a.val b.val
  | .sub d a b => key 4 d.val a.val b.val
  | .mul d a b => key 5 d.val a.val b.val
  | .div d a b => key 6 d.val a.val b.val
  | .load d a => key 7 d.val a.val 0
  | .store a b => key 8 a.val b.val 0
  | .jump l => key 9 0 0 0 + 2 ^ 19 * l
  | .jlt a b l => key 10 a.val b.val 0 + 2 ^ 19 * l
  | .jeq a b l => key 11 a.val b.val 0 + 2 ^ 19 * l
  | .halt => key 12 0 0 0

/-- **The fingerprint.** -/
def V : Program → ZMod P
  | [] => 0
  | i :: l => (num i : ZMod P) * (X : ZMod P) ^ l.length + V l

theorem V_append : ∀ l l' : Program, V (l ++ l') = V l * (X : ZMod P) ^ l'.length + V l'
  | [], l' => by simp [V]
  | i :: l, l' => by simp only [List.cons_append, V, List.length_append, V_append l l', pow_add]; ring

/-- Length, power, and the fingerprint as a linear function of the number of the first instruction. -/
structure S where
  len : ℕ
  pw : ℕ
  h0 : ℕ
  h1 : ℕ

def app (s : S) (j : ℕ) (t : S) : S := ⟨s.len + t.len, s.pw * t.pw % P, (s.h0 * t.pw + t.h0 + j * t.h1) % P, (s.h1 * t.pw + t.h1) % P⟩
def one (n l : ℕ) : S := ⟨1, X % P, n % P, l % P⟩

structure Good (s : S) (l : ℕ → Program) : Prop where
  len : ∀ p, (l p).length = s.len
  pw : (s.pw : ZMod P) = (X : ZMod P) ^ s.len
  val : ∀ p : ℕ, V (l p) = (s.h0 : ZMod P) + p * (s.h1 : ZMod P)
  small : s.pw < P ∧ s.h0 < P ∧ s.h1 < P

theorem pos : 0 < P := by decide +kernel

theorem Good.app {s t : S} {l l' : ℕ → Program} (h : Good s l) (h' : Good t l') (j : ℕ) : Good (app s j t) fun p => l p ++ l' (p + j) where
  len p := by rw [List.length_append, h.len, h'.len]; rfl
  pw := by change ((_ % P : ℕ) : ZMod P) = _ ^ (s.len + t.len); rw [ZMod.natCast_mod, Nat.cast_mul, h.pw, h'.pw, pow_add]
  val p := by
    change _ = ((_ % P : ℕ) : ZMod P) + p * ((_ % P : ℕ) : ZMod P)
    rw [V_append, h.val, h'.val, h'.len, ← h'.pw, ZMod.natCast_mod, ZMod.natCast_mod]; push_cast; ring
  small := ⟨Nat.mod_lt _ pos, Nat.mod_lt _ pos, Nat.mod_lt _ pos⟩

theorem good_one {i : ℕ → Instr} {n k : ℕ} (h : ∀ p, num (i p) = n + p * k) : Good (one n k) fun p => [i p] where
  len _ := rfl
  pw := by change ((_ % P : ℕ) : ZMod P) = _ ^ 1; rw [ZMod.natCast_mod, pow_one]
  val p := by change (num (i p) : ZMod P) * _ ^ 0 + 0 = ((_ % P : ℕ) : ZMod P) + p * ((_ % P : ℕ) : ZMod P); rw [h, ZMod.natCast_mod, ZMod.natCast_mod]; push_cast; ring
  small := ⟨Nat.mod_lt _ pos, Nat.mod_lt _ pos, Nat.mod_lt _ pos⟩

theorem good_nil : Good ⟨0, 1, 0, 0⟩ fun _ => [] where
  len _ := rfl
  pw := by simp
  val p := by simp [V]
  small := by decide +kernel

/-- What is needed of a program. -/
def sig : Cmd → S
  | .op i => one (num i) 0
  | .skip => ⟨0, 1, 0, 0⟩
  | .halt => one (num .halt) 0
  | .seq c d => app (sig c) (sig c).len (sig d)
  | .ifEq a b c d => app (app (app (one (num (.jeq a b ((sig d).len + 2))) (2 ^ 19)) 1 (sig d)) 0 (one (num (.jump ((sig d).len + 2 + (sig c).len))) (2 ^ 19))) ((sig d).len + 2) (sig c)
  | .ifLt a b c d => app (app (app (one (num (.jlt a b ((sig d).len + 2))) (2 ^ 19)) 1 (sig d)) 0 (one (num (.jump ((sig d).len + 2 + (sig c).len))) (2 ^ 19))) ((sig d).len + 2) (sig c)

theorem sig_len : ∀ c : Cmd, (sig c).len = c.len
  | .op _ => rfl
  | .skip => rfl
  | .halt => rfl
  | .seq c d => by change (sig c).len + (sig d).len = _; rw [sig_len c, sig_len d]; rfl
  | .ifEq a b c d => by change 1 + (sig d).len + 1 + (sig c).len = c.len + d.len + 2; rw [sig_len c, sig_len d]; omega
  | .ifLt a b c d => by change 1 + (sig d).len + 1 + (sig c).len = c.len + d.len + 2; rw [sig_len c, sig_len d]; omega

theorem good_sig : ∀ c : Cmd, Good (sig c) c.code
  | .op i => good_one (i := fun _ => i) fun p => by simp
  | .skip => good_nil
  | .halt => good_one (i := fun _ => .halt) fun p => by simp
  | .seq c d => by have := (good_sig c).app (good_sig d) (sig c).len; rw [sig_len] at this; simpa only [sig, sig_len, Cmd.code] using this
  | .ifEq a b c d => by
    have h1 : Good (one (num (.jeq a b (d.len + 2))) (2 ^ 19)) fun p => [Instr.jeq a b (p + d.len + 2)] := good_one fun p => by simp only [num]; ring
    have h2 : Good (one (num (.jump (d.len + 2 + c.len))) (2 ^ 19)) fun p => [Instr.jump (p + d.len + 2 + c.len)] := good_one fun p => by simp only [num]; ring
    have := ((h1.app (good_sig d) 1).app h2 0).app (good_sig c) (d.len + 2)
    simpa only [sig, sig_len, Cmd.code, List.append_assoc, List.cons_append, List.nil_append, Nat.add_zero, Nat.add_assoc] using this
  | .ifLt a b c d => by
    have h1 : Good (one (num (.jlt a b (d.len + 2))) (2 ^ 19)) fun p => [Instr.jlt a b (p + d.len + 2)] := good_one fun p => by simp only [num]; ring
    have h2 : Good (one (num (.jump (d.len + 2 + c.len))) (2 ^ 19)) fun p => [Instr.jump (p + d.len + 2 + c.len)] := good_one fun p => by simp only [num]; ring
    have := ((h1.app (good_sig d) 1).app h2 0).app (good_sig c) (d.len + 2)
    simpa only [sig, sig_len, Cmd.code, List.append_assoc, List.cons_append, List.nil_append, Nat.add_zero, Nat.add_assoc] using this

theorem cast_inj {a b : ℕ} (ha : a < P) (hb : b < P) (h : (a : ZMod P) = b) : a = b := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem Good.unique {s t : S} {l : ℕ → Program} (h : Good s l) (h' : Good t l) : s = t := by
  have e : s.len = t.len := (h.len 0).symm.trans (h'.len 0)
  have h0 : (s.h0 : ZMod P) = t.h0 := by simpa using (h.val 0).symm.trans (h'.val 0)
  have h1 : (s.h1 : ZMod P) = t.h1 := by have := (h.val 1).symm.trans (h'.val 1); rw [h0] at this; simpa using this
  have hp : (s.pw : ZMod P) = t.pw := by rw [h.pw, h'.pw, e]
  cases s; cases t
  simp only [S.mk.injEq]
  exact ⟨e, cast_inj h.small.1 h'.small.1 hp, cast_inj h.small.2.1 h'.small.2.1 h0, cast_inj h.small.2.2 h'.small.2.2 h1⟩

/-- The table, by the recursor. -/
noncomputable def sigT (t : Tab) : S := Tab.rec (fun u v _ => sig (pairC u v)) (fun _ _ _ x y => app x x.len y) t

theorem code_append : ∀ (l l' : List (Word × Word)) (p : ℕ), (imageC (l ++ l')).code p = (imageC l).code p ++ (imageC l').code (p + (imageC l).len)
  | [], l', p => rfl
  | (u, v) :: l, l', p => by simp only [List.cons_append, imageC, Cmd.code, Cmd.len, code_append l l', List.append_assoc, Nat.add_assoc]

theorem good_table : ∀ t : Tab, Good (sigT t) (imageC t.list).code
  | .leaf u v _ => by
    have : (imageC [(u, v)]).code = (pairC u v).code := by funext p; change (pairC u v).code p ++ [] = _; exact List.append_nil _
    rw [Tab.list, this]; exact good_sig _
  | .node k a b => by
    have h := (good_table a).app (good_table b) (sigT a).len
    have e : (sigT a).len = (imageC a.list).len := by rw [← (good_table a).len 0, Cmd.length_code]
    have : (imageC (Tab.node k a b).list).code = fun p => (imageC a.list).code p ++ (imageC b.list).code (p + (sigT a).len) := by
      funext p; rw [Tab.list, code_append, e]
    rw [this]; exact h

theorem sig_image (t : Tab) : sig (imageC t.heap.toList) = sigT t := (good_sig _).unique (good_table t)

theorem V_loop (c : Cmd) : V (loop c) = ((app (sig c) 0 (one (num (.jump 0)) 0)).h0 : ZMod P) := by
  have := ((good_sig c).app (good_one (i := fun _ => .jump 0) (n := num (.jump 0)) (k := 0) fun p => by simp) 0).val 0
  unfold loop
  simpa using this

/-- The fingerprint of a program from that of its table. -/
theorem V_ram (t : Tab) (c p : Word) (two : Bool) (k : ℕ) (h : ∀ s, s = sigT t → sig (imageC t.heap.toList) = s → (app (sig (whole (coldC t.heap c p) two)) 0 (one (num (.jump 0)) 0)).h0 = k) :
    V (ram t.heap c p two) = k := (V_loop _).trans (congrArg _ (h _ rfl (sig_image t)))

end RangeLIS.Checks.ProgramPrint

/-!
# A fingerprint of the two RAM programs, checked by the kernel

`V` (`Checks/ProgramPrint.lean`) reads a program as the digits of a number in base `X`, modulo the prime `P = 2 ^ 127 - 1`; the digit of an instruction contains its kind, its registers and its number (`num`). `first_print` and `second_print` give the
value for `First.program` and `Second.program`. `scripts/fingerprint.py` computes the same from a file, and `scripts/run_ram.sh` compares. If they agree, the exported file is the program of the theorem, except for an
accident: two programs of at most `2 ^ 20` instructions with digits that differ modulo `P` have the same fingerprint for at most `2 ^ 20` of the about `2 ^ 127` bases, and `X`, digits of `e`, was chosen without a look at the programs.
That `scripts/fingerprint.py` computes `V` is by reading. Nothing depends on this file. It needs about 21 GB and 3 minutes.
-/

set_option autoImplicit false

open RangeLIS.Ram RangeLIS.Ram.Rc RangeLIS.Final

namespace RangeLIS.Checks.ProgramPrint

theorem first_print : V First.program = (98414383773292325569736609270241980490 : ℕ) := V_ram _ _ _ _ _ fun s e h => by
  simp only [whole, main, boot, coldC, isC, sig, h]; subst e; decide +kernel

theorem second_print : V Second.program = (122471645564564719139708968797878420920 : ℕ) := V_ram _ _ _ _ _ fun s e h => by
  simp only [whole, main, boot, coldC, isC, sig, h]; subst e; decide +kernel

/-- One changed number in the fingerprint is refused. -/
example : V First.program = (98414383773292325569736609270241980491 : ℕ) → False := fun h => absurd (cast_inj (by decide +kernel) (by decide +kernel) (first_print.symm.trans h)) (by decide +kernel)

end RangeLIS.Checks.ProgramPrint

open RangeLIS.Checks.ProgramPrint

#check @first_print
#check @second_print
#print axioms first_print
#print axioms second_print
