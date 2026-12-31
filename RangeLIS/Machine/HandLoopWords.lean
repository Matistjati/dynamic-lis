import RangeLIS.Machine.HandLoop
import RangeLIS.Machine.HandReach

/-!
# The loop on words

What the program of `HandLoop.lean` does between two calls of the function, with the words of the present state, the function and the remaining elements. The shapes of the stack while the function
works are `after₂ (keep …) (after₀ … K)`: the loop, the function, the count, the remaining elements. The state is not there.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Loop

open RangeLIS.Machine.Under
open Final (Word)
open Final.Word Shape

/-- What waits on the stack: program, function, count, remaining elements. -/
def keep (f : Word) (c : ℕ) (L : Shape) : Shape := two (two (tree body) (word f)) (two (word (num c)) L)
/-- What a turn starts with. -/
def turnArg (f : Word) (c : ℕ) (L : Shape) (s : Word) : Shape := two (two (tree body) (word f)) (two (two (word (num c)) L) (word s))

def rest₂ : V := seq close call
def rest₁ : V := seq open₂ (seq aside rest₂)

variable {M : Final.Machine} {f z l s g : Word} {c d : ℕ} {K L X Y : Shape}

theorem to_aside {b : V} : To M 9 (seq aside b) (two X Y) K call Y (after₂ X (after₀ b K)) :=
  (To.enter.trans ((To.both Adm.fst).trans (To.seq Adm.snd))).mono (by simp)

/-- From the start of a turn to the call of `f` on the state. -/
theorem phase₁ : To M 80 body (turnArg f c (two (word z) (word l)) s) K call (two (word f) (word s)) (after₂ (keep f c (two (word z) (word l))) (after₀ rest₁ K)) := by
  have h1 : Adm M (both (path [true, false, true]) ident) (turnArg f c (two (word z) (word l)) s) (two (two (word z) (word l)) (turnArg f c (two (word z) (word l)) s)) 20 :=
    ((Adm.path [true, false, true] _ rfl).both Adm.ident).mono (by simp)
  have h2 : Adm M open₁ (turnArg f c (two (word z) (word l)) s) (two (keep f c (two (word z) (word l))) (two (word f) (word s))) 40 :=
    ((Adm.fst.both (Adm.path [true, false] _ rfl)).both ((Adm.path [false, true] _ rfl).both (Adm.path [true, true] _ rfl))).mono (by simp)
  exact ((To.seq h1).trans (To.branch_true.trans ((To.seq h2).trans to_aside))).mono (by omega)

/-- After it, to the call of the result on the element. -/
theorem phase₂ : To M 80 rest₁ (two (keep f c (two (word z) (word l))) (word g)) K call (two (word g) (word z)) (after₂ (keep f c (word l)) (after₀ rest₂ K)) := by
  have h : Adm M open₂ (two (keep f c (two (word z) (word l))) (word g)) (two (keep f c (word l)) (two (word g) (word z))) 65 :=
    (((Adm.path [false, false] _ rfl).both ((Adm.path [false, true, false] _ rfl).both (Adm.path [false, true, true, true] _ rfl))).both
      (Adm.snd.both (Adm.path [false, true, true, false] _ rfl))).mono (by simp)
  exact ((To.seq h).trans to_aside).mono (by omega)

theorem to_call {b : V} : To M 1 call (two (two (tree b) X) Y) K b (two (two (tree b) X) Y) K :=
  To.call fun _ _ ⟨u, v, h1, ⟨q, r, h2, h3, _⟩, _⟩ => ⟨u, v, h1, q, r, h2, h3⟩

theorem add_adm {a b : V} {t₁ t₂ : ℕ} {i j : ℕ} (h₁ : Adm M a X (word (num i)) t₁) (h₂ : Adm M b X (word (num j)) t₂) (le : i + j < 2 ^ M.L) :
    Adm M (plus a b) X (word (num (i + j : ℕ))) (t₁ + t₂ + 6) := by
  have := (h₁.both h₂).seq (Adm.add (M := M) (i := i) (j := j) (by omega))
  rw [← Nat.cast_add] at this
  exact this.mono (by omega)

/-- After the second call, to the start of the next turn. -/
theorem phase₃ (le : c + 1 + d < 2 ^ M.L) : To M 100 rest₂ (two (keep f c (word l)) (two (word s) (word (num d)))) K body (turnArg f (c + 1 + d) (word l) s) K := by
  have h : Adm M close (two (keep f c (word l)) (two (word s) (word (num d)))) (turnArg f (c + 1 + d) (word l) s) 90 :=
    ((Adm.path [false, false] _ rfl).both (((add_adm (add_adm (Adm.path [false, true, false] _ rfl) (Adm.quote_num (1 : ℕ)) (by omega)) (Adm.path [true, true] _ rfl) le).both
      (Adm.path [false, true, true] _ rfl)).both (Adm.path [true, false] _ rfl))).mono (by simp)
  exact ((To.seq h).trans to_call).mono (by omega)

theorem last (le : c + 1 < 2 ^ M.L) : Adm M body (turnArg f c (word (num 0)) s) (two (word s) (word (num (c + 1 : ℕ)))) 70 := by
  have h1 : Adm M (both (path [true, false, true]) ident) (turnArg f c (word (num 0)) s) (two (word (num 0)) (turnArg f c (word (num 0)) s)) 20 :=
    ((Adm.path [true, false, true] _ rfl).both Adm.ident).mono (by simp)
  have h2 : Adm M done (turnArg f c (word (num 0)) s) (two (word s) (word (num (c + 1 : ℕ)))) 40 :=
    ((Adm.path [true, true] _ rfl).both (add_adm (Adm.path [true, false, false] _ rfl) (Adm.quote_num (1 : ℕ)) le)).mono (by simp)
  exact (Adm.of_to (fun _ => (To.seq h1).trans To.branch_false) h2).mono (by omega)

theorem first : To M 60 prog (two (word f) (two (word s) (word l))) K body (turnArg f 0 (word l) s) K := by
  have h : Adm M init (two (word f) (two (word s) (word l))) (turnArg f 0 (word l) s) 50 :=
    (((Adm.quote _).both Adm.fst).both (((Adm.quote_num (0 : ℕ)).both (Adm.path [true, true] _ rfl)).both (Adm.path [true, false] _ rfl))).mono (by simp)
  exact ((To.seq h).trans to_call).mono (by omega)

end RangeLIS.Machine.Loop
