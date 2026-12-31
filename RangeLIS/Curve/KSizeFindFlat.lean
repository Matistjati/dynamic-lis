import RangeLIS.Curve.USFlatDefs
import RangeLIS.Curve.KSizeFindLayer

/-!
# The size of the stored numbers, searches 6: a flat term (`FlatVer`, `Flat`)

**Paper:** `sec:formal`, "The size of the numbers".

The slab never changes, the reference is a date, and the switches have no pivots of legs: their numbers are thresholds, `jointSet_in` with an empty list.  So the bounds hold for every run, right or not.
**Not covered**: `FlatVer.pick`, `FlatVer.a` (functions).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Quest

variable {T H V : ℤ} {N k v t m n : ℕ} {X : Slab} {c : Quest.Flat}

/-- The last version is one of the table. -/
theorem top_in {α : Type} {P : α → Prop} {L : Log α} (h : LogIn' T t m P L) {x : α} (e : L.top.val = some x) : P x := by
  simp only [Log.top, val_bind, val_pure] at e
  obtain ⟨y, y1, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (h.2.get y1).2

/-- The visible numbers of an own version of a flat term. -/
def flatVerN (x : FlatVer) : List ℤ := (x.v : ℤ) :: x.X.i₀ :: x.X.i₁ :: x.X.x₀ :: x.X.x₁ :: x.X.p₀ :: x.X.p₁ :: (x.X.d : ℤ) :: swN x.J

/-- The number of versions, dates, versions. -/
def flatN (c : Quest.Flat) : List ℤ := (c.L.size : ℤ) :: tabN (fun x : ℕ × FlatVer => (x.1 : ℤ) :: flatVerN x.2) c.L.tab

/-- `t` bounds the keys and the references, `m` the number of versions. -/
def FlatIn (T H V : ℤ) (X : Slab) (t m : ℕ) (c : Quest.Flat) : Prop := LogIn' T t m (fun x : FlatVer => x.v ≤ t ∧ x.X = X ∧ SwIn H V x.J) c.L

theorem FlatIn.mono {t' m' : ℕ} (h : FlatIn T H V X t m c) (ht : t ≤ t') (hm : m ≤ m') : FlatIn T H V X t' m' c :=
  ⟨h.1.trans hm, h.2.imp fun _ k => ⟨k.1.trans ht, k.2.1.trans ht, k.2.2⟩⟩

/-- **All visible numbers of a flat term.** -/
theorem FlatIn.sized (h : FlatIn T H V X t m c) (hX : SlabIn H V X) (hx : |X.x₀| ≤ H ∧ |X.x₁| ≤ H) (hT : 0 ≤ T) (hm : m ≤ t) : Sized (T + 2 * H + 2 * V + 3 + t + X.d) (flatN c) := by
  obtain ⟨H0, V0⟩ := hX.pos
  have nat : ∀ {x : ℕ}, x ≤ t → |(x : ℤ)| ≤ T + 2 * H + 2 * V + 3 + t + X.d := fun q => by rw [abs_of_nonneg (by positivity)]; omega
  refine sized_cons.2 ⟨nat (h.1.trans hm), h.2.sized (by omega) fun x k => ?_⟩
  have e := k.2.2.1
  have q1 := hX.names; have q2 := hX.pivots
  refine sized_cons.2 ⟨nat k.1, sized_cons.2 ⟨nat k.2.1, ?_⟩⟩
  rw [e]
  refine sized_cons.2 ⟨by omega, sized_cons.2 ⟨by omega, sized_cons.2 ⟨by omega, sized_cons.2 ⟨by omega, sized_cons.2 ⟨by omega, sized_cons.2 ⟨?_, sized_cons.2 ⟨?_, (k.2.2.2.sized H0 V0).mono (by omega)⟩⟩⟩⟩⟩⟩⟩
  · simp only [abs_le] at *; omega
  · rw [abs_of_nonneg (by positivity)]; omega

/-- **The birth.** -/
theorem flatBirth_in (hN : (N : ℤ) + 3 ≤ T) (f : Entry) (low : ℤ → Steps ℤ) (r : Entry) (pts : Steps (List Point)) (ext : ℤ) (hk : k ≤ t) (hv : v ≤ t) : FlatIn T H V X t m (flatBirthT N k v X f low r pts ext).val := by
  simp only [flatBirthT, flatVerT, val_bind, val_pure]
  refine ⟨Nat.zero_le _, TabIn.put (tab_start (by simp; omega) ?_ (by omega) (by omega)) _ ⟨hk, hv, rfl, trivial⟩⟩
  rw [abs_of_nonneg (by positivity)]; omega

/-- **After an event in the span.** -/
theorem flatMove_in (h : FlatIn T H V X t m c) (hk : k ≤ t) {last : Steps ℕ} (hl : last.val ≤ t) (f : Entry) (low : ℤ → Steps ℤ) (r : ℕ → Entry) (pts : ℕ → Steps (List Point)) (ext : ℤ) : FlatIn T H V X t (m + 1) (Quest.Flat.moveT c k last f low r pts ext).val := by
  simp only [Quest.Flat.moveT, val_bind]
  cases e : c.L.top.val with
  | none => exact h.mono le_rfl (Nat.le_succ m)
  | some x =>
    simp only [val_ite, val_pure]
    split_ifs
    · exact h.mono le_rfl (Nat.le_succ m)
    · simp only [flatVerT, val_bind, val_pure]
      exact LogIn'.push h hk ⟨hl, (top_in h e).2.1, trivial⟩

/-- **A new family.** -/
theorem flatFeed_in (h : FlatIn T H V X t m c) (hX : SlabIn H V X) (hk : k ≤ t) (f : Entry) (U : List Shift) : FlatIn T H V X t (m + 1) (Quest.Flat.feedT c k f U).val := by
  simp only [Quest.Flat.feedT, val_bind]
  cases e : c.L.top.val with
  | none => exact h.mono le_rfl (Nat.le_succ m)
  | some x =>
    obtain ⟨o1, o2, o3⟩ := top_in h e
    simp only [val_bind, val_pure]
    refine LogIn'.push h hk ⟨o1, o2, ?_⟩
    simp only [o2]
    exact jointSet_in hX o3 U fun w hw => absurd hw List.not_mem_nil

end RangeLIS.Curve.Size
