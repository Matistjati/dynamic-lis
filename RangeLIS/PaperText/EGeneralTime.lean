import RangeLIS.PaperText.EGeneralMain
import RangeLIS.CubeOuter.Final

/-!
# `E*.lean`, part 18: `lem:general` (a section of an earlier version of the text), the time: the counted structures of the library return the objects of the lemma

The library theorem is `DynLIS.CubeOuter.inner_good`, with the contracts `ShortGoodS` and `LegsGoodS`. It has lists of points; `Lists` are such lists for the states of a `History`.
Coordinates are the same (no doubled grid, no shift). `n` bounds the numbers of points and the coordinates: "Here `Õ` hides factors that are polylogarithmic in the coordinates."
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

open DynLIS.CubeOuter DynLIS.CubeBlock

variable {a b α β : ℤ} {S T : ℕ} {P : ℕ → Finset Pt}

/-- the points of each state by slots -/
def Lists (T : ℕ) (P : ℕ → Finset Pt) (X : ℕ → List Pt) : Prop := ∀ t ≤ T, WaveLIS.Sorted (X t) ∧ ∀ c, c ∈ X t ↔ c ∈ P t

theorem History.lists (h : History a b α β S T P) : ∃ X, Lists T P X := by
  classical
  exact ⟨fun t => if ht : t ≤ T then (exists_list (h.one t ht)).choose else [], fun t ht => by
    simp only [ht, dite_true]; exact (exists_list (h.one t ht)).choose_spec⟩

theorem Lists.score {X : ℕ → List Pt} (hX : Lists T P X) (h : History a b α β S T P) {t : ℕ} (ht : t ≤ T) (u v : Pt) : WaveLIS.score (X t) u v = ch (P t) u v :=
  (ch_eq_score (hX t ht).1 (hX t ht).2 (h.one t ht) u v).symm

theorem sorted_ext {X Y : List Pt} (hX : WaveLIS.Sorted X) (hY : WaveLIS.Sorted Y) (h : ∀ c, c ∈ X ↔ c ∈ Y) : X = Y :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 (not_lt.2 (le_of_lt h2))) hX hY ((List.perm_ext_iff_of_nodup (sorted_nodup hX) (sorted_nodup hY)).2 h)

/-- **the event from the state `t` to the state `t + 1`**: the point `c` appears (`add`), or it disappears -/
def IsEvent (P : ℕ → Finset Pt) (t : ℕ) (c : Pt) (add : Bool) : Prop := if add then c ∉ P t ∧ P (t + 1) = insert c (P t) else c ∈ P t ∧ P (t + 1) = (P t).erase c

/-- an event for the lists -/
theorem Lists.grew {X : ℕ → List Pt} (hX : Lists T P X) (h : History a b α β S T P) {t : ℕ} (ht : t < T) :
    ∃ (c : Pt) (add : Bool), IsEvent P t c add ∧ (α < c.2 ∧ c.2 ≤ β) ∧ if add then Grew (X t) (X (t + 1)) c a b else Grew (X (t + 1)) (X t) c a b := by
  obtain ⟨U, c, m, o, r, -, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h.event ht
  · obtain ⟨s1, m1⟩ := hX t ht.le
    obtain ⟨s2, m2⟩ := hX (t + 1) ht
    rw [e2] at m1; rw [e1] at m2
    exact ⟨c, true, ⟨by rw [e2]; exact Finset.notMem_erase _ _, by rw [e1, e2, Finset.insert_erase m]⟩, (r c m).2, s2, (m2 c).2 m, sorted_ext s1 (WaveLIS.sorted_erase s2 c) fun d => (m1 d).trans (erase_list s2 m2 c d).symm, (r c m).1.1, (r c m).1.2⟩
  · obtain ⟨s1, m1⟩ := hX t ht.le
    obtain ⟨s2, m2⟩ := hX (t + 1) ht
    rw [e1] at m1; rw [e2] at m2
    exact ⟨c, false, ⟨by rw [e1]; exact m, by rw [e1, e2]⟩, (r c m).2, s1, (m1 c).2 m, sorted_ext s2 (WaveLIS.sorted_erase s1 c) fun d => (m2 d).trans (erase_list s1 m1 c d).symm, (r c m).1.1, (r c m).1.2⟩

/-- the rectangle as a window of the library, of the scale `2^k S` -/
def win (α β : ℤ) (k : ℕ) : Win := ⟨some α, some β, k⟩

theorem win_covers {k : ℕ} {i j : ℤ} : (win α β k).Covers i j ↔ α ≤ i ∧ j ≤ β := by simp [Win.Covers, win]
theorem win_holds {k : ℕ} {y : ℤ} : (win α β k).Holds y ↔ α < y ∧ y ≤ β := by simp [Win.Holds, win]

theorem Lists.pts {X : ℕ → List Pt} (hX : Lists T P X) (h : History a b α β S T P) (k : ℕ) : (win α β k).pts (X 0) a b = X 0 := by
  refine List.filter_eq_self.2 fun c hc => ?_
  have := h.rect 0 (Nat.zero_le _) c (((hX 0 (Nat.zero_le _)).2 c).1 hc)
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, win_holds]
  exact this

theorem Lists.length {X : ℕ → List Pt} (hX : Lists T P X) : (X 0).length = (P 0).card := by
  obtain ⟨s, m⟩ := hX 0 (Nat.zero_le _)
  rw [← List.toFinset_card_of_nodup (sorted_nodup s)]
  exact congrArg _ (Finset.ext fun c => List.mem_toFinset.trans (m c))

theorem Lists.low {X : ℕ → List Pt} (hX : Lists T P X) (h : History a b α β S T P) {k : ℕ} (hl : len (P 0) ≤ 800 * (S * 2 ^ k)) : Low S (win α β k) (X 0) a b := by
  unfold Low
  rw [hX.pts h]
  have e : WaveLIS.score (X 0) (a, α) (b, β) = DynLIS.lis ((X 0).map Prod.snd) := by
    unfold WaveLIS.score
    rw [List.filter_eq_self.2 fun c hc => ?_]
    have := h.rect 0 (Nat.zero_le _) c (((hX 0 (Nat.zero_le _)).2 c).1 hc)
    exact decide_eq_true ⟨this.1.1, this.2.1, this.1.2, this.2.2⟩
  rw [hX.score h (Nat.zero_le _)] at e
  have := ch_le_len (P 0) (a, α) (b, β)
  exact (Int.ofNat_inj.1 e).symm.le.trans (this.trans hl)

/-- `n` bounds the numbers of points and the coordinates -/
structure Fits (n : ℕ) (a b α β : ℤ) (P₀ : Finset Pt) : Prop where
  slots : a ≤ b ∧ b - a ≤ n
  keys : -n ≤ α ∧ β ≤ n
  points : P₀.card ≤ n

theorem Fits.small {n : ℕ} (hn : Fits n a b α β (P 0)) {X : ℕ → List Pt} (hX : Lists T P X) (h : History a b α β S T P) : Small n a b (X 0) :=
  ⟨hn.slots.1, hn.slots.2, fun c hc _ _ => by
    have := (h.rect 0 (Nat.zero_le _) c (((hX 0 (Nat.zero_le _)).2 c).1 hc)).2
    exact ⟨hn.keys.1.trans this.1.le, this.2.trans hn.keys.2⟩⟩

/-- **`lem:general` (a)**, time: "a structure for `T` can be built in `Õ(m+1)` time and changed in `Õ(S)` time for an event. The change returns … products. … a single value is read in `Õ(1)` time, in *every* state since
the build." `s t` is the state after `t` events; it is a value that stays readable, since it is only an input of the programs that make later states. The program for event `t` gets the point `c` that changes and whether it appears (`IsEvent`). One unit is `C · lg n ^ e`.
Differences: the build has the summand `S` (`m + S` instead of `m + 1`, as a section of an earlier version of the text says); the program returns at most `C · lg n ^ e · S` products (`Band`s), and that `1604 S` are enough is `lem_general_a`. -/
theorem _root_.RangeLIS.PaperText.lem_general_a_time : ∃ C e : ℕ, ∀ (n S T : ℕ) (a b α β : ℤ) (P : ℕ → Finset Pt), 1 ≤ S → History a b α β S T P → len (P 0) ≤ 800 * S → Fits n a b α β (P 0) →
    ∀ X, Lists T P X → let O := shortsAt n a b
    ∃ s : ℕ → _, s 0 = (O.build (win α β 0) (X 0)).val ∧ (O.build (win α β 0) (X 0)).cost ≤ C * lg n ^ e * ((P 0).card + S) ∧
      (∀ t ≤ T, ∀ x z, α ≤ x → x ≤ z → z ≤ β → (O.read (s t) x z).val = ch (P t) (a, x) (b, z) ∧ (O.read (s t) x z).cost ≤ C * lg n ^ e) ∧
      ∀ t < T, ∃ (c : Pt) (add : Bool), IsEvent P t c add ∧ let r := O.event (s t) c add
        s (t + 1) = r.val.2.1 ∧ r.cost ≤ C * lg n ^ e * S ∧ r.val.2.2.length ≤ C * lg n ^ e * S ∧
        ∀ x z, α ≤ x → x ≤ z → z ≤ β → (ch (P t) (a, x) (b, z) ≠ ch (P (t + 1)) (a, x) (b, z) ↔ ∃ B ∈ r.val.2.2, B.Row x ∧ B.Col z) := by
  classical
  obtain ⟨PL, PS, linv, sinv, good⟩ := inner_good
  refine ⟨PS.c, PS.e, fun n S T a b α β P hS hh hl hn X hX => ?_⟩
  obtain ⟨read, build, event⟩ := (good S n a b).2 hS
  have unit : PS.unit n 0 = PS.c * lg n ^ PS.e := by rw [Price.unit, zero_add, mul_one]
  rw [unit] at read build event
  obtain ⟨b1, b2⟩ := build (win α β 0) (X 0) (hX 0 (Nat.zero_le _)).1 (hn.small hX hh) rfl (by rw [hX.pts hh, hX.length]; exact hn.points) (hX.low hh (by simpa using hl))
  rw [hX.pts hh] at b1 b2
  choose! cs ad g0 g1 g2 using fun t (ht : t < T) => hX.grew hh ht
  let s : ℕ → _ := fun t => Nat.rec (motive := fun _ => _) ((shortsAt n a b).build (win α β 0) (X 0)).val (fun t s => ((shortsAt n a b).event s (cs t) (ad t)).val.2.1) t
  have fit : ∀ t < T, Fit n (cs t).2 := fun t ht => ⟨hn.keys.1.trans (g1 t ht).1.le, (g1 t ht).2.trans hn.keys.2⟩
  have inv : ∀ t ≤ T, sinv S n a b (s t) (win α β 0) (X t) t := by
    intro t
    induction t with
    | zero => exact fun _ => b1
    | succ t ih => exact fun ht => (event (s t) _ (X t) t (X (t + 1)) (cs t) (ad t) (ih (by omega)) (lt_of_lt_of_le ht hh.few) (win_holds.2 (g1 t ht)) (fit t ht) (g2 t ht)).2.1
  refine ⟨s, rfl, by rw [← hX.length]; exact b2, fun t ht x z h1 h2 h3 => ?_, fun t ht => ⟨cs t, ad t, g0 t ht, rfl, ?_⟩⟩
  · have := read (s t) _ (X t) t (inv t ht) x z h2 (win_covers.2 ⟨h1, h3⟩)
    rwa [hX.score hh ht] at this
  · obtain ⟨-, -, e3, e4, e5⟩ := event (s t) _ (X t) t (X (t + 1)) (cs t) (ad t) (inv t ht.le) (ht.trans_le hh.few) (win_holds.2 (g1 t ht)) (fit t ht) (g2 t ht)
    refine ⟨e5, e4, fun x z h1 h2 h3 => ?_⟩
    have := e3.1 x z h2 (win_covers.2 ⟨h1, h3⟩)
    cases had : ad t <;> simp only [had, Bool.false_eq_true, ite_true, ite_false] at this ⊢ <;> rw [hX.score hh ht.le, hX.score hh (t := t + 1) ht] at this
    · exact ⟨fun h => (this.1 (by exact_mod_cast h)).imp fun B q => ⟨q.1, q.2.2, q.2.1⟩, fun ⟨B, q1, q2, q3⟩ => by exact_mod_cast this.2 ⟨B, q1, q3, q2⟩⟩
    · exact ⟨fun h => (this.1 (by exact_mod_cast h.symm)).imp fun B q => ⟨q.1, q.2.2, q.2.1⟩, fun ⟨B, q1, q2, q3⟩ => by exact_mod_cast (this.2 ⟨B, q1, q3, q2⟩).symm⟩

/-- the pivots as a list -/
def pivList (r : ℕ) (p : ℤ → Pt) : List Pt := (List.range r).map fun i : ℕ => p (i + 1)

theorem pivList_get {r : ℕ} {p : ℤ → Pt} {i : ℕ} (hi : i < r) : (pivList r p)[i]? = some (p (i + 1)) := by simp [pivList, hi]

/-- **`lem:general` (b)**, time: "A structure for the legs `a_i(x) = ch((a,x),p_i)` with `α ≤ x ≤ (p_i)₂` and `b_i(z) = ch(p_i,(b,z))` with `(p_i)₂ ≤ z ≤ β` can be built in `Õ(m+1)` time and changed in
`Õ(S+(r+1)(1+2^k))` time for an event. The change returns for each `i` the interval on which `a_i` changes and the one on which `b_i` changes. … a single value is read in `Õ(1)` time, in *every* state."
Pivot `p_{i+1}` has the number `i`; `c`, `add` are the event (`IsEvent`). Difference: the build takes `Õ(m + (r+1)(1+2^k))` time in the library (a section of an earlier version of the text says so); the text has `Õ(m+1)`. -/
theorem _root_.RangeLIS.PaperText.lem_general_b_time : ∃ C e : ℕ, ∀ (n S T k r : ℕ) (a b α β : ℤ) (P : ℕ → Finset Pt) (p : ℤ → Pt), 1 ≤ S → History a b α β S T P → len (P 0) ≤ 800 * 2 ^ k * S →
    Fits n a b α β (P 0) → Anti r p → (∀ i : ℤ, 1 ≤ i → i ≤ r → p i ∈ P 0) → ∀ X, Lists T P X → let O := legsAt S n a b
    ∃ s : ℕ → _, s 0 = (O.build (win α β k) (X 0) (pivList r p)).val ∧ (O.build (win α β k) (X 0) (pivList r p)).cost ≤ C * lg n ^ e * ((P 0).card + (r + 1) * (1 + 2 ^ k)) ∧
      (∀ t ≤ T, ∀ i : ℕ, i < r →
        (∀ x, α ≤ x → x ≤ (p (i + 1)).2 → (O.readF (s t) i x).val = ch (P t) (a, x) (p (i + 1)) ∧ (O.readF (s t) i x).cost ≤ C * lg n ^ e) ∧
        ∀ z, (p (i + 1)).2 ≤ z → z ≤ β → (O.readB (s t) i z).val = ch (P t) (p (i + 1)) (b, z) ∧ (O.readB (s t) i z).cost ≤ C * lg n ^ e) ∧
      ∀ t < T, ∃ (c : Pt) (add : Bool), IsEvent P t c add ∧ let q := O.event (s t) c add
        s (t + 1) = q.val.2.1 ∧ q.cost ≤ C * lg n ^ e * (S + (r + 1) * (1 + 2 ^ k)) ∧ ∀ i : ℕ, i < r → ∃ o, q.val.2.2[i]? = some o ∧
          (∀ x, α ≤ x → x ≤ (p (i + 1)).2 → (ch (P t) (a, x) (p (i + 1)) ≠ ch (P (t + 1)) (a, x) (p (i + 1)) ↔ ∃ B ∈ o.1, B.Row x)) ∧
          ∀ z, (p (i + 1)).2 ≤ z → z ≤ β → (ch (P t) (p (i + 1)) (b, z) ≠ ch (P (t + 1)) (p (i + 1)) (b, z) ↔ ∃ I ∈ o.2, I.At z) := by
  classical
  obtain ⟨PL, PS, linv, sinv, good⟩ := inner_good
  refine ⟨PL.c, PL.e, fun n S T k r a b α β P p hS hh hl hn hp hpP X hX => ?_⟩
  obtain ⟨read, build, event⟩ := (good S n a b).1 hS
  have unit : PL.unit n 0 = PL.c * lg n ^ PL.e := by rw [Price.unit, zero_add, mul_one]
  unfold LegReads at read
  rw [unit] at read build event
  have len : (pivList r p).length = r := by simp [pivList]
  have key : ∀ i : ℕ, i < r → α < (p (i + 1)).2 ∧ (p (i + 1)).2 ≤ β := fun i hi => (hh.rect 0 (Nat.zero_le _) _ (hpP (i + 1) (by omega) (by omega))).2
  have st : Stairs (pivList r p) := by
    refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {i j} hi hj l => ?_)
    have hj := List.mem_range.1 hj
    have up := hp.up (i + 1) (j + 1) (by omega) (by omega) (by omega)
    have we := hp.west (i := i + 1) (j := j + 1) (by omega) (by omega) (by omega)
    refine ⟨up.le, lt_of_le_of_ne we fun e => ?_⟩
    have := hh.one 0 (Nat.zero_le _) _ (hpP (j + 1) (by omega) (by omega)) _ (hpP (i + 1) (by omega) (by omega)) (Or.inl e)
    rw [this] at up; exact lt_irrefl _ up
  obtain ⟨b1, b2⟩ := build (win α β k) (X 0) (pivList r p) (hX 0 (Nat.zero_le _)).1 (hn.small hX hh) (hX.low hh (by rw [mul_comm S, ← mul_assoc]; exact hl)) st (fun q hq => by
      rw [hX.pts hh, (hX 0 (Nat.zero_le _)).2]
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
      have := List.mem_range.1 hi
      exact hpP _ (by omega) (by omega)) (by rw [hX.pts hh, hX.length]; exact hn.points)
  rw [hX.pts hh, len] at b2
  rw [hX.pts hh] at b1
  choose! cs ad g0 g1 g2 using fun t (ht : t < T) => hX.grew hh ht
  let s : ℕ → _ := fun t => Nat.rec (motive := fun _ => _) ((legsAt S n a b).build (win α β k) (X 0) (pivList r p)).val (fun t s => ((legsAt S n a b).event s (cs t) (ad t)).val.2.1) t
  have fit : ∀ t < T, Fit n (cs t).2 := fun t ht => ⟨hn.keys.1.trans (g1 t ht).1.le, (g1 t ht).2.trans hn.keys.2⟩
  have inv : ∀ t ≤ T, linv S n a b (s t) (win α β k) (X t) (pivList r p) t := by
    intro t
    induction t with
    | zero => exact fun _ => b1
    | succ t ih => exact fun ht => (event (s t) _ (X t) _ t (X (t + 1)) (cs t) (ad t) (ih (by omega)) (lt_of_lt_of_le ht hh.few) (win_holds.2 (g1 t ht)) (fit t ht) (g2 t ht)).2.1
  refine ⟨s, rfl, by rw [← hX.length]; exact b2, fun t ht i hi => ?_, fun t ht => ⟨cs t, ad t, g0 t ht, rfl, ?_⟩⟩
  · obtain ⟨r1, r2⟩ := read (s t) _ (X t) _ t (inv t ht) i _ (pivList_get hi)
    refine ⟨fun x h1 h2 => ?_, fun z h1 h2 => ?_⟩
    · have := r1 x h2 (win_covers.2 ⟨h1, (key i hi).2⟩)
      rwa [hX.score hh ht] at this
    · have := r2 z h1 (win_covers.2 ⟨(key i hi).1.le, h2⟩)
      rwa [hX.score hh ht] at this
  · obtain ⟨-, -, e3, e4, e5⟩ := event (s t) _ (X t) _ t (X (t + 1)) (cs t) (ad t) (inv t ht.le) (lt_of_lt_of_le ht hh.few) (win_holds.2 (g1 t ht)) (fit t ht) (g2 t ht)
    rw [len] at e3 e5
    refine ⟨e5, fun i hi => ?_⟩
    obtain ⟨o, ho⟩ : ∃ o, ((legsAt S n a b).event (s t) (cs t) (ad t)).val.2.2[i]? = some o := ⟨_, List.getElem?_eq_getElem (by rw [e3]; exact hi)⟩
    obtain ⟨f1, f2⟩ := e4 i _ o (pivList_get hi) ho
    refine ⟨o, ho, fun x h1 h2 => ?_, fun z h1 h2 => ?_⟩
    · have := f1 x h2 (win_covers.2 ⟨h1, (key i hi).2⟩)
      cases had : ad t <;> simp only [had, Bool.false_eq_true, ite_true, ite_false] at this <;> rw [hX.score hh ht.le, hX.score hh (t := t + 1) ht] at this
      · exact ⟨fun h => this.1 (by exact_mod_cast h), fun h => by exact_mod_cast this.2 h⟩
      · exact ⟨fun h => this.1 (by exact_mod_cast h.symm), fun h => by exact_mod_cast (this.2 h).symm⟩
    · have := f2 z h1 (win_covers.2 ⟨(key i hi).1.le, h2⟩)
      unfold bump at this
      cases had : ad t <;> simp only [had, Bool.false_eq_true, ite_true, ite_false] at this <;> rw [hX.score hh ht.le, hX.score hh (t := t + 1) ht] at this <;> split_ifs at this with q
      · exact ⟨fun _ => q, fun _ => by omega⟩
      · exact ⟨fun h => absurd (by omega) h, fun h => absurd h q⟩
      · exact ⟨fun _ => q, fun _ => by omega⟩
      · exact ⟨fun h => absurd (by omega) h, fun h => absurd h q⟩

end E
end RangeLIS.PaperText
