import RangeLIS.Curve.AWorld

/-!
# The history that a state of the logs tells (T4, D2)

**Paper:** `lem:regions`, `def:group`.

`hist`: the partition of every clock reading, the heights of the events and the scores, stopped at the clock reading `m`.  From the invariant of the state: `hist_good` ("a partition at every date, its dyadic renewal at an event, terms cut into generations") and `hist_ruled` (the records and quotas of D2).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Logs

open RangeLIS.PaperText.Below (Ev)
open WaveLIS (Point)

variable {n N S Qs K m : ℕ} {fx : Fix} {Q : ℕ → List Point} {v : ℕ → ℕ × Ev} {st : LogSt} {T : ℕ → ℤ → ℤ → ℤ}

def hist (I : Place) (v : ℕ → ℕ × Ev) (st : LogSt) (T : ℕ → ℤ → ℤ → ℤ) (m : ℕ) : History where
  d := I.d
  e := I.e
  y s := if s ≤ m then yOf I.d v s else I.d
  V s := st.V (min s m)
  T s := T (min s m)

/-- The count of the state and that of the history. -/
theorem hist_count {b : Box} (hb : fx.I.d ≤ b.r₁) (u t : ℕ) : (hist fx.I v st T m).count b u t = cnt fx.I.d v b u (min t m) := by
  have no : ¬ b.Sees fx.I.d := by unfold Box.Sees; omega
  by_cases h : u ≤ t
  · induction t, h using Nat.le_induction with
    | base =>
      rw [History.count_self]
      unfold cnt History.count
      rw [Nat.sub_eq_zero_of_le (min_le_left u m)]; rfl
    | succ t h ih =>
      rw [History.count_succ _ b h, ih]
      show _ + (if b.Sees (if t + 1 ≤ m then yOf fx.I.d v (t + 1) else fx.I.d) then 1 else 0) = _
      by_cases q : t + 1 ≤ m
      · rw [if_pos q, yOf_succ, min_eq_left q, min_eq_left (by omega : t ≤ m), cnt_succ _ b h]
      · rw [if_neg q, if_neg no, min_eq_right (by omega : m ≤ t), min_eq_right (by omega : m ≤ t + 1)]; rfl
  · unfold cnt History.count
    rw [Nat.sub_eq_zero_of_le (by omega : t ≤ u), Nat.sub_eq_zero_of_le (by omega : min t m ≤ u)]; rfl

/-- Names in a list of lists. -/
theorem flat_inj {α β : Type} {f : α → List β} {φ : β → ℕ} : ∀ {L : List α}, ((L.flatMap f).map φ).Nodup → ∀ {a b : α} {x y : β}, a ∈ L → b ∈ L → x ∈ f a → y ∈ f b → φ x = φ y → a = b ∧ x = y
  | [], _, _, _, _, _, ha, _, _, _, _ => by simp at ha
  | c :: L, h, a, b, x, y, ha, hb, hx, hy, e => by
    rw [List.flatMap_cons, List.map_append, List.nodup_append'] at h
    obtain ⟨h1, h2, h3⟩ := h
    have far : ∀ {a : α} {x y : β}, a ∈ L → x ∈ f a → y ∈ f c → φ x ≠ φ y := fun {a x y} ha hx hy e =>
      h3 (List.mem_map_of_mem hy) (by rw [← e]; exact List.mem_map_of_mem (List.mem_flatMap.2 ⟨a, ha, hx⟩))
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact ⟨rfl, List.inj_on_of_nodup_map h1 hx hy e⟩
    · exact absurd e.symm (far hb' hy hx)
    · exact absurd e (far ha' hx hy)
    · exact flat_inj h2 ha' hb' hx hy e

/-- **The history is one of T4.** -/
theorem hist_good (I : Inv n S Qs K fx Q v m st) {E : List Gen} (hE : ∀ i, i < st.gens.size → genOf st.gens i ∈ E) (names : ((E.flatMap Gen.terms).map Term.name).Nodup)
    (mask : ∀ s < m, ∃ A : ℤ → ℤ → Prop, BelowHalf.Meet.Boxed A ∧ (∀ x j, A x j → x < (v s).2.c.2 ∧ (v s).2.c.2 ≤ j) ∧
      ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ x j, (A x j → T (s + 1) x j = T s x j + e) ∧ (¬ A x j → T (s + 1) x j = T s x j)) : (hist fx.I v st T m).Good K where
  start := by
    obtain ⟨F, _, _⟩ := I.fits 0 (Nat.zero_le _)
    have := F.parts
    show RangeLIS.Curve.Parts _ _ ((st.V (min 0 m)).map Gen.dom)
    rw [Nat.zero_min]; unfold LogSt.V; rw [List.map_map]; exact this
  born g hg := by
    have hg' : g ∈ st.V 0 := by have h : g ∈ st.V (min 0 m) := hg; rwa [Nat.zero_min] at h
    obtain ⟨r, r1, r2, r3⟩ := I.record (Nat.zero_le _) hg'
    subst r2
    rcases (I.logs _ r r1).2 with ⟨_, _, a⟩ | ⟨w, _, a⟩
    · have := (a 0 (Nat.zero_le _)).1 r3; omega
    · have := (a 0 (Nat.zero_le _)).1 r3; omega
  turn s := by
    show Event (if s + 1 ≤ m then yOf fx.I.d v (s + 1) else fx.I.d) (s + 1) (st.V (min s m)) (st.V (min (s + 1) m))
    by_cases q : s + 1 ≤ m
    · rw [if_pos q, min_eq_left q, min_eq_left (by omega : s ≤ m)]; exact I.turn s q
    · rw [min_eq_right (by omega : m ≤ s), min_eq_right (by omega : m ≤ s + 1)]; exact Event.same _ _ _
  cut s g hg := by
    obtain ⟨r, r1, r2, _⟩ := I.record (min_le_right s m) hg
    subst r2; exact (I.logs _ r r1).1.cut
  names s s' g hg g' hg' e := by
    obtain ⟨r, r1, r2, _⟩ := I.record (min_le_right s m) hg
    obtain ⟨r', r1', r2', _⟩ := I.record (min_le_right s' m) hg'
    rw [e, r1'] at r1
    rw [← r2, ← r2', Option.some.inj r1]
  terms s s' g hg g' hg' C hC C' hC' e := by
    have mem : ∀ {s} {g : Gen}, g ∈ st.V (min s m) → g ∈ E := fun {s g} hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
      exact hE i ((I.fits _ (min_le_right s m)).2.2 i hi)
    exact flat_inj names (mem hg) (mem hg') hC hC' e
  event s := by
    show ∃ A : ℤ → ℤ → Prop, _ ∧ (∀ x j, A x j → x < (if s + 1 ≤ m then yOf fx.I.d v (s + 1) else fx.I.d) ∧ (if s + 1 ≤ m then yOf fx.I.d v (s + 1) else fx.I.d) ≤ j) ∧
      ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ x j, (A x j → T (min (s + 1) m) x j = T (min s m) x j + e) ∧ (¬ A x j → T (min (s + 1) m) x j = T (min s m) x j)
    by_cases q : s + 1 ≤ m
    · rw [if_pos q, min_eq_left q, min_eq_left (by omega : s ≤ m), yOf_succ]; exact mask s q
    · rw [min_eq_right (by omega : m ≤ s), min_eq_right (by omega : m ≤ s + 1)]
      exact ⟨fun _ _ => False, fun _ _ _ _ _ _ h => h.elim, fun _ _ h => h.elim, 1, Or.inl rfl, fun x j => ⟨fun h => h.elim, fun _ => rfl⟩⟩

/-- **The records and the quotas.** -/
theorem hist_ruled (I : Inv n S Qs K fx Q v m st) (hS : 1 ≤ S) (hQ : 1 ≤ Qs) {rec : ℕ → Finset ℤ} (hr : ∀ s, rec s = recOf Q v (min s m)) : Ruled (hist fx.I v st T m) S Qs rec where
  pos := ⟨hS, hQ⟩
  grow s := by rw [hr, hr]; exact rec_mono (by omega)
  add s := by
    rw [hr, hr]
    show recOf Q v (min (s + 1) m) ⊆ insert (if s + 1 ≤ m then yOf fx.I.d v (s + 1) else fx.I.d) (recOf Q v (min s m))
    by_cases q : s + 1 ≤ m
    · rw [if_pos q, min_eq_left q, min_eq_left (by omega : s ≤ m), yOf_succ, rec_succ]
    · rw [min_eq_right (by omega : m ≤ s), min_eq_right (by omega : m ≤ s + 1)]; exact Finset.subset_insert _ _
  small s g hg hs := by
    obtain ⟨r, r1, r2, _⟩ := I.record (min_le_right s m) hg
    subst r2
    have l := (I.logs _ r r1).1
    have := l.size
    rw [if_pos hs] at this; rw [hr, min_eq_left l.birth]; exact this
  large s g hg hs := by
    obtain ⟨r, r1, r2, _⟩ := I.record (min_le_right s m) hg
    subst r2
    have l := (I.logs _ r r1).1
    have := l.size
    rw [if_neg hs] at this; rw [hr, min_eq_left l.birth]; exact this
  «open» s g hg := by
    obtain ⟨r, r1, r2, r3⟩ := I.record (min_le_right s m) hg
    subst r2
    obtain ⟨l, q⟩ := I.logs _ r r1
    have e : quota S Qs rec r.g = r.quota := by unfold quota; rw [l.quota, hr, min_eq_left l.birth]
    have hd : fx.I.d ≤ r.g.dom.r₁ := by have := l.dom.2; unfold Box.Within at this; exact this.1.1
    rw [e, hist_count hd]
    rcases q with ⟨a, b, c⟩ | ⟨w, a, c⟩
    · have h1 := (c _ (min_le_right s m)).1 r3
      rw [a.seen] at b
      exact lt_of_le_of_lt (cnt_mono _ _ h1 (min_le_right s m)) b
    · have h1 := (c _ (min_le_right s m)).1 r3
      exact lt_of_le_of_lt (cnt_mono _ _ h1.1 (by omega)) a.before
  full g w hw := by
    obtain ⟨s, rfl, h1, h2⟩ := hw
    have q : s + 1 ≤ m := by
      by_contra q
      refine h2 ?_
      show g ∈ st.V (min (s + 1) m)
      rw [min_eq_right (by omega : m ≤ s + 1)]
      have h : g ∈ st.V (min s m) := h1
      rwa [min_eq_right (by omega : m ≤ s)] at h
    have h1' : g ∈ st.V s := by have h : g ∈ st.V (min s m) := h1; rwa [min_eq_left (by omega : s ≤ m)] at h
    have h2' : g ∉ st.V (s + 1) := by have h : g ∉ st.V (min (s + 1) m) := h2; rwa [min_eq_left q] at h
    obtain ⟨r, r1, r2, r3⟩ := I.record (by omega) h1'
    subst r2
    obtain ⟨l, z⟩ := I.logs _ r r1
    have e : quota S Qs rec r.g = r.quota := by unfold quota; rw [l.quota, hr, min_eq_left l.birth]
    have hd : fx.I.d ≤ r.g.dom.r₁ := by have := l.dom.2; unfold Box.Within at this; exact this.1.1
    rw [e, hist_count hd, min_eq_left q]
    rw [I.mem_V q r1] at h2'
    rcases z with ⟨a, b, c⟩ | ⟨w, a, c⟩
    · have := (c s (by omega)).1 r3
      exact absurd ((c (s + 1) q).2 (by omega)) h2'
    · have h3 := (c s (by omega)).1 r3
      have h4 : w = s + 1 := by
        by_contra ne
        exact h2' ((c (s + 1) q).2 (by omega))
      rw [← h4]; exact a.after

end RangeLIS.Curve.Ind.Logs
