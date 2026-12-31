import RangeLIS.Machine.CubeSafeTree

/-!
# The conditions of the cutter

`cutterWith_safe`: the condition `Safe` of the cutter holds if these numbers fit into a word (`Setting.Upto X`: all integers up to `X` fit), where `n` is the number of points of the strip:
`4 n + 8`, `2 M + 1`, `T`, `R`, `κ M`, `n M`, `c n`; and `y - 1` for each value `y` of a point (the rank of a point asks for the tails below its value). The tape must be readable everywhere.
`cutter_safe` is the same for `κ = 400`.

Nothing is asked of the points: they may be unsorted, repeated or outside the strip. Every tape is allowed: its numbers are only compared.

NOT said here: how large the windows are that come out (`cutGood`). An example on a machine: `CubeSafeTest.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS.CubeOuter DynLIS.CubeOuter.O2 WaveLIS DirectLIS Steps SqrtAlg
open C.DynLIS.CubeOuter

variable {σ : Setting} {X N M R : ℕ}

/-! ### One patience step -/

theorem push_low {z : ℤ} {t : Ordnode ℤ} (ht : t.Valid) : (push z t).val.Valid ∧ (push z t).val.size ≤ t.size + 1 := by
  have h1 := TreeSafe.insertS_low (TreeSafe.Valid.ok (N := t.size + 1) ht z le_rfl)
  simp only [push, val_bind]
  split
  · exact ⟨TreeSafe.insertS_valid ht z, h1.2⟩
  · rename_i s _
    have h2 := TreeSafe.eraseS_low (N := t.size) s ⟨⊥, ⊤, ht, le_rfl⟩
    have h3 := TreeSafe.insertS_low (TreeSafe.Valid.ok (N := t.size + 1) (TreeSafe.eraseS_valid ht s) z (by omega))
    exact ⟨TreeSafe.insertS_valid (TreeSafe.eraseS_valid ht s) z, by simp only [val_bind]; omega⟩

theorem push_safe (h : 4 * N + 4 ≤ 2 ^ (σ.L - 1)) (z : ℤ) {t : Ordnode ℤ} (ht : t.Valid) (hs : t.size + 1 ≤ N) : O2.push.Safe σ z t := by
  refine ⟨TreeSafe.insertS_safe h (TreeSafe.Valid.ok ht z hs), ?_, ?_⟩
  · intro _ _ s _; exact TreeSafe.eraseS_safe h s ⟨⊥, ⊤, ht, by omega⟩
  · rintro _ _ s _ _ rfl
    have := TreeSafe.eraseS_low (N := N) s ⟨⊥, ⊤, ht, by omega⟩
    exact TreeSafe.insertS_safe h (TreeSafe.Valid.ok (TreeSafe.eraseS_valid ht s) z (by omega))

/-! ### The passes -/

theorem tops_low (ks : List Point) : (tops ks).val.2.Valid ∧ (tops ks).val.2.size ≤ ks.length ∧ (tops ks).val.1.length = ks.length := by
  induction ks with
  | nil => exact ⟨Ordnode.valid_nil, le_rfl, rfl⟩
  | cons p ks ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨h4, h5⟩ := push_low (z := -p.1) h1
    simp only [tops, val_bind, val_pure, List.length_cons]
    exact ⟨h4, by omega, by omega⟩

theorem tops_safe (h : 4 * N + 4 ≤ 2 ^ (σ.L - 1)) {ks : List Point} (hs : ks.length ≤ N) : O2.tops.Safe σ ks := by
  refine ⟨fun ks => ks.length ≤ N, hs, fun ks hs => ⟨?_, ?_⟩⟩
  · rintro p ks rfl; exact (Nat.le_succ _).trans hs
  · rintro p ks rfl _ rfl
    rw [List.length_cons] at hs
    obtain ⟨h1, h2, -⟩ := tops_low ks
    exact push_safe h _ h1 (by omega)

theorem cuts_safe (h : 4 * N + 4 ≤ 2 ^ (σ.L - 1)) {cap : ℕ} {t : Ordnode ℤ} {d : Option ℤ} {hs : List (Point × ℕ)} (ht : t.Valid) (hN : t.size + hs.length ≤ N) : O2.cuts.Safe σ cap t d hs := by
  refine ⟨fun _ t _ hs => t.Valid ∧ t.size + hs.length ≤ N, ⟨ht, hN⟩, ?_⟩
  rintro cap t d hs ⟨ht, hN⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals rintro _ ks rfl p y rfl _
  all_goals rw [List.length_cons] at hN
  · exact ⟨ht, by omega⟩
  · intro _; exact push_safe h _ ht (by omega)
  · intros; exact ⟨Ordnode.valid_nil, by rw [Ordnode.size_nil]; omega⟩
  · rintro _ _ rfl _
    obtain ⟨h1, h2⟩ := push_low (z := p.1) ht
    exact ⟨h1, by omega⟩

theorem row_safe (h : σ.Upto X) (hR : R ≤ X) {ω : Tape (Shared.Scale M) R} {k : Shared.Scale M} {D : Shared.Scale M → Fin R → Prop} (hD : ∀ k i, D k i) : O2.row.Safe σ M R ω k R le_rfl D :=
  ⟨fun _ _ _ => True, trivial, fun k _ _ _ => ⟨fun _ _ _ => trivial, fun _ h1 _ => h.nat (h1.trans hR), fun _ _ _ => hD k _⟩⟩

theorem ranks_length : ∀ (ps : List Point) (t : Ordnode ℤ), (ranks t ps).val.length = ps.length
  | [], _ => rfl
  | p :: ps, t => by simp only [ranks, val_bind, val_pure, List.length_cons, ranks_length ps]

theorem ranks_safe (h : 4 * N + 4 ≤ 2 ^ (σ.L - 1)) {t : Ordnode ℤ} {ps : List Point} (ht : t.Valid) (hN : t.size + ps.length ≤ N) (hv : ∀ p ∈ ps, σ.fits (p.2 - 1) = true) : O2.ranks.Safe σ t ps := by
  refine ⟨fun t ps => t.Valid ∧ t.size + ps.length ≤ N ∧ ∀ p ∈ ps, σ.fits (p.2 - 1) = true, ⟨ht, hN, hv⟩, ?_⟩
  rintro t ps ⟨ht, hN, hv⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals rintro p ps rfl
  all_goals rw [List.length_cons] at hN
  · exact hv p List.mem_cons_self
  · exact TreeSafe.rankS_safe h _ ht.sz (by omega)
  · exact push_safe h _ ht (by omega)
  · rintro _ rfl
    obtain ⟨h1, h2⟩ := push_low (z := p.2) ht
    exact ⟨h1, by omega, fun q hq => hv q (List.mem_cons_of_mem _ hq)⟩
  · rintro _ rfl
    have := TreeSafe.rankS_le (p.2 - 1) ht.sz
    exact TreeSafe.fit h _ (by omega)

/-! ### One window -/

theorem oneLayer_safe (h : σ.Upto X) {ℓ c m x : ℕ} {rs : List (Point × ℕ)} (h1 : rs.length ≤ X) (h2 : rs.length * ℓ ≤ X) (h3 : c * m ≤ X) : O2.oneLayer.Safe σ ℓ c m rs x := by
  refine ⟨filterL_safe σ fun _ _ => trivial, ?_, ?_, h.nat h3, ?_⟩
  · rintro _ rfl
    exact lenL_safe σ (((List.length_filter_le _ _).trans h1).trans h)
  · rintro _ rfl _ rfl
    rw [val_lenL]
    exact h.nat ((Nat.mul_le_mul_right ℓ (List.length_filter_le _ _)).trans h2)
  · intros; exact mapL_safe σ fun _ _ => trivial

theorem room_safe (h : σ.Upto X) {ℓ c k n : ℕ} {xs : List ℕ} {u : (Option ℤ × Option ℤ) × List Point} (hu : u.2.length ≤ n) (h1 : 4 * n + 4 ≤ X) (h2 : n * ℓ ≤ X) (h3 : c * n ≤ X)
    (hv : ∀ p ∈ u.2, σ.fits (p.2 - 1) = true) : O2.room.Safe σ ℓ c k xs u := by
  refine ⟨lenL_safe σ ((show u.2.length ≤ X by omega).trans h), ?_, ?_⟩
  · rintro _ rfl _ rfl
    rw [val_ofPair]
    have p := msort_perm byPos (lenL u.2).val u.2
    exact ranks_safe (N := n) (h1.trans h) Ordnode.valid_nil (by rw [Ordnode.size_nil, p.length_eq]; omega) fun q hq => hv q (p.mem_iff.1 hq)
  · rintro _ rfl _ rfl _ rfl _ rfl
    refine traverseL_safe σ fun x _ => ?_
    have e : (ofPair (msort byKeyR (lenL u.2).val (ranks .nil (ofPair (msort byPos (lenL u.2).val u.2)).val).val)).val.length = u.2.length := by
      rw [val_ofPair, (msort_perm byKeyR _ _).length_eq, ranks_length, val_ofPair, (msort_perm byPos _ _).length_eq]
    refine oneLayer_safe h (by rw [e]; omega) ?_ ?_
    · rw [e]; exact (Nat.mul_le_mul_right ℓ hu).trans h2
    · rw [val_lenL]; exact (Nat.mul_le_mul_left c hu).trans h3

/-! ### All windows -/

theorem span_sub (c : ℤ) (ks : List Point) : (span c ks).val.1.Sublist ks ∧ (span c ks).val.2.Sublist ks := by
  induction ks with
  | nil => exact ⟨.slnil, .slnil⟩
  | cons p ks ih =>
    simp only [span, val_bind]
    split_ifs
    · exact ⟨ih.1.cons_cons p, ih.2.cons p⟩
    · exact ⟨List.nil_sublist _, List.Sublist.refl _⟩

theorem parts_sub : ∀ (es : List ℤ) (a : Option ℤ) (ks : List Point), ∀ u ∈ (parts a es ks).val, u.2.Sublist ks
  | [], a, ks, u, hu => by obtain rfl := List.mem_singleton.1 hu; exact .refl _
  | [_], a, ks, u, hu => by obtain rfl := List.mem_singleton.1 hu; exact .refl _
  | c :: d :: es, a, ks, u, hu => by
    simp only [parts, val_bind, val_pure] at hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact (span_sub d ks).1
    · exact (parts_sub (d :: es) (some c) _ u hu).trans (span_sub c ks).2

theorem loop_safe (h : σ.Upto X) {κ T c n k p : ℕ} {ω : Tape (Shared.Scale M) R} {ks : List Point} {hs : List (Point × ℕ)} {e : IsPow k p} {D : Shared.Scale M → Fin R → Prop} {n₀ : ℕ} (hD : ∀ k i, D k i)
    (h1 : 4 * n + 4 ≤ X) (h2 : 2 * M ≤ X) (h3 : R ≤ X) (h4 : κ * M ≤ X) (h5 : n * M ≤ X) (h6 : c * n ≤ X) (hk : ks.length ≤ n) (hh : hs.length ≤ n) (hp : T * p ≤ X)
    (hv : ∀ q ∈ ks, σ.fits (q.2 - 1) = true) : O2.loop.Safe σ M R κ T c ω ks hs n₀ k p e D := by
  refine ⟨fun κ' T' c' ks' hs' _ _ p _ => κ' = κ ∧ T' = T ∧ c' = c ∧ ks' = ks ∧ hs' = hs ∧ T * p ≤ X, ⟨rfl, rfl, rfl, rfl, rfl, hp⟩, ?_⟩
  rintro κ T c ks hs _ k p e ⟨rfl, rfl, rfl, rfl, rfl, hp⟩
  have low : 0 < T ∧ T * p ≤ M → p ≤ M ∧ k < p := fun ⟨a, b⟩ => ⟨(Nat.le_mul_of_pos_left _ a).trans b, by rw [show p = 2 ^ k from e]; exact Nat.lt_two_pow_self⟩
  refine ⟨fun _ _ => h.nat hp, fun _ _ _ => h.nat hp, fun _ _ q => h.nat ((Nat.mul_le_mul_left _ q.2).trans h4), fun _ _ _ => ?_, fun _ _ _ => row_safe h h3 hD, ?_, fun _ _ q => ?_, fun _ _ q => ?_, fun _ _ q => ?_⟩
  · exact cuts_safe (N := n) (h1.trans h) Ordnode.valid_nil (by rw [Ordnode.size_nil]; omega)
  · rintro _ _ q _ rfl _ rfl _ rfl
    refine traverseL_safe σ fun u hu => ⟨h.nat hp, ?_⟩
    have su := parts_sub _ _ _ u hu
    exact room_safe h (su.length_le.trans hk) h1 ((Nat.mul_le_mul_left _ q.2).trans h5) h6 fun r hr => hv r (su.subset hr)
  · exact ⟨rfl, rfl, rfl, rfl, rfl, by have := q.2; rw [Nat.mul_left_comm]; omega⟩
  · have := low q; exact h.nat (by omega)
  · have := low q; exact h.nat (by omega)

/-- **The cutter.** -/
theorem cutterWith_safe (h : σ.Upto X) {κ T c : ℕ} {ω : Tape (Shared.Scale M) R} {S : List Point} {D : Shared.Scale M → Fin R → Prop} (hS : 4 * S.length + 4 ≤ X) (hM : 2 * M + 1 ≤ X) (hT : T ≤ X)
    (hR : R ≤ X) (hκ : κ * M ≤ X) (hn : S.length * M ≤ X) (hc : c * S.length ≤ X) (hv : ∀ p ∈ S, σ.fits (p.2 - 1) = true) (hD : ∀ k i, D k i) : O2.cutterWith.Safe σ M R κ T c ω S D := by
  have p := msort_perm byKey (lenL S).val S
  refine ⟨lenL_safe σ ((show S.length ≤ X by omega).trans h), ?_, h.nat (by omega), ?_⟩
  · rintro _ rfl _ rfl
    exact tops_safe (N := S.length) (hS.trans h) (by rw [val_ofPair, p.length_eq])
  · rintro _ rfl _ rfl _ rfl
    refine loop_safe h hD hS (by omega) hR hκ hn hc ?_ ?_ (by omega) ?_
    · rw [val_ofPair, p.length_eq]
    · rw [(tops_low _).2.2, val_ofPair, p.length_eq]
    · rw [val_ofPair]; exact fun q hq => hv q (p.mem_iff.1 hq)

theorem cutter_safe (h : σ.Upto X) {T c : ℕ} {ω : Tape (Shared.Scale M) R} {S : List Point} {D : Shared.Scale M → Fin R → Prop} (hS : 4 * S.length + 4 ≤ X) (hM : 400 * M + 1 ≤ X) (hT : T ≤ X)
    (hR : R ≤ X) (hn : S.length * M ≤ X) (hc : c * S.length ≤ X) (hv : ∀ p ∈ S, σ.fits (p.2 - 1) = true) (hD : ∀ k i, D k i) : C.DynLIS.CubeOuter.cutter.Safe σ M R T c ω S D :=
  cutterWith_safe h hS (by omega) hT hR (by omega) hn hc hv hD

end RangeLIS.Machine.CubeSafe
