module

public import RangeLIS.BelowHalf.SizeBirth

/-!
# The size of the numbers in a family with two levels

`DuoK … r k T D`: on both levels, all vectors and names have had at most `k` changes, all coordinates are between `-H` and `H`, there are at most `r` lines, and all pieces are younger than
`T`. For any points of the grid, any versions and waves, right or wrong:

* **`duo_push`**: one phase adds at most one change on both levels. A wave from an earlier piece changes a name without ageing its piece, and the vectors stay when a piece is installed anew.
  So `k` is the number of phases since the birth, and not the age of a piece.
* **`duo_new`**: a new one has no changes. `takeIn_box`: the cuts, the marks and the numbers of an inner family.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {Tk : ℕ → τ → Prop} {m k r₀ T : ℕ} {H lo hi : ℤ}

/-! ### Ages -/

/-- After new installations every piece is young, whatever it was before. -/
theorem refresh_young (hT : 0 < T) : ∀ (ss : List (Slab γ)) (Ls : List (Line ρ γ ν)), ∀ s ∈ (refresh K lo hi T ss Ls).val.1, s.age < T
  | [], _, s, h => by simp [refresh] at h
  | s₀ :: ss, Ls, s, h => by
    have ih := refresh_young hT ss Ls
    simp only [refresh, val_bind, val_ite] at h
    split_ifs at h with c
    · rcases List.mem_cons.1 h with rfl | h
      · exact hT
      · exact ih s h
    · rcases List.mem_cons.1 h with rfl | h
      · exact not_le.1 c
      · exact ih s h

theorem push_young (hT : 0 < T) (F : Family ρ γ ν) (z : Point) (up : Bool) (es : List Wave) : ∀ s ∈ (F.push K T z up es).val.1.slabs, s.age < T := refresh_young hT _ _

theorem install_age {mk : ℕ → Point → ℤ → Steps ρ} {ps : List Point} : ∀ (bs : List ℤ) (x : ℤ) (Z : List Point), ∀ s ∈ (install K mk lo hi ps x bs Z).val.1, s.age = 0
  | [], _, _, s, h => by simp [install] at h
  | b :: bs, x, Z, s, h => by
    simp only [install, val_bind, val_pure] at h
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · exact install_age bs b _ s h

/-! ### The state -/

/-- **Both levels after `k` phases.** -/
structure DuoK (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (H : ℤ) (r₀ k T : ℕ) (D : Duo ρ γ ν) : Prop where
  main : FamK P N G H r₀ k D.main
  inner : ∀ F ∈ D.inner, FamK P N G H r₀ k F
  young : D.Young T

variable (M : Meter K P N G Tk H r₀ m)
include M

theorem pushInner_count (hT : 0 < T) (hk : k + 1 ≤ m) {z : Point} (hz : |z.2| ≤ H) (up : Bool) : ∀ (ss : List (Slab γ)) (Fs : List (Family ρ γ ν)),
    (∀ F ∈ Fs, FamK P N G H r₀ k F ∧ ∀ s ∈ F.slabs, s.age < T) → ∀ F ∈ (pushInner K T z up ss Fs).val.1, FamK P N G H r₀ (k + 1) F ∧ ∀ s ∈ F.slabs, s.age < T
  | [], Fs, _, F, hF => by simp [pushInner] at hF
  | s :: ss, [], _, F, hF => by simp [pushInner] at hF
  | s :: ss, F₀ :: Fs, h, F, hF => by
    have h0 := h F₀ List.mem_cons_self
    have h' : ∀ F ∈ Fs, FamK P N G H r₀ k F ∧ ∀ s ∈ F.slabs, s.age < T := fun F hF => h F (List.mem_cons_of_mem _ hF)
    simp only [pushInner, val_bind, val_ite] at hF
    split_ifs at hF <;> rcases List.mem_cons.1 hF with rfl | hF
    · exact ⟨h0.1.more M (Nat.le_succ k), h0.2⟩
    · exact pushInner_count hT hk hz up ss Fs h' F hF
    · exact ⟨push_count M h0.1 hk T hz up [], push_young hT _ _ _ _⟩
    · exact ⟨(h' F hF).1.more M (Nat.le_succ k), (h' F hF).2⟩

/-- **One phase**, at any point with a height between `-H` and `H`. -/
theorem duo_push (hT : 0 < T) {D : Duo ρ γ ν} (h : DuoK P N G H r₀ k T D) (hk : k + 1 ≤ m) {z : Point} (hz : |z.2| ≤ H) (up : Bool) : DuoK P N G H r₀ (k + 1) T (D.push K T z up).val := by
  have i := pushInner_count M hT hk hz up D.main.slabs D.inner fun F hF => ⟨h.inner F hF, h.young.2 F hF⟩
  exact ⟨push_count M h.main hk T hz up _, fun F hF => (i F hF).1, push_young hT _ _ _ _, fun F hF => (i F hF).2⟩

/-! ### The birth -/

omit M in
/-- **The marks of a piece `(a, b]`**, from the marks `qs` by column, of which there are at most `k`. The cuts increase from `a` to `b`; the marks are among the given ones; their numbers, from
`r.2.1` on, are below `k`. -/
theorem takeIn_box {a b : ℤ} (hab : a < b) : ∀ (qs acc : List Point) (k : ℕ), qs.Pairwise (fun p q => p.1 < q.1) → qs.length ≤ k → let r := (takeIn a b k qs acc).val
    (CutsIn b a r.1.1 ∧ ∀ c ∈ r.1.1, c = b ∨ ∃ q ∈ qs, q.1 = c) ∧ (∀ p ∈ r.1.2, p ∈ qs ∨ p ∈ acc) ∧ r.2.1 + r.1.2.length ≤ k + acc.length ∧ r.2.2.length ≤ r.2.1 ∧ r.2.2.Sublist qs
  | [], acc, k, _, h => by simp [takeIn, CutsIn, hab]
  | p :: qs, acc, k, hq, hk => by
    rw [List.length_cons] at hk
    have less := fun q hq' => List.rel_of_pairwise_cons hq (a' := q) hq'
    simp only [takeIn, val_bind, val_ite]
    split_ifs with c c'
    · obtain ⟨⟨a1, a2⟩, a3, a4, a5, a6⟩ := takeIn_box hab qs acc (k - 1) hq.of_cons (by omega)
      exact ⟨⟨a1, fun x hx => (a2 x hx).imp id fun ⟨q, h, e⟩ => ⟨q, List.mem_cons_of_mem _ h, e⟩⟩, fun x hx => (a3 x hx).imp (List.mem_cons_of_mem _) id, by omega, a5,
        a6.trans (List.sublist_cons_self _ _)⟩
    · obtain ⟨⟨a1, a2⟩, a3, a4, a5, a6⟩ := takeIn_box hab qs (p :: acc) (k - 1) hq.of_cons (by omega)
      rw [List.length_cons] at a4
      refine ⟨⟨⟨?_, fun x hx => ?_⟩, fun x hx => ?_⟩, fun x hx => ?_, by simp only [val_bind, val_pure]; omega, a5, a6.trans (List.sublist_cons_self _ _)⟩
      · refine List.pairwise_cons.2 ⟨fun x hx => ?_, List.pairwise_cons.2 ⟨fun x hx => ?_, a1.1.of_cons⟩⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact List.rel_of_pairwise_cons a1.1 hx
        · rcases a2 x hx with rfl | ⟨q, h, rfl⟩
          · exact c'
          · exact less q h
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact c'.le
        · exact a1.2 x hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .inr ⟨p, List.mem_cons_self, rfl⟩
        · exact (a2 x hx).imp id fun ⟨q, h, e⟩ => ⟨q, List.mem_cons_of_mem _ h, e⟩
      · rcases a3 x hx with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact (List.mem_cons.1 h).imp (fun e => by rw [e]; exact List.mem_cons_self) id
    · simp only [val_pure, List.length_cons]
      exact ⟨⟨⟨by simp [hab], by simp⟩, by simp⟩, fun x hx => .inr hx, by omega, by omega, List.Sublist.refl _⟩

theorem inners_count {mk : ℕ → Point → ℤ → Steps ρ} {ps : List Point} (h0 : Fresh P H ps.length ps mk) (hp : Heads H r₀ ps) (hlo : |lo| ≤ H) (hhi : |hi| ≤ H) {X : ℤ} :
    ∀ (cuts : List ℤ) (a : ℤ) (k : ℕ) (qs Z : List Point), |a| ≤ H → CutsIn H a cuts → qs.Pairwise (fun p q => p.1 < q.1) → qs.length ≤ k → k ≤ ps.length → (∀ q ∈ qs, q ∈ ps) → InBox H a X Z →
      ∀ F ∈ (inners K mk lo hi a cuts k qs Z).val, FamK P N G H r₀ 0 F ∧ ∀ s ∈ F.slabs, s.age = 0
  | [], a, k, qs, Z, _, _, _, _, _, _, _, F, hF => by simp [inners] at hF
  | b :: bs, a, k, qs, Z, ha, hc, hq, hl, hk, hs, hZ, F, hF => by
    have ab : a < b := List.rel_of_pairwise_cons hc.1 List.mem_cons_self
    have bH : b ≤ H := hc.2 b List.mem_cons_self
    have b' : |b| ≤ H := by rw [abs_le] at *; omega
    have u := (upTo_spec b (Z := Z) hZ.1).1
    have front : InBox H a b (upTo b Z).val.1 := by
      rw [u]
      refine ⟨(hZ.sub List.filter_sublist).1, fun z hz => ?_⟩
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hz
      exact ⟨(hZ.2 z h1).1, by simpa using h2, (hZ.2 z h1).2.2⟩
    have rest : InBox H b X (upTo b Z).val.2 := by
      rw [u]
      refine ⟨(hZ.sub List.filter_sublist).1, fun z hz => ?_⟩
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hz
      exact ⟨(by simpa using h2 : b < z.1).le, (hZ.2 z h1).2⟩
    obtain ⟨⟨a1, -⟩, a3, a4, a5, a6⟩ := takeIn_box ab qs [] k hq hl
    simp only [inners, val_bind, val_pure] at hF
    generalize (takeIn a b k qs []).val = J at *
    rw [List.length_nil, Nat.add_zero] at a4
    have mem : ∀ p ∈ J.1.2, p ∈ ps := fun p h => (a3 p h).elim (hs p) (by simp)
    rcases List.mem_cons.1 hF with rfl | hF
    · have l := hp.1
      exact ⟨family_count M (fun i p x hi h hx => h0 (J.2.1 + i) p x (by omega) (mem p h) hx) hlo hhi ha ⟨a1.1, fun c h => (a1.2 c h).trans bH⟩
        ⟨by omega, fun p h => hp.2 p (mem p h)⟩ front, install_age _ _ _⟩
    · exact inners_count h0 hp hlo hhi bs b J.2.1 J.2.2 _ b' ⟨hc.1.of_cons, fun c h => hc.2 c (List.mem_cons_of_mem _ h)⟩ (hq.sublist a6) a5 (by omega) (fun q h => hs q (a6.subset h)) rest F hF

/-- **A new family with two levels**, for the marks `ps`, and `qs`, the same by column. -/
theorem duo_new (hT : 0 < T) {mk : ℕ → Point → ℤ → Steps ρ} {ps qs : List Point} (h0 : Fresh P H ps.length ps mk) (hp : Heads H r₀ ps) (hq : qs.Pairwise fun p q => p.1 < q.1) (hl : qs.length ≤ ps.length)
    (hs : ∀ q ∈ qs, q ∈ ps) (hlo : |lo| ≤ H) (hhi : |hi| ≤ H) {X X' : ℤ} (hX : X ≤ H) (hH : 0 ≤ H) {Z : List Point} (hZ : InBox H 0 X' Z) (d : ℤ) (h : ℕ) :
    DuoK P N G H r₀ 0 T (Duo.build K mk lo hi d X h ps qs Z).val := by
  have i := fun cuts hc => inners_count M h0 hp hlo hhi cuts 0 qs.length qs Z (by simpa using hH) hc hq le_rfl hl hs hZ
  simp only [Duo.build, val_bind, val_pure, val_lenL, val_mapL]
  have hc := cuts_in hX d (every h (qs.map Prod.fst)).val
  exact ⟨family_count M h0 hlo hhi (by simpa using hH) hc hp hZ, fun F hF => (i _ hc F hF).1, fun s hs => by rw [install_age _ _ _ s hs]; exact hT, fun F hF s hs => by
    rw [(i _ hc F hF).2 s hs]; exact hT⟩

end RangeLIS.BelowHalf.Route
