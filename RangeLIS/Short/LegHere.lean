import RangeLIS.Short.LegAll

/-!
# Short proof, leg calculations, 11: what the desk needs to know of the groups

`Here`: a calculation with right groups.  `raw k f`: the terms of the group `f` after `k` commands, as the program of the group shows them; `viewAt (fan k)`: as the calculation sees them (still, if nothing has happened).
* `raw_reads`, `view_reads`: `ReadsAt` of the kits; `raw_follow`, `raw_new`, `raw_first`: which terms stay, which are new and can be prepared; `view_follow`: both have the same terms.
* **`colds_here`**: line 6, preparing: afterwards every term is prepared.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.Curve.Ind (Truth Place)

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {ω K h k b : ℕ} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {i₁ : ℤ} {leg : Bool}

theorem stays_un {τ τ' : TermView} : (Stays τ.still τ' → Stays τ τ') ∧ (Stays τ τ'.still → Stays τ τ') := by
  obtain ⟨box, leaf, body, rows, size, points⟩ := τ
  obtain ⟨box', leaf', body', rows', size', points'⟩ := τ'
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> cases body <;> cases body' <;> first | exact h5.elim | skip
  · exact ⟨h1, h2, h3, h4, trivial⟩
  · refine ⟨h1, h2, h3, h4, ?_⟩
    have h5 : List.map _ _ = List.map _ (List.map _ _) := h5
    rw [List.map_map] at h5; exact h5
  · exact ⟨h1, h2, h3, h4, trivial⟩
  · refine ⟨h1, h2, h3, h4, ?_⟩
    have h5 : List.map _ (List.map _ _) = List.map _ _ := h5
    rw [List.map_map] at h5; exact h5

/-- **A calculation with right groups.** -/
structure Here (W : Truth) (r : Life) (E : Env) (A : GMaker) (ω K h : ℕ) (C : CalcData) (Zs : List (List PaperText.Below.Pt)) (i₁ : ℤ) (leg : Bool) : Prop where
  R : r.Ok W E
  A : GroupClaims E ω K h A
  w1 : 1 ≤ ω
  K1 : 1 ≤ K
  H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ i₁ leg C Zs
  hi : leg = true → i₁ = r.G.i₀ + r.G.src.length - 1
  I : ∀ f < C.t, Inside W E h r (partG W r C leg f)

noncomputable def raw (A : GMaker) (W : Truth) (r : Life) (C : CalcData) (leg : Bool) (k f : ℕ) : GView := A.view (fan1 A W r C leg k (f - 1)).s

/-- The terms of a group after `k` commands. -/
def names (A : GMaker) (W : Truth) (r : Life) (C : CalcData) (leg : Bool) (k f j : ℕ) : Prop := ((raw A W r C leg k f).term j).val ≠ none
def news (A : GMaker) (W : Truth) (r : Life) (C : CalcData) (leg : Bool) (k f j : ℕ) : Prop := j ∈ (fan1 A W r C leg k (f - 1)).new

theorem part_place {f : ℕ} (hf : 1 ≤ f) : (partG W r C leg (f - 1)).I = C.slab r.G.I f ∧ (partG W r C leg (f - 1)).i₀ = C.fst f := by
  rw [partG_eq, Nat.sub_add_cancel hf]; exact ⟨rfl, rfl⟩

namespace Here
variable (X : Here W r E A ω K h C Zs i₁ leg)
include X

theorem raw_reads {Q : Calc} (e : Q.toCalcData = C) (e' : Q.I = r.G.I) (hk : k ≤ r.cs.length) : ReadsAt Q W (raw A W r C leg k) (r.saved k) W.n ω := by
  intro f h1 h2
  rw [e] at h2
  obtain ⟨κ, cφ, cρ, fin, g⟩ := raw_good (js := ids A W r C leg (f - 1)) X.A (X.I (f - 1) (by omega)) hk
  obtain ⟨p1, p2⟩ := part_place (W := W) (r := r) (C := C) (leg := leg) h1
  rw [p1, p2] at g
  rw [e, e']
  exact ⟨_, κ, cφ, cρ, fin, _, g, rfl⟩

open Classical in
theorem view_good (hk : k ≤ r.cs.length) {f : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ C.t) : (viewAt (fan A W r C leg k).toArray f).Good W (C.slab r.G.I f) (r.saved k) (r.date k) ω (if r.fin k then ω else K) (if r.fin k then ω else K * r.G.N.g)
    (if r.fin k then ω else K * K * r.G.N.g ^ 2) (r.fin k) (Pairs r.G.I) (partG W r C leg (f - 1)).src (C.fst f) := by
  have g := seat_good (js := ids A W r C leg (f - 1)) X.A X.w1 X.K1 (X.I (f - 1) (by omega)) hk
  obtain ⟨p1, p2⟩ := part_place (W := W) (r := r) (C := C) (leg := leg) h1
  rw [p1, p2, show (partG W r C leg (f - 1)).N = r.G.N by rw [partG_eq]] at g
  rw [fan_view h1 h2]
  unfold fan1
  convert g using 1
  rfl

theorem view_reads {Q : Calc} (e : Q.toCalcData = C) (e' : Q.I = r.G.I) (hk : k ≤ r.cs.length) : ReadsAt Q W (viewAt (fan A W r C leg k).toArray) (r.saved k) W.n ω := by
  classical
  intro f h1 h2
  rw [e] at h2
  rw [e, e']
  exact ⟨_, _, _, _, _, _, X.view_good hk h1 h2, rfl⟩

omit X in
theorem view_names {f : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ C.t) (j : ℕ) : ((viewAt (fan A W r C leg k).toArray f).term j).val ≠ none ↔ names A W r C leg k f j := by
  rw [fan_view h1 h2]; exact not_congr seat_none

omit X in
theorem view_follow {Q : Calc} (e : Q.toCalcData = C) (T : ℕ → ℕ → Prop) : Follows Q (raw A W r C leg k) (viewAt (fan A W r C leg k).toArray) T := by
  intro f h1 h2 j _ τ q
  rw [e] at h2
  rw [fan_view h1 h2] at q
  obtain ⟨τ₀, a, b⟩ := seat_term q
  exact ⟨τ₀, a, stays_any (stays_refl τ₀) (.inl rfl) b⟩

omit X in
theorem view_unfollow {Q : Calc} (e : Q.toCalcData = C) {G : ℕ → GView} {T : ℕ → ℕ → Prop} (H : Follows Q (raw A W r C leg k) G T) : Follows Q (viewAt (fan A W r C leg k).toArray) G T := by
  intro f h1 h2 j t τ q
  obtain ⟨τ₀, a, b⟩ := H f h1 h2 j t τ q
  rw [e] at h2
  rw [fan_view h1 h2]
  obtain ⟨τ₁, c, d⟩ := seat_term' a
  exact ⟨τ₁, c, stays_any b d (.inl rfl)⟩

omit X in
theorem unfollow_view {Q : Calc} (e : Q.toCalcData = C) {G : ℕ → GView} {T : ℕ → ℕ → Prop} (H : Follows Q (viewAt (fan A W r C leg k).toArray) G T) : Follows Q (raw A W r C leg k) G T := by
  intro f h1 h2 j t τ q
  obtain ⟨τ₀, a, b⟩ := H f h1 h2 j t τ q
  rw [e] at h2
  rw [fan_view h1 h2] at a
  obtain ⟨τ₁, c, d⟩ := seat_term a
  refine ⟨τ₁, c, ?_⟩
  rcases d with rfl | rfl
  · exact b
  · exact stays_un.1 b

/-- **Which terms stay.** -/
theorem raw_follow {Q : Calc} (e : Q.toCalcData = C) {c : ℕ × Cmd} (hc : r.cs[k]? = some c) :
    Follows Q (raw A W r C leg k) (raw A W r C leg (k + 1)) (fun f j => names A W r C leg (k + 1) f j ∧ ¬ news A W r C leg (k + 1) f j) := by
  intro f h1 h2 j t τ q
  rw [e] at h2
  obtain ⟨-, s⟩ := seat_terms (js := ids A W r C leg (f - 1)) X.A (X.I (f - 1) (by omega)) hc
  obtain ⟨τ', q1, q2⟩ := seat_term' q
  have s := s j τ' q1
  have s : ∃ τ, ((fan1 A W r C leg k (f - 1)).view.term j).val = some τ ∧ Stays τ τ' := by
    split_ifs at s with m
    · exact absurd m t.2
    · exact s
  obtain ⟨σ, s1, s2⟩ := s
  obtain ⟨σ₀, t1, t2⟩ := seat_term s1
  refine ⟨σ₀, t1, ?_⟩
  have s3 : Stays σ₀ τ' := by
    rcases t2 with rfl | rfl
    · exact s2
    · exact stays_un.1 s2
  rcases q2 with rfl | rfl
  · exact s3
  · exact stays_un.2 s3

theorem raw_new {c : ℕ × Cmd} (hc : r.cs[k]? = some c) {f j : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ C.t) {τ : TermView} (n : news A W r C leg (k + 1) f j) (q : ((raw A W r C leg (k + 1) f).term j).val = some τ) :
    Fresh W (C.slab r.G.I f) (r.saved (k + 1)) τ := by
  obtain ⟨-, s⟩ := seat_terms (js := ids A W r C leg (f - 1)) X.A (X.I (f - 1) (by omega)) hc
  obtain ⟨τ', q1, q2⟩ := seat_term' q
  have s := s j τ' q1
  have s : Fresh W (partG W r C leg (f - 1)).I (r.saved (k + 1)) τ' := by
    split_ifs at s with m
    · exact s.1
    · exact absurd n m
  rw [(part_place (W := W) (r := r) (C := C) (leg := leg) h1).1] at s
  rcases q2 with rfl | rfl
  · exact s
  · exact ⟨s.rows, s.points⟩

theorem raw_first {f j : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ C.t) {τ : TermView} (q : ((raw A W r C leg 0 f).term j).val = some τ) : Fresh W (C.slab r.G.I f) r.G.I.D₀ τ ∧ news A W r C leg 0 f j := by
  have i := X.I (f - 1) (by omega)
  obtain ⟨L, c⟩ := i.life (k := 0) (Nat.zero_le _)
  have s := X.A.first W _ L c j τ q
  obtain ⟨p1, -⟩ := part_place (W := W) (r := r) (C := C) (leg := leg) h1
  have s : Fresh W (partG W r C leg (f - 1)).I (partG W r C leg (f - 1)).I.D₀ τ := s
  rw [p1] at s
  obtain ⟨κ, cφ, cρ, fin, g⟩ := raw_good (js := ids A W r C leg (f - 1)) X.A i (k := 0) (Nat.zero_le _)
  exact ⟨s, (g.term j).2.1.2 (by rw [show ((A.view (seatAt A W r (partG W r C leg (f - 1)) (ids A W r C leg (f - 1)) 0).s).term j).val = some τ from q]; exact Option.some_ne_none _)⟩

/-- **Line 6: all new terms are prepared.** -/
theorem colds_here {Q : Calc} {St : Type} {cold : St → (f j : ℕ) → TermView → Steps St} {Iv : (ℕ → ℕ → Prop) → St → Prop} {c : ℕ} (e : Q.toCalcData = C) (e' : Q.I = r.G.I) (hk : k ≤ r.cs.length)
    (step : ∀ T s f j τ, Iv T s → 1 ≤ f → f ≤ C.t → ((raw A W r C leg k f).term j).val = some τ → news A W r C leg k f j → let x := cold s f j τ; Iv (fun f' j' => T f' j' ∨ f' = f ∧ j' = j) x.val ∧ x.cost ≤ c * (1 + τ.size + τ.points))
    (mono : ∀ T T' s, Iv T s → (∀ f j, T' f j → T f j) → Iv T' s) {T : ℕ → ℕ → Prop} {s : St} (h : Iv T s) (hT : ∀ f j, 1 ≤ f → f ≤ C.t → names A W r C leg k f j → ¬ news A W r C leg k f j → T f j) : let x := coldsT cold 1 (fan A W r C leg k) s
    Iv (fun f j => 1 ≤ f ∧ f ≤ C.t ∧ names A W r C leg k f j) x.val ∧ x.cost ≤ 1 + ((fan A W r C leg k).map (coldPrice c ω)).sum := by
  obtain ⟨a, b⟩ := colds_ok (G := raw A W r C leg k) (New := news A W r C leg k) (t := C.t) (ω := ω) step mono (fun f j h1 h2 => by
      obtain ⟨D', κ, cφ, cρ, fin, src, g⟩ := X.raw_reads e e' hk f h1 (by rw [e]; exact h2)
      exact (g.1.term j).1) (fan A W r C leg k) 1 T s le_rfl (by rw [fan_len]; omega) (fun i x q => by
      obtain ⟨q1, rfl⟩ := fan_get' q
      have : 1 + i - 1 = i := by omega
      unfold raw news; rw [this]; exact ⟨rfl, fun j m => m⟩) h
  refine ⟨mono _ _ _ a fun f j ⟨h1, h2, n⟩ => ?_, b⟩
  by_cases m : news A W r C leg k f j
  · exact .inr ⟨f - 1, _, fan_get (by omega), by omega, m, n⟩
  · exact .inl (hT f j h1 h2 n m)

end Here

end RangeLIS.Short
