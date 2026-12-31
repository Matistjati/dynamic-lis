import RangeLIS.Short.GroupEnv

/-!
# Short proof: one term of the group in the situation `At`

* `Chain`: the family `F^{f-1}` between the save and now as a list of at most `3k` patches.
* `nFam`: how many of them contain some but not all pairs of names × `Ξ` (lem:charge).
* `ord_sit`, `high_sit`: the situations `OrdSit` and `HighSit` of the programs for one term.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass
open OldRow (Old Req)

open Classical in
/-- "at most `k_t` patches": those that contain some but not all pairs of `a … b` × `Ξ`. -/
noncomputable def nFam (m : ℕ) (Pt : ℕ → ℤ → ℤ → Prop) (t : Term) (a b : ℤ) : ℕ := ((Finset.range m).filter fun j => Curve.Part (Pt j) ⟨a, b, t.X₀, t.X₁⟩).card

theorem nFam_le (m : ℕ) (Pt : ℕ → ℤ → ℤ → Prop) (t : Term) (a b : ℤ) : nFam m Pt t a b ≤ m := by
  classical
  unfold nFam; exact (Finset.card_filter_le _ _).trans (by simp)

/-- A helper says only on its entries what the present matrix is; with one step more this is a path to the matrix itself. -/
theorem next_path {a b c d : ℤ} {k : ℕ} {M M' : Mat} (h : Curve.Low.Near (full a b c d) k M M') : Path (full a b c d) (k + 1) M M' :=
  near_path (fun _ _ _ _ _ => le_rfl) (h.more (Nat.le_succ k)) (Nat.succ_pos k)

/-- The desk and the helpers of one layer. -/
def layDesk {τ : Type} (K : Desk τ) (f j q : ℕ) (l : LayerView) : LayDesk τ := ⟨l.W, q, K.site f j q, K.pivot f j q, K.edge f j q, l.fst.diff, l.snd.diff⟩

theorem picks_mono {pick : ℤ → ℤ → Steps (ℤ × ℤ)} {G : ℤ → ℤ} {c c' : ℕ} {l r : ℤ} (h : Picks pick G c l r) (k : c ≤ c') : Picks pick G c' l r := fun u v h1 h2 h3 => ⟨(h u v h1 h2 h3).1, (h u v h1 h2 h3).2.trans k⟩

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

/-- **The family of the inputs as a list of patches.** -/
def Chain (C : Calc) (W : Truth) (u D f : ℕ) (Pt : ℕ → ℤ → ℤ → Prop) : Prop :=
  ∃ M, PatchSeq (full (C.fst (f - 1)) C.i₁ C.I.d C.I.e) (3 * (C.I.own W u D).length) M Pt ∧ M 0 = C.F u (f - 1) ∧ M (3 * (C.I.own W u D).length) = C.F D (f - 1)

theorem exists_chain (A : At b n ω κ cφ cρ C W K X u D src) (hf : f ≤ C.t) : ∃ Pt, Chain C W u D f Pt := by
  obtain ⟨M, Pt, h, h0, h1⟩ := exists_seq (fam_path A (f := f - 1) (by omega))
  exact ⟨Pt, M, h, h0, h1⟩

variable {Pt : ℕ → ℤ → ℤ → Prop} {j : ℕ} {t : TermView} {a₀ b₀ : ℤ}

theorem chain_fam (H : Chain C W u D f Pt) {t : Term} (ht : t.In C.I.d C.I.e) (names : C.fst (f - 1) ≤ a₀ ∧ a₀ ≤ b₀ ∧ b₀ ≤ C.i₁) :
    ∃ (N : Mat) (ξ : ℤ), Path (full a₀ b₀ t.X₀ t.X₁) (nFam (3 * (C.I.own W u D).length) Pt t a₀ b₀) (C.F u (f - 1)) N ∧ ∀ i x, (a₀ ≤ i ∧ i ≤ b₀) → (t.X₀ ≤ x ∧ x ≤ t.X₁) → C.F D (f - 1) i x = N i x + ξ := by
  classical
  obtain ⟨M, h, h0, h1⟩ := H
  obtain ⟨N, ξ, p, e⟩ := path_charge h (b := ⟨a₀, b₀, t.X₀, t.X₁⟩) fun p j hp => Curve.feas_full.2 (by have := ht.x₀; have := ht.x₁; obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hp; simp only at q1 q2 q3 q4; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
  rw [h0] at p; rw [h1] at e
  exact ⟨N, ξ, p, fun i x hi hx => e i x ⟨hi, hx⟩⟩

theorem box_in (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (h : ((X.group f).term j).val = some t) : t.box.In C.I.d C.I.e :=
  (((A.parts.group f hf.1 hf.2).term j).2.2 t h).box.1

theorem term_good (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (h : ((X.group f).term j).val = some t) : t.Good W (C.slab C.I f) u D ω κ cφ cρ False :=
  ((A.parts.group f hf.1 hf.2).term j).2.2 t h

theorem term_le (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (h : ((X.group f).term j).val = some t) : t.box.X₀ ≤ t.box.C₀ := by
  have g := term_good A hf h
  have k := g.kind
  split_ifs at k
  · exact k.1.le
  · have := g.box.1.x; omega

/-- The number of events of one term is at most that of all. -/
theorem seen_le (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (x y : ℤ) : seen W (C.slab C.I f) u D x y ≤ (C.I.own W u D).length := by
  unfold seen
  refine (List.length_filter_le _ _).trans ?_
  unfold Place.own
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine List.countP_mono_left fun v _ hv => ?_
  have c0 := cuts_mono A 0 (f - 1) (by omega) (by omega)
  have c2 := cuts_mono A f C.t hf.2 le_rfl
  have e := A.calc_.cuts.2.1
  have hv : v.InBox (C.cut (f - 1)) (C.cut f) C.I.d C.I.e := of_decide_eq_true hv
  refine decide_eq_true (?_ : v.InBox C.I.a C.I.b C.I.d C.I.e)
  unfold PaperText.Below.Ev.InBox at hv ⊢
  omega

/-- **An ordinary term.** -/
theorem ord_sit (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) (H : Chain C W u D f Pt) (h : ((X.group f).term j).val = some t) {s : Side} (hb : t.body = .ord s)
    (names : C.fst (f - 1) ≤ a₀ ∧ a₀ ≤ b₀ ∧ b₀ ≤ C.i₁) {w M : ℕ} (dp : Deep w M (5 * (C.I.own W u D).length + 2)) (hM : n ≤ M) :
    OrdSit (K.live f j) s.diff t.box (gAt C W f u) (gAt C W f D) a₀ b₀ (nFam (3 * (C.I.own W u D).length) Pt t.box a₀ b₀) (seen W (C.slab C.I f) u D t.box.X₀ t.box.C₁ + 1) (ω * κ)
      (cφ * seen W (C.slab C.I f) u D t.box.X₀ t.box.C₁) (cρ * seen W (C.slab C.I f) u D t.box.X₀ t.box.C₁) w M := by
  have g := term_good A hf h
  have s1 := g.ord s hb
  have k1 := A.size.2.2
  have ds := (A.desk.terms f hf.1 hf.2 (names.1.trans (names.2.1.trans names.2.2)) j t h)
  unfold Desk.TermOk at ds
  rw [hb] at ds
  obtain ⟨I, hI⟩ := ds
  have w1 := nFam_le (3 * (C.I.own W u D).length) Pt t.box a₀ b₀
  have w2 := seen_le A hf t.box.X₀ t.box.C₁
  exact ⟨gAt_ok A hf (A.dates.1.trans A.dates.2) le_rfl, g.box.1, g.box.2, names, chain_fam H g.box.1 names, next_path s1.path,
    ⟨I, (old_names hI names.1 names.2.2).mono (Nat.le_mul_of_pos_right _ k1)⟩, s1.diff.mono (Nat.le_mul_of_pos_left _ hω) le_rfl, Nat.mul_pos hω k1, dp.mono le_rfl (by omega), by
      have := range_ok A; have := (box_in A hf h).x₀; have := (box_in A hf h).x₁; omega⟩

/-- **A high term.** -/
theorem high_sit (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) (H : Chain C W u D f Pt) (h : ((X.group f).term j).val = some t) {ls : List LayerView} (hb : t.body = .high ls)
    (names : C.fst (f - 1) ≤ a₀ ∧ a₀ ≤ b₀ ∧ b₀ ≤ C.i₁) {w M : ℕ} (dp : Deep w M (5 * (C.I.own W u D).length + 2)) (hM : n ≤ M) :
    HighSit (fun q : Fin ls.length => layDesk K f j q.1 ls[q]) t.box (gAt C W f u) (gAt C W f D) a₀ b₀ (nFam (3 * (C.I.own W u D).length) Pt t.box a₀ b₀) (seen W (C.slab C.I f) u D t.box.X₀ t.box.C₁ + 1)
      (fun q => ls[q].at_ W (C.slab C.I f) u) (fun q => ls[q].at_ W (C.slab C.I f) D) (ω * κ) (cφ * seen W (C.slab C.I f) u D t.box.X₀ t.box.C₁) (cρ * seen W (C.slab C.I f) u D t.box.X₀ t.box.C₁) w M := by
  have g := term_good A hf h
  obtain ⟨g1, g2, g3, g4, -, g6⟩ := g.high ls hb
  have k1 := A.size.2.2
  have ds := (A.desk.terms f hf.1 hf.2 (names.1.trans (names.2.1.trans names.2.2)) j t h)
  unfold Desk.TermOk at ds
  rw [hb] at ds
  have w1 := nFam_le (3 * (C.I.own W u D).length) Pt t.box a₀ b₀
  have w2 := seen_le A hf t.box.X₀ t.box.C₁
  have sep : t.box.X₁ < t.box.C₀ := by have := g.kind; rw [g1] at this; simpa using this
  have up1 : ω ≤ ω * κ := Nat.le_mul_of_pos_right _ k1
  have up2 : κ ≤ ω * κ := Nat.le_mul_of_pos_left _ hω
  refine ⟨gAt_ok A hf (A.dates.1.trans A.dates.2) le_rfl, g.box.1, g.box.2, names, fun q => ?_, fun q => rfl, fun x z hx hz => ?_, Nat.mul_pos hω k1, dp.mono le_rfl (by omega), by
      have := range_ok A; have := (box_in A hf h).x₀; have := (box_in A hf h).x₁; omega, fun q => ?_⟩
  · have gl := g4 _ (List.getElem_mem q.2)
    have dl := ds q.1 ls[q] (by simp)
    obtain ⟨o1, o2⟩ := layer_ok A hf gl g.box.1 sep
    refine ⟨⟨chain_fam H g.box.1 names, next_path gl.fst.path, next_path gl.snd.path⟩, o1, o2, ⟨rfl, rfl⟩, fun hW => ?_, fun hW => ?_, fun hW x hx => ?_, gl.fst.diff.mono up2 le_rfl, gl.snd.diff.mono up2 le_rfl⟩ <;>
      obtain ⟨⟨I, d1⟩, ⟨I', d2⟩, d3⟩ := dl (by have : (1 : ℤ) ≤ (ls[q].ps.size : ℤ) := hW; omega)
    · exact ⟨I, (old_names d1 names.1 names.2.2).mono up1⟩
    · exact ⟨I', (old_names d2 names.1 names.2.2).mono up1⟩
    · exact ⟨picks_mono (d3 x hx).1 up1, picks_mono (d3 x hx).2 up1⟩
  · classical
    by_contra no
    push_neg at no
    have d := g6 x z hx hz
    have all : ls.countP (fun l => decide (¬ (l.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) x z)) = ls.length := List.countP_eq_length.2 fun l hl => by
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hl
      exact decide_eq_true (no ⟨q, hq⟩)
    rw [all] at d
    have : 2 ^ 3 ≤ L W.n ^ 3 := Nat.pow_le_pow_left (by have := Curve.Text.six_le W.n; omega) 3
    nlinarith
  · have := layer_size A (g4 _ (List.getElem_mem q.2)) g.box.1
    exact this.trans (by exact_mod_cast hM)

end

end RangeLIS.Short.Grp
