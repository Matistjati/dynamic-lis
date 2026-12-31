import RangeLIS.Short.CalcDefs
import RangeLIS.Short.GroupEnv

/-!
# Short proof, thm:calc: paths and lost layers

**Paper:** `sec:calc-helper`, "*Paths*"; `sec:contacts`, "Lost layers" (eq:lost).

* `WayOk`: a right path.  `way_mono`: "Along an ordered list of pairs the paths are ordered at each cut that two of them have, by lem:product-patch, used at one cut after the other."
* `Fine`: the layer gives the contact that a pair between needs from this neighbour, for every end.  `Loss ψ lo up`: at most the part `ψ / L³` of the layers of a term are not fine for the two neighbours.  **The union for both neighbours is counted**, so one round adds only the layers that miss one new pair (`loss_low`, `loss_high`); two bounds added up would double in each round.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul

open RangeLIS.Curve (Piece)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Store (Splits)

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt}

variable (C W X D) in
/-- **A right path.** -/
structure WayOk (w : Way) : Prop where
  name : C.fst C.t ≤ w.i ∧ w.i ≤ C.i₁
  fin : C.I.d ≤ w.z ∧ w.z ≤ C.I.e
  on : ∀ c < C.t, C.fst c ≤ w.i → ∃ r, w.at_ c = some r ∧ RepOk C W (X.group (c + 1)) D (c + 1) r ∧ r.i = w.i ∧ r.z = w.out C.t (c + 1)
  off : ∀ c < C.t, ¬ C.fst c ≤ w.i → w.at_ c = none

theorem fst_mono (A : At b n ω κ cφ cρ C W K X u D src) : ∀ {f g : ℕ}, f ≤ g → g ≤ C.t → C.fst g ≤ C.fst f := fun {f g} h => by
  induction h with
  | refl => intro _; exact le_rfl
  | @step g _ ih => intro hg; exact (A.calc_.suffix.1 g (by omega)).trans (ih (by omega))

theorem WayOk.rep {w : Way} (h : WayOk C W X D w) {c : ℕ} (hc : c < C.t) {r : Rep} (e : w.at_ c = some r) : C.fst c ≤ w.i ∧ RepOk C W (X.group (c + 1)) D (c + 1) r ∧ r.i = w.i ∧ r.z = w.out C.t (c + 1) ∧ w.out C.t c = r.x := by
  by_cases a : C.fst c ≤ w.i
  · obtain ⟨r', e', h'⟩ := h.on c hc a
    rw [e] at e'; cases e'
    refine ⟨a, h'.1, h'.2.1, h'.2.2, ?_⟩
    unfold Way.out; rw [if_neg (by omega), e]; rfl
  · rw [h.off c hc a] at e; cases e

/-- The site of a solved pair is a height of the range. -/
theorem rep_site {f : ℕ} {r : Rep} {G : GView} (h : RepOk C W G D f r) : C.I.d ≤ r.x ∧ r.x ≤ C.I.e := (best_iff.1 h.site.1).1.1

theorem WayOk.out_in {w : Way} (h : WayOk C W X D w) {c : ℕ} (hc : c ≤ C.t) (a : C.fst c ≤ w.i) : C.I.d ≤ w.out C.t c ∧ w.out C.t c ≤ C.I.e := by
  by_cases e : c = C.t
  · unfold Way.out; rw [if_pos e]; exact h.fin
  · obtain ⟨r, e', h', -⟩ := h.on c (by omega) a
    rw [(h.rep (by omega) e').2.2.2.2]; exact rep_site h'

/-- Sites are ordered as the pairs are. -/
theorem site_mono (A : At b n ω κ cφ cρ C W K X u D src) {f : ℕ} (hf : 1 ≤ f ∧ f ≤ C.t) {r r' : Rep} {G : GView} (h : RepOk C W G D f r) (h' : RepOk C W G D f r') (hi : r.i ≤ r'.i) (hz : r.z ≤ r'.z) : r.x ≤ r'.x :=
  First.le (A.calc_.pass D (A.dates.1.trans A.dates.2) le_rfl f hf.1 hf.2 (h.name.1.trans h.name.2)) ⟨h.name, h.fin⟩ ⟨h'.name, h'.fin⟩ hi hz h.site h'.site.1

/-- **The paths of two ordered pairs are ordered** at each cut that the first one has. -/
theorem way_mono (A : At b n ω κ cφ cρ C W K X u D src) {v w : Way} (hv : WayOk C W X D v) (hw : WayOk C W X D w) (hi : v.i ≤ w.i) (hz : v.z ≤ w.z) : ∀ {c : ℕ}, c ≤ C.t → C.fst c ≤ v.i → v.out C.t c ≤ w.out C.t c := by
  have key : ∀ k c : ℕ, c + k = C.t → C.fst c ≤ v.i → v.out C.t c ≤ w.out C.t c := fun k => by
    induction k with
    | zero => intro c e _; unfold Way.out; rw [if_pos (by omega), if_pos (by omega)]; exact hz
    | succ k ih =>
      intro c e a
      have a' := (A.calc_.suffix.1 c (by omega)).trans a
      have h := ih (c + 1) (by omega) a'
      obtain ⟨r, r1, -⟩ := hv.on c (by omega) a
      obtain ⟨r', r1', -⟩ := hw.on c (by omega) (a.trans hi)
      obtain ⟨-, r2, r3, r4, r5⟩ := hv.rep (by omega) r1
      obtain ⟨-, r2', r3', r4', r5'⟩ := hw.rep (by omega) r1'
      rw [r5, r5']
      exact site_mono A ⟨by omega, by omega⟩ r2 r2' (by omega) (by omega)
  intro c hc a
  exact key (C.t - c) c (by omega) a

/-! ### Lost layers -/

section
variable (C W D) (f : ℕ)

/-- The layer `q` of the term `j` gives what a pair between needs from the neighbour `r`. -/
def Fine (r : Rep) (j q : ℕ) (t : Pass.Term) (l : LayerView) : Prop := t.Site r.x →
  (t.End r.z → r.Said j q) ∧ (r.z < t.C₀ → (l.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x t.C₀) ∧
    (t.C₁ < r.z → (l.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x t.C₁)

def FineO (o : Option Rep) (j q : ℕ) (t : Pass.Term) (l : LayerView) : Prop := ∀ r ∈ o, Fine C W D f r j q t l

variable (X) in
open Classical in
/-- **Few layers are lost** for the pairs between two solved ones, in the group `f`. -/
def Lost (ψ : ℕ) (lo up : Option Rep) : Prop := ∀ j τ ls, ((X.group f).term j).val = some τ → τ.body = .high ls →
  L W.n ^ 3 * (ls.zipIdx.countP fun x => decide ¬ (FineO C W D f lo j x.2 τ.box x.1 ∧ FineO C W D f up j x.2 τ.box x.1)) ≤ ψ * ls.length

end

variable (C W X D) in
/-- In all groups. -/
def Loss (ψ : ℕ) (lo up : Option Way) : Prop := ∀ c < C.t, Lost C W X D (c + 1) ψ (lo.bind (Way.at_ · c)) (up.bind (Way.at_ · c))

theorem fine_lo {f : ℕ} {lo : Option Rep} {j q : ℕ} {t : Pass.Term} {l : LayerView} (h : FineO C W D f lo j q t l) {z : ℤ} (hz : t.End z) (le : ∀ r ∈ lo, r.z ≤ z) : loUse C W D f lo j q t l := fun r hr s => by
  obtain ⟨a, b, -⟩ := h r hr s
  split_ifs with c
  · exact a ⟨c, (le r hr).trans hz.2⟩
  · exact b (by omega)

theorem fine_up {f : ℕ} {up : Option Rep} {j q : ℕ} {t : Pass.Term} {l : LayerView} (h : FineO C W D f up j q t l) {z : ℤ} (hz : t.End z) (le : ∀ r ∈ up, z ≤ r.z) : upUse C W D f up j q t l := fun r hr s => by
  obtain ⟨a, -, b⟩ := h r hr s
  split_ifs with c
  · exact a ⟨hz.1.trans (le r hr), c⟩
  · exact b (by omega)

/-- `most` of a question: fewer than a quarter are lost. -/
theorem most_ok {f ψ : ℕ} {lo up : Option Rep} (h : Lost C W X D f ψ lo up) (hψ : 4 * ψ ≤ L W.n ^ 3) {j : ℕ} {τ : TermView} {ls : List LayerView} (e : ((X.group f).term j).val = some τ) (e' : τ.body = .high ls)
    {z : ℤ} (hz : τ.box.End z) (l1 : ∀ r ∈ lo, r.z ≤ z) (l2 : ∀ r ∈ up, z ≤ r.z) (p : LayerView × ℕ → Bool) (hp : ∀ x, p x = true → ¬ (loUse C W D f lo j x.2 τ.box x.1 ∧ upUse C W D f up j x.2 τ.box x.1)) :
    4 * ls.zipIdx.countP p ≤ ls.length := by
  classical
  have h1 := h j τ ls e e'
  set N := ls.zipIdx.countP fun x => decide ¬ (FineO C W D f lo j x.2 τ.box x.1 ∧ FineO C W D f up j x.2 τ.box x.1) with hN
  have h2 : ls.zipIdx.countP p ≤ N := List.countP_mono_left fun x _ hx => decide_eq_true fun g => hp x hx ⟨fine_lo g.1 hz l1, fine_up g.2 hz l2⟩
  have Lp : 0 < L W.n ^ 3 := Nat.pow_pos (by have := Curve.Text.six_le W.n; omega)
  refine (Nat.mul_le_mul_left 4 h2).trans (Nat.le_of_mul_le_mul_left ?_ Lp)
  calc L W.n ^ 3 * (4 * N) = 4 * (L W.n ^ 3 * N) := by ring
    _ ≤ 4 * (ψ * ls.length) := Nat.mul_le_mul_left _ h1
    _ = (4 * ψ) * ls.length := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hψ

/-- Counting layers with their numbers. -/
theorem count_idx {α : Type} (p : α → Bool) (l : List α) (k : ℕ) : (l.zipIdx k).countP (fun x => p x.1) = l.countP p := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => rw [List.zipIdx_cons, List.countP_cons, List.countP_cons, ih]

theorem count_or {α : Type} (p q : α → Bool) (l : List α) : l.countP (fun x => p x || q x) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.countP_cons]; cases p a <;> cases q a <;> simp <;> omega

/-- **One round**: a new pair `r` between the neighbours adds only the layers that miss one pair of its site. -/
theorem lost_mid (A : At b n ω κ cφ cρ C W K X u D src) {f : ℕ} (hf : 1 ≤ f ∧ f ≤ C.t) {ψ : ℕ} {lo up : Option Rep} (h : Lost C W X D f ψ lo up) {q : Quest} (q1 : q.lo = lo) (q2 : q.up = up) {r : Rep} (hr : RepOk C W (X.group f) D f r)
    (told : Told C W (X.group f) D f q r) (l1 : ∀ s ∈ lo, s.z ≤ r.z) (l2 : ∀ s ∈ up, r.z ≤ s.z) :
    Lost C W X D f (ψ + 1) lo (some r) ∧ Lost C W X D f (ψ + 1) (some r) up := by
  classical
  have key : ∀ j τ ls, ((X.group f).term j).val = some τ → τ.body = .high ls → ∃ z', L W.n ^ 3 * (ls.countP fun l => decide (¬ (τ.box.Site r.x → (l.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x z'))) ≤ ls.length ∧
      ∀ x ∈ ls.zipIdx, FineO C W D f lo j x.2 τ.box x.1 ∧ FineO C W D f up j x.2 τ.box x.1 → (τ.box.Site r.x → (x.1.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x z') → Fine C W D f r j x.2 τ.box x.1 := by
    intro j τ ls e e'
    have G := A.parts.group f hf.1 hf.2
    have T := (G.term j).2.2 τ e
    obtain ⟨-, -, -, -, -, dn⟩ := T.high ls e'
    have cc := T.box.2
    refine ⟨max τ.box.C₀ (min r.z τ.box.C₁), ?_, ?_⟩
    · by_cases s : τ.box.Site r.x
      · refine le_trans (Nat.mul_le_mul_left _ (List.countP_mono_left fun l _ hl => ?_)) (dn r.x (max τ.box.C₀ (min r.z τ.box.C₁)) s ⟨by omega, by omega⟩)
        simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at hl ⊢
        exact fun g => hl fun _ => g
      · have : ls.countP (fun l => decide (¬ (τ.box.Site r.x → (l.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x (max τ.box.C₀ (min r.z τ.box.C₁))))) = 0 := List.countP_eq_zero.2 fun l _ => by simp [s]
        rw [this]; exact Nat.zero_le _
    · intro x hx g hit s
      have hit := hit s
      refine ⟨fun en => ?_, fun c => ?_, fun c => ?_⟩
      · rw [show max τ.box.C₀ (min r.z τ.box.C₁) = r.z by have := en.1; have := en.2; omega] at hit
        cases e2 : r.high with
        | none => exact absurd ⟨s, en⟩ (hr.none_ e2 j τ ls e e')
        | some jp =>
          obtain ⟨j', ps⟩ := jp
          obtain ⟨τ', ls', t1, t2, t3, -⟩ := hr.some_ j' ps e2
          have xz : r.x ≤ r.z := A.calc_.site D (A.dates.1.trans A.dates.2) le_rfl f hf.1 hf.2 r.i r.z r.x hr.name.1 hr.name.2 hr.fin.1 hr.fin.2 hr.site
          obtain ⟨j₀, -, un⟩ := G.part r.x r.z ⟨(rep_site hr).1, xz, hr.fin.2⟩
          have ej : j' = j := (un j' ⟨τ', t1, t3⟩).trans (un j ⟨τ, e, s, en⟩).symm
          subst ej
          have hq : ls[x.2]? = some x.1 := List.mem_zipIdx_iff_getElem?.1 hx
          refine (told j' ps e2 τ ls e e' x.2 x.1 hq).2 ⟨⟨?_, ?_⟩, hit⟩
          · rw [q1]; exact fine_lo g.1 en l1
          · rw [q2]; exact fine_up g.2 en l2
      · rwa [show max τ.box.C₀ (min r.z τ.box.C₁) = τ.box.C₀ by omega] at hit
      · rwa [show max τ.box.C₀ (min r.z τ.box.C₁) = τ.box.C₁ by omega] at hit
  have fin : ∀ (lo' up' : Option Rep), (∀ j q t l, FineO C W D f lo j q t l ∧ FineO C W D f up j q t l → Fine C W D f r j q t l → FineO C W D f lo' j q t l ∧ FineO C W D f up' j q t l) → Lost C W X D f (ψ + 1) lo' up' := by
    intro lo' up' imp j τ ls e e'
    obtain ⟨z', c1, c2⟩ := key j τ ls e e'
    have c3 := h j τ ls e e'
    have c4 : ls.zipIdx.countP (fun x => decide ¬ (FineO C W D f lo' j x.2 τ.box x.1 ∧ FineO C W D f up' j x.2 τ.box x.1)) ≤ ls.zipIdx.countP (fun x => decide ¬ (FineO C W D f lo j x.2 τ.box x.1 ∧ FineO C W D f up j x.2 τ.box x.1)) +
        ls.countP fun l => decide (¬ (τ.box.Site r.x → (l.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x z')) := by
      rw [← count_idx (fun l : LayerView => decide (¬ (τ.box.Site r.x → (l.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x z'))) ls 0]
      refine le_trans (List.countP_mono_left fun x hx hp => ?_) (count_or _ _ _)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hp ⊢
      by_contra no
      push Not at no
      exact hp (imp j x.2 τ.box x.1 no.1 (c2 x hx no.1 no.2))
    calc _ ≤ _ := Nat.mul_le_mul_left _ c4
      _ ≤ _ := by rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add c3 c1
  exact ⟨fin lo (some r) fun j q t l g g' => ⟨g.1, fun s hs => by cases hs; exact g'⟩, fin (some r) up fun j q t l g g' => ⟨fun s hs => by cases hs; exact g', g.2⟩⟩

end

end RangeLIS.Short.Calcul
