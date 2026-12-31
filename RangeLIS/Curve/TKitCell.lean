import RangeLIS.Curve.TClock
import RangeLIS.Curve.TEdges
import RangeLIS.Curve.TLink
import RangeLIS.PaperText.ETermsB

/-!
# A high cell of the induction as T3 sees it (`HighTerm` → `HighCell`)

**Paper:** `lem:endpoints`.

"At either the birth or the retirement of a high cell one can prepare … a raw restricted solver for that endpoint `v`"; the screens of `A_s - A_v`, `C_s - C_v` are those of (10).
* `legScreen`: the screen of a leg between any two dates; an empty layer is never asked anything.
* `HighTerm.cell`: from the solvers `TermKit.stay` at one end `v` of the life to any date `s` of the life: `HighCell`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price lg)

/-- The change of a leg from the date `v` to `s`, in any order of the dates. -/
def legScreen (l : StandLayer) (E : Adopted) (v s : ℕ) : Screen := if l.p₀ ≤ l.p₁ then E.between v s else calmScreen

theorem calm_good {S : Shape} {D : Mat} {κ φ ρ : ℕ} (hS : ∀ p j, ¬ S.Feas p j) (hκ : 1 ≤ κ) : calmScreen.Good S D κ φ ρ := by
  constructor
  · intro L hL _
    have : L = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => hS _ _ (hL x hx)
    subst this
    refine ⟨rfl, ?_⟩
    show 1 ≤ κ * (0 + 1) + ρ; omega
  · intro L hL _
    have : L = [] := List.eq_nil_iff_forall_not_mem.2 fun b hb => by
      have := hL b hb
      exact hS b.r₁ b.c₁ (this.2 _ _ ⟨⟨le_rfl, this.1.1⟩, le_rfl, this.1.2⟩)
    subst this
    refine ⟨.nil, Nat.zero_le _, ?_⟩
    show 1 ≤ κ * (0 + 1) + ρ; omega

theorem masks_neg {S : Shape} {k : ℕ} {D : Mat} (h : Masks S k D) : ∀ {D' : Mat}, (∀ p j, D' p j = -D p j) → Masks S k D' := by
  induction h with
  | zero h => exact fun e => .zero fun p j f => by rw [e, h p j f, neg_zero]
  | step _ s ih =>
    intro D' e
    refine .step (ih fun _ _ => rfl) ?_
    obtain ⟨A, h | h⟩ := s
    · exact ⟨A, .inr ⟨h.sub, h.box, fun p j a => by rw [e, h.gain p j a]; ring, fun p j f a => by rw [e, h.same p j f a]⟩⟩
    · exact ⟨A, .inl ⟨h.sub, h.box, fun p j a => by rw [e, h.gain p j a]; ring, fun p j f a => by rw [e, h.same p j f a]⟩⟩

section standing
variable {z : Box} {E : List StandLayer} {T : ℕ → Mat} {A C : StandLayer → ℕ → Mat} {ht : StandLayer → ℤ → ℤ} {ev : ℕ → ℕ} {at_ : StandLayer → ℕ → ℕ} {birth now n κ φ Pa H η : ℕ} {Λ : ℤ} {P₁ : Price}

/-- (10) for the first leg, also of an empty layer. -/
theorem Standing.first_screen (h₁ : AcrossGood P₁) (h : Standing z E T A C ht ev at_ birth now n κ φ Pa H η Λ) {l : StandLayer} (hl : l ∈ E) {v s : ℕ} (hv : birth ≤ v ∧ v ≤ now) (hs : birth ≤ s ∧ s ≤ now) : let k := evs ev (min v s) (max v s)
    (legScreen l l.A v s).Good (full z.r₁ z.r₂ l.p₀ l.p₁) (fun x p => A l s x p - A l v x p) (P₁.unit n κ + 1) ((φ + 2) * k) (P₁.unit n κ * (Pa + k)) := by
  obtain ⟨-, z1, z2, z3, z4⟩ := h.some
  obtain ⟨⟨-, x2, x3⟩, -⟩ := h.axes l hl
  obtain ⟨e, a, -⟩ := h.legs l hl
  unfold legScreen
  split_ifs with c
  · exact (h₁ n κ φ Pa H now _ _ _ _ l.A (A l) ev (at_ l) z1 z3 c x2 a v s (e ▸ hv.1) hv.2 (e ▸ hs.1) hs.2).mono (Nat.le_succ _) le_rfl
  · exact calm_good (fun p j f => by have := feas_full.1 f; omega) (Nat.le_add_left _ _)

theorem Standing.last_screen (h₁ : AcrossGood P₁) (h : Standing z E T A C ht ev at_ birth now n κ φ Pa H η Λ) {l : StandLayer} (hl : l ∈ E) {v s : ℕ} (hv : birth ≤ v ∧ v ≤ now) (hs : birth ≤ s ∧ s ≤ now) : let k := evs ev (min v s) (max v s)
    (legScreen l l.C v s).Good (full l.p₀ l.p₁ z.c₁ z.c₂) (fun p j => C l s p j - C l v p j) (P₁.unit n κ + 1) ((φ + 2) * k) (P₁.unit n κ * (Pa + k)) := by
  obtain ⟨-, z1, z2, z3, z4⟩ := h.some
  obtain ⟨⟨-, x2, x3⟩, -⟩ := h.axes l hl
  obtain ⟨e, -, a⟩ := h.legs l hl
  unfold legScreen
  split_ifs with c
  · exact (h₁ n κ φ Pa H now _ _ _ _ l.C (C l) ev (at_ l) c x2 z2 z4 a v s (e ▸ hv.1) hv.2 (e ▸ hs.1) hs.2).mono (Nat.le_succ _) le_rfl
  · exact calm_good (fun p j f => by have := feas_full.1 f; omega) (Nat.le_add_left _ _)

/-- Both legs have increasing differences at every date. -/
theorem Standing.legs_rise (h : Standing z E T A C ht ev at_ birth now n κ φ Pa H η Λ) {l : StandLayer} (hl : l ∈ E) {s : ℕ} (hs : birth ≤ s ∧ s ≤ now) : Rising (full z.r₁ z.r₂ l.p₀ l.p₁) (A l s) ∧ Rising (full l.p₀ l.p₁ z.c₁ z.c₂) (C l s) := by
  obtain ⟨e, a, c⟩ := h.legs l hl
  exact ⟨(a.path s s (e ▸ hs.1) le_rfl hs.2).rising.1, (c.path s s (e ▸ hs.1) le_rfl hs.2).rising.1⟩

end standing

/-- A more generous bound on the lengths. -/
theorem Fixed.Good.wider {L : Fixed} {ht : ℤ → ℤ} {x₀ x₁ z₀ z₁ : ℤ} {A C : Mat} {κ κ' n n' : ℕ} (h : L.Good ht x₀ x₁ z₀ z₁ A C κ n) (hκ : κ ≤ κ') (hn : n ≤ n') : L.Good ht x₀ x₁ z₀ z₁ A C κ' n' where
  axis := h.axis
  depth := h.depth.trans (Nat.succ_le_succ (DynLIS.CubeBlock.K3.lg_mono hn))
  lo x h1 h2 := by obtain ⟨a, b, c⟩ := h.lo x h1 h2; exact ⟨a, b, c.trans hκ⟩
  hi j h1 h2 := by obtain ⟨a, b, c⟩ := h.hi j h1 h2; exact ⟨a, b, c.trans hκ⟩
  ask x j l r h1 h2 h3 h4 h5 h6 h7 := by obtain ⟨a, b⟩ := h.ask x j l r h1 h2 h3 h4 h5 h6 h7; exact ⟨a, b.trans hκ⟩

theorem rising_part {S S' : Shape} {M : Mat} (h : Rising S M) (h1 : ∀ p, S'.Row p → S.Row p) (h2 : ∀ p j, S'.Feas p j → S.Feas p j) (h3 : S'.stop ≤ S.stop) : Rising S' M :=
  fun s t j k a b c d e => h s t j k (h1 s a) b (h2 t j c) d (e.trans_le h3)

namespace Ind

open RangeLIS.PaperText.Below (OneEach)

variable {B : ℕ} {N : Num} {K : ℕ} {W : Truth} {I : Place} {M : Meaning} {Y : Depth} {T : TermKit} {D : ℕ} {g : Gen} {C : Term}

/-- The raw scores of a full rectangle have increasing differences at every date. -/
theorem Place.score_rising (hW : W.Ok B) (hI : I.Ok W) (t : ℕ) {r₁ r₂ c₁ c₂ : ℤ} (h : r₂ ≤ c₁) : Rising (full r₁ r₂ c₁ c₂) (I.score W t) := by
  have one : OneEach (I.file W t) := (PaperText.Below.ptsAt_run hW.run hW.one I.g (le_refl t)).1
  refine rising_full.2 fun u v x y h1 h2 h3 h4 h5 h6 => ?_
  have := PaperText.E.tr_monge (P := I.file W t) (fun c hc d hd e => one c hc d hd e) hI.slab.2.1 h2 (h3.trans (h.trans h4)) h5
  unfold Place.score
  exact_mod_cast this

/-- One layer `l.1`, with the number `l.2`, from the end `v` of the life (`side`: the closing date) to the date `s`. -/
def TermKit.endOf (T : TermKit) (C : Term) (side : Bool) (v s : ℕ) (l : StandLayer × ℕ) : EndLayer := ⟨T.stay C l.2 side, legScreen l.1 l.1.A v s, legScreen l.1 l.1.C v s⟩

/-- The same with its meaning. -/
def legOf (Y : Depth) (T : TermKit) (C : Term) (side : Bool) (v s φ ρ : ℕ) (l : StandLayer × ℕ) : Leg := (T.endOf C side v s l, ⟨Y.ht C l.1, Y.A C l.1 v, Y.C C l.1 v, Y.A C l.1 s, Y.C C l.1 s, φ, ρ⟩)

/-- The end `side` of the life of `g`. -/
noncomputable def Place.endAt (W : Truth) (I : Place) (G : History) (g : Gen) (D : ℕ) (side : Bool) : ℕ := if side then I.until_ W G g D else I.date W g.birth

/-- **A high cell of the induction is a high cell of T3**, from both ends of its life. -/
theorem HighTerm.cell {P₁ : Price} (h₁ : AcrossGood P₁) (hW : W.Ok B) (hI : I.Ok W) (h : HighTerm N K W I M Y T D g C) (side : Bool) (hside : side = true → g ∉ M.G.V (I.loc W D)) (hlife : I.date W g.birth ≤ I.until_ W M.G g D) {s n : ℕ}
    (hs : I.Serving W M.G g D s) (hn : W.n ≤ n) : let v := I.endAt W M.G g D side; let k := evs (I.seen W C.dom) (min v s) (max v s)
    HighCell ((T.stand C).zipIdx.map (legOf Y T C side v s ((K + 2) * k) (P₁.unit W.n K * (M.PC C + 1 + k)))) C.dom.r₁ C.dom.r₂ C.dom.c₁ C.dom.c₂ (fun d => I.score W (if d then s else v)) (2 * k) (P₁.unit W.n K + K + 1) n := by
  intro v k
  obtain ⟨H, st⟩ := h.stand
  obtain ⟨mk, -, -, geo⟩ := h.geo
  have hv : I.Serving W M.G g D v := by
    show I.Serving W M.G g D (I.endAt W M.G g D side)
    unfold Place.endAt; cases side
    · exact ⟨le_rfl, hlife⟩
    · exact ⟨hlife, le_rfl⟩
  have k1 : P₁.unit W.n K + 1 ≤ P₁.unit W.n K + K + 1 := by omega
  -- one layer
  have at_ : ∀ l γ, (l, γ) ∈ (T.stand C).zipIdx → (T.stand C)[γ]? = some l := fun l γ hl => List.mk_mem_zipIdx_iff_getElem?.1 hl
  have mem : ∀ l γ, (l, γ) ∈ (T.stand C).zipIdx → l ∈ T.stand C := fun l γ hl => List.mem_of_getElem? (at_ l γ hl)
  have leg : ∀ l γ, (l, γ) ∈ (T.stand C).zipIdx → ((T.stay C γ side).p₀ = l.p₀ ∧ (T.stay C γ side).p₁ = l.p₁) ∧ (T.stay C γ side).Good (Y.ht C l) C.dom.r₁ C.dom.r₂ C.dom.c₁ C.dom.c₂ (Y.A C l v) (Y.C C l v) (P₁.unit W.n K + K + 1) n := fun l γ hl => by
    obtain ⟨a, b⟩ := h.stay γ l (at_ l γ hl) side hside
    exact ⟨a, b.wider (by omega) hn⟩
  have riseA : ∀ l γ, (l, γ) ∈ (T.stand C).zipIdx → ∀ t, I.Serving W M.G g D t → Rising ((T.stay C γ side).shapeA C.dom.r₁ C.dom.r₂) (Y.A C l t) := fun l γ hl t ht => by
    obtain ⟨⟨e0, e1⟩, b⟩ := leg l γ hl
    refine rising_part (st.legs_rise (mem l γ hl) ht).1 (fun _ h => h) (fun p j f => ?_) (by show (T.stay C γ side).p₁ + 1 ≤ l.p₁ + 1; rw [e1])
    have f' : (C.dom.r₁ ≤ p ∧ p < C.dom.r₂ + 1) ∧ ((T.stay C γ side).lo p).val ≤ j ∧ j < (T.stay C γ side).p₁ + 1 := f
    have := (b.lo p f'.1.1 (by omega)).1.1
    rw [e0] at this; rw [e1] at f'
    exact feas_full.2 (by omega)
  have riseC : ∀ l γ, (l, γ) ∈ (T.stand C).zipIdx → ∀ t, I.Serving W M.G g D t → Rising ((T.stay C γ side).shapeC (Y.ht C l) C.dom.c₁ C.dom.c₂) (Y.C C l t) := fun l γ hl t ht => by
    obtain ⟨⟨e0, e1⟩, b⟩ := leg l γ hl
    refine rising_part (st.legs_rise (mem l γ hl) ht).2 (fun p f => ?_) (fun p j f => ?_) le_rfl
    · have f' : (T.stay C γ side).p₀ ≤ p ∧ p < (T.stay C γ side).p₁ + 1 := f
      rw [e0, e1] at f'; exact f'
    · have f' : ((T.stay C γ side).p₀ ≤ p ∧ p < (T.stay C γ side).p₁ + 1) ∧ max C.dom.c₁ (Y.ht C l p) ≤ j ∧ j < C.dom.c₂ + 1 := f
      rw [e0, e1] at f'
      exact feas_full.2 (by have := le_max_left C.dom.c₁ (Y.ht C l p); omega)
  have offer : ∀ l γ, (l, γ) ∈ (T.stand C).zipIdx → ∀ t, I.Serving W M.G g D t → ∀ x j p, C.dom.r₁ ≤ x → x ≤ C.dom.r₂ → C.dom.c₁ ≤ j → j ≤ C.dom.c₂ → (legOf Y T C side v s ((K + 2) * k) (P₁.unit W.n K * (M.PC C + 1 + k)) (l, γ)).May x j p →
      Y.A C l t x p + Y.C C l t p j ≤ I.score W t x j := fun l γ hl t ht x j p x1 x2 j1 j2 hm => by
    obtain ⟨⟨e0, e1⟩, -⟩ := leg l γ hl
    have m1 : (T.stay C γ side).p₀ ≤ p ∧ p ≤ (T.stay C γ side).p₁ := hm.1
    rw [e0, e1] at m1
    exact (st.offer l (mem l γ hl) t x j p ht.1 ht.2 ⟨⟨x1, x2⟩, j1, j2⟩ m1.1 m1.2).1
  refine ⟨by omega, by rw [List.length_map, List.length_zipIdx]; exact st.some.1, fun l' hl' => ?_, fun l' hl' => ?_, fun l' hl' => ?_, fun l' hl' x j p => ?_, fun d => I.score_rising hW hI _ h.apart, fun d x j _ _ _ _ => Int.natCast_nonneg _, fun d x j x1 x2 j1 j2 => ?_, fun L hL ho => ?_⟩
  · obtain ⟨⟨l, γ⟩, hl, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨⟨e0, e1⟩, b⟩ := leg l γ hl
    obtain ⟨-, mk1, -, mk2⟩ := geo γ l (at_ l γ hl)
    refine ⟨b, ?_, ?_, riseA l γ hl s hs, riseC l γ hl s hs, offer l γ hl s hs⟩
    · show Screen.Good _ (full _ _ (T.stay C γ side).p₀ (T.stay C γ side).p₁) _ _ _ _
      rw [e0, e1]
      refine ((st.first_screen h₁ (mem l γ hl) hv hs).cut le_rfl le_rfl le_rfl le_rfl k1 le_rfl).congr fun x p f => ?_
      obtain ⟨⟨f1, f2⟩, f3, f4⟩ := feas_full.1 f
      show (if x ≤ Y.ht C l p then _ else _) = _
      split_ifs with c
      · rfl
      · rw [(mk1 p f3 f4).2.2.1] at c
        show 0 = Y.A C l s x p - Y.A C l v x p
        rw [(mk2 s hs).1 x p f1 f2 f3 f4, (mk2 v hv).1 x p f1 f2 f3 f4]
        unfold legFirst; rw [if_neg c, if_neg c, sub_self]
    · show Screen.Good _ (full (T.stay C γ side).p₀ (T.stay C γ side).p₁ _ _) _ _ _ _
      rw [e0, e1]
      refine ((st.last_screen h₁ (mem l γ hl) hv hs).cut le_rfl le_rfl le_rfl le_rfl k1 le_rfl).congr fun p j f => ?_
      obtain ⟨⟨f1, f2⟩, f3, f4⟩ := feas_full.1 f
      show (if Y.ht C l p ≤ j then _ else _) = _
      split_ifs with c
      · rfl
      · rw [(mk1 p f1 f2).2.2.1] at c
        show 0 = Y.C C l s p j - Y.C C l v p j
        rw [(mk2 s hs).2 p j f1 f2 f3 f4, (mk2 v hv).2 p j f1 f2 f3 f4]
        unfold legSecond; rw [if_neg c, if_neg c, sub_self]
  · obtain ⟨⟨l, γ⟩, hl, rfl⟩ := List.mem_map.1 hl'; exact riseA l γ hl v hv
  · obtain ⟨⟨l, γ⟩, hl, rfl⟩ := List.mem_map.1 hl'; exact riseC l γ hl v hv
  · obtain ⟨⟨l, γ⟩, hl, rfl⟩ := List.mem_map.1 hl'; exact offer l γ hl v hv x j p
  · classical
    have hz : C.dom.Has x j := ⟨⟨x1, x2⟩, j1, j2⟩
    have ht : I.Serving W M.G g D (if d then s else v) := by split_ifs; exacts [hs, hv]
    let Q : StandLayer → Prop := fun l => ∃ p, (l.p₀ ≤ p ∧ p ≤ l.p₁) ∧ (x ≤ Y.ht C l p ∧ Y.ht C l p ≤ j) ∧ Y.A C l (if d then s else v) x p + Y.C C l (if d then s else v) p j = I.score W (if d then s else v) x j
    have key := st.few ht.1 ht.2 hz (Q := Q) fun l _ hc => hc
    rw [card_get fun l => ¬ Q l] at key
    rw [card_get fun l : Leg => ¬ ∃ p, (l.on d).Hit (I.score W (if d then s else v)) x j p, List.countP_map, List.length_map, List.length_zipIdx]
    refine (Nat.mul_le_mul_left _ ?_).trans key
    have e1 : (T.stand C).countP (fun l => decide (¬ Q l)) = (T.stand C).zipIdx.countP fun l => decide (¬ Q l.1) := by
      conv_lhs => rw [← List.zipIdx_map_fst 0 (T.stand C), List.countP_map]
      rfl
    rw [e1]
    refine List.countP_mono_left fun ⟨l, γ⟩ hl hn => ?_
    rw [Function.comp, decide_eq_true_eq] at hn
    refine decide_eq_true fun ⟨p, p1, p2, p3⟩ => hn ?_
    obtain ⟨⟨e0, e1⟩, -⟩ := leg l γ hl
    rw [← e0, ← e1] at p1
    cases d
    · exact ⟨p, ⟨p1, p2⟩, p3⟩
    · exact ⟨p, ⟨p1, p2⟩, p3⟩
  · have ms : Masks (full C.dom.r₁ C.dom.r₂ C.dom.c₁ C.dom.c₂) k fun x j => I.score W s x j - I.score W v x j := by
      rcases le_total v s with c | c
      · have := st.masks v s hv.1 c hs.2
        rwa [show evs (I.seen W C.dom) v s = k by show _ = evs _ (min v s) (max v s); rw [min_eq_left c, max_eq_right c]] at this
      · have := (st.masks s v hs.1 c hv.2)
        rw [show evs (I.seen W C.dom) s v = k by show _ = evs _ (min v s) (max v s); rw [min_eq_right c, max_eq_left c]] at this
        exact masks_neg this fun x j => by ring
    have := ms.nonflat ho fun b hb => (hL b hb).1
    rw [List.countP_eq_length.2 fun b hb => by simpa using (hL b hb).2] at this
    exact this

end Ind
end RangeLIS.Curve
