import RangeLIS.Short.GroupBoxProg
import RangeLIS.Short.GroupItems

/-!
# Short proof: lem:group-boxes, the corners at the save

`oldT_spec`: "the old ones are read": value and least best site of a pair at the date `u`, from the desk alone, in at most `≲ 1` time.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Box full)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass
open OldRow (Old)

/-- **One question to the desk.** -/
theorem askOld_spec {τ : Type} {E : Old τ} {r0 r1 c0 c1 i0 i1 : ℤ} {F S : Mat} {I : ℤ → τ → (ℤ → ℤ) → Prop} {κ : ℕ} (h : E.Good r0 r1 c0 c1 i0 i1 F S I κ) (hr : r0 ≤ r1) {i z : ℤ} (hi : i0 ≤ i ∧ i ≤ i1) (hz : c0 ≤ z ∧ z ≤ c1) :
    LBest r0 r1 (fun x => F i x + S x z) (askOld E i z).val.2 ∧ (askOld E i z).val.1 = (mx r0 r1 fun x => F i x + S x z) ∧ (askOld E i z).cost ≤ 2 * κ := by
  obtain ⟨s1, s2⟩ := h.start i hi.1 hi.2
  obtain ⟨t1, ⟨⟨t2, t3⟩, t4⟩, -, t5⟩ := Curve.High.ask_spec (E := OldRow.lone (E.live i) (E.start i).val) (bx := OldRow.oneBox r0 r1 c0 c1) (c := ()) (pr := κ) (J := I i) (h.live i hi.1 hi.2) s1 hr hz.1 hz.2
  refine ⟨lbest_iff.2 ⟨⟨t2, t3⟩, fun y hy => t4 y hy⟩, t1, ?_⟩
  have t5 : ((E.live i).ask (E.start i).val z).cost ≤ κ := t5
  unfold askOld; simp only [val_bind, cost_bind, cost_pure]; omega

theorem bestT_spec : ∀ A : List (Option (ℤ × ℤ)), (bestT A).cost = A.length + 1 ∧ ((bestT A).val = none → ∀ a ∈ A, a = none) ∧
    ∀ r, (bestT A).val = some r → some r ∈ A ∧ ∀ a, some a ∈ A → a.1 < r.1 ∨ (a.1 = r.1 ∧ r.2 ≤ a.2)
  | [] => by simp [bestT]
  | x :: X => by
    obtain ⟨h1, h2, h3⟩ := bestT_spec X
    simp only [bestT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    refine ⟨by omega, fun h => ?_, fun r h => ?_⟩
    · cases x <;> cases er : (bestT X).val <;> rw [er] at h <;> simp only [bestV] at h
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        exacts [rfl, h2 er y hy]
      · cases h
      · cases h
      · split_ifs at h
    · cases x with
      | none =>
        have h : (bestT X).val = some r := by cases er : (bestT X).val <;> rw [er] at h <;> simpa [bestV] using h
        obtain ⟨k1, k2⟩ := h3 r h
        exact ⟨List.mem_cons_of_mem _ k1, fun a ha => k2 a (by simpa using ha)⟩
      | some x =>
        cases er : (bestT X).val with
        | none =>
          rw [er] at h; simp only [bestV, Option.some.injEq] at h; subst h
          refine ⟨List.mem_cons_self, fun a ha => ?_⟩
          rcases List.mem_cons.1 ha with ha | ha
          · cases ha; exact Or.inr ⟨rfl, le_rfl⟩
          · cases h2 er _ ha
        | some r' =>
          rw [er] at h; simp only [bestV] at h
          obtain ⟨k1, k2⟩ := h3 r' er
          split_ifs at h with c <;> cases h
          · refine ⟨List.mem_cons_self, fun a ha => ?_⟩
            rcases List.mem_cons.1 ha with ha | ha
            · cases ha; exact Or.inr ⟨rfl, le_rfl⟩
            · have := k2 a ha; omega
          · refine ⟨List.mem_cons_of_mem _ k1, fun a ha => ?_⟩
            rcases List.mem_cons.1 ha with ha | ha
            · cases ha; omega
            · exact k2 a ha

theorem numT_spec : ∀ (ls : List LayerView) (q : ℕ), (numT q ls).val = ls.zipIdx q ∧ (numT q ls).cost = ls.length + 1
  | [], q => by simp [numT]
  | l :: ls, q => by
    obtain ⟨h1, h2⟩ := numT_spec ls (q + 1)
    simp only [numT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, h2, List.length_cons, List.zipIdx_cons]
    exact ⟨trivial, by omega⟩

/-- What one part offers at the save. -/
def Offers (G : Group) (i z : ℤ) (a : Option (ℤ × ℤ)) : Prop := ∀ v ∈ a, (G.h₀ ≤ v.2 ∧ v.2 ≤ G.h₁) ∧ v.1 ≤ G.F i v.2 + G.T v.2 z

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

theorem hterm (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {i : ℤ} (hi : C.fst (f - 1) ≤ i ∧ i ≤ C.i₁) {j : ℕ} {t : TermView} (h : ((X.group f).term j).val = some t) : K.TermOk C W u ω f j t :=
  A.desk.terms f hf.1 hf.2 (hi.1.trans hi.2) j t h

/-- **One layer at the save.** -/
theorem oldLay_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {i z : ℤ} (hi : C.fst (f - 1) ≤ i ∧ i ≤ C.i₁) {j : ℕ} {t : TermView} (h : ((X.group f).term j).val = some t) {ls : List LayerView} (hb : t.body = .high ls)
    (he : t.box.End z) {q : ℕ} {l : LayerView} (hl : ls[q]? = some l) :
    Offers (gAt C W f u) i z (oldLay K f j i z (l, q)).val ∧ (oldLay K f j i z (l, q)).cost ≤ 4 * ω ∧
      ∀ x, (gAt C W f u).SiteOf i z x → t.box.Site x → (l.at_ W (C.slab C.I f) u).Hits (transAt W (C.slab C.I f) u) x z → (oldLay K f j i z (l, q)).val = some ((gAt C W f u).val i z, x) := by
  have g := term_good A hf h
  obtain ⟨g1, -, -, g4, -, -⟩ := g.high ls hb
  have ds := hterm A hf hi h
  unfold Desk.TermOk at ds
  rw [hb] at ds
  have dl := ds q l hl
  have gl := g4 l (List.mem_of_getElem? hl)
  have sep : t.box.X₁ < t.box.C₀ := by have := g.kind; rw [g1] at this; simpa using this
  have ok := (layer_ok A hf gl g.box.1 sep).1
  have bx := box_in A hf h
  have go := gAt_ok A hf A.dates.1 A.dates.2
  unfold oldLay
  by_cases c : l.ps.size = 0
  · rw [if_pos c]
    refine ⟨fun v hv => by simp at hv, by simp, fun x _ _ hh => ?_⟩
    obtain ⟨p, hp⟩ := hh
    have : (1 : ℤ) ≤ (l.ps.size : ℤ) := hp.1.1.trans hp.1.2
    omega
  · rw [if_neg c]
    have W1 : (1 : ℤ) ≤ l.W := by show (1 : ℤ) ≤ (l.ps.size : ℤ); omega
    obtain ⟨⟨I, d1⟩, ⟨I', d2⟩, -⟩ := dl (by omega)
    obtain ⟨p1, p2, p3⟩ := askOld_spec d2 W1 hi he
    obtain ⟨s1, s2, s3⟩ := askOld_spec d1 bx.x hi p1.1
    simp only [val_bind, cost_bind, val_pure, cost_pure]
    set p := (askOld (K.pivot f j q) i z).val.2
    set s := (askOld (K.site f j q) i p).val.2
    have e : (askOld (K.pivot f j q) i z).val.1 = C.F u (f - 1) i s + (l.at_ W (C.slab C.I f) u).fl s p + (l.at_ W (C.slab C.I f) u).sl p z := by
      rw [p2, p1.mx]
      show (mx _ _ fun x => C.F u (f - 1) i x + (l.at_ W (C.slab C.I f) u).fl x p) + _ = _
      rw [s1.mx]
    refine ⟨fun v hv => ?_, by omega, fun x hx sx hh => ?_⟩
    · cases Option.some.inj hv
      refine ⟨⟨bx.x₀.trans s1.1.1, s1.1.2.trans bx.x₁⟩, ?_⟩
      have := ok.offer s p z s1.1 p1.1.1 p1.1.2 he
      show (askOld (K.pivot f j q) i z).val.1 ≤ C.F u (f - 1) i s + transAt W (C.slab C.I f) u s z
      rw [e]; omega
    · obtain ⟨r, hr⟩ : ∃ r, (l.at_ W (C.slab C.I f) u).First (transAt W (C.slab C.I f) u) x z r := by
        obtain ⟨p0, hp0⟩ := hh
        obtain ⟨m, h1, h2⟩ := Int.exists_least_of_bdd (P := fun p => (l.at_ W (C.slab C.I f) u).Contact (transAt W (C.slab C.I f) u) x z p) ⟨1, fun p hp => hp.1.1⟩ ⟨p0, hp0⟩
        exact ⟨m, h1, h2⟩
      obtain ⟨e1, e2, e3⟩ := hit_term (G := gAt C W f u) bx ok go.famF hi he (hx.sub bx.x₀ bx.x₁ sx.1 sx.2) hr
      have ep : p = r := p1.unique e2
      have es : s = x := s1.unique (by rw [ep]; exact e3)
      rw [es]
      congr 2
      rw [p2]
      exact e1.trans (bar_val bx hx sx)

end

end RangeLIS.Short.Grp
