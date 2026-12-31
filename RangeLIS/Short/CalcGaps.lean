import RangeLIS.Short.CalcRound

/-!
# Short proof, thm:calc: the pairs between solved ones

**Paper:** `sec:calc-helper`, "*Points*": "We solve the middle one first and go on with the two halves, all blocks of a depth together."

* `GapOk`: what is known of the pairs between two solved ones after `ψ` rounds; `TurnOk`: the middle pair is solved, the halves go on.
* `Linked`: between two neighbours of the solved list few layers are lost; `Ans`: the answer for a gap; `glue_ok`: two answers and the middle pair are the answer of the whole.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul

open RangeLIS.Steps
open RangeLIS.Curve (Turn kids)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ}

/-- The order of pairs. -/
def Le (p q : ℤ × ℤ) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2
def Way.pair (w : Way) : ℤ × ℤ := (w.i, w.z)

theorem Le.trans {p q r : ℤ × ℤ} (h : Le p q) (h' : Le q r) : Le p r := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem Loss.mono {ψ ψ' : ℕ} {lo up : Option Way} (h : Loss C W X D ψ lo up) (l : ψ ≤ ψ') : Loss C W X D ψ' lo up :=
  fun c hc j σ ls e e' => (h c hc j σ ls e e').trans (Nat.mul_le_mul_right _ l)

variable (C W X D) in
/-- **Pairs between two solved ones.** -/
structure GapOk (ψ : ℕ) (g : Gap) : Prop where
  len : g.len = g.pts.length
  pts : ∀ p ∈ g.pts, (C.fst C.t ≤ p.1 ∧ p.1 ≤ C.i₁) ∧ C.I.d ≤ p.2 ∧ p.2 ≤ C.I.e
  ord : g.pts.Pairwise Le
  lo : ∀ w ∈ g.lo, WayOk C W X D w ∧ ∀ p ∈ g.pts, Le w.pair p
  up : ∀ w ∈ g.up, WayOk C W X D w ∧ ∀ p ∈ g.pts, Le p w.pair
  loss : Loss C W X D ψ g.lo g.up

/-- The order of the gaps of one depth. -/
def Gap.Before (g g' : Gap) : Prop := (∀ p ∈ g.pts, ∀ q ∈ g'.pts, Le p q) ∧ ∃ v ∈ g.up, ∃ w ∈ g'.lo, Le v.pair w.pair

variable (C W X u D) in
/-- **A right turn.** -/
def TurnOk (ψ : ℕ) (g : Gap) (t : Turn Gap (List (Way × ℤ)) (Way × ℤ)) : Prop :=
  (g.pts = [] ∧ t = .done []) ∨ ∃ l x r a, g.pts = l ++ x :: r ∧ l.length = g.len / 2 ∧ Solved C W X u D ψ ⟨x.1, x.2, g.lo, g.up⟩ a ∧
    t = .split ⟨g.lo, some a.1, l, g.len / 2⟩ ⟨some a.1, g.up, r, g.len - g.len / 2 - 1⟩ a

variable {ψ : ℕ}

theorem Solved.pair {m : Mid} {a : Way × ℤ} (h : Solved C W X u D ψ m a) : a.1.pair = (m.i, m.z) := Prod.ext h.same.1 h.same.2

theorem cut_order {l r : List (ℤ × ℤ)} {x : ℤ × ℤ} (h : (l ++ x :: r).Pairwise Le) : (l.Pairwise Le ∧ r.Pairwise Le) ∧ (∀ p ∈ l, Le p x) ∧ ∀ p ∈ r, Le x p := by
  rw [List.pairwise_append, List.pairwise_cons] at h
  exact ⟨⟨h.1, h.2.1.2⟩, fun p hp => h.2.2 p hp x List.mem_cons_self, h.2.1.1⟩

/-- **The halves are right gaps**, and shorter. -/
theorem halves_ok {g : Gap} (h : GapOk C W X D ψ g) {l r : List (ℤ × ℤ)} {x : ℤ × ℤ} {a : Way × ℤ} (e : g.pts = l ++ x :: r) (el : l.length = g.len / 2) (s : Solved C W X u D ψ ⟨x.1, x.2, g.lo, g.up⟩ a) :
    GapOk C W X D (ψ + 1) ⟨g.lo, some a.1, l, g.len / 2⟩ ∧ GapOk C W X D (ψ + 1) ⟨some a.1, g.up, r, g.len - g.len / 2 - 1⟩ := by
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := cut_order (e ▸ h.ord)
  have ml : ∀ p ∈ l, p ∈ g.pts := fun p hp => by rw [e]; exact List.mem_append_left _ hp
  have mr : ∀ p ∈ r, p ∈ g.pts := fun p hp => by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
  have sp : a.1.pair = x := s.pair
  refine ⟨⟨el.symm, fun p hp => h.pts p (ml p hp), o1, fun w hw => ⟨(h.lo w hw).1, fun p hp => (h.lo w hw).2 p (ml p hp)⟩, fun w hw => ?_, s.low⟩,
    ⟨?_, fun p hp => h.pts p (mr p hp), o2, fun w hw => ?_, fun w hw => ⟨(h.up w hw).1, fun p hp => (h.up w hw).2 p (mr p hp)⟩, s.high⟩⟩
  · cases hw; exact ⟨s.way, fun p hp => by rw [sp]; exact o3 p hp⟩
  · have := h.len; rw [e, List.length_append, List.length_cons] at this; show g.len - g.len / 2 - 1 = r.length; omega
  · cases hw; exact ⟨s.way, fun p hp => by rw [sp]; exact o4 p hp⟩

/-- **The order passes to the halves.** -/
theorem halves_before {g : Gap} (h : GapOk C W X D ψ g) {l r : List (ℤ × ℤ)} {x : ℤ × ℤ} {a : Way × ℤ} (e : g.pts = l ++ x :: r) (s : Solved C W X u D ψ ⟨x.1, x.2, g.lo, g.up⟩ a) {k k' : ℕ} :
    let y : Gap := ⟨g.lo, some a.1, l, k⟩
    let z : Gap := ⟨some a.1, g.up, r, k'⟩
    y.Before z ∧ (∀ v : Gap, v.Before g → v.Before y ∧ v.Before z) ∧ ∀ v : Gap, g.Before v → y.Before v ∧ z.Before v := by
  obtain ⟨-, o3, o4⟩ := cut_order (e ▸ h.ord)
  have ml : ∀ p ∈ l, p ∈ g.pts := fun p hp => by rw [e]; exact List.mem_append_left _ hp
  have mr : ∀ p ∈ r, p ∈ g.pts := fun p hp => by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
  have mx : x ∈ g.pts := by rw [e]; simp
  have sp : a.1.pair = x := s.pair
  refine ⟨⟨fun p hp q hq => (o3 p hp).trans (o4 q hq), a.1, rfl, a.1, rfl, le_rfl, le_rfl⟩, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨v1, w, hw, w', hw', v2⟩ := hv
    exact ⟨⟨fun p hp q hq => v1 p hp q (ml q hq), w, hw, w', hw', v2⟩, fun p hp q hq => v1 p hp q (mr q hq), w, hw, a.1, rfl, v2.trans (by rw [sp]; exact (h.lo w' hw').2 x mx)⟩
  · obtain ⟨v1, w, hw, w', hw', v2⟩ := hv
    exact ⟨⟨fun p hp q hq => v1 p (ml p hp) q hq, a.1, rfl, w', hw', Le.trans (by rw [sp]; exact (h.up w hw).2 x mx) v2⟩, fun p hp q hq => v1 p (mr p hp) q hq, w, hw, w', hw', v2⟩

/-! ### Answers -/

variable (C W X D) in
/-- **Few layers are lost between neighbours** of the list `lo, ws, up`. -/
def Linked (ψ : ℕ) : Option Way → List Way → Option Way → Prop
  | lo, [], up => Loss C W X D ψ lo up
  | lo, w :: ws, up => Loss C W X D ψ lo (some w) ∧ Linked ψ (some w) ws up

theorem Linked.append {w : Way} {r : List Way} {up : Option Way} : ∀ {l : List Way} {lo : Option Way}, Linked C W X D ψ lo l (some w) → Linked C W X D ψ (some w) r up → Linked C W X D ψ lo (l ++ w :: r) up
  | [], _, h, h' => ⟨h, h'⟩
  | _ :: _, _, h, h' => ⟨h.1, h.2.append h'⟩

variable (C W X u D) in
/-- **The answer for a gap.** -/
structure Ans (Ψ : ℕ) (g : Gap) (A : List (Way × ℤ)) : Prop where
  same : A.map (fun a => a.1.pair) = g.pts
  right : ∀ a ∈ A, WayOk C W X D a.1 ∧ a.2 = C.F D C.t a.1.i a.1.z - C.F u C.t a.1.i a.1.z
  link : Linked C W X D Ψ g.lo (A.map Prod.fst) g.up

theorem fits_ok {Ψ : ℕ} (hΨ : ψ < Ψ) {g : Gap} (h : GapOk C W X D ψ g) {t : Turn Gap (List (Way × ℤ)) (Way × ℤ)} (ht : TurnOk C W X u D ψ g t) :
    RangeLIS.Curve.Fits (Ans C W X u D Ψ) (fun w b b' => appendL b (w :: b')) g t := by
  obtain ⟨e, rfl⟩ | ⟨l, x, r, a, e, el, s, rfl⟩ := ht
  · exact ⟨by rw [e]; rfl, by simp, h.loss.mono (by omega)⟩
  · intro A A' hA hA'
    rw [val_appendL]
    refine ⟨?_, fun y hy => ?_, ?_⟩
    · rw [List.map_append, List.map_cons, hA.same, hA'.same, e, s.pair]
    · rcases List.mem_append.1 hy with hy | hy
      · exact hA.right y hy
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨s.way, by rw [s.val, s.same.1, s.same.2]⟩
        · exact hA'.right y hy
    · rw [List.map_append, List.map_cons]; exact hA.link.append hA'.link

end

end RangeLIS.Short.Calcul
