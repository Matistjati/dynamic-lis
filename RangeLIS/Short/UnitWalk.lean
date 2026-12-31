import RangeLIS.Short.UnitTurn2

/-!
# Short proof, units, part 9: the walks through the height tree

**Paper:** `sec:periods`, procedures *Event* and *Save*.

`upT A τ T`: the tree of the program for the tree `T` of the clock.  **`event_walk`**, **`finish_walk`**: the program walks along one path, or through the units with an event in the period, and has then the tree of the clock; the names it reports are those of the new terms (`Names`).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {b u t τ D D' ω K : ℕ} {W : Truth} {G : Given} {A : Makers} {P P' : Part} {fin : Prop} {v : Ev} {d e : ℤ} {T : Tree}

def upT (A : Makers) (τ : ℕ) : Tree → UTree A
  | .leaf P => .leaf (upOf A P τ)
  | .cross P lo hi => .cross (upOf A P τ) (upT A τ lo) (upT A τ hi)

theorem Fit.sub (h : Fit u W G τ D fin P) : Sub P.G.I G.I := ⟨h.same.2.2, h.inside.1, h.inside.2.2⟩

/-- The new terms of a unit are new terms of the group. -/
theorem Turn.up {U U' : UPart A} {ev : Prop} {js : List ℕ} {Dom : ℤ → ℤ → Prop} {src : List PaperText.Below.Pt} {i₀ : ℤ} {κ φ ρ : ℕ} (h : Turn (New W P.G.I t ev) U U' js) (V : U'.view.Good W P.G.I t D ω κ φ ρ fin Dom src i₀) (s : Sub P.G.I G.I) :
    Turn (New W G.I t ev) U U' js := by
  have key : ∀ i σ, (U'.view.term i).val = some σ → New W P.G.I t ev σ → New W G.I t ev σ := fun i σ q n => by
    have g := (V.term i).2.2 σ q
    refine ⟨n.1.widen s g.box.1 ?_, n.2⟩
    have k := g.kind
    split_ifs at k
    · exact k.2.le
    · exact k.le.trans g.box.2
  refine ⟨h.nodup, h.key, fun q i σ w => ?_, fun q i σ w => ?_⟩
  · have := h.same q i σ w
    split_ifs at this ⊢
    · exact ⟨key i σ w this.1, this.2⟩
    · exact this
  · exact ⟨(h.other q i σ w).1, key i σ w (h.other q i σ w).2⟩

/-- Where the names of a unit lie. -/
structure KeyOk (n : ℕ) (P : Part) (d e : ℤ) : Prop where
  num : P.G.sd.n = n
  high : (((if P.kind = .cross then P.G.mid else P.G.I.d).toNat : ℕ) : ℤ) = if P.kind = .cross then (d + e + 1) / 2 else d
  range : 0 ≤ d ∧ d ≤ e ∧ e ≤ n

def Part.key (P : Part) : ℕ := (if P.kind = .cross then P.G.mid else P.G.I.d).toNat

theorem Tree.Ok.keys (hG : Real W G) : (∀ {P : Part}, (Tree.leaf P).Ok u W G τ D fin d e → KeyOk W.n P d e ∧ P.kind = .leaf) ∧ ∀ {P : Part} {lo hi : Tree}, (Tree.cross P lo hi).Ok u W G τ D fin d e → KeyOk W.n P d e ∧ P.kind = .cross := by
  have lab := hG.place.labels
  constructor
  · rintro P ⟨r, f, x, y⟩
    have i := f.inside
    refine ⟨⟨by rw [f.same.2.1, hG.seed]; rfl, ?_, by omega⟩, x.1⟩
    rw [x.1]; simp; omega
  · rintro P lo hi ⟨r, f, x, y, -⟩
    have i := f.inside
    refine ⟨⟨by rw [f.same.2.1, hG.seed]; rfl, ?_, by omega⟩, x.1⟩
    rw [x.1, x.2.2.2]; simp; omega

theorem KeyOk.le {n : ℕ} (h : KeyOk n P d e) : P.key ≤ n ∧ ((upOf A P τ).key = P.key ∧ (upOf A P τ).G.sd.n = n ∧ (upOf A P τ).kind = P.kind) := by
  obtain ⟨g1, g2, -⟩ := upOf_same (A := A) (P := P) (τ := τ)
  refine ⟨?_, up_key P τ, by rw [g1, h.num], g2⟩
  have a := h.high; have r := h.range
  unfold Part.key
  split_ifs at a ⊢ <;> omega

theorem KeyOk.cross {n : ℕ} (h : KeyOk n P d e) (hk : P.kind = .cross) : (P.key : ℤ) = (d + e + 1) / 2 := by
  have a := h.high; rw [if_pos hk, if_pos hk] at a; unfold Part.key; rw [if_pos hk]; exact a
theorem KeyOk.leaf {n : ℕ} (h : KeyOk n P d e) (hk : P.kind = .leaf) : (P.key : ℤ) = d := by
  have hk' : ¬ P.kind = .cross := by rw [hk]; simp
  have a := h.high; rw [if_neg hk', if_neg hk'] at a; unfold Part.key; rw [if_neg hk']; exact a

/-- **One unit of the walk.** -/
theorem unit_walk (hW : W.Ok b) {ev : Prop} {js : List ℕ} (h : Turn (New W P.G.I t ev) (upOf A P τ) (upOf A P' t) js) (hG : P'.G = P.G) (f : Fit u W G t D fin P') (F : Fine A W P' t D ω K) (hω : 1 ≤ ω) (hK : 1 ≤ K) (k : KeyOk W.n P d e) :
    ∃ js', (∀ acc, ((upOf A P' t).namesT js acc).val = js' ++ acc) ∧ Names (New W G.I t ev) (One W.n (decide (P.kind = .cross)) P.key) (upOf A P τ).look (upOf A P' t).look js' := by
  obtain ⟨k1, k2, k3, k4⟩ := k.le (A := A) (τ := τ)
  have V := unit_view hW f F.served hω hK
  rw [hG] at V
  have T := h.up V (by rw [← hG]; exact f.sub)
  have N := T.names (by rw [k2, k3]; exact k1)
  rw [k2, k3, k4] at N
  exact ⟨_, fun acc => namesT_val _ js acc, N⟩

variable {Q : TermView → Prop} {a a' x x' y y' : ℕ → TermView → Prop} {ja jx jy : List ℕ}

/-- A crossing and the units below it. -/
theorem cross_names {n : ℕ} (k : KeyOk n P d e) (hk : P.kind = .cross) (hd : d + 1 < e) (h1 : Names Q (One n (decide (P.kind = .cross)) P.key) a a' ja) (h2 : Names Q (Reg n d ((d + e + 1) / 2 - 1)) x x' jx) (h3 : Names Q (Reg n ((d + e + 1) / 2) e) y y' jy) :
    Names Q (Reg n d e) (fun j σ => a j σ ∨ x j σ ∨ y j σ) (fun j σ => a' j σ ∨ x' j σ ∨ y' j σ) (jy ++ (jx ++ ja)) := by
  have hh := k.cross hk
  rw [show decide (P.kind = .cross) = true by simp [hk]] at h1
  have ap := fun j => reg_apart (n := n) (h := P.key) (d := d) (e := e) (j := j)
  rw [hh] at ap
  have one := h1.both h2 (R := fun j => One n true P.key j ∨ Reg n d ((d + e + 1) / 2 - 1) j) (fun j => (ap j).1) (fun _ => Or.inl) fun _ => Or.inr
  refine (one.both h3 (R := Reg n d e) (fun j q => q.elim (ap j).2.1 (ap j).2.2) (fun j q => ?_) fun j q => q.mono (by omega) le_rfl).iff (fun j σ => or_assoc.symm) fun j σ => or_assoc.symm
  rcases q with q | q
  · exact q.reg (by omega) (by omega) fun _ => by omega
  · exact q.mono le_rfl (by omega)

theorem leaf_reg {n : ℕ} (k : KeyOk n P d e) (hk : P.kind = .leaf) (j : ℕ) (q : One n (decide (P.kind = .cross)) P.key j) : Reg n d e j := by
  have hh := k.leaf hk; have r := k.range
  exact q.reg (by omega) (by omega) fun w => by rw [hk] at w; simp at w

/-- All names lie on the heights of the tree. -/
theorem look_reg (hG : Real W G) : ∀ {T : Tree} {d e : ℤ}, T.Ok u W G τ D fin d e → ∀ j σ, (upT A t T).look j σ → Reg W.n d e j
  | .leaf P, d, e, h, j, σ, q => by
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).1 h
    obtain ⟨k1, k2, k3, k4⟩ := k.le (A := A) (τ := t)
    have := (look_one (U := upOf A P t) (by rw [k2, k3]; exact k1) j).2 σ q
    rw [k2, k3, k4] at this
    exact leaf_reg k hk j this
  | .cross P lo hi, d, e, h, j, σ, q => by
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).2 h
    obtain ⟨k1, k2, k3, k4⟩ := k.le (A := A) (τ := t)
    obtain ⟨r, f, x, y, a, a'⟩ := h
    have hh := k.cross hk
    rcases q with q | q | q
    · have := (look_one (U := upOf A P t) (by rw [k2, k3]; exact k1) j).2 σ q
      rw [k2, k3, k4] at this
      exact this.reg (by omega) (by omega) fun _ => by omega
    · exact (look_reg hG a j σ q).mono le_rfl (by omega)
    · exact (look_reg hG a' j σ q).mono (by omega) le_rfl

/-- **Event.** -/
theorem event_walk (hW : W.Ok b) (hG : Real W G) (h1 : D < D') (h2 : D' ≤ W.es.length) (hv : G.I.dated W D D' = [(D', v)]) (hω : 1 ≤ ω) (hK : 1 ≤ K) : ∀ {T : Tree} {d e : ℤ} (acc : List ℕ), T.Ok u W G τ D False d e →
    (∀ P ∈ (T.event (paper u) τ D' v).parts, Fine A W P τ D' ω K) →
    ∃ js, ((upT A τ T).eventT (paper u) τ D' v acc).val = (upT A τ (T.event (paper u) τ D' v), js ++ acc) ∧ Names (New W G.I τ True) (Reg W.n d e) (upT A τ T).look (upT A τ (T.event (paper u) τ D' v)).look js := by
  have hear : ∀ P : Part, (upOf A P τ).Hears v ↔ P.Hears v := fun P => by unfold UPart.Hears Part.Hears; rw [(upOf_same (A := A) (P := P) (τ := τ)).1]
  have unit : ∀ {P : Part} {d e : ℤ}, Fit u W G τ D False P → KeyOk W.n P d e → P.Hears v → Fine A W (P.event (paper u) τ D' v) τ D' ω K → ∃ js', (∀ acc, ((upOf A (P.event (paper u) τ D' v) τ).namesT ((upOf A P τ).eventT (paper u) τ D' v).val.2 acc).val = js' ++ acc) ∧
      Names (New W G.I τ True) (One W.n (decide (P.kind = .cross)) P.key) (upOf A P τ).look (upOf A (P.event (paper u) τ D' v) τ).look js' ∧ ((upOf A P τ).eventT (paper u) τ D' v).val.1 = upOf A (P.event (paper u) τ D' v) τ := by
    intro P d e f k q F
    have hv' : P.G.I.dated W D D' = [(D', v)] := by rw [f.dated, hv]; simp [q]
    obtain ⟨js, n1, n2⟩ := unit_walk hW (event_turn hW f h1 h2 hv' F) (keep_event _ _).1 (f.event hW h1 h2 hv') F hω hK k
    exact ⟨js, n1, n2, event_val hW f h1 h2 hv'⟩
  intro T
  induction T with
  | leaf P =>
    intro d e acc h H
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).1 h
    have h₀ := h
    obtain ⟨r, f, -⟩ := h
    unfold Tree.event at H ⊢
    unfold upT UTree.eventT
    by_cases q : P.Hears v
    · rw [ite_eq_left q] at H ⊢
      obtain ⟨js, n1, n2, n3⟩ := unit f k q (H _ (List.mem_singleton_self _))
      refine ⟨js, ?_, n2.wider (leaf_reg k hk)⟩
      rw [val_bind, ite_eq_left ((hear P).2 q)]
      simp only [val_bind, val_pure, n3, n1]
    · rw [ite_eq_right q]
      refine ⟨[], ?_, Names.same (look_reg (T := .leaf P) hG h₀)⟩
      rw [val_bind, ite_eq_right (fun w => q ((hear P).1 w))]; rfl
  | cross P lo hi ih ih' =>
    intro d e acc h H
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).2 h
    have h₀ := h
    obtain ⟨r, f, x, y, a, a'⟩ := h
    unfold Tree.event at H ⊢
    unfold upT UTree.eventT
    by_cases q : P.Hears v
    · rw [ite_eq_left q] at H ⊢
      obtain ⟨js, n1, n2, n3⟩ := unit f k q (H _ List.mem_cons_self)
      obtain ⟨js₁, m1, m2⟩ := ih (js ++ acc) a fun V hV => H V (List.mem_cons_of_mem _ (List.mem_append_left _ hV))
      obtain ⟨js₂, l1, l2⟩ := ih' (js₁ ++ (js ++ acc)) a' fun V hV => H V (List.mem_cons_of_mem _ (List.mem_append_right _ hV))
      refine ⟨js₂ ++ (js₁ ++ js), ?_, cross_names k hk y.1 n2 m2 l2⟩
      rw [val_bind, ite_eq_left ((hear P).2 q)]
      simp only [val_bind, val_pure, n3, n1, m1, l1, List.append_assoc]
    · rw [ite_eq_right q]
      refine ⟨[], ?_, Names.same (look_reg hG h₀)⟩
      rw [val_bind, ite_eq_right (fun w => q ((hear P).1 w))]; rfl

end RangeLIS.Short.Clock
