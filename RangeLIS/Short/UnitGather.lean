import RangeLIS.Short.UnitRenew

/-!
# Short proof, units, part 12: reading the terms of the group

**`term_look`**: the program `termT` finds the term with a name.  **`gather_val`**, **`gather_cost`**: the lists of the group (all terms, the terms with an end, with a site, the marked terms) from the lists of the units.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.Curve.Ind (Place Truth)

variable {b u t τ D ω K : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {fin : Prop} {d e : ℤ} {T : Tree}

/-! ### One term -/

theorem name_of (n j : ℕ) : j = nameOf n (decide (j / 2 % 2 = 1)) (decide (j % 2 = 1)) (j / 4 % (n + 1)) (j / 4 / (n + 1)) := by
  unfold nameOf
  have a := Nat.div_add_mod' (j / 4) (n + 1)
  have c1 : (decide (j / 2 % 2 = 1)).toNat = j / 2 % 2 := by rcases Nat.mod_two_eq_zero_or_one (j / 2) with q | q <;> simp [q]
  have c2 : (decide (j % 2 = 1)).toNat = j % 2 := by rcases Nat.mod_two_eq_zero_or_one j with q | q <;> simp [q]
  rw [c1, c2, a]; omega

/-- The terms of one unit, by the parts of the name. -/
theorem unit_look {n : ℕ} (k : KeyOk n P d e) (j : ℕ) (σ : TermView) : (upOf A P τ).look j σ ↔ One n (decide (P.kind = .cross)) P.key j ∧ (upOf A P τ).sus = decide (j % 2 = 1) ∧ ((upOf A P τ).view.term (j / 4 / (n + 1))).val = some σ := by
  obtain ⟨k1, k2, k3, k4⟩ := k.le (A := A) (τ := τ)
  constructor
  · rintro ⟨i, rfl, q⟩
    have o := name_parts (n := n) (c := decide (P.kind = .cross)) (s := (upOf A P τ).sus) (i := i) k1
    have e : (upOf A P τ).name i = nameOf n (decide (P.kind = .cross)) (upOf A P τ).sus P.key i := by unfold UPart.name; rw [k2, k3, k4]
    rw [e]
    refine ⟨⟨o.1, o.2.1⟩, ?_, by rw [o.2.2.2]; exact q⟩
    rw [o.2.2.1]; cases (upOf A P τ).sus <;> rfl
  · rintro ⟨o, s, q⟩
    refine ⟨_, ?_, q⟩
    unfold UPart.name
    rw [k2, k3, k4, s]
    have c : decide (P.kind = .cross) = decide (j / 2 % 2 = 1) := by rw [o.2]; cases decide (P.kind = .cross) <;> rfl
    rw [c, ← o.1]
    exact name_of n j

/-- What `termT` returns when it has found the unit. -/
def pick (s : Bool) (i : ℕ) (U : Option (UPart A)) : Option TermView := match U with
  | some U => if U.sus = s then (U.view.term i).val else none
  | none => none

theorem termT_val (n : ℕ) (t : UTree A) (j : ℕ) : (t.termT n j).val = pick (decide (j % 2 = 1)) (j / 4 / (n + 1)) (t.findT (decide (j / 2 % 2 = 1)) (j / 4 % (n + 1))).val := by
  unfold UTree.termT
  rw [val_bind]
  cases (t.findT (decide (j / 2 % 2 = 1)) (j / 4 % (n + 1))).val with
  | none => rfl
  | some U => show (if _ then _ else _ : Steps _).val = _; rw [val_ite]; rfl

theorem pick_look {n : ℕ} (k : KeyOk n P d e) {j : ℕ} (o : One n (decide (P.kind = .cross)) P.key j) (σ : TermView) : pick (decide (j % 2 = 1)) (j / 4 / (n + 1)) (some (upOf A P τ)) = some σ ↔ (upOf A P τ).look j σ := by
  rw [unit_look k]
  unfold pick
  by_cases s : (upOf A P τ).sus = decide (j % 2 = 1)
  · dsimp only; rw [ite_eq_left s]; exact ⟨fun q => ⟨o, s, q⟩, fun q => q.2.2⟩
  · dsimp only; rw [ite_eq_right s]; exact ⟨fun q => (by cases q), fun q => (s q.2.1).elim⟩

theorem find_look (hG : Real W G) (j : ℕ) (σ : TermView) : ∀ {T : Tree} {d e : ℤ}, T.Ok u W G τ D fin d e →
    (pick (decide (j % 2 = 1)) (j / 4 / (W.n + 1)) ((upT A t T).findT (decide (j / 2 % 2 = 1)) (j / 4 % (W.n + 1))).val = some σ ↔ (upT A t T).look j σ)
  | .leaf P, d, e, h => by
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).1 h
    obtain ⟨k1, k2, k3, k4⟩ := k.le (A := A) (τ := t)
    have e1 : ((upT A t (.leaf P)).findT (decide (j / 2 % 2 = 1)) (j / 4 % (W.n + 1))).val = if decide (j / 2 % 2 = 1) = false ∧ (upOf A P t).key = j / 4 % (W.n + 1) then some (upOf A P t) else none := rfl
    have cb : One W.n (decide (P.kind = .cross)) P.key j ↔ decide (j / 2 % 2 = 1) = false ∧ (upOf A P t).key = j / 4 % (W.n + 1) := by
      rw [k2, hk]; unfold One
      rcases Nat.mod_two_eq_zero_or_one (j / 2) with q | q <;> simp [q, eq_comm]
    rw [e1]
    by_cases c : One W.n (decide (P.kind = .cross)) P.key j
    · rw [ite_eq_left (cb.1 c)]; exact pick_look k c σ
    · rw [ite_eq_right fun w => c (cb.2 w)]
      exact ⟨fun q => (by cases q), fun q => (c ((unit_look k j σ).1 q).1).elim⟩
  | .cross P lo hi, d, e, h => by
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).2 h
    obtain ⟨k1, k2, k3, k4⟩ := k.le (A := A) (τ := t)
    obtain ⟨r, f, x, y, a, a'⟩ := h
    have hh := k.cross hk
    have mid : (upOf A P t).G.mid = (d + e + 1) / 2 := by rw [(upOf_same (A := A) (P := P) (τ := t)).1]; exact x.2.2.2
    have e1 : ((upT A t (.cross P lo hi)).findT (decide (j / 2 % 2 = 1)) (j / 4 % (W.n + 1))).val = if decide (j / 2 % 2 = 1) = true ∧ (upOf A P t).key = j / 4 % (W.n + 1) then some (upOf A P t) else
        if ((j / 4 % (W.n + 1) : ℕ) : ℤ) < (upOf A P t).G.mid then ((upT A t lo).findT (decide (j / 2 % 2 = 1)) (j / 4 % (W.n + 1))).val else ((upT A t hi).findT (decide (j / 2 % 2 = 1)) (j / 4 % (W.n + 1))).val := by
      show (UTree.findT _ _ (UTree.cross (upOf A P t) (upT A t lo) (upT A t hi))).val = _
      rw [UTree.findT, val_bind, val_ite, val_ite]; rfl
    have cb : One W.n (decide (P.kind = .cross)) P.key j ↔ decide (j / 2 % 2 = 1) = true ∧ (upOf A P t).key = j / 4 % (W.n + 1) := by
      rw [k2, hk]; unfold One
      rcases Nat.mod_two_eq_zero_or_one (j / 2) with q | q <;> simp [q, eq_comm]
    have ap := reg_apart (n := W.n) (h := P.key) (d := d) (e := e) (j := j)
    rw [hh] at ap
    have rl := look_reg (A := A) (t := t) hG a j σ
    have rh := look_reg (A := A) (t := t) hG a' j σ
    have sp : (upT A t (.cross P lo hi)).look j σ ↔ (upOf A P t).look j σ ∨ (upT A t lo).look j σ ∨ (upT A t hi).look j σ := Iff.rfl
    rw [e1, sp]
    by_cases c : One W.n (decide (P.kind = .cross)) P.key j
    · rw [ite_eq_left (cb.1 c), pick_look k c σ]
      have c' : One W.n true P.key j := by simpa [hk] using c
      exact ⟨Or.inl, fun q => q.elim id fun q => q.elim (fun q => (ap.1 c' (rl q)).elim) fun q => (ap.2.1 c' (rh q)).elim⟩
    · rw [ite_eq_right fun w => c (cb.2 w), mid]
      have nU : ¬ (upOf A P t).look j σ := fun q => c ((unit_look k j σ).1 q).1
      by_cases q : ((j / 4 % (W.n + 1) : ℕ) : ℤ) < (d + e + 1) / 2
      · rw [ite_eq_left q, find_look hG j σ a]
        exact ⟨fun w => Or.inr (Or.inl w), fun w => w.elim (fun w => (nU w).elim) fun w => w.elim id fun w => absurd (rh w).1 (by omega)⟩
      · rw [ite_eq_right q, find_look hG j σ a']
        exact ⟨fun w => Or.inr (Or.inr w), fun w => w.elim (fun w => (nU w).elim) fun w => w.elim (fun w => absurd (rl w).2.1 (by omega)) id⟩

/-- **The term with a name.** -/
theorem term_look (hG : Real W G) (h : T.Ok u W G τ D fin d e) (j : ℕ) (σ : TermView) : ((upT A t T).termT W.n j).val = some σ ↔ (upT A t T).look j σ := by
  rw [termT_val]; exact find_look hG j σ h

/-! ### Lists of terms -/

/-- Below a unit without `p` there is none with `p`. -/
def Tree.Shut (p : Part → Prop) : Tree → Prop
  | .leaf _ => True
  | .cross P lo hi => (¬ p P → ∀ V ∈ lo.parts ++ hi.parts, ¬ p V) ∧ Shut p lo ∧ Shut p hi

theorem look_mem {j : ℕ} {σ : TermView} : ∀ {T : Tree}, (upT A t T).look j σ → ∃ P ∈ T.parts, (upOf A P t).look j σ
  | .leaf P, h => ⟨P, List.mem_singleton_self _, h⟩
  | .cross P lo hi, h => by
    rcases h with h | h | h
    · exact ⟨P, List.mem_cons_self, h⟩
    · obtain ⟨V, m, q⟩ := look_mem h; exact ⟨V, List.mem_cons_of_mem _ (List.mem_append_left _ m), q⟩
    · obtain ⟨V, m, q⟩ := look_mem h; exact ⟨V, List.mem_cons_of_mem _ (List.mem_append_right _ m), q⟩

theorem gather_val (hG : Real W G) (p : UPart A → Bool) (p' : Part → Prop) (hp : ∀ P, p (upOf A P t) = true ↔ p' P) (f : GView → Steps (List ℕ)) (φ : TermView → Prop) : ∀ {T : Tree} {d e : ℤ} (acc : List ℕ), T.Ok u W G τ D fin d e → T.Shut p' →
    (∀ P ∈ T.parts, p' P → (f (upOf A P t).view).val.Nodup ∧ ∀ i, i ∈ (f (upOf A P t).view).val ↔ ∃ σ, ((upOf A P t).view.term i).val = some σ ∧ φ σ) →
    (∀ P ∈ T.parts, ¬ p' P → ∀ i σ, ((upOf A P t).view.term i).val = some σ → ¬ φ σ) →
    ∃ js, ((upT A t T).gatherT p f acc).val = js ++ acc ∧ js.Nodup ∧ ∀ j, j ∈ js ↔ ∃ σ, (upT A t T).look j σ ∧ φ σ := by
  have none_ : ∀ {T : Tree}, (∀ P ∈ T.parts, ¬ p' P) → (∀ P ∈ T.parts, ¬ p' P → ∀ i σ, ((upOf A P t).view.term i).val = some σ → ¬ φ σ) → ∀ j, j ∈ ([] : List ℕ) ↔ ∃ σ, (upT A t T).look j σ ∧ φ σ := fun {T} h1 h2 j =>
    ⟨fun w => (List.not_mem_nil w).elim, fun ⟨σ, l, w⟩ => by
      obtain ⟨V, m, i, _, q⟩ := look_mem l
      exact (h2 V m (h1 V m) i σ q w).elim⟩
  have unit : ∀ {P : Part} {d e : ℤ}, KeyOk W.n P d e → ((f (upOf A P t).view).val.Nodup ∧ ∀ i, i ∈ (f (upOf A P t).view).val ↔ ∃ σ, ((upOf A P t).view.term i).val = some σ ∧ φ σ) →
      ((f (upOf A P t).view).val.map (upOf A P t).name).reverse.Nodup ∧ ∀ j, j ∈ ((f (upOf A P t).view).val.map (upOf A P t).name).reverse ↔ ∃ σ, (upOf A P t).look j σ ∧ φ σ := by
    intro P d e k h
    obtain ⟨k1, k2, k3, k4⟩ := k.le (A := A) (τ := t)
    refine ⟨names_nodup (by rw [k2, k3]; exact k1) h.1, fun j => ?_⟩
    rw [List.mem_reverse, List.mem_map]
    constructor
    · rintro ⟨i, m, rfl⟩
      obtain ⟨σ, a, b⟩ := (h.2 i).1 m
      exact ⟨σ, ⟨i, rfl, a⟩, b⟩
    · rintro ⟨σ, ⟨i, rfl, a⟩, b⟩
      exact ⟨i, (h.2 i).2 ⟨σ, a, b⟩, rfl⟩
  intro T
  induction T with
  | leaf P =>
    intro d e acc h _ H N
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).1 h
    by_cases q : p' P
    · obtain ⟨u1, u2⟩ := unit k (H P (List.mem_singleton_self _) q)
      refine ⟨_, ?_, u1, u2⟩
      unfold upT UTree.gatherT
      rw [val_bind, ite_eq_left ((hp P).2 q), val_bind, namesT_val]
    · refine ⟨[], ?_, List.nodup_nil, none_ (fun V hV => by rw [List.mem_singleton.1 hV]; exact q) N⟩
      unfold upT UTree.gatherT
      rw [val_bind, ite_eq_right fun w => q ((hp P).1 w)]; rfl
  | cross P lo hi ih ih' =>
    intro d e acc h s H N
    have h₀ := h
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).2 h
    obtain ⟨r, ft, x, y, a, a'⟩ := h
    by_cases q : p' P
    · obtain ⟨u1, u2⟩ := unit k (H P List.mem_cons_self q)
      obtain ⟨js₁, m1, m2, m3⟩ := ih (((f (upOf A P t).view).val.map (upOf A P t).name).reverse ++ acc) a s.2.1 (fun V hV => H V (List.mem_cons_of_mem _ (List.mem_append_left _ hV))) fun V hV => N V (List.mem_cons_of_mem _ (List.mem_append_left _ hV))
      obtain ⟨js₂, l1, l2, l3⟩ := ih' (js₁ ++ (((f (upOf A P t).view).val.map (upOf A P t).name).reverse ++ acc)) a' s.2.2 (fun V hV => H V (List.mem_cons_of_mem _ (List.mem_append_right _ hV))) fun V hV => N V (List.mem_cons_of_mem _ (List.mem_append_right _ hV))
      have ap := fun j => reg_apart (n := W.n) (h := P.key) (d := d) (e := e) (j := j)
      rw [k.cross hk] at ap
      have rU : ∀ j σ, (upOf A P t).look j σ → One W.n true P.key j := fun j σ w => by have := ((unit_look k j σ).1 w).1; simpa [hk] using this
      refine ⟨js₂ ++ (js₁ ++ ((f (upOf A P t).view).val.map (upOf A P t).name).reverse), ?_, ?_, fun j => ?_⟩
      · unfold upT UTree.gatherT
        rw [val_bind, ite_eq_left ((hp P).2 q)]
        simp only [val_bind, namesT_val, m1, l1, List.append_assoc]
      · refine List.nodup_append.2 ⟨l2, List.nodup_append.2 ⟨m2, u1, fun i hi c hc e => ?_⟩, fun i hi c hc e => ?_⟩
        · obtain ⟨σ, w, -⟩ := (m3 i).1 hi
          obtain ⟨σ', w', -⟩ := (u2 c).1 hc
          exact (ap c).1 (rU c σ' w') (e ▸ look_reg hG a i σ w)
        · obtain ⟨σ, w, -⟩ := (l3 i).1 hi
          have w := look_reg hG a' i σ w
          rcases List.mem_append.1 hc with hc | hc
          · obtain ⟨σ', w', -⟩ := (m3 c).1 hc
            exact (ap c).2.2 (look_reg hG a c σ' w') (e ▸ w)
          · obtain ⟨σ', w', -⟩ := (u2 c).1 hc
            exact (ap c).2.1 (rU c σ' w') (e ▸ w)
      · rw [List.mem_append, List.mem_append, l3, m3, u2]
        constructor
        · rintro (⟨σ, w, z⟩ | ⟨σ, w, z⟩ | ⟨σ, w, z⟩)
          · exact ⟨σ, Or.inr (Or.inr w), z⟩
          · exact ⟨σ, Or.inr (Or.inl w), z⟩
          · exact ⟨σ, Or.inl w, z⟩
        · rintro ⟨σ, w | w | w, z⟩
          · exact Or.inr (Or.inr ⟨σ, w, z⟩)
          · exact Or.inr (Or.inl ⟨σ, w, z⟩)
          · exact Or.inl ⟨σ, w, z⟩
    · refine ⟨[], ?_, List.nodup_nil, none_ (fun V hV => ?_) N⟩
      · unfold upT UTree.gatherT
        rw [val_bind, ite_eq_right fun w => q ((hp P).1 w)]; rfl
      · rcases List.mem_cons.1 hV with rfl | hV
        · exact q
        · exact s.1 q V hV

end RangeLIS.Short.Clock
