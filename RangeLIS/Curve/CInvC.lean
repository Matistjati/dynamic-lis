import RangeLIS.Curve.CInvB

/-!
# The invariant, third part: the loops of one command

**Paper:** `thm:levels`.

`Inv.events`: an event at all generations that see it; `Inv.closes`: all closings with the births that replace them; `Inv.searches`: programs that change searches only.  `bases`: the unchanging parts of all generations, in the order of their births.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {A A' : Maker} {fx : Fix} {s s' : GroupSt T A A'} {H : ℕ → Option (Entry T)} {i : ℕ} {E E' : Entry T}

def bases (s : GroupSt T A A') : List Base := s.gens.toList.map GenRec.b

/-- The names of all terms so far are `0, 1, …`. -/
def Flat (s : GroupSt T A A') : Prop := ((bases s).flatMap fun b => b.g.terms).map Term.name = List.range s.cells.size

theorem Inv.base (h : Inv fx s H) (i : ℕ) : (bases s)[i]? = (H i).map Entry.b := by
  unfold bases; rw [List.getElem?_map, Array.getElem?_toList, h.gens i, Option.map_map]; rfl

theorem bases_len (s : GroupSt T A A') : (bases s).length = s.gens.size := by unfold bases; rw [List.length_map, Array.length_toList]

/-- Two tables of one state agree on the bases. -/
theorem Inv.bases_eq (h : Inv fx s H) {H' : ℕ → Option (Entry T)} (h' : Inv fx s' H') (e : ∀ i, (H' i).map Entry.b = (H i).map Entry.b) : bases s' = bases s :=
  List.ext_getElem? fun i => by rw [h.base, h'.base, e]

/-! ### Sizes -/

theorem storeT_size (o m : ℕ) : ∀ (L : List (ℕ × (T.small.High ⊕ T.small.Flat))) (C : Array (Cell T A A')), (storeT o m L C).val.size = C.size
  | [], _ => rfl
  | x :: L, C => by
    rw [storeT]
    by_cases hx : x.1 < m
    · simp only [hx, if_true, val_bind, val_writeA]; rw [storeT_size o m L]; simp
    · simp only [hx, if_false, val_bind]; exact storeT_size o m L C

theorem cellsT_size (fh : (T.high A).St → Steps (T.high A).St) (fl : (T.low A').St → Steps (T.low A').St) : ∀ (L : List Term) (C : Array (Cell T A A')), (cellsT fh fl L C).val.size = C.size
  | [], _ => rfl
  | t :: L, C => by
    rw [cellsT]
    rcases hc : C[t.name]? with _ | (x | x) | (x | x) <;> simp only [val_bind, val_writeA, cellsT_size fh fl L, Array.size_setIfInBounds]

theorem genEventT_size (D : ℕ) (v : Ev) (g : Gen) (s : GroupSt T A A') : let r := (genEventT D v g s).val
    r.cells.size = s.cells.size ∧ r.clock = s.clock ∧ r.logs = s.logs ∧ r.fam = s.fam ∧ r.opens = s.opens := by
  unfold genEventT
  rcases s.gens[g.name]? with _ | ⟨b, _ | t, n⟩
  · exact ⟨cellsT_size _ _ _ _, rfl, rfl, rfl, rfl⟩
  · exact ⟨cellsT_size _ _ _ _, rfl, rfl, rfl, rfl⟩
  · exact ⟨storeT_size _ _ _ _, rfl, rfl, rfl, rfl⟩

theorem genCloseT_size (D : ℕ) (g : Gen) (s : GroupSt T A A') : let r := (genCloseT D g s).val
    r.cells.size = s.cells.size ∧ r.clock = s.clock ∧ r.logs = s.logs ∧ r.fam = s.fam ∧ r.opens = s.opens := by
  unfold genCloseT
  rcases s.gens[g.name]? with _ | ⟨b, _ | t, n⟩
  · exact ⟨cellsT_size _ _ _ _, rfl, rfl, rfl, rfl⟩
  · exact ⟨cellsT_size _ _ _ _, rfl, rfl, rfl, rfl⟩
  · exact ⟨storeT_size _ _ _ _, rfl, rfl, rfl, rfl⟩

/-! ### Loops -/

/-- A loop with an invariant that depends on the part already done. -/
theorem eachT_pre {σ α : Type} (f : α → σ → Steps σ) (P : List α → σ → Prop) (L₀ : List α) (hs : ∀ l x R s, L₀ = l ++ x :: R → P l s → P (l ++ [x]) (f x s).val) :
    ∀ (L l : List α) (s : σ), L₀ = l ++ L → P l s → P L₀ (eachT f L s).val
  | [], l, s, e, h => by rw [List.append_nil] at e; rw [e]; exact h
  | x :: L, l, s, e, h => eachT_pre f P L₀ hs L (l ++ [x]) (f x s).val (by rw [e]; simp) (hs l x L s e h)

/-- The entries that a list of generations changes. -/
noncomputable def touchE (f : Entry T → Entry T) (L : List Gen) (E : Entry T) : Entry T := by classical exact if E.b.g ∈ L then f E else E

theorem touchE_b {f : Entry T → Entry T} (hf : ∀ E, (f E).b = E.b) (L : List Gen) (E : Entry T) : (touchE f L E).b = E.b := by unfold touchE; split_ifs <;> simp [hf]

/-- What a list of generations must satisfy: each is in the table, is still in use, and all are different. -/
def Live (H : ℕ → Option (Entry T)) (L : List Gen) : Prop := L.Nodup ∧ ∀ g ∈ L, ∃ E, H g.name = some E ∧ E.b.g = g ∧ E.shut = none

variable {f : Entry T → Entry T} {l L : List Gen} {x : Gen} {D : ℕ}

theorem touchE_no (h : E.b.g ∉ l) : touchE f l E = E := by unfold touchE; rw [if_neg h]
theorem touchE_yes (h : E.b.g ∈ l) : touchE f l E = f E := by unfold touchE; rw [if_pos h]

theorem touch_update (hn : ∀ i E, H i = some E → E.b.g.name = i) (hx : x ∉ l) (hE : H x.name = some E) (hg : E.b.g = x) :
    Function.update (fun i => (H i).map (touchE f l)) x.name (some (f E)) = fun i => (H i).map (touchE f (l ++ [x])) := by
  funext i
  by_cases hi : i = x.name
  · subst hi
    rw [Function.update_self, hE, Option.map_some, touchE_yes (by rw [hg]; simp)]
  · rw [Function.update_of_ne hi]
    rcases hF : H i with _ | F
    · rfl
    · have ne : F.b.g ≠ x := fun h => hi (by rw [← h]; exact (hn i F hF).symm)
      rw [Option.map_some, Option.map_some]
      by_cases h : F.b.g ∈ l
      · rw [touchE_yes h, touchE_yes (by simp [h])]
      · rw [touchE_no h, touchE_no (by simp [h, ne])]

/-- What a command leaves alone. -/
def Rest (s s' : GroupSt T A A') : Prop := s'.clock = s.clock ∧ s'.logs = s.logs ∧ s'.fam = s.fam ∧ s'.opens = s.opens

theorem Rest.trans {s s' s'' : GroupSt T A A'} (h : Rest s s') (h' : Rest s' s'') : Rest s s'' := ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

/-- One more event. -/
def hear (D : ℕ) (v : Ev) (E : Entry T) : Entry T := { E with evs := E.evs ++ [(D, v)] }
/-- The closing. -/
def shutAt (D : ℕ) (E : Entry T) : Entry T := { E with shut := some D }

/-- **One event at all generations of a list.** -/
theorem Inv.events (h : Inv fx s H) (hL : Live H L) (D : ℕ) (v : Ev) : let r := (eachT (genEventT D v) L s).val
    Inv fx r (fun i => (H i).map (touchE (hear D v) L)) ∧ r.cells.size = s.cells.size ∧ Rest s r := by
  refine eachT_pre (genEventT D v) (fun l s' => Inv fx s' (fun i => (H i).map (touchE (hear D v) l)) ∧ s'.cells.size = s.cells.size ∧ Rest s s') L (fun l x R s' e ⟨p1, p2, p3⟩ => ?_) L [] s rfl ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  · have nd := hL.1; rw [e] at nd
    have hx : x ∉ l := fun h => (List.nodup_append.1 nd).2.2 x h x (List.mem_cons_self ..) rfl
    obtain ⟨E, e1, e2, e3⟩ := hL.2 x (by rw [e]; simp)
    have k := p1.genEvent (i := x.name) (E := E) (by show (H x.name).map _ = _; rw [e1, Option.map_some, touchE_no (by rw [e2]; exact hx)]) e3 D v
    rw [e2] at k
    obtain ⟨q1, q2, q3, q4, q5⟩ := genEventT_size D v x s'
    refine ⟨?_, q1.trans p2, p3.trans ⟨q2, q3, q4, q5⟩⟩
    rw [← touch_update (f := hear D v) (fun i E hE => (h.ok i E hE).1.1) hx e1 e2]; exact k
  · have : (fun i => (H i).map (touchE (hear D v) [])) = H := by
      funext i
      rcases H i with _ | F
      · rfl
      · rw [Option.map_some, touchE_no List.not_mem_nil]
    rw [this]; exact h

/-! ### Births -/

def newE (b : Base) : Entry T := ⟨b, [], none, none⟩

/-- The table `H` of `n` generations, and new ones. -/
def ext (H : ℕ → Option (Entry T)) (n : ℕ) (nb : List Base) : ℕ → Option (Entry T) := fun i => if i < n then H i else nb[i - n]?.map newE

theorem ext_ext (n : ℕ) (a b : List Base) : ext (ext H n a) (n + a.length) b = ext H n (a ++ b) := by
  funext i
  unfold ext
  by_cases h1 : i < n
  · rw [if_pos (by omega), if_pos h1, if_pos h1]
  · by_cases h2 : i < n + a.length
    · rw [if_pos h2, if_neg h1, if_neg h1, List.getElem?_append_left (by omega)]
    · rw [if_neg h2, if_neg h1, List.getElem?_append_right (by omega), Nat.sub_sub]

theorem ext_nil (h : Inv fx s H) : ext H s.gens.size [] = H := by
  funext i
  unfold ext
  split_ifs with h1
  · rfl
  · exact (h.fresh (by omega)).symm

/-- What new generations are: the regions `Ps`, born at the date `D` and the clock reading `c`. -/
def Births (D c : ℕ) (Ps : List Plan) (gs : List Gen) (nb : List Base) : Prop := nb.map Base.P = Ps ∧ nb.map Base.g = gs ∧ ∀ b ∈ nb, b.D = D ∧ b.g.birth = c

theorem Births.append {c : ℕ} {P P' : List Plan} {g g' : List Gen} {a b : List Base} (h : Births D c P g a) (h' : Births D c P' g' b) : Births D c (P ++ P') (g ++ g') (a ++ b) :=
  ⟨by rw [List.map_append, h.1, h'.1], by rw [List.map_append, h.2.1, h'.2.1], fun x hx => (List.mem_append.1 hx).elim (h.2.2 x) (h'.2.2 x)⟩

theorem Inv.born (D : ℕ) : ∀ (Ps : List Plan) {s : GroupSt T A A'} {H : ℕ → Option (Entry T)}, Inv fx s H → let r := (bornT D Ps s).val
    ∃ nb, (bases r.2 = bases s ++ nb ∧ Births D s.clock Ps r.1 nb) ∧ Inv fx r.2 (ext H s.gens.size nb) ∧ (Flat s → Flat r.2) ∧ Rest s r.2
  | [], s, H, h => ⟨[], ⟨(List.append_nil _).symm, rfl, rfl, fun _ hb => absurd hb List.not_mem_nil⟩, by rw [ext_nil h]; exact h, id, rfl, rfl, rfl, rfl⟩
  | P :: Ps, s, H, h => by
    obtain ⟨⟨-, b2, -⟩, ⟨c1, c2, c3, c4, c5⟩, b, ⟨d1, d2, d3⟩, ⟨x, x1, x2⟩, ⟨o1, o2⟩, k⟩ := h.bear P D
    set r := (bearT P D s).val with hr
    have hb : bases r.2 = bases s ++ [b] := by unfold bases; rw [x2]; simp [x1]
    have he : Function.update H s.gens.size (some (⟨b, [], none, none⟩ : Entry T)) = ext H s.gens.size [b] := by
      funext i
      unfold ext
      by_cases hi : i = s.gens.size
      · subst hi; rw [Function.update_self, if_neg (lt_irrefl _), Nat.sub_self]; rfl
      · rw [Function.update_of_ne hi]
        split_ifs with h1
        · rfl
        · rw [h.fresh (by omega), List.getElem?_eq_none (by simp; omega)]; rfl
    rw [he] at k
    obtain ⟨nb, ⟨e1, e2⟩, e3, e4, e5⟩ := Inv.born D Ps k
    refine ⟨b :: nb, ⟨?_, ?_⟩, ?_, fun hf => e4 ?_, Rest.trans ⟨c1, c2, c3, c4⟩ e5⟩
    · show bases (bornT D Ps r.2).val.2 = _
      rw [e1, hb, List.append_assoc]; rfl
    · refine Births.append (P := [P]) (g := [r.1]) (a := [b]) ⟨by simp [d2], by simp [d1], fun x hx => ?_⟩ (c1 ▸ e2)
      rw [List.mem_singleton.1 hx]; exact ⟨d3, by rw [d1]; exact b2⟩
    · have : ext H s.gens.size (b :: nb) = ext (ext H s.gens.size [b]) r.2.gens.size nb := by rw [c5]; exact (ext_ext _ [b] nb).symm
      rw [this]; exact e3
    · have row := k.terms_row (i := s.gens.size) (E := newE b) (by unfold ext; rw [if_neg (lt_irrefl _), Nat.sub_self]; rfl)
      unfold Flat at hf ⊢
      rw [hb, List.flatMap_append, List.map_append, hf, o2, List.range_eq_range', List.range_eq_range', List.flatMap_singleton]
      rw [show (b.g.terms.map Term.name) = List.range' b.o b.m from row, o1]
      have := List.range'_append (s := 0) (m := s.cells.size) (n := b.m) (step := 1)
      simpa using this

/-! ### All closings of one date -/

theorem Inv.closes (D : ℕ) : ∀ (X : List (Gen × List Plan)) {s : GroupSt T A A'} {H : ℕ → Option (Entry T)}, Inv fx s H → Live H (X.map Prod.fst) → let r := (closesT D X s).val
    ∃ nb, (bases r.2 = bases s ++ nb ∧ Births D s.clock (X.flatMap Prod.snd) r.1 nb) ∧ Inv fx r.2 (ext (fun i => (H i).map (touchE (shutAt D) (X.map Prod.fst))) s.gens.size nb) ∧ (Flat s → Flat r.2) ∧ Rest s r.2
  | [], s, H, h, _ => by
    have e : (fun i => (H i).map (touchE (shutAt D) (([] : List (Gen × List Plan)).map Prod.fst))) = H := by
      funext i
      rcases H i with _ | F
      · rfl
      · exact congrArg some (touchE_no List.not_mem_nil)
    refine ⟨[], ⟨(List.append_nil _).symm, rfl, rfl, fun _ hb => absurd hb List.not_mem_nil⟩, ?_, id, rfl, rfl, rfl, rfl⟩
    rw [e, ext_nil h]; exact h
  | x :: X, s, H, h, hL => by
    obtain ⟨nd, li⟩ := hL
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨E, a1, a2, a3⟩ := li x.1 (by simp)
    have k := h.genClose a1 a3 D
    rw [a2] at k
    have hn := fun i E hE => (h.ok i E hE).1.1
    have e0 : (fun i => (H i).map (touchE (shutAt D) [])) = H := by
      funext i
      rcases H i with _ | F
      · rfl
      · rw [Option.map_some, touchE_no List.not_mem_nil]
    have e1 := touch_update (f := shutAt D) (l := []) hn List.not_mem_nil a1 a2
    rw [e0, List.nil_append] at e1
    rw [show some { E with shut := some D } = some (shutAt D E) from rfl, e1] at k
    obtain ⟨q1, q2, q3, q4, q5⟩ := genCloseT_size D x.1 s
    set s₁ := (genCloseT D x.1 s).val with hs₁
    have b1 : bases s₁ = bases s := h.bases_eq k fun i => by
      rcases H i with _ | F
      · rfl
      · show some (touchE (shutAt D) [x.1] F).b = _; rw [touchE_b (f := shutAt D) fun _ => rfl]; rfl
    have z1 : s₁.gens.size = s.gens.size := by rw [← bases_len, ← bases_len, b1]
    obtain ⟨nb, ⟨c1, c2⟩, c3, c4, c5⟩ := k.born D x.2
    set r := (bornT D x.2 s₁).val with hr
    have z2 : r.2.gens.size = s.gens.size + nb.length := by rw [← bases_len, c1, List.length_append, bases_len, z1]
    -- the others are still in use
    have old : ∀ g ∈ X.map Prod.fst, ∃ F, H g.name = some F ∧ F.b.g = g ∧ F.shut = none ∧ g.name < s.gens.size ∧ touchE (shutAt D) [x.1] F = F := fun g hg => by
      obtain ⟨F, f1, f2, f3⟩ := li g (List.mem_cons_of_mem _ hg)
      exact ⟨F, f1, f2, f3, (h.get f1).2, touchE_no (by rw [f2, List.mem_singleton]; exact fun e => nd.1 (e ▸ hg))⟩
    obtain ⟨nb', ⟨d1, d2⟩, d3, d4, d5⟩ := Inv.closes D X c3 ⟨nd.2, fun g hg => by
      obtain ⟨F, f1, f2, f3, f4, f5⟩ := old g hg
      exact ⟨F, by unfold ext; rw [if_pos (by rw [z1]; exact f4)]; show (H g.name).map _ = _; rw [f1, Option.map_some, f5], f2, f3⟩⟩
    refine ⟨nb ++ nb', ⟨?_, ?_⟩, ?_, fun hf => d4 (c4 ?_), Rest.trans (Rest.trans ⟨q2, q3, q4, q5⟩ c5) d5⟩
    · show bases (closesT D X r.2).val.2 = _
      rw [d1, c1, b1, List.append_assoc]
    · refine Births.append (q2 ▸ c2) ?_
      rw [← show r.2.clock = s.clock from c5.1.trans q2]; exact d2
    · have e : ext (fun i => (H i).map (touchE (shutAt D) ((x :: X).map Prod.fst))) s.gens.size (nb ++ nb') =
          ext (fun i => (ext (fun i => (H i).map (touchE (shutAt D) [x.1])) s₁.gens.size nb i).map (touchE (shutAt D) (X.map Prod.fst))) r.2.gens.size nb' := by
        rw [z1, z2, ← ext_ext]
        funext i
        unfold ext
        beta_reduce
        by_cases h1 : i < s.gens.size + nb.length
        · rw [if_pos h1, if_pos h1]
          by_cases h2 : i < s.gens.size
          · rw [if_pos h2, if_pos h2]
            rcases hF : H i with _ | F
            · rfl
            · simp only [Option.map_some, List.map_cons]
              by_cases m1 : F.b.g = x.1
              · rw [touchE_yes (l := [x.1]) (by rw [m1]; simp), touchE_yes (by rw [m1]; simp), touchE_no (by show F.b.g ∉ _; rw [m1]; exact nd.1)]
              · rw [touchE_no (l := [x.1]) (by simpa using m1)]
                by_cases m2 : F.b.g ∈ X.map Prod.fst
                · rw [touchE_yes m2, touchE_yes (List.mem_cons_of_mem _ m2)]
                · rw [touchE_no m2, touchE_no (by simp only [List.mem_cons, not_or]; exact ⟨m1, m2⟩)]
          · rw [if_neg h2, if_neg h2]
            rcases hF : nb[i - s.gens.size]? with _ | b
            · rfl
            · rw [Option.map_some, Option.map_some, touchE_no]
              intro hm
              obtain ⟨F, -, -, -, f4, -⟩ := old _ hm
              have := (c3.ok i (newE b) (by unfold ext; rw [if_neg (by rw [z1]; exact h2), z1, hF]; rfl)).1.1
              omega
        · rw [if_neg h1, if_neg h1]
      rw [e]; exact d3
    · unfold Flat at hf ⊢; rw [b1, q1]; exact hf

end RangeLIS.Curve.Ind.Comp
