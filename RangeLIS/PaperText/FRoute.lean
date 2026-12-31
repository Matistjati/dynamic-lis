import RangeLIS.PaperText.FRouteDefs

/-!
# Lemma "Routes" (a section of an earlier version of the text, `lem:route`), equation (profile-step), Lemma `lem:route-inputs`
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P P' : Finset Pt} {v : Pt} {a a' z : ℤ}

/-- **Equation (profile-step)**: "`ψ_v(a';z) = max_{v₂ ≤ s ≤ z} (ψ_v(a;s) + T(s,z))`", `T` the transfer of `(a,a']`.
Difference: none. -/
theorem eq_profile_step (hP : OneEach P) (h1 : v.1 ≤ a) (h2 : a ≤ a') (hz : v.2 ≤ z) :
    ((prof P v a' z : ℤ) : WithBot ℤ) = out P a a' v.2 (prof P v a) z := by
  symm
  unfold out
  rw [maxW_eq_coe]
  constructor
  · obtain ⟨s, s1, s2, e⟩ := ch_tr_split (z := z) hP.slotInj h1 h2 hz
    exact ⟨s, mem_Icc.2 ⟨s1, s2⟩, by unfold prof; exact_mod_cast e.symm⟩
  · intro t ht
    rw [mem_Icc] at ht
    unfold prof
    exact_mod_cast ch_tr_join hP.slotInj h1 h2 ht.1 ht.2

/-- The conditions of Lemma "Small piece" on the inputs at the birth of a piece: at most `S` of them, `l_i` does not
decrease with `i`, every `ω_i` does not decrease with `s`, and (inputs):
"`ω_i(s) + ω_{i'}(s') ≥ ω_i(s') + ω_{i'}(s)` for `i < i'` and `l_{i'} ≤ s < s'`". -/
structure InputsOk (S K : ℕ) (l : Fin K → ℤ) (ω : Fin K → ℤ → ℤ) : Prop where
  few : K ≤ S
  start : ∀ i i', i ≤ i' → l i ≤ l i'
  mono : ∀ i s s', l i ≤ s → s ≤ s' → ω i s ≤ ω i s'
  cross : ∀ i i', i < i' → ∀ s s', l i' ≤ s → s < s' → ω i s' + ω i' s ≤ ω i s + ω i' s'

/-- **Lemma `lem:route-inputs`.**  "In any state of the points, the profiles of the active sources of a piece at its left
cut satisfy the conditions of Lemma "Small piece" for the inputs of a new piece."  `act` lists the active sources in the
order of the sources, `a` is the left cut.  Difference: none.  (That the high rectangles are good is a condition of
Lemma "Small piece" on the piece, not on the inputs.) -/
theorem lem_route_inputs (hP : OneEach P) {S r K : ℕ} (hr : r ≤ S) {v : Fin r → Pt} (hv : Sources r v) (a : ℤ)
    (act : Fin K → Fin r) (hact : StrictMono act) (hleft : ∀ i, (v (act i)).1 ≤ a) :
    InputsOk S K (fun i => (v (act i)).2) (fun i => prof P (v (act i)) a) where
  few := le_trans (by simpa using Fintype.card_le_of_injective act hact.injective) hr
  start i i' h := hv.heights _ _ (hact.monotone h)
  mono i s s' _ h := by
    unfold prof; exact_mod_cast ch_mono_box (P := P) (u := v (act i)) le_rfl (show ((a, s) : Pt) ≤ (a, s') from ⟨le_rfl, h⟩)
  cross i i' h s s' h1 h2 := by
    have k := ch_monge hP.slotInj (u := v (act i)) (u' := v (act i')) (v := (a, s)) (v' := (a, s'))
      (hv.west _ _ (hact h)).le (hv.heights _ _ (hact h).le) le_rfl h2.le ⟨hleft i', h1⟩
      ⟨hleft i, (hv.heights _ _ (hact h).le).trans (h1.trans h2.le)⟩
    unfold prof; exact_mod_cast k

/-! ### The invariant -/

namespace RouteData
variable {r Q : ℕ} {D : RouteData r} {χ : Fin Q → ℕ} {st : RouteSt r} {e : Ev}

/-- What is always true of a route: the births are sets of points, and the profiles are right. -/
structure Inv (D : RouteData r) (st : RouteSt r) : Prop where
  one : OneEach st.P
  births : ∀ L, OneEach (st.birth L)
  right : D.Right st
  young : ∀ L, st.age L < D.S

theorem profile_outF (hP : OneEach P) (h1 : v.1 ≤ a) (h2 : a ≤ a') (hz : v.2 ≤ z) :
    outF P a a' v.2 (prof P v a) z = prof P v a' z := by
  have := eq_profile_step hP h1 h2 hz
  rw [out_coe hz] at this
  exact (WithBot.coe_inj.1 this).symm

theorem pathOk_ge {S : ℕ} {X : ℤ} : ∀ {Ls : List (ℤ × ℤ)} {a : ℤ}, PathOk S X a Ls →
    ∀ L ∈ Ls, a ≤ L.1 ∧ L.1 < L.2 ∧ L.2 - L.1 ≤ (S : ℤ) ^ 2 ∧ L.2 ≤ X
  | [], _, _, _, h => absurd h List.not_mem_nil
  | L :: Ls, a, h, M, hM => by
    have last : ∀ {Ls : List (ℤ × ℤ)} {a : ℤ}, PathOk S X a Ls → a ≤ X := by
      intro Ls
      induction Ls with
      | nil => intro a h; exact le_of_eq h
      | cons L Ls ih => intro a h; have := ih h.2.2.2; have := h.1; have := h.2.1; omega
    rcases List.mem_cons.1 hM with rfl | hM
    · exact ⟨h.1.ge, h.2.1, h.2.2.1, last h.2.2.2⟩
    · obtain ⟨h1, h2, h3, h4⟩ := pathOk_ge h.2.2.2 M hM
      have := h.1; have := h.2.1
      exact ⟨by omega, h2, h3, h4⟩

theorem adj_of_path {S : ℕ} {X : ℤ} (birth : ℤ × ℤ → Finset Pt) : ∀ {Ls : List (ℤ × ℤ)} {a : ℤ}, PathOk S X a Ls →
    Adj X a (Ls.map (D.piece birth))
  | [], _, h => h
  | _ :: _, _, h => ⟨h.1, h.2.1, adj_of_path birth h.2.2.2⟩

/-- "A piece never has more than `S²` points", as there is at most one point in a slot; so every copy is a small piece. -/
theorem piece_valid (hD : D.Ok) {birth : ℤ × ℤ → Finset Pt} (hb : ∀ L, OneEach (birth L)) {i : Fin r} {L : ℤ × ℤ}
    (hL : L ∈ D.path i) : (D.piece birth L).Valid where
  slab := (pathOk_ge (hD.paths i) L hL).2.1.le
  range := hD.range
  size := hD.size
  one := hb L
  few := by
    obtain ⟨-, h1, h2, -⟩ := pathOk_ge (hD.paths i) L hL
    have h3 : (btw (birth L) (L.1, D.xm) (L.2, D.xp)).card ≤ (Ioc L.1 L.2).card := by
      refine card_le_card_of_injOn Prod.fst (fun c hc => ?_) fun c hc d hd h => ?_
      · have := (mem_btw.1 hc).2
        exact mem_coe.2 (mem_Ioc.2 ⟨this.1.1, this.2.1⟩)
      · exact hb L c (mem_btw.1 hc).1 d (mem_btw.1 hd).1 (.inl h)
    rw [Int.card_Ioc] at h3
    change (btw (birth L) (L.1, D.xm) (L.2, D.xp)).card ≤ 2 * D.S ^ 2
    zify at h3 ⊢
    omega

/-- Right profiles are the same as a state of the chain for the profile at the slot of the source. -/
theorem state_of_right (hP : OneEach P) {xp X : ℤ} {S : ℕ} (birth : ℤ × ℤ → Finset Pt) :
    ∀ {Ls : List (ℤ × ℤ)} {vs : List (ℤ → ℤ)} {a : ℤ}, v.1 ≤ a → PathOk S X a Ls →
    List.Forall₂ (fun L ω => ∀ s, v.2 ≤ s → s ≤ xp → ω s = (ch P v (L.1, s) : ℤ)) Ls vs →
    IsState P v.2 xp (prof P v a) ((Ls.map (D.piece birth)).zip vs)
  | [], _, _, _, _, h => by cases h; trivial
  | L :: Ls, _, a, ha, hp, h => by
    cases h with
    | cons h1 h2 =>
      have e := hp.1
      subst e
      exact ⟨h1, isState_congr (fun s s1 _ => (profile_outF hP ha hp.2.1.le s1).symm) (fun _ _ _ _ _ _ _ => rfl)
        (state_of_right hP birth (ha.trans hp.2.1.le) hp.2.2.2 h2)⟩

theorem right_of_state (hP : OneEach P) {xp X : ℤ} {S : ℕ} (birth : ℤ × ℤ → Finset Pt) :
    ∀ {Ls : List (ℤ × ℤ)} {vs : List (ℤ → ℤ)} {a : ℤ}, v.1 ≤ a → PathOk S X a Ls → vs.length = Ls.length →
    IsState P v.2 xp (prof P v a) ((Ls.map (D.piece birth)).zip vs) →
    List.Forall₂ (fun L ω => ∀ s, v.2 ≤ s → s ≤ xp → ω s = (ch P v (L.1, s) : ℤ)) Ls vs
  | [], [], _, _, _, _, _ => .nil
  | L :: Ls, ω :: vs, a, ha, hp, hl, h => by
    have e := hp.1
    subst e
    exact .cons h.1 (right_of_state hP birth (ha.trans hp.2.1.le) hp.2.2.2 (by simpa using hl)
      (isState_congr (fun s s1 _ => profile_outF hP ha hp.2.1.le s1) (fun _ _ _ _ _ _ _ => rfl) h.2))

/-- The output behind the last piece is the profile at `X`. -/
theorem endOut_path (hP : OneEach P) {xp X : ℤ} {S : ℕ} (birth : ℤ × ℤ → Finset Pt) :
    ∀ {Ls : List (ℤ × ℤ)} {a : ℤ}, v.1 ≤ a → PathOk S X a Ls → ∀ z, v.2 ≤ z → z ≤ xp →
    endOut P v.2 (prof P v a) (Ls.map (D.piece birth)) z = prof P v X z
  | [], a, _, h, z, _, _ => by rw [show a = X from h]; rfl
  | L :: Ls, a, ha, hp, z, z1, z2 => by
    have e := hp.1
    subst e
    rw [List.map_cons]
    unfold endOut
    rw [← endOut_path hP birth (ha.trans hp.2.1.le) hp.2.2.2 z z1 z2]
    exact endOut_congr (xp := xp) (fun s s1 _ => profile_outF hP ha hp.2.1.le s1) (fun _ _ _ _ _ _ _ => rfl) z z1 z2

end RouteData
end RangeLIS.PaperText.Below
