import RangeLIS.Curve.CInvI

/-!
# The invariant, tenth part: `Track` after an event, after a change of the family, and at the birth

**Paper:** `thm:levels`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open Place (own_split own_self loc_add loc_mono loc_birth date_spec date_le date_mono date_birth dated_birth)
open WaveLIS (Point)

variable {T : Tools} {A A' : Maker} {W : Truth} {I : Place} {N : Num} {B now K K₂ m D : ℕ} {Z : List Point} {mk : ℕ → List Gen} {v : Ev}
variable {s s' : GroupSt T A A'} {H : ℕ → Option (Entry T)}

theorem heard_snoc (b : Box) (L : List (ℕ × Ev)) (x : ℕ × Ev) : heard b (L ++ [x]) = if b.Sees x.2.c.2 then heard b L ++ [x] else heard b L := by
  unfold heard
  rw [List.filter_append]
  split_ifs with h
  · rw [List.filter_cons_of_pos (by simpa using h), List.filter_nil]
  · rw [List.filter_cons_of_neg (by simpa using h), List.filter_nil, List.append_nil]

/-- **One more event.** -/
theorem Track.event (hF : Fresh T A A' W I N now K) (h : Track T W I N now Z mk K m s H) (hL : Logs T W I N now Z mk K K₂) (hD : I.D₀ ≤ now) (hv : (I.dated W I.D₀ now)[m]? = some (D, v))
    (hmk : mk (m + 1) = (closed D v s).1) : ∃ H', Track T W I N now Z mk K (m + 1) (turned D v s) H' := by
  have hm1 : m + 1 ≤ I.loc W now := by rw [← dated_len hD]; exact (List.getElem?_eq_some_iff.1 hv).1
  have hm : m ≤ I.loc W now := (Nat.le_succ m).trans hm1
  obtain ⟨nb, b1, b2, b3, b4, b5, b6⟩ := h.turn hL hD hv
  obtain ⟨n1, n2, n3⟩ := hL.next m hm h.named _ hv
  obtain ⟨⟨t1, t2⟩, t3, t4⟩ := event_get hD hv
  obtain ⟨l1, l2, l3⟩ := event_loc hD hv
  dsimp only at n1 t1 t2 t3 t4 l1 l2 l3
  have hu : I.D₀ ≤ D ∧ D ≤ now ∧ I.loc W D = m + 1 := ⟨t1.le, t2, l1⟩
  have all : (bases (turned D v s)).map Base.g = (List.range (m + 1 + 1)).flatMap mk := by
    rw [b2, List.map_append, h.all, List.range_succ (n := m + 1), List.flatMap_append, b1.2.1, ← hmk, List.flatMap_singleton]
  have named' : Named N.S K mk (plansX T W I N now Z mk) (m + 1) := named_of b6 b3 all fun t ht => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le ht) with h1 | rfl
    · exact h.named.fits t (by omega)
    · rw [hmk]; exact fits_new hF b6 (fun b hb => by rw [b2]; exact List.mem_append_right _ hb) b1 hu l2 n3
  have good := hL.good (m + 1) hm1 named'
  have e : ∀ t ≤ m, (logG (T.log.kit (logX T W I N now Z mk m)) W I (I.date W m)).V t = (logG (T.log.kit (logX T W I N now Z mk (m + 1))) W I (I.date W (m + 1))).V t := hL.same (m + 1) hm1 named' m (Nat.le_succ m)
  have ev := good.turn m
  have hy : (logG (T.log.kit (logX T W I N now Z mk (m + 1))) W I (I.date W (m + 1))).y (m + 1) = v.c.2 := by rw [l2]; exact logG_y _ hD hv
  rw [hy] at ev
  refine ⟨_, b6, b3, b4, by rw [b5, logX_succ hv, hmk], all, fun b hb => ?_, named', fun i E' hE' => ?_⟩
  · rw [b2] at hb
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨p1, p2, p3⟩ := h.src b hb; exact ⟨p1, p2, p3.trans (Nat.le_succ m)⟩
    · obtain ⟨p1, p2⟩ := b1.2.2 b hb
      rw [p2, l2]
      exact ⟨n3 _ (by rw [← b1.1]; exact List.mem_map_of_mem hb), p1, le_rfl⟩
  unfold ext at hE'
  split_ifs at hE' with hi
  · obtain ⟨E₁, e1, rfl⟩ := Option.map_eq_some_iff.1 hE'
    obtain ⟨E, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
    have hb : E.b ∈ bases s := List.mem_of_getElem? (by rw [h.inv.base, e2]; rfl)
    obtain ⟨-, d1, d2⟩ := h.src _ hb
    have dm : E.b.D ≤ I.date W m := by rw [d1]; exact date_mono hD d2 hm
    have st := dated_step hD hv dm
    dsimp only at st
    rcases h.life i E e2 with ⟨q1, q2, q3⟩ | ⟨c, q1, q2, ⟨X, q3, q3'⟩, q4, q5, q6⟩
    · by_cases se : E.b.g.dom.Sees v.c.2
      · have hit : E.b.g ∈ (outX T W I N now Z mk m).1 := by rw [n1]; exact List.mem_filter.2 ⟨q1, by simpa using se⟩
        have cl := hL.close m hm h.named _ hv named' _ hit
        dsimp only at cl
        rw [← l2] at cl
        have evs : (hear D v E).evs = heard E.b.g.dom (I.dated W E.b.D (I.date W (m + 1))) := by
          rw [l2, st, heard_snoc, if_pos se, ← q3]; rfl
        rw [touchE_yes hit]
        by_cases hc : E.b.g ∈ (outX T W I N now Z mk m).2.map Prod.fst
        · rw [touchE_yes (show (hear D v E).b.g ∈ _ from hc)]
          refine .inr ⟨m + 1, ⟨Nat.lt_succ_of_le d2, le_rfl⟩, cl.1 hc, ⟨_, ?_, rfl⟩, cl.1 hc, by rw [l2]; rfl, evs⟩
          show E.b.g ∈ _
          rw [Nat.add_sub_cancel, ← e m le_rfl]; exact q1
        · rw [touchE_no (show (hear D v E).b.g ∉ _ from hc)]
          exact .inl ⟨by by_contra hn; exact hc (cl.2 hn), q2, evs⟩
      · have hit : E.b.g ∉ (outX T W I N now Z mk m).1 := by rw [n1]; exact fun hn => se (by simpa using (List.mem_filter.1 hn).2)
        rw [touchE_no hit, touchE_no fun hn => hit (n2.subset hn)]
        refine .inl ⟨Event.unseen ev (by rw [← e m le_rfl]; exact q1) se, q2, ?_⟩
        rw [l2, st, heard_snoc, if_neg se]; exact q3
    · have hit : E.b.g ∉ (outX T W I N now Z mk m).1 := by rw [n1]; exact fun hn => q2 (List.mem_filter.1 hn).1
      rw [touchE_no hit, touchE_no fun hn => hit (n2.subset hn)]
      refine .inr ⟨c, ⟨q1.1, q1.2.trans (Nat.le_succ m)⟩, ?_, ⟨_, ?_, rfl⟩, ?_, q5, q6⟩
      · exact good.gone d2 (by rw [← e m le_rfl]; exact q2) 1
      · rw [← e (c - 1) (by omega), ← q3']; exact q3
      · rw [← e c q1.2]; exact q4
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hE'
    have hb := List.mem_of_getElem? hb
    obtain ⟨p1, p2⟩ := b1.2.2 b hb
    have := (hL.new (m + 1) hm1 named' b.g).2 (by rw [hmk, ← b1.2.1]; exact List.mem_map_of_mem hb)
    refine .inl ⟨this.1, rfl, ?_⟩
    show [] = heard b.g.dom (I.dated W b.D _)
    rw [p1, l2, dated_birth]; rfl

/-- **A change of the searches only.** -/
theorem Track.names (h : Track T W I N now Z mk K m s H) {nm : ℕ → Option T.name.St} (h1 : Inv (fxOf W I N) s' (setN nm H)) (h2 : s'.cells = s.cells) (h3 : bases s' = bases s) (h4 : s'.clock = s.clock) (h5 : s'.logs = s.logs) :
    Track T W I N now Z mk K m s' (setN nm H) := by
  refine ⟨h1, ?_, h4.trans h.clock, h5.trans h.logs, by rw [h3]; exact h.all, by rw [h3]; exact h.src, h.named, fun i E' hE' => ?_⟩
  · have hf := h.flat
    unfold Flat at hf ⊢
    rw [h2, h3]; exact hf
  · obtain ⟨E, e1, rfl⟩ := Option.map_eq_some_iff.1 hE'
    exact h.life i E e1

/-- **The birth.** -/
theorem track_birth (hF : Fresh T A A' W I N now K) (hL : Logs T W I N now Z mk K K₂) (hD : I.D₀ ≤ now)
    (hmk : mk 0 = (bornT I.D₀ (plansX T W I N now Z mk 0) (blank (A := A) (A' := A') (fxOf W I N) (T.log.birth (fxOf W I N) Z).val.1)).val.1) :
    ∃ H', Track T W I N now Z mk K 0 (birthT (T := T) (A := A) (A' := A') N W.seed I Z).val H' := by
  obtain ⟨nb, ⟨c1, c2⟩, c3, c4, c5⟩ := (inv_blank (T := T) (A := A) (A' := A') (fxOf W I N) (T.log.birth (fxOf W I N) Z).val.1).born I.D₀ (plansX T W I N now Z mk 0)
  have e : (birthT (T := T) (A := A) (A' := A') N W.seed I Z).val = _ := birthT_val N W.seed I Z
  dsimp only at e
  set u := (bornT I.D₀ (plansX T W I N now Z mk 0) (blank (A := A) (A' := A') (fxOf W I N) (T.log.birth (fxOf W I N) Z).val.1)).val with hu
  have e' : (birthT (T := T) (A := A) (A' := A') N W.seed I Z).val = { u.2 with logs := (T.log.put u.1 u.2.logs).val } := e
  rw [e']
  have b2 : bases u.2 = nb := c1.trans (List.nil_append nb)
  have f : Flat u.2 := c4 rfl
  have b6 : Inv (fxOf W I N) { u.2 with logs := (T.log.put u.1 u.2.logs).val } _ := c3.other rfl rfl rfl
  have all : (bases u.2).map Base.g = (List.range (0 + 1)).flatMap mk := by rw [b2, c2.2.1, ← hmk]; simp
  have hd : I.date W 0 = I.D₀ := date_birth
  have named' : Named N.S K mk (plansX T W I N now Z mk) 0 := named_of c3 f all fun t ht => by
    obtain rfl := Nat.le_zero.1 ht
    rw [hmk]; exact fits_new hF c3 (fun b hb => by rw [b2]; exact hb) c2 ⟨le_rfl, hD, loc_birth⟩ hd hL.first
  refine ⟨_, b6, f, c5.1, ?_, all, fun b hb => ?_, named', fun i E' hE' => ?_⟩
  · show (T.log.put u.1 u.2.logs).val = (T.log.put (mk 0) (T.log.birth (fxOf W I N) Z).val.1).val
    rw [c5.2.1, hmk]; rfl
  · obtain ⟨p1, p2⟩ := c2.2.2 b (by rw [← b2]; exact hb)
    have p2' : b.g.birth = 0 := p2
    rw [p2', hd]
    exact ⟨hL.first _ (by rw [← c2.1]; exact List.mem_map_of_mem (by rw [← b2]; exact hb)), p1, le_rfl⟩
  · unfold ext at hE'
    split_ifs at hE' with hi
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hE'
    have hb := List.mem_of_getElem? hb
    have := (hL.new 0 (Nat.zero_le _) named' b.g).2 (by rw [hmk, ← c2.2.1]; exact List.mem_map_of_mem hb)
    refine .inl ⟨this.1, rfl, ?_⟩
    show [] = heard b.g.dom (I.dated W b.D _)
    rw [(c2.2.2 b hb).1, hd, dated_birth]; rfl

end RangeLIS.Curve.Ind.Comp
