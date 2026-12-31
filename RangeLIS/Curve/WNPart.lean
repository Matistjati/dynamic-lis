import RangeLIS.Curve.WNTerm

/-!
# `NameDues` from the prices of the single calls

**Paper:** `lem:layer-solvers`.

* `Body.move_one`: **one term at one event**: a refresh costs `≲ S` for each event in its span since the reference before.  The reference is read in one fixed late state, so the intervals of all refreshes are disjoint.
* `Body.move_all`: all events of the life of a generation: `≲ S` for each event that it sees.
* **`name_dues`**: `NameDues` from `NameCalls`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

variable {B K κ₀ : ℕ} {N : Num} {W : Truth} {D : ℕ} {g : Gen} {C : Term} {Φ : Step} {Ψ : Sense Φ} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {r : Script (Φ.make N A A')} {k s : ℕ}

theorem zip_sum_le {α β : Type} (c : α → ℕ) (d : β → ℕ) (m : ℕ) : ∀ (L : List α) (E : List β), (∀ a ∈ L, c a ≤ m) → (List.zipWith (fun a b => c a * d b) L E).sum ≤ m * (E.map d).sum
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: L, b :: E, h => by
    have h1 := zip_sum_le c d m L E fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := Nat.mul_le_mul_right (d b) (h a List.mem_cons_self)
    rw [List.zipWith_cons_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.mul_add]; omega

/-- The references of one term, one for each layer. -/
noncomputable def refsOf (ev : ℕ → ℕ) (Y : Depth) (T : TermKit) (b : ℕ) (C : Term) : List (ℕ → ℕ) :=
  if T.high C then (T.stand C).map fun l => refOf (Y.at_ C l) else [topOf ev (fun t => (T.last C t).val) b]

/-- **References begin at the birth, only grow, and lie in the past.** -/
theorem Body.refs_ok (h : Body Ψ N K Z Z' W r) (hK : 1 ≤ K) (hk : r.Upto k D) (hs : s ≤ r.I.loc W D) (hg : g ∈ (Ψ.m N Z Z' W r).G.V s) (hC : C ∈ g.terms) :
    let b := r.I.date W g.birth; let R := refsOf (r.I.seen W C.dom) (Ψ.depth N Z Z' W r k) (r.kit W k) b C
    R.length ≤ K ∧ ∀ f ∈ R, Monotone f ∧ b ≤ f b ∧ f (r.I.until_ W (Ψ.m N Z Z' W r).G g D) ≤ r.I.until_ W (Ψ.m N Z Z' W r).G g D := by
  have F := h.frame
  have H := h.term hk hs hg hC
  have sv := serves_birth F.good hk.le.2.1 hs hg
  obtain ⟨-, l1, -, -⟩ := life_ends F.good hk.le.2.1 hs hg
  dsimp only
  unfold refsOf
  split_ifs with hf
  · rw [ite_eq_left hf] at H
    refine ⟨by rw [List.length_map]; exact h.stand_le hk hs hg hC hf, fun f hf' => ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hf'
    obtain ⟨_, st⟩ := H.stand
    obtain ⟨e, lA, -⟩ := st.legs l hl
    refine ⟨refOf_mono _, ?_, refOf_le _ _⟩
    rw [refOf_eq (i := 0) lA.dates e.le (by have := lA.dates (Nat.lt_succ_self 0); rw [e] at this; exact this), e]
  · rw [ite_eq_right hf] at H
    refine ⟨hK, fun f hf' => ?_⟩
    obtain rfl := List.mem_singleton.1 hf'
    refine ⟨topOf_mono _ _ _, ?_, ?_⟩
    · obtain ⟨⟨k1, k2⟩, -⟩ := H.kept _ sv
      exact k1.1.trans (le_topOf _ (fun t => ((r.kit W k).last C t).val) le_rfl le_rfl (Or.inl rfl))
    · obtain ⟨t, t1, t2, e⟩ := topOf_at (r.I.seen W C.dom) (fun t => ((r.kit W k).last C t).val) l1
      rw [e]
      exact (H.kept t ⟨t1, t2⟩).1.2.trans t2

/-- **One term at one event in its span**, at the date `v + 1`, the command `m`. -/
theorem Body.move_one (h : Body Ψ N K Z Z' W r) (hS : 1 ≤ N.S) (hV : 1 ≤ N.V) (hK : 1 ≤ K) (hk : r.Upto k D) {m v : ℕ} (hm : m + 1 ≤ k) (hu : r.Upto (m + 1) (v + 1)) (hv : r.I.D₀ ≤ v) (hD : v + 1 ≤ D)
    (hg : g ∈ (Ψ.m N Z Z' W r).G.V (r.I.loc W (v + 1))) (hb : r.I.date W g.birth ≤ v) (hC : C ∈ g.terms) (see : 1 ≤ r.I.seen W C.dom v) {q : ℕ} (hq : q ≤ N.S) :
    moveP W r.I (Ψ.depth N Z Z' W r (m + 1)) (r.kit W (m + 1)) q (r.I.date W g.birth) v C ≤
      4 * K * N.S * ((refsOf (r.I.seen W C.dom) (Ψ.depth N Z Z' W r k) (r.kit W k) (r.I.date W g.birth) C).map fun f => ∑ u ∈ Finset.Ico (f v) (f (v + 1)), r.I.seen W C.dom u).sum := by
  classical
  have F := h.frame
  have H := h.term hu le_rfl hg hC
  obtain ⟨⟨s1, -⟩, s2, s3, s4⟩ := F.same (m + 1) k (v + 1) D hm hu hk _ le_rfl g hg C hC
  have srv : ∀ t, r.I.date W g.birth ≤ t → t ≤ v + 1 → r.I.Serving W (Ψ.m N Z Z' W r).G g (v + 1) t := fun t t1 t2 => ⟨t1, by unfold Place.until_; rw [ite_eq_left hg]; exact t2⟩
  have k1 : N.S ≤ K * N.S := Nat.le_mul_of_pos_left _ hK
  unfold moveP refsOf
  rw [s1]
  split_ifs with hf ht ht
  · -- a high cell that has adopted
    rw [ite_eq_left hf] at H
    have adopt := (H.quiet hg v rfl see).resolve_left fun e => by rw [e] at ht; exact absurd ht (by decide)
    have len : ((r.kit W k).stand C).length = ((r.kit W (m + 1)).stand C).length := by have := congrArg List.length s2; simpa using this
    have e0 : ((r.kit W (m + 1)).stand C).map (fun l => (1 + q + (l.p₁ + 1 - l.p₀).toNat) * ∑ u ∈ Finset.Ico (refOf ((Ψ.depth N Z Z' W r (m + 1)).at_ C l) v) (v + 1), r.I.seen W C.dom u) =
        List.zipWith (fun (l : StandLayer) (f : ℕ → ℕ) => (1 + q + (l.p₁ + 1 - l.p₀).toNat) * ∑ u ∈ Finset.Ico (f v) (f (v + 1)), r.I.seen W C.dom u) ((r.kit W (m + 1)).stand C) (((r.kit W k).stand C).map fun l => refOf ((Ψ.depth N Z Z' W r k).at_ C l)) := by
      refine List.ext_getElem (by simp [len]) fun i i1 i2 => ?_
      rw [List.length_map] at i1
      have i3 : i < ((r.kit W k).stand C).length := by rw [len]; exact i1
      rw [List.getElem_map, List.getElem_zipWith, List.getElem_map]
      have g1 := List.getElem?_eq_getElem i1
      have g2 := List.getElem?_eq_getElem i3
      obtain ⟨a, a1, a2⟩ := adopt i _ g1
      have at' := (s3 i _ _ g1 g2).2
      obtain ⟨_, st⟩ := H.stand
      have mE := (st.legs _ (List.getElem_mem i1)).2.1.dates
      have Hk := h.term hk (Place.loc_mono (hv.trans (Nat.le_succ v)) hD) hg hC
      · rw [ite_eq_left (s1.trans hf)] at Hk
        obtain ⟨_, st'⟩ := Hk.stand
        have mL := (st'.legs _ (List.getElem_mem i3)).2.1.dates
        have b1 := at' a (Or.inl a1.le)
        have b2 := at' (a + 1) (Or.inl a2.ge)
        rw [refOf_eq mE (i := a) (by omega) (by omega), refOf_eq mL (v := v) (i := a) (by omega) (by omega), refOf_eq mL (v := v + 1) (i := a + 1) (by omega) (by have := mL (show a + 1 < a + 1 + 1 by omega); omega), b1, b2, ← a2]
    rw [e0]
    refine zip_sum_le (fun l : StandLayer => 1 + q + (l.p₁ + 1 - l.p₀).toNat) (fun f : ℕ → ℕ => ∑ u ∈ Finset.Ico (f v) (f (v + 1)), r.I.seen W C.dom u) (4 * K * N.S) _ _ fun l hl => ?_
    have := h.marks_le_S hS hV hu le_rfl hg hC hf hl
    have e : 4 * K * N.S = 2 * (K * N.S) + 2 * K * N.S := by ring
    omega
  · exact Nat.zero_le _
  · -- a flat term with a later reference
    rw [ite_eq_right hf] at H
    set last := fun t => ((r.kit W (m + 1)).last C t).val with hl
    set last' := fun t => ((r.kit W k).last C t).val with hl'
    have hf' : (r.kit W (m + 1)).high C = false := by simpa using hf
    have same : ∀ t, r.I.date W g.birth ≤ t → t ≤ v + 1 → last' t = last t := fun t t1 t2 => s4 hf' t (srv t t1 t2)
    have top : topOf (r.I.seen W C.dom) last' (r.I.date W g.birth) v = topOf (r.I.seen W C.dom) last (r.I.date W g.birth) v := topOf_congr fun t t1 t2 => same t t1 (t2.trans (Nat.le_succ v))
    obtain ⟨t, t1, t2, e⟩ := topOf_at (r.I.seen W C.dom) last hb
    have ren := h.dues.renew (m + 1) (v + 1) hu _ le_rfl g hg C hC trivial hf' t (v + 1) (srv t t1 (by omega)) (by omega) (srv _ (by omega) le_rfl) ⟨v, rfl, see⟩
    have lt : last t < last (v + 1) := by rw [← e]; exact ht
    have ren : needP W r.I (r.kit W (m + 1)) C (last (v + 1)) ≤ K * N.S * ∑ u ∈ Finset.Ico (last t) (last (v + 1)), r.I.seen W C.dom u := ren lt
    rw [List.map_singleton, List.sum_singleton, top, e]
    refine ren.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl ?_)))
    rw [← same _ (by omega) le_rfl]
    exact le_topOf _ last' (by omega) le_rfl (Or.inr see)
  · exact Nat.zero_le _

/-! ### All events of a life -/

theorem sum_list_comm {α : Type} (s : Finset ℕ) (F : α → ℕ → ℕ) : ∀ L : List α, ∑ v ∈ s, (L.map fun a => F a v).sum = (L.map fun a => ∑ v ∈ s, F a v).sum
  | [] => by simp
  | a :: L => by simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, sum_list_comm s F L]

theorem sum_filter_mono {α : Type} (p : α → Bool) (f g : α → ℕ) : ∀ L : List α, (∀ a ∈ L, p a = true → f a ≤ g a) → ((L.filter p).map f).sum ≤ (L.map g).sum
  | [], _ => le_rfl
  | a :: L, h => by
    have h1 := sum_filter_mono p f g L fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h2 := h a List.mem_cons_self
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs with c
    · rw [List.map_cons, List.sum_cons]; have := h2 c; omega
    · omega

/-- Commands with different dates: a sum over the commands is at most a sum over the dates. -/
theorem sum_dates {mv q : ℕ → ℕ} {k b e : ℕ} (P : ℕ → ℕ → Prop) (h : ∀ m < k, mv m = 0 ∨ ∃ v, P m v ∧ b ≤ v ∧ v < e ∧ mv m ≤ q v) (inj : ∀ m m' v, m < m' → P m v → P m' v → False) :
    ∑ m ∈ Finset.range k, mv m ≤ ∑ v ∈ Finset.Ico b e, q v := by
  classical
  have h' : ∀ m, ∃ v, m < k → mv m ≠ 0 → P m v ∧ b ≤ v ∧ v < e ∧ mv m ≤ q v := fun m => by
    by_cases c : m < k
    · rcases h m c with z | ⟨v, hv⟩
      · exact ⟨0, fun _ n => absurd z n⟩
      · exact ⟨v, fun _ _ => hv⟩
    · exact ⟨0, fun c' => absurd c' c⟩
  choose f hf using h'
  set act := (Finset.range k).filter fun m => mv m ≠ 0 with ha
  have mem : ∀ m ∈ act, P m (f m) ∧ b ≤ f m ∧ f m < e ∧ mv m ≤ q (f m) := fun m hm => by
    obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hm
    exact hf m (Finset.mem_range.1 m1) m2
  have i : Set.InjOn f (act : Set ℕ) := fun m hm m' hm' e => by
    have p := (mem m hm).1
    have p' := (mem m' hm').1
    rw [← e] at p'
    rcases lt_trichotomy m m' with c | c | c
    · exact absurd p' fun p' => inj _ _ _ c p p'
    · exact c
    · exact absurd p' fun p' => inj _ _ _ c p' p
  calc ∑ m ∈ Finset.range k, mv m = ∑ m ∈ act, mv m := (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ m ∈ act, q (f m) := Finset.sum_le_sum fun m hm => (mem m hm).2.2.2
    _ = ∑ v ∈ act.image f, q v := (Finset.sum_image i).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset fun v hv => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_Ico.2 ⟨(mem m hm).2.1, (mem m hm).2.2.1⟩

/-- **All events of the life of a generation**, in any prefix: `≲ S` for each event that it sees. -/
theorem Body.move_all (h : Body Ψ N K Z Z' W r) (hr : r.Right (Ψ.of N Z Z') W N.S κ₀) (hS : 1 ≤ N.S) (hV : 1 ≤ N.V) (hK : 1 ≤ K) (hk : r.Upto k D) (hs : s ≤ r.I.loc W D) (hg : g ∈ (Ψ.m N Z Z' W r).G.V s) {q K₂ : ℕ} (hq : q ≤ N.S) {mv : ℕ → ℕ}
    (hm : ∀ m < k, mv m = 0 ∨ ∃ v e, r.cs[m]? = some (v + 1, .event e) ∧ g.dom.Sees e.c.2 ∧ g ∈ (Ψ.m N Z Z' W r).G.V (r.I.loc W (v + 1)) ∧ r.I.date W g.birth ≤ v ∧
      mv m ≤ K₂ * (1 + g.terms.length + ((g.terms.filter fun C => decide (C.dom.Sees e.c.2)).map (moveP W r.I (Ψ.depth N Z Z' W r (m + 1)) (r.kit W (m + 1)) q (r.I.date W g.birth) v)).sum)) :
    ∑ m ∈ Finset.range k, mv m ≤ 9 * K₂ * K ^ 3 * N.S * (Ψ.m N Z Z' W r).G.count g.dom g.birth ((Ψ.m N Z Z' W r).G.last g (r.I.loc W D)) := by
  have F := h.frame
  have G := F.good
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := life_ends G hk.le.2.1 hs hg
  set b := r.I.date W g.birth with hb
  set e := r.I.until_ W (Ψ.m N Z Z' W r).G g D with he
  have cnt : ∀ x : Box, r.I.d ≤ x.r₁ ∧ x.c₂ ≤ r.I.e → ∑ u ∈ Finset.Ico b e, r.I.seen W x u = (Ψ.m N Z Z' W r).G.count x g.birth ((Ψ.m N Z Z' W r).G.last g (r.I.loc W D)) := fun x hx => by
    have := F.shows.count_evs hx a1 a3 (a4.trans hk.le.2.2)
    rw [a2, a5] at this; exact this
  have gin : r.I.d ≤ g.dom.r₁ ∧ g.dom.c₂ ≤ r.I.e := by
    obtain ⟨-, c⟩ := (G.parts s).mem (List.mem_map_of_mem hg)
    unfold Box.Within tri at c
    rw [F.shows.ends.1, F.shows.ends.2] at c
    exact ⟨c.1.1, c.2.2⟩
  have tin : ∀ C ∈ g.terms, r.I.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ r.I.e := fun C hC => by
    obtain ⟨-, -, c⟩ := in_group G hg hC
    rwa [F.shows.ends.1, F.shows.ends.2] at c
  let R := fun C => refsOf (r.I.seen W C.dom) (Ψ.depth N Z Z' W r k) (r.kit W k) b C
  let p := fun v => K₂ * (5 * K ^ 3 * N.S * r.I.seen W g.dom v + 4 * K * N.S * (g.terms.map fun C => ((R C).map fun f => ∑ u ∈ Finset.Ico (f v) (f (v + 1)), r.I.seen W C.dom u).sum).sum)
  have step : ∑ m ∈ Finset.range k, mv m ≤ ∑ v ∈ Finset.Ico b e, p v := by
    refine sum_dates (fun m v => ∃ e, r.cs[m]? = some (v + 1, .event e)) (fun m hmk => (hm m hmk).imp id ?_) fun m m' v c ⟨_, x⟩ ⟨_, y⟩ => absurd (event_dates hr x y c) (lt_irrefl _)
    rintro ⟨v, ev, h1, h2, h3, h4, h5⟩
    obtain ⟨u1, ⟨u2, u3⟩, u4⟩ := event_at hr hk hmk h1
    have sv := serves_at G (u2.trans (Nat.le_succ v)) u3 h3
    refine ⟨v, ⟨ev, h1⟩, h4, sv.2, h5.trans (Nat.mul_le_mul_left _ (Nat.add_le_add ?_ ?_))⟩
    · have := h.terms_le hK hS u1 le_rfl h3
      have k3 : 1 ≤ K ^ 3 * N.S := Nat.mul_pos (Nat.pow_pos hK) hS
      calc 1 + g.terms.length ≤ 5 * K ^ 3 * N.S * 1 := by
            have e1 : 5 * K ^ 3 * N.S * 1 = 4 * K ^ 3 * N.S + K ^ 3 * N.S := by ring
            omega
        _ ≤ _ := Nat.mul_le_mul_left _ (u4 _ h2)
    · rw [← sum_map_mul']
      exact sum_filter_mono _ _ _ _ fun C hC hb => h.move_one hS hV hK hk hmk u1 u2 u3 h3 h4 hC (u4 _ (of_decide_eq_true hb)) hq
  refine step.trans ?_
  have inner : ∀ C ∈ g.terms, ∑ v ∈ Finset.Ico b e, ((R C).map fun f => ∑ u ∈ Finset.Ico (f v) (f (v + 1)), r.I.seen W C.dom u).sum ≤ K * (Ψ.m N Z Z' W r).G.count C.dom g.birth ((Ψ.m N Z Z' W r).G.last g (r.I.loc W D)) := fun C hC => by
    obtain ⟨r1, r2⟩ := h.refs_ok hK hk hs hg hC
    rw [← cnt C.dom (tin C hC), sum_list_comm]
    refine (sum_le_const _ _ _ fun f hf => ?_).trans (Nat.mul_le_mul_right _ r1)
    obtain ⟨f1, f2, f3⟩ := r2 f hf
    rw [steps_sum _ f f1 b e a3]
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico f2 f3)
  have total : ∑ v ∈ Finset.Ico b e, (g.terms.map fun C => ((R C).map fun f => ∑ u ∈ Finset.Ico (f v) (f (v + 1)), r.I.seen W C.dom u).sum).sum ≤ K * (K * (Ψ.m N Z Z' W r).G.count g.dom g.birth ((Ψ.m N Z Z' W r).G.last g (r.I.loc W D))) := by
    rw [sum_list_comm]
    refine (sum_map_le_sum_map inner).trans ?_
    rw [sum_map_mul']
    exact Nat.mul_le_mul_left _ (terms_count G hg _ _)
  have e0 : ∑ v ∈ Finset.Ico b e, p v = K₂ * (5 * K ^ 3 * N.S * ∑ v ∈ Finset.Ico b e, r.I.seen W g.dom v + 4 * K * N.S * ∑ v ∈ Finset.Ico b e, (g.terms.map fun C => ((R C).map fun f => ∑ u ∈ Finset.Ico (f v) (f (v + 1)), r.I.seen W C.dom u).sum).sum) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [e0, cnt g.dom gin]
  generalize (Ψ.m N Z Z' W r).G.count g.dom g.birth ((Ψ.m N Z Z' W r).G.last g (r.I.loc W D)) = c at *
  calc _ ≤ K₂ * (5 * K ^ 3 * N.S * c + 4 * K * N.S * (K * (K * c))) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ total) _)
    _ = _ := by ring

/-! ### The part -/

theorem count_le (hr : r.Right (Ψ.of N Z Z') W N.S κ₀) (h : r.starts k ≠ []) : r.φ.count ≤ N.S := by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨c, hc, -⟩ := List.mem_map.1 hd
  obtain ⟨c1, c2⟩ := List.mem_filter.1 hc
  have := (hr.fam c (List.mem_of_mem_take c1) c2).few
  unfold Fam.count
  split_ifs with q
  · have := this q; omega
  · exact Nat.zero_le _

/-- **`NameDues` from the price of each call**: R2, R5, B5 and (34) for the searches. -/
theorem name_dues {K₂ : ℕ} (hW : W.Ok B) (hr : r.Right (Ψ.of N Z Z') W N.S κ₀) (hS : 1 ≤ N.S) (hV : 1 ≤ N.V) (hK : 1 ≤ K) (h : Body Ψ N K Z Z' W r) (hc : NameCalls W Ψ N K₂ Z Z' r) : NameDues Ψ N (18 * K₂ * K ^ 4) Z Z' W r := by
  have F := h.frame
  have k4 : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ hK
  have k1 : K ≤ K ^ 4 := Nat.le_self_pow (by norm_num) K
  have k3 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right hK (by norm_num)
  refine ⟨fun k D hk g hg => ?_, fun k D L hL g hg => ?_, fun k D C V hC g hg => ?_⟩
  · by_cases c0 : r.starts k = []
    · rw [hc.none_ k g c0]; exact Nat.zero_le _
    have hq := count_le hr c0
    obtain ⟨s, hs, hg'⟩ := History.mem_made.1 hg
    obtain ⟨st, mv, a1, a2, a3⟩ := hc.names k D hk g hg
    refine a1.trans (Nat.add_le_add ?_ ?_)
    · rcases a2 with rfl | ⟨k', -, b1, b2⟩
      · exact Nat.zero_le _
      · have up := F.good.since hg' le_rfl (F.good.birth_le hg')
        have lb := (life_ends F.good hk.le.2.1 hs hg').1.2
        have := h.start_all hW hK hS b1.le.2 b1 lb.ge up hq
        exact (b2.trans (Nat.mul_le_mul_left _ this)).trans (le_of_eq (by ring))
    · refine (h.move_all hr hS hV hK hk hs hg' hq a3).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) k3
  · refine (hc.exposed k D L hL g hg).trans (Nat.add_le_add ?_ ?_)
    · calc _ ≤ K₂ * (touch L g.dom + 2 * K * touch L g.dom) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (terms_touch F.good hg L) _)
        _ = K₂ * (1 + 2 * K) * touch L g.dom := by ring
        _ ≤ K₂ * (18 * K ^ 4) * touch L g.dom := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = _ := by ring
    · split_ifs with c0
      · have up := change_at hr (c := .expose L) rfl hL
        have hq : r.φ.count ≤ N.S := count_le (k := k + 1) hr fun e => by
          have m : (D, Cmd.expose L) ∈ (r.cs.take (k + 1)).filter fun c => c.2.change := by
            obtain ⟨i1, i2⟩ := List.getElem?_eq_some_iff.1 hL
            exact List.mem_filter.2 ⟨List.mem_take_iff_getElem.2 ⟨k, by omega, i2⟩, rfl⟩
          have := List.mem_map_of_mem (f := Prod.fst) m
          unfold Script.starts at e
          rw [e] at this; exact List.not_mem_nil this
        have hD : D = r.I.D₀ := by
          rcases (hr.exposed k D L hL).2 with ⟨-, -, h1⟩ | ⟨π, h1, -⟩
          · exact h1
          · rw [c0] at h1; cases h1
        have b0 : g.birth = 0 := F.good.born g (by rw [hD, Place.loc_birth] at hg; exact hg)
        have db : r.I.date W g.birth = D := by rw [b0, Place.date_birth, hD]
        have := h.start_all hW hK hS ⟨up.le.2.1, up.le.2.2⟩ up le_rfl hg hq
        rw [db] at this
        exact (Nat.mul_le_mul_left _ this).trans (le_of_eq (by ring))
      · exact le_rfl
  · refine (Nat.mul_le_mul_right _ (hc.opened k D C V hC g)).trans (Nat.mul_le_mul ?_ (Nat.le_add_right _ _))
    calc K₂ = 1 * K₂ * 1 := by ring
      _ ≤ 18 * K₂ * K ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) k4

theorem NameDues.mono {a a' : ℕ} (h : NameDues Ψ N a Z Z' W r) (ha : a ≤ a') : NameDues Ψ N a' Z Z' W r := by
  refine ⟨fun k D hk g hg => (h.names k D hk g hg).trans ?_, fun k D L hL g hg => (h.exposed k D L hL g hg).trans (Nat.add_le_add (Nat.mul_le_mul_right _ ha) ?_), fun k D C V hC g hg => (h.opened k D C V hC g hg).trans (Nat.mul_le_mul_right _ ha)⟩
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha))
  · split_ifs
    · exact Nat.mul_le_mul_right _ ha
    · exact le_rfl

/-- **In the numbers of a step** (`FromFacts`): if one call costs at most `K₂ = (2L)^a K^a` times its price, then `NameDues` holds with the constant `K'` of `Big`, as soon as `b ≥ a + 5`. -/
theorem name_dues_big {b a K₂ K' : ℕ} {p : Par} {st : Stage} {r : Script (Φ.make st.N A A')} (hB : Big B b p st κ₀ K K') (hs : Setting B p st κ₀ (Ψ.of st.N Z Z') W r) (h : Body Ψ st.N K Z Z' W r)
    (h2 : K₂ ≤ (2 * PaperText.Below.bits p.n) ^ a * K ^ a) (hab : a + 5 ≤ b) (hc : NameCalls W Ψ st.N K₂ Z Z' r) : NameDues Ψ st.N K' Z Z' W r := by
  have hbit : 1 ≤ PaperText.Below.bits p.n := Nat.clog_pos (by norm_num) (by unfold PaperText.Below.NN; omega)
  have hS := hB.place.num.same.1
  have hr := hs.right
  rw [← hS] at hr
  have h1 := hB.par.one.1
  have hK : 1 ≤ K := (Nat.one_le_pow _ _ (by omega)).trans (hB.read.1.trans hB.read.2)
  refine (name_dues hs.truth.1 hr (by omega) hB.place.num.one.1 hK h hc).mono (le_trans ?_ hB.up)
  set β := 2 * PaperText.Below.bits p.n with hβ
  calc 18 * K₂ * K ^ 4 ≤ β ^ 5 * (β ^ a * K ^ a) * K ^ 4 := by
        have : 18 ≤ β ^ 5 := (by norm_num : 18 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left (by omega) 5)
        gcongr
    _ = β ^ (a + 5) * K ^ (a + 4) := by ring
    _ ≤ β ^ b * K ^ b := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hab) (Nat.pow_le_pow_right hK (by omega))

end RangeLIS.Curve.Ind
