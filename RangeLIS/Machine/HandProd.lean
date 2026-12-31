import RangeLIS.Machine.HandTree

/-!
# Hand-counted functions, 6: the index of a product

`KP.pBuild` and `KP.pQuery` of `ProductIndexDefs.lean`. `pQuery` has an exact equation. `pBuild` charges its own passes by the length of the first list also
where it reads the second one, so its program returns the count as a number (`meter`), and `repack` makes the rule: at most `4 (1 + count)` steps.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

encode RangeLIS.KP.PIdx

namespace RangeLIS.Machine

open Steps Hand

def P.RangeLIS.KP.pBuild (Ls Ds : List ℕ) : Steps KP.PIdx := ofPair (_root_.RangeLIS.KP.pBuild Ls Ds)
def P.RangeLIS.KP.pQuery (I : KP.PIdx) (a b : ℕ) : Steps ℤ := ofPair (_root_.RangeLIS.KP.pQuery I a b)

@[cert_eqn] theorem pQuery_eqn (I : KP.PIdx) (a b : ℕ) : P.RangeLIS.KP.pQuery I a b = (do
    tick
    let i := (a + 1) * (I.q + 1)
    let k := (b + 1) * (I.q + 1)
    let x ← P.RangeLIS.mtQuery I.tree (i - 1) 0
    let y ← P.RangeLIS.mtQuery I.tree (i - 1) k
    let c ← P.RangeLIS.bsearch (fun j => decide (b < I.dv.getD j 0)) 0 I.dv.size
    return (c : ℤ) - ((x - y : ℕ) : ℤ)) := by
  unfold P.RangeLIS.KP.pQuery P.RangeLIS.mtQuery P.RangeLIS.bsearch
  exact ext (by simp [KP.pQuery]) (by simp [KP.pQuery]; omega)

namespace Hand

/-- `pBuild` with its count. -/
def pBuildM (Ls Ds : List ℕ) : Steps (KP.PIdx × ℕ) := do
  let q ← lenE Ls
  let zl ← zipE Ls 0
  let a ← mapE (fun x => (KP.label q x.1 x.2, some x.2)) zl
  let A ← meter (P.RangeLIS.msort KP.fstLe q a)
  let zd ← zipE Ds 0
  let b ← mapE (fun x => (KP.label q x.1 x.2, some x.2)) zd
  let B ← meter (P.RangeLIS.msort KP.fstLe q b)
  let p ← meter (P.RangeLIS.ant (Nat.log 2 q + 1) 0 A.1 B.1)
  let V ← mapE KP.treePt p.1.1
  let m ← lenE V
  let T ← meter (P.RangeLIS.mtBuild m V)
  let S ← meter (P.RangeLIS.msort (fun x y => decide (x ≤ y)) q Ds)
  let dv ← toArrayL S.1
  return (⟨q, dv, T.1.1⟩, A.2 + B.2 + p.2 + T.2 + S.2 + 8 * q + 1)

theorem pBuildM_val (Ls Ds : List ℕ) : (pBuildM Ls Ds).val = ((P.RangeLIS.KP.pBuild Ls Ds).val, (P.RangeLIS.KP.pBuild Ls Ds).cost) := by
  simp only [pBuildM, P.RangeLIS.KP.pBuild, P.RangeLIS.msort, P.RangeLIS.ant, P.RangeLIS.mtBuild, KP.pBuild, KP.rawL, val_bind, val_pure, val_ofPair,
    cost_ofPair, lenE_val, zipE_val, mapE_val, meter_val, val_toArrayL]

/-- Each element of the second list is paid for by the product (if the first list is empty) or by the sorting. -/
theorem pBuild_second (Ls Ds : List ℕ) : Ds.length ≤ (_root_.RangeLIS.KP.pBuild Ls Ds).2 := by
  rcases Ls with _ | ⟨x, Ls⟩
  · have h : (_root_.RangeLIS.msort KP.fstLe 0 (KP.rawL 0 Ds)).1.length = Ds.length := by simp [msort_length, KP.rawL]
    have : ∀ (B : View), B.length ≤ (_root_.RangeLIS.ant 1 0 [] B).2 := fun B => by simp only [ant, List.isEmpty_nil, Bool.true_or, ite_true]; omega
    have := this (_root_.RangeLIS.msort KP.fstLe 0 (KP.rawL 0 Ds)).1
    simp only [KP.pBuild, List.length_nil, Nat.log_zero_right, Nat.zero_add, show (_root_.RangeLIS.msort KP.fstLe 0 (KP.rawL 0 [])).1 = [] from rfl]
    omega
  · have : ∀ (f : ℕ) (l : List ℕ), l.length ≤ (_root_.RangeLIS.msort (fun x y => decide (x ≤ y)) (f + 1) l).2 := fun f l => by
      simp only [msort]; split_ifs <;> simp only <;> omega
    have := this Ls.length Ds
    simp only [KP.pBuild, List.length_cons]
    omega

theorem pBuildM_cost (Ls Ds : List ℕ) : (pBuildM Ls Ds).cost ≤ 4 * (1 + (P.RangeLIS.KP.pBuild Ls Ds).cost) := by
  have h := pBuild_second Ls Ds
  have l1 := (ant_length (Nat.log 2 Ls.length + 1) 0 (_root_.RangeLIS.msort KP.fstLe Ls.length (KP.rawL Ls.length Ls)).1
    (_root_.RangeLIS.msort KP.fstLe Ls.length (KP.rawL Ls.length Ds)).1).1
  have l2 := msort_length KP.fstLe Ls.length (KP.rawL Ls.length Ls)
  have l3 : (KP.rawL Ls.length Ls).length = Ls.length := by simp [KP.rawL]
  have l4 := msort_length (fun x y => decide (x ≤ y)) Ls.length Ds
  rw [l2, l3] at l1
  simp only [KP.rawL] at l1
  simp only [pBuildM, P.RangeLIS.KP.pBuild, P.RangeLIS.msort, P.RangeLIS.ant, P.RangeLIS.mtBuild, KP.pBuild, KP.rawL, val_bind, cost_bind, val_pure,
    cost_pure, val_ofPair, cost_ofPair, lenE_val, lenE_cost, zipE_val, zipE_cost, mapE_val, mapE_cost, meter_val, meter_cost, cost_toArrayL, List.length_map,
    List.length_zipIdx] at h ⊢
  omega

end Hand

end RangeLIS.Machine

translate RangeLIS.Machine.P.RangeLIS.KP.pQuery RangeLIS.Machine.Hand.pBuildM

namespace RangeLIS.Machine

open Steps Hand C.RangeLIS.Machine.P.RangeLIS C.RangeLIS.Machine.Hand

variable {σ : Setting}

/-! ### The partners in a product are labels of the other factor -/

theorem adv_mem (act : ℕ → ℕ × Bool × Option ℕ → Bool) (t : ℕ) (ys : TView) (need : ℕ) : ∀ e ∈ (_root_.RangeLIS.adv act t ys need).1, e ∈ ys := by
  induction ys generalizing need with
  | nil => simp [_root_.RangeLIS.adv]
  | cons y ys ih =>
    intro e he
    simp only [_root_.RangeLIS.adv] at he
    split_ifs at he
    · cases need with
      | zero => exact he
      | succ k => exact List.mem_cons_of_mem _ (ih _ e he)
    · exact List.mem_cons_of_mem _ (ih _ e he)

theorem rowGo_partner {p : ℕ → Prop} (xs ys : TView) (h : ∀ e ∈ xs, ∀ c ∈ e.2.2, p c) (h' : ∀ e ∈ ys, p e.1) :
    ∀ e ∈ (_root_.RangeLIS.rowGo xs ys).1, ∀ c ∈ e.2, p c := by
  induction xs generalizing ys with
  | nil => simp [_root_.RangeLIS.rowGo]
  | cons e xs ih =>
    obtain ⟨r, hi, c⟩ := e
    simp only [_root_.RangeLIS.rowGo, List.mem_cons, forall_eq_or_imp]
    refine ⟨?_, ih _ (fun e he => h e (List.mem_cons_of_mem _ he)) fun e he => h' e (adv_mem _ _ _ _ e he)⟩
    intro c' hc
    split_ifs at hc
    · cases ys with
      | nil => simp [headL] at hc
      | cons y ys => simp only [headL, List.head?_cons, Option.map_some, Option.mem_some_iff] at hc; subst hc; exact h' _ List.mem_cons_self
    · exact h _ List.mem_cons_self c' hc

theorem ant_partner {p : ℕ → Prop} (d lo : ℕ) (A B : View) (h : ∀ e ∈ B, p e.1) : ∀ e ∈ (_root_.RangeLIS.ant d lo A B).1.1, ∀ c ∈ e.2, p c := by
  have none : ∀ e ∈ blank A, ∀ c ∈ e.2, p c := by
    intro e he c hc
    simp only [blank, List.mem_map] at he
    obtain ⟨a, _, rfl⟩ := he
    simp at hc
  induction d generalizing lo A B with
  | zero =>
    by_cases e : (A.isEmpty || B.isEmpty) = true
    · simpa only [ant, e, ite_true] using none
    · simp only [ant, e, ite_false, Bool.false_eq_true, List.mem_map]
      rintro _ ⟨a, _, rfl⟩ c hc
      obtain ⟨_, _, hc⟩ := Option.mem_bind_iff.1 hc
      simp only [firstSome, Option.mem_def, Option.map_eq_some_iff] at hc
      obtain ⟨b, hb, rfl⟩ := hc
      exact h b (List.mem_of_find?_eq_some hb)
  | succ d ih =>
    by_cases e : (A.isEmpty || B.isEmpty) = true
    · simpa only [ant, e, ite_true] using none
    · simp only [ant, e, ite_false, rowPass, List.mem_reverse, Bool.false_eq_true]
      have blank' : ∀ U : View, ∀ e ∈ blank U, ∀ c ∈ e.2, p c := by
        intro U e he c hc
        simp only [blank, List.mem_map] at he
        obtain ⟨a, _, rfl⟩ := he
        simp at hc
      have h1 := fun U lo q => ih lo U (B.filter q) (fun e he => h e (List.mem_of_mem_filter he)) (blank' U)
      refine rowGo_partner _ _ ?_ fun e he => merge_all (p := p) ?_ ?_ e (adv_mem _ _ _ _ e he)
      · intro e he
        simp only [List.mem_reverse, mergeL, tagV, List.mem_merge, List.mem_map] at he
        rcases he with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
        · exact h1 _ _ _ a ha
        · exact h1 _ _ _ a ha
      · exact (ant_all (p := p) _ _ _ _).2 fun e he => h e (List.mem_of_mem_filter he)
      · exact (ant_all (p := p) _ _ _ _).2 fun e he => h e (List.mem_of_mem_filter he)

/-! ### Which numbers are made -/

/-- What is asked for building: the labels `value (q + 1) + place` fit, for the values of both lists. -/
def PBuildOk (σ : Setting) (Ls Ds : List ℕ) : Prop := ∀ v ∈ Ls ++ Ds, Small σ (v * (Ls.length + 1) + (Ls.length + Ds.length) + 1)

theorem rawL_ok {q : ℕ} {Ls Ds vs : List ℕ} (h : ∀ v ∈ vs, Small σ (v * (q + 1) + (Ls.length + Ds.length) + 1)) (hv : vs.length ≤ Ls.length + Ds.length) :
    ∀ e ∈ KP.rawL q vs, Small σ (e.1 + 1) := by
  intro e he
  simp only [KP.rawL, List.mem_map] at he
  obtain ⟨⟨v, i⟩, hx, rfl⟩ := he
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hx)
  have hm : v ∈ vs := by rw [← show vs[i] = v from hx]; exact List.getElem_mem hi
  exact (h v hm).mono (by simp only [KP.label]; have : i < vs.length := hi; omega)

theorem pBuildM_safe {Ls Ds : List ℕ} (h : PBuildOk σ Ls Ds) (hc : (_root_.RangeLIS.KP.pBuild Ls Ds).2 ≤ σ.lim) : pBuildM.Safe σ Ls Ds := by
  have hs : Small σ (_root_.RangeLIS.KP.pBuild Ls Ds).2 := .of_lim hc
  have hd := pBuild_second Ls Ds
  have hl : Nat.log 2 Ls.length ≤ Ls.length := Charges.log_le_self _
  have hq : 8 * Ls.length + 2 ≤ (_root_.RangeLIS.KP.pBuild Ls Ds).2 := by
    have := Charges.msort_pos KP.fstLe Ls.length (KP.rawL Ls.length Ls)
    simp only [KP.pBuild]; omega
  have oL := rawL_ok (vs := Ls) (fun v hv => h v (List.mem_append_left _ hv)) (by omega)
  have oD := rawL_ok (vs := Ds) (fun v hv => h v (List.mem_append_right _ hv)) (by omega)
  have oA : ∀ e ∈ (_root_.RangeLIS.msort KP.fstLe Ls.length (KP.rawL Ls.length Ls)).1, Small σ (e.1 + 1) := fun e he => oL e ((msort_perm _ _ _).subset he)
  have oB : ∀ e ∈ (_root_.RangeLIS.msort KP.fstLe Ls.length (KP.rawL Ls.length Ds)).1, Small σ (e.1 + 1) := fun e he => oD e ((msort_perm _ _ _).subset he)
  have oP := ant_partner (p := fun a => Small σ (a + 1)) (Nat.log 2 Ls.length + 1) 0 (_root_.RangeLIS.msort KP.fstLe Ls.length (KP.rawL Ls.length Ls)).1 _ oB
  have l1 := (ant_length (Nat.log 2 Ls.length + 1) 0 (_root_.RangeLIS.msort KP.fstLe Ls.length (KP.rawL Ls.length Ls)).1
    (_root_.RangeLIS.msort KP.fstLe Ls.length (KP.rawL Ls.length Ds)).1).1
  have l2 := msort_length KP.fstLe Ls.length (KP.rawL Ls.length Ls)
  have l3 : (KP.rawL Ls.length Ls).length = Ls.length := by simp [KP.rawL]
  rw [l2, l3] at l1
  have lab : ∀ vs : List ℕ, (∀ e ∈ KP.rawL Ls.length vs, Small σ (e.1 + 1)) → ∀ x ∈ vs.zipIdx, C.RangeLIS.KP.label.Safe σ Ls.length x.1 x.2 := by
    intro vs hv x hx
    have := hv _ (List.mem_map_of_mem hx)
    simp only [KP.label] at this
    exact ⟨hs.fits' (by omega), this.fits' (by omega), this.fits' (by omega)⟩
  have two : Tiny σ (0 + 2 ^ (Nat.log 2 Ls.length + 1)) := (Tiny.of_lim hc).mono (by
    rcases Nat.eq_zero_or_pos Ls.length with e | e
    · simp only [e, Nat.log_zero_right] at hq ⊢; omega
    · have := Nat.pow_log_le_self 2 e.ne'
      rw [pow_succ]; omega)
  have sum := hs
  simp only [KP.pBuild] at sum
  simp only [KP.rawL] at oL oD oA oB oP l1 sum lab
  unfold C.RangeLIS.Machine.Hand.pBuildM.Safe
  simp only [lenE_val, zipE_val, mapE_val, meter_val, P.RangeLIS.msort, P.RangeLIS.ant, P.RangeLIS.mtBuild, val_ofPair, cost_ofPair]
  repeat' apply And.intro
  all_goals intros; subst_vars; try dsimp only
  all_goals first
    | omega
    | exact lenE_safe σ (hs.mono (by omega))
    | exact lenE_safe σ (hs.mono (by simp only [List.length_map]; omega))
    | exact zipE_safe σ (hs.mono (by omega))
    | exact mapE_safe σ (lab _ oL)
    | exact mapE_safe σ (lab _ oD)
    | exact ⟨two, oA, oB⟩
    | exact mapE_safe σ fun e he => fun c hc => (oP e he c hc).fits
    | exact hs.fits' (by omega)
    | exact sum.fits' (by omega)

/-- What is asked for a query. -/
def PQueryOk (σ : Setting) (I : KP.PIdx) (a b : ℕ) : Prop :=
  Small σ ((a + 1) * (I.q + 1)) ∧ Small σ ((b + 1) * (I.q + 1)) ∧ Small σ (2 * I.tree.room) ∧ Small σ (2 * I.dv.size)

theorem bsearch_le (p : ℕ → Bool) (lo hi : ℕ) : (_root_.RangeLIS.bsearch p lo hi).1 ≤ hi := by
  fun_induction _root_.RangeLIS.bsearch p lo hi <;> simp only <;> omega

theorem pQuery_safe {I : KP.PIdx} {a b : ℕ} (h : PQueryOk σ I a b) : KP.pQuery.Safe σ I a b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : a + 1 ≤ (a + 1) * (I.q + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have e2 : b + 1 ≤ (b + 1) * (I.q + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have e3 : I.q + 1 ≤ (b + 1) * (I.q + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine ⟨h1.fits' e1, h2.fits' e3, h1.fits, h2.fits' e2, h2.fits' e3, h2.fits, h3, h3, h4, ?_⟩
  rintro _ rfl _ rfl _ rfl _ rfl _ rfl
  have b1 := mtQuery_room I.tree ((a + 1) * (I.q + 1) - 1) 0
  have b2 := bsearch_le (fun j => decide (b < I.dv.getD j 0)) 0 I.dv.size
  simp only [P.RangeLIS.mtQuery, P.RangeLIS.bsearch, val_ofPair]
  rcases Nat.le_total I.tree.room I.dv.size with h | h
  · exact h4.fitsInt (by omega)
  · exact h3.fitsInt (by omega)

/-! ### An index is stored in the same way on the machine that counts more steps -/

theorem array_wide {r n : ℕ} (h : σ.Slow (r + 1)) (a : Array ℕ) (v : V) :
    (Ty.array (σ.wide h) (Ty.nat (σ.wide h))).R n a v ↔ (Ty.array σ (Ty.nat σ)).R n a v :=
  and_congr_right fun _ => exists_congr fun p => and_congr_right fun _ => (arr_at (σ := σ.wide h) (m := n) p v).trans (arr_at (σ := σ) (m := n) p v).symm

theorem mtree_wide {r n : ℕ} (h : σ.Slow (r + 1)) : ∀ (T : MTree) (v : V), C.RangeLIS.MTree.R (σ.wide h) n T v ↔ C.RangeLIS.MTree.R σ n T v
  | .nil, _ => by simp only [C.RangeLIS.MTree.R]
  | .leaf _ _, _ => by simp only [C.RangeLIS.MTree.R]; exact Iff.rfl
  | .node _ _ L R, _ => by simp only [C.RangeLIS.MTree.R, mtree_wide h L, mtree_wide h R, array_wide]; exact Iff.rfl

theorem index_wide {r n : ℕ} (h : σ.Slow (r + 1)) : ∀ (I : KP.PIdx) (v : V), (C.RangeLIS.KP.PIdx.ty (σ.wide h)).R n I v → (C.RangeLIS.KP.PIdx.ty σ).R n I v
  | ⟨q, d, T⟩, v => fun H => by
    simp only [C.RangeLIS.KP.PIdx.ty, C.RangeLIS.KP.PIdx.R, C.RangeLIS.MTree.ty] at H ⊢
    obtain ⟨a, b, c, e, h1, h2, h3⟩ := H
    exact ⟨a, b, c, e, h1, (array_wide h _ _).1 h2, (mtree_wide h T c).1 h3⟩

/-! ### The rules -/

variable {n K : ℕ} {ρ c₁ c₂ c₃ : V} {κ₁ κ₂ κ₃ : ℕ}

/-- **`pQuery`**, for a small index. -/
@[cert] theorem pQueryRule (slow : σ.Slow 1) {I : KP.PIdx} {a b : ℕ} (h₁ : Cert σ n K ρ I c₁ (C.RangeLIS.KP.PIdx.ty σ) κ₁)
    (h₂ : Cert σ n K ρ a c₂ (Ty.nat σ) κ₂) (h₃ : Cert σ n K ρ b c₃ (Ty.nat σ) κ₃) (hK : KP.pQuery.req ≤ K) (ok : PQueryOk σ I a b) :
    Cert σ n K ρ (P.RangeLIS.KP.pQuery I a b) (seq (both c₁ (both c₂ c₃)) KP.pQuery.code) (Ty.steps (Ty.int σ))
      (κ₁ + (κ₂ + κ₃ + 3) + 3 + KP.pQuery.k + 2) := KP.pQuery.cert slow I a b h₁ h₂ h₃ hK (pQuery_safe ok)

/-- **`pBuild`**, for lists of small numbers. -/
@[cert] theorem pBuildRule (slow : σ.Slow 2) {Ls Ds : List ℕ} (h₁ : Cert σ n K ρ Ls c₁ (Ty.list (Ty.nat σ)) κ₁)
    (h₂ : Cert σ n K ρ Ds c₂ (Ty.list (Ty.nat σ)) κ₂) (hK : pBuildM.req * 4 ≤ K) (ok : PBuildOk σ Ls Ds) :
    Cert σ n K ρ (P.RangeLIS.KP.pBuild Ls Ds) (seq (both c₁ c₂) (seq (seq (both (path [false]) (path [true])) pBuildM.code) fst))
      (Ty.steps (C.RangeLIS.KP.PIdx.ty σ)) (κ₁ + κ₂ + (pBuildM.k + pBuildM.req * 4 + 60)) := fun hn hc => by
  obtain ⟨v₁, r1, e1⟩ := h₁.free hn
  obtain ⟨v₂, r2, e2⟩ := h₂.free hn
  have hc' : (_root_.RangeLIS.KP.pBuild Ls Ds).2 ≤ σ.lim := le_trans (show (P.RangeLIS.KP.pBuild Ls Ds).cost ≤ n from hc) hn
  have cert := pBuildM.cert (σ := σ.wide (r := 1) slow) ((σ.wide_slow slow)) Ls Ds (K := pBuildM.req) (n := σ.lim * 2 ^ 8) (ρ := V.pair v₁ v₂)
    (at_ (m := σ.lim * 2 ^ 8) (A := Ty.list (Ty.nat σ)) (Flat.flat r1) [false] rfl rfl) (at_ (m := σ.lim * 2 ^ 8) (A := Ty.list (Ty.nat σ)) (Flat.flat r2) [true] rfl rfl) le_rfl
    (pBuildM_safe (σ := σ.wide slow) ok (hc'.trans (Nat.le_mul_of_pos_right _ (by decide))))
  have cert' : Cert _ _ _ _ _ _ (Ty.steps (((C.RangeLIS.KP.PIdx.ty σ).at n).prod (Ty.nat σ))) _ := fun a b => by
    obtain ⟨_, ⟨_, rfl, u, w, rfl, h, h'⟩, e⟩ := cert a b
    exact ⟨_, ⟨_, rfl, u, w, rfl, index_wide slow _ _ (Flat.flat h), h'⟩, e⟩
  obtain ⟨w, h6, e4⟩ := repack (e := P.RangeLIS.KP.pBuild Ls Ds) (b := 4) slow cert' (pBuildM_val Ls Ds) (pBuildM_cost Ls Ds) (by decide) hK hn hc
  refine ⟨w, h6, ((e1.both e2).seq e4).mono ?_⟩
  simp only [List.length_cons, List.length_nil]
  generalize pBuildM.k = k at *
  generalize pBuildM.req = r at *
  tb σ

end RangeLIS.Machine
