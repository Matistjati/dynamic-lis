import RangeLIS.Machine.SafeAskSel

/-!
# Word-size conditions of a query (2): runs, and the change of weights

`monoRuns_safe`: the runs of a function below `hi` need `2 hi`, and the function is only asked below `hi`. `plusRuns_safe`: the sums of the values. `convert_safe`: the change of
weights of a request with values at most `n`: scores at most `2 n`, differences at most `3 n`. `fullRuns_safe`: with a list of runs with values at most `3 n` beside it: at most `6 n`.
`req_small`, `ask_small'`: the requests and asks as the procedures get them (`ReqOK`, `AskOK`, values at most `n`) are such requests.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg

variable {σ : Setting} {n c V V' : ℕ} {S : Split}

/-! ### Lists of runs -/

theorem monoRuns_safe {f : ℕ → Steps ℤ} {D : ℕ → Prop} {fuel lo hi : ℕ} (h : 2 * hi ≤ 2 ^ (σ.L - 1)) (hD : ∀ i < hi, D i) : monoRuns.Safe σ f fuel lo hi D := by
  refine ⟨fun _ _ h' => h' = hi, rfl, ?_⟩
  rintro fuel lo _ rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro k rfl h1; exact hD _ (by omega)
  · rintro k rfl h1; exact Setting.nat (by omega)
  · rintro k rfl h1 _ rfl; exact searchS_safe h fun m _ h2 => hD m h2
  · rintro k rfl h1 _ rfl _ rfl; rfl

theorem plusRuns_safe (hB : Ample σ n c) (hV : V + V' ≤ 6 * n + 8) {l l' : List Run} (h : Light V l) (h' : Light V' l') : plusRuns.Safe σ l l' := by
  refine ⟨fun l l' => Light V l ∧ Light V' l', ⟨h, h'⟩, ?_⟩
  rintro l l' ⟨h, h'⟩
  have tl : ∀ {V : ℕ} {a : Run} {l : List Run}, Light V (a :: l) → Light V l := fun h r hr => h r (List.mem_cons_of_mem _ hr)
  have s : ∀ {a b : Run} {l l' : List Run}, Light V (a :: l) → Light V' (b :: l') → σ.fits (a.val + b.val) := fun {a b l l'} h h' => by
    have h1 := h a List.mem_cons_self
    have h2 := h' b List.mem_cons_self
    refine hB.int ((abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_))
    exact_mod_cast hV
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro a l rfl b l' rfl
  · exact fun _ => ⟨tl h, h'⟩
  · exact fun _ => s h h'
  · exact fun _ _ => ⟨h, tl h'⟩
  · exact fun _ _ => s h h'
  · exact fun _ _ => ⟨tl h, tl h'⟩
  · exact fun _ _ => s h h'

/-! ### The change of weights -/

theorem convVal_safe (h : SelGood n S) (hB : Ample σ n c) (y : ℕ) {r : Run} (hr : |r.val| ≤ (n : ℤ)) (i : ℕ) : convVal.Safe σ S y r i := by
  refine ⟨runBest_safe h hB _ _ hr _ _, h.ask hB _ _ _ _, ?_⟩
  rintro _ rfl _ rfl
  have := convVal_small h.2 y hr i
  simp only [convVal, val_bind, val_pure] at this
  exact hB.int (this.trans (by push_cast; omega))

theorem convGo_safe (h : SelGood n S) (hB : Ample σ n c) {J : Job} (hJ : J.box.x1 ≤ n) {rs : List Run} (hr : Light n rs) (l : ℕ) : convGo.Safe σ S J rs l := by
  have hn := hB.num
  refine ⟨fun S' J' rs _ => S' = S ∧ J' = J ∧ Light n rs, ⟨rfl, rfl, hr⟩, ?_⟩
  rintro S' J' rs l ⟨rfl, rfl, hr⟩
  have e : ∀ r : Run, (TreeAlg.searchS (fun i => do let r' ← J'.sel.pick i; return decide (r.lo < r'.lo)) l (J'.box.x1 + 1)).val ≤ n + 1 := fun r =>
    (searchS_le _ _ _).trans (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro r rs rfl; exact hB.nat (by omega)
  · rintro r rs rfl; exact searchS_safe (by omega) fun _ _ _ => trivial
  · rintro r rs rfl _ rfl
    exact searchS_safe (by have := e r; omega) fun _ _ _ => h.ask hB _ _ _ _
  · rintro r rs rfl _ rfl _ rfl
    exact monoRuns_safe (by have := (searchS_le (fun i => do let f ← splitBest S' i J'.y i J'.y; return decide (r.lo ≤ f.2)) l _).trans (e r); omega)
      fun _ _ => convVal_safe h hB _ (hr r List.mem_cons_self) _
  · rintro r rs rfl _ rfl _ rfl
    exact monoRuns_safe (by have := e r; omega) fun _ _ => convVal_safe h hB _ (hr r List.mem_cons_self) _
  · rintro r rs rfl _ rfl; exact ⟨rfl, rfl, fun s hs => hr s (List.mem_cons_of_mem _ hs)⟩

theorem convert_safe (h : SelGood n S) (hB : Ample σ n c) {J : Job} (hJ : Words.weighted n n J) : Job.convert.Safe σ S J := convGo_safe h hB hJ.1.1.2.1 (req_light hJ.1) _

theorem fullRuns_safe (h : SelGood n S) (hB : Ample σ n c) {J : Job} (hJ : Words.weighted n n J) {rs : List Run} (hr : Light (3 * n) rs) : fullRuns.Safe σ S (J, rs) := by
  refine ⟨convert_safe h hB hJ, ?_⟩
  rintro _ rfl
  exact plusRuns_safe hB (V := 3 * n) (V' := 2 * n + n) (by omega) hr fun r hr => (convert_small h.2 hJ r hr).2.2

/-! ### Requests and asks -/

theorem req_small {q : Req} (h : ReqOK n q) (hV : Light V q.runs) : Words.req n V q := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
  have hz := h5.trans h6
  refine ⟨⟨h3.trans (h2.trans hz), h4.trans hz, h2.trans hz, hz⟩, h6, fun r hr => ?_⟩
  · obtain ⟨c1, c2, c3⟩ := V9.covers_mem h7 r hr
    exact ⟨by omega, by omega, hV r hr⟩

theorem ask_small' {C : Type} {b : Block C} {rev : Bool} {a : Ask} (h : AskOK n b rev a) (hV : Light V a.job.runs) : Words.weighted n V a.job ∧ a.x ≤ n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hq := req_small h1 hV
  have := mkJob_small (S := b.selD rev) hq
  rw [← h4] at this
  exact ⟨this, h3.trans hq.1.2.1⟩

end RangeLIS.Machine
