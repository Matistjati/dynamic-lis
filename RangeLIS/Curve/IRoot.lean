import RangeLIS.Curve.IInduct
import RangeLIS.Curve.ITotal

/-!
# The root: the claims for the outermost group give `Run.Claims`

**Paper:** `lem:query`, `lem:assignments`.  `outermost` belongs to `lem:query` and `lem:assignments`.

E1: "Rebuild the whole group with fresh records after each epoch."  The root is the whole file: the slab `(0, X]`, the labels `0 … n`, every event is its own, no incoming family.  The epoch `k` is a group that is born at the date `k E` and lives until `(k+1) E`.

`rootEpoch`: one epoch, from the programs `A` and their meaning; its accounts, doors and prices are those of `Claims`.  `root`: its claims.  `rootRun`, `root_run`: the whole run with the file of paper 2 (`file`, `events`: lem:file).
A true history is finite and `Run.Claims` asks for every epoch; after the last complete epoch `N` of the history the run repeats it, and no date of the first `N` epochs sees this.
`root_right` shows that the premises of `Holds` can be met.  Everything in this file is proved from the parts.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (bits Ev)

/-- The whole file as a group that is born at the date `D₀`. -/
def rootPlace (W : Truth) (D₀ : ℕ) : Place := ⟨false, 0, W.X, 0, W.n, D₀⟩

/-- The life of the root in the epoch `k`: no family, every event. -/
noncomputable def rootScript (A : Maker) (W : Truth) (E k : ℕ) : Script A where
  I := rootPlace W (k * E)
  φ := ⟨true, 1, 0, fun _ => 0, fun _ _ _ => 0⟩
  Q := fun _ => ⟨1, 0, fun _ => return 0, fun _ _ _ => return 0, fun _ _ _ => return 0⟩
  Z := ((rootPlace W (k * E)).pop W (k * E)).toList.mergeSort fun c c' => decide (c.1 ≤ c'.1)
  cs := (((W.es.drop (k * E)).take E).zipIdx (k * E + 1)).map fun x => (x.2, .event x.1)
  now := (k + 1) * E

/-- One epoch, with accounts for its steps. -/
noncomputable def rootEpoch (A : Maker) (Z : Spec A) (W : Truth) (a : Accounts) (E k : ℕ) : Rates.Epoch :=
  let r := rootScript A W E k
  let M := Z.of W r
  { G := M.G, recs := M.recs, PC := M.PC, born := a.born, fin := a.fin, spent := a.spent
    build := (A.birth W.seed r.I r.Z).cost
    event := fun t => r.price W.seed t
    door := fun t => A.door (r.play W.seed t) (k * E + t) }

/-- The run of the program `A` on the file `W`; `a k`: accounts for the epoch `k`, which only the statements use. -/
noncomputable def rootRun (A : Maker) (Z : Spec A) (W : Truth) (a : ℕ → Accounts) (E N : ℕ) (events file : ℕ → ℕ) : Rates.Run := ⟨E, fun k => rootEpoch A Z W (a k) E (min k N), events, file⟩

variable {B : ℕ} {p : Par} {U : Num} {h κ₀ K E k N : ℕ} {A : Maker} {Z : Spec A} {W : Truth}

/-! ### The root life is right -/

section Right

variable (hW : W.Ok B) (hk : (k + 1) * E ≤ W.es.length)
include hW

theorem root_own (D₀ u t : ℕ) : (rootPlace W D₀).own W u t = (W.es.take t).drop u := by
  unfold Place.own rootPlace PaperText.Below.evsAt
  simp only [Bool.false_eq_true, if_false]
  exact List.filter_eq_self.2 fun v hv => decide_eq_true (hW.inside.2 v (List.mem_of_mem_take (List.mem_of_mem_drop hv)))

theorem root_loc {D₀ t : ℕ} (h : D₀ + t ≤ W.es.length) : (rootPlace W D₀).loc W (D₀ + t) = t := by
  unfold Place.loc; rw [root_own hW]
  show ((W.es.take (D₀ + t)).drop D₀).length = t
  rw [List.length_drop, List.length_take]; omega

/-- At most one point at each height. -/
theorem root_pop (D₀ : ℕ) : ((rootPlace W D₀).pop W D₀).card ≤ W.n := by
  have h1 := (PaperText.Below.ptsAt_run (X := W.X) (n := W.n) hW.run hW.one false (le_refl D₀)).1
  have h2 : ((rootPlace W D₀).pop W D₀).image Prod.snd ⊆ Finset.Ioc (0 : ℤ) W.n := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_Ioc.2 (Finset.mem_filter.1 hc).2.2
  have h3 : ((rootPlace W D₀).pop W D₀).card = (((rootPlace W D₀).pop W D₀).image Prod.snd).card := by
    refine (Finset.card_image_of_injOn fun c hc c' hc' e => ?_).symm
    exact h1 c (Finset.mem_filter.1 hc).1 c' (Finset.mem_filter.1 hc').1 (Or.inr e)
  rw [h3]; exact (Finset.card_le_card h2).trans (by simp)

omit hW in
theorem dated_eq (es : List Ev) : ∀ m a, a + m ≤ es.length →
    (((es.drop a).take m).zipIdx (a + 1)).map (fun x => ((x.2, x.1) : ℕ × Ev)) = (List.range' (a + 1) m).flatMap fun D => ((es.take D).drop (D - 1)).map fun v => (D, v)
  | 0, a, _ => by simp
  | m + 1, a, h => by
    have ha : a < es.length := by omega
    have e : (es.take (a + 1)).drop a = [es[a]] := by
      rw [List.take_succ_eq_append_getElem ha, List.drop_append_of_le_length (by rw [List.length_take]; omega), List.drop_eq_nil_of_le (by rw [List.length_take]; omega), List.nil_append]
    rw [List.drop_eq_getElem_cons ha, List.take_succ_cons, List.zipIdx_cons, List.map_cons, dated_eq es m (a + 1) (by omega), List.range'_succ, List.flatMap_cons, Nat.add_sub_cancel, e]
    rfl

include hk

omit hW in
theorem root_length (A : Maker) : (rootScript A W E k).cs.length = E := by
  rw [Nat.succ_mul] at hk
  show (List.map _ _).length = E
  rw [List.length_map, List.length_zipIdx, List.length_take, List.length_drop]; omega

omit hW in
theorem root_cmd (A : Maker) {t : ℕ} (ht : t < (rootScript A W E k).cs.length) : ∃ v, (rootScript A W E k).cs[t] = (k * E + 1 + t, .event v) := by
  have h1 : t < ((W.es.drop (k * E)).take E).length := by
    have : (rootScript A W E k).cs.length = ((W.es.drop (k * E)).take E).length := by
      show (List.map _ _).length = _
      rw [List.length_map, List.length_zipIdx]
    omega
  refine ⟨((W.es.drop (k * E)).take E)[t], ?_⟩
  have h2 : t < (((W.es.drop (k * E)).take E).zipIdx (k * E + 1)).length := by rw [List.length_zipIdx]; exact h1
  have h3 := List.getElem_zipIdx h2
  have h4 : ∀ (l : List (Ev × ℕ)) (h : t < l.length) (h' : t < (l.map fun x => ((x.2, .event x.1) : ℕ × Cmd A.Cap)).length), (l.map fun x => ((x.2, .event x.1) : ℕ × Cmd A.Cap))[t] = (l[t].2, .event l[t].1) := fun l h h' => List.getElem_map _
  refine (h4 _ h2 ht).trans ?_
  rw [h3]

omit hW in
theorem root_mem (A : Maker) {c : ℕ × Cmd A.Cap} (hc : c ∈ (rootScript A W E k).cs) : (k * E < c.1 ∧ c.1 ≤ (k + 1) * E) ∧ c.2.change = false := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hc
  obtain ⟨v, hv⟩ := root_cmd hk A ht
  rw [root_length hk] at ht
  rw [hv, Nat.succ_mul]
  exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩

omit hW in
theorem root_starts (A : Maker) (t : ℕ) : (rootScript A W E k).starts t = [] := by
  unfold Script.starts
  rw [List.filter_eq_nil_iff.2 fun c hc => by rw [(root_mem hk A (List.mem_of_mem_take hc)).2]; exact Bool.false_ne_true]
  rfl

/-- **The root is used rightly**: so the premises of `Holds` can be met. -/
theorem root_right (S : ℕ) : (rootScript A W E k).Right Z W S κ₀ where
  place := ⟨⟨le_rfl, Int.natCast_nonneg _, le_rfl⟩, ⟨le_rfl, Int.natCast_nonneg _, le_rfl⟩, by rw [Nat.succ_mul] at hk; show k * E ≤ _; omega⟩
  list := by
    refine ⟨fun c => ?_, ?_⟩
    · show c ∈ List.mergeSort _ _ ↔ _
      rw [List.mem_mergeSort, Finset.mem_toList]; rfl
    · have h1 := (PaperText.Below.ptsAt_run (X := W.X) (n := W.n) hW.run hW.one false (le_refl (k * E))).1
      have s := List.pairwise_mergeSort (le := fun c c' : ℤ × ℤ => decide (c.1 ≤ c'.1)) (fun a b c h h' => by rw [decide_eq_true_eq] at *; omega) (fun a b => by rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega)
        ((rootPlace W (k * E)).pop W (k * E)).toList
      have nd : (((rootPlace W (k * E)).pop W (k * E)).toList.mergeSort fun c c' : ℤ × ℤ => decide (c.1 ≤ c'.1)).Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
      refine (s.and nd).imp_of_mem fun {c c'} hc hc' h => ?_
      replace hc := Finset.mem_toList.1 (List.mem_mergeSort.1 hc)
      replace hc' := Finset.mem_toList.1 (List.mem_mergeSort.1 hc')
      have h2 := of_decide_eq_true h.1
      refine lt_of_le_of_ne h2 fun e => h.2 (h1 c (Finset.mem_filter.1 hc).1 c' (Finset.mem_filter.1 hc').1 (Or.inl e))
  span := ⟨Nat.mul_le_mul_right _ (Nat.le_succ k), hk⟩
  order := by
    rw [List.pairwise_iff_getElem]
    intro s t hs ht st
    obtain ⟨v, hv⟩ := root_cmd hk A hs
    obtain ⟨v', hv'⟩ := root_cmd hk A ht
    rw [hv, hv']
    exact ⟨by dsimp only; omega, fun h => by cases h⟩
  inside c hc := ⟨(root_mem hk A hc).1.1.le, (root_mem hk A hc).1.2⟩
  events := by
    show (List.map _ _).filterMap _ = ((rootPlace W (k * E)).dated W (k * E) ((k + 1) * E))
    unfold Place.dated
    simp only [root_own hW]
    rw [show (k + 1) * E - k * E = E by rw [Nat.succ_mul]; omega, ← dated_eq W.es E (k * E) (by rw [Nat.succ_mul] at hk; omega), List.filterMap_map]
    exact (List.filterMap_eq_map (f := fun x : Ev × ℕ => ((x.2, x.1) : ℕ × Ev))) ▸ rfl
  fam c hc h := by rw [(root_mem hk A hc).2] at h; cases h
  lent t π h := by rw [root_starts hk A] at h; cases h
  exposed t D L h := by have := (root_mem hk A (List.mem_of_getElem? h)).2; cases this
  opened t D C V h := by have := (root_mem hk A (List.mem_of_getElem? h)).2; cases this

theorem root_upto (A : Maker) {t : ℕ} (ht : t ≤ E) : (rootScript A W E k).Upto t (k * E + t) where
  le := ⟨by rw [root_length hk]; exact ht, Nat.le_add_right _ _, by show _ ≤ (k + 1) * E; rw [Nat.succ_mul]; omega⟩
  past c hc := by
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.1 hc
    rw [List.length_take] at hs
    rw [List.getElem_take]
    obtain ⟨v, hv⟩ := root_cmd hk A (show s < _ by omega)
    rw [hv]; dsimp only; omega
  future c hc := by
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.1 hc
    rw [List.length_drop] at hs
    rw [List.getElem_drop]
    obtain ⟨v, hv⟩ := root_cmd hk A (show t + s < _ by omega)
    rw [hv]; exact ⟨by dsimp only; omega, fun _ => by dsimp only; omega⟩

omit hW in
theorem root_work (A : Maker) {t : ℕ} (ht : t ≤ E) : (rootScript A W E k).work W.seed t = (A.birth W.seed (rootScript A W E k).I (rootScript A W E k).Z).cost + ∑ m ∈ Finset.range t, (rootScript A W E k).price W.seed m := by
  unfold Script.work
  congr 1
  refine Finset.sum_congr (Finset.filter_true_of_mem fun m hm => ?_) fun _ _ => rfl
  have h1 : m < (rootScript A W E k).cs.length := by rw [root_length hk]; exact lt_of_lt_of_le (Finset.mem_range.1 hm) ht
  exact ⟨_, List.getElem?_eq_getElem h1, (root_mem hk A (List.getElem_mem h1)).2⟩

end Right

/-- **One epoch.**  `h`: the number of large steps at the root, `n + E ≤ S² F^h`, a constant. -/
theorem root (H : Holds B p U (h, 0) κ₀ K A Z) (hU : U.S = p.S) (hp : p.Ok 1) (hW : W.Ok B) (hn : W.n = p.n) (hE : E ≤ p.n) (hk : (k + 1) * E ≤ W.es.length) (hh : 2 * p.n ≤ p.S ^ 2 * p.F ^ h) :
    ∃ a, (rootEpoch A Z W a E k).Claims p.n p.S E U.V (max U.hi U.lo) U.q K := by
  have hk' : k * E + E ≤ W.es.length := by rw [Nat.succ_mul] at hk; exact hk
  have cap : (rootPlace W (k * E)).cap W ((k + 1) * E) ≤ 2 * p.n := by
    unfold Place.cap
    have h1 := root_pop hW (k * E)
    have h2 := root_loc hW hk'
    rw [show (k + 1) * E = k * E + E by rw [Nat.succ_mul]]
    show ((rootPlace W (k * E)).pop W (k * E)).card + _ ≤ _
    omega
  have rank : (rootScript A W E k).I.Rank W p (h, 0) (rootScript A W E k).now := by
    refine ⟨Nat.zero_le _, cap.trans hh, ?_⟩
    rw [pow_zero, Nat.mul_one]
    calc _ ≤ 2 * p.n := cap
      _ ≤ 2 * (p.S ^ 2 * p.R) := Nat.mul_le_mul_left _ hp.grid
      _ = p.S ^ 2 * (2 * p.R) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hp.root
  have C := H W hW hn (rootScript A W E k) (root_right hW hk p.S) rank
  have L := C.life
  have ser : ∀ t ≤ E, Serves U K A Z W (rootScript A W E k) (Z.of W (rootScript A W E k)) t (k * E + t) := fun t ht => C.serves t _ (root_upto hW hk A ht)
  have loc : ∀ t ≤ E, (rootScript A W E k).I.loc W (k * E + t) = t := fun t ht => root_loc hW (by omega)
  obtain ⟨a, pa⟩ := C.paid
  rw [← hU]
  refine ⟨a, ⟨K, L.good⟩, L.ruled.imp fun _ h => ⟨h.1, h.2.2⟩, ?_, L.levels, pa.prices, pa.inner, fun t ht => ?_, L.priced, fun t ht => ?_⟩
  · show ((Z.of W (rootScript A W E k)).recs 0).card ≤ p.n
    rw [L.start]
    exact Finset.card_image_le.trans ((root_pop hW (k * E)).trans hn.le)
  · have := pa.work t _ (root_upto hW hk A ht)
    rw [loc t ht, root_work hk A ht] at this
    exact this
  · have := (ser t ht).door (k * E + t) (Nat.le_add_right _ _) le_rfl
    rw [loc t ht] at this
    exact this

/-- **The whole run**, for a history of at least `N + 1` epochs. -/
theorem root_run (H : Holds B p U (h, 0) κ₀ K A Z) (hU : U.S = p.S) (hp : p.Ok 1) (hW : W.Ok B) (hn : W.n = p.n) (hE : E ≤ p.n) (hN : (N + 1) * E ≤ W.es.length) (hh : 2 * p.n ≤ p.S ^ 2 * p.F ^ h) {events file : ℕ → ℕ}
    (hf : ∀ m, ∑ i ∈ Finset.range m, file i ≤ K * m ∧ ∑ i ∈ Finset.range m, events i ≤ K * m) :
    ∃ a, (rootRun A Z W a E N events file).Claims p.n p.S U.V (max U.hi U.lo) U.q K := by
  choose a ha using fun k => root H hU hp hW hn hE (k := min k N) (le_trans (Nat.mul_le_mul_right _ (by omega)) hN) hh
  exact ⟨a, ha, hf⟩

/-- **At the end**: from the parts of the step to the hypothesis of `Rates.outer`, with one power of the logarithm, for **the program `rootMaker Φ p o st`, which does not depend on the history**.  `st` is the place of the outermost group: `Stage.left p h` for LEFT and CENTER, `Stage.right p J_* h` for RIGHT (`left_ok`, `right_stage`); its children are `tower`s of the height `h`.  Only the accounts `a` depend on the history. -/
theorem outermost {Φ : Step} {Ψ : Sense Φ} (P : Parts B Φ Ψ) : ∃ b : ℕ, ∀ (p : Par) (o : Maker) (z : Spec o) (st : Stage) (h : ℕ), 1 ≤ bits p.n → p.Ok ((2 * bits p.n) ^ b) → p.n < p.F ^ B → st.Ok p ((2 * bits p.n) ^ b) →
    st.top.2 = 0 → 2 * p.n ≤ p.S ^ 2 * p.F ^ st.top.1 → (∀ k, st.high = some k ∨ st.low = some k → k.1 = h) →
    let K := Kh (bits p.n) b (h + 1)
    ∀ (W : Truth) (E N : ℕ) (events file : ℕ → ℕ), W.Ok B → W.n = p.n → E ≤ p.n → (N + 1) * E ≤ W.es.length → (∀ m, ∑ i ∈ Finset.range m, file i ≤ K * m ∧ ∑ i ∈ Finset.range m, events i ≤ K * m) →
      ∃ a, (rootRun (rootMaker Φ p o st) (rootSpec Ψ p z st) W a E N events file).Claims p.n p.S st.N.V (max st.N.hi st.N.lo) st.N.q K := by
  obtain ⟨b, b₀, -, -, hb⟩ := holds_all P
  refine ⟨b, fun p o z st h hL hp hF hst h0 hh hk W E N events file hW hn hE hN hf => ?_⟩
  obtain ⟨all, top⟩ := hb p o z hL hp hF
  have kids : ∀ x : Option (ℕ × ℕ), (∀ k, x = some k → k.1 = h) → ∀ k, x = some k → Holds B p (p.num k.2) k ((2 * bits p.n) ^ b₀) (Kh (bits p.n) b h) (kid Φ p o x) (kid.spec Ψ p z x) := fun x hx k e => by
    subst e
    obtain rfl := hx k rfl
    exact all k.1 k.2
  have H := top st h _ _ _ _ hst ⟨kids st.high fun k h => hk k (Or.inl h), kids st.low fun k h => hk k (Or.inr h)⟩
  have e : st.top = (st.top.1, 0) := Prod.ext rfl h0
  rw [e] at H
  exact root_run H hst.num.same.1 (hp.mono (Nat.one_le_pow _ _ (by omega))) hW hn hE hN hh hf

end RangeLIS.Curve.Ind
