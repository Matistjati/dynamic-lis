import RangeLIS.PaperText.CTimeLook

/-! # Time, 20: one round of the walk on the stored copy (§"Finding the interval of change", procedure `Walk`)

"The walk needs probes in the lower state; both versions of the copy are available." `Gl` is the copy in the lower state; `Gn` is the new copy, which keeps the intervals `H_p`
(`HOk`). A round at `q`: a probe; stop if `λ↓(q) ≥ k*`; with a pivot `p`: `w + b_p(q) = f̂↓(q)` gives the weight `w`, a binary search gives `q'`, and `H_p` gives `i`; without a
pivot: "the short window with `q ≤ β` and the least `α`". -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q τ b1 lam κ κl : ℕ} {b2 : ℕ → ℕ → ℕ} {C : View Q} {Sc : Scores C.S C.M C.Y τ b1 b2} {K0 : Finset ℕ} {ag ag1 ag2 : ℕ} {c : ℕ × ℕ}

def roundT {σ1 σ2 : Type} (rb : σ2 → ℕ → ℕ → Steps ℤ) (prL : ℕ → Steps (Ans Q)) (Gl Gn : List (Array (Win Q σ1 σ2))) (S k q : ℕ) : Steps (Option (List ℕ × ℕ)) := do
  let r ← prL q
  if k ≤ r.lo then return none
  else match r.piv with
    | none => do
      let a ← findA S Gl
      let i ← seek Win.W a q
      return some ([], a[i]!.W.2 + 1)
    | some v => do
      let o ← lookL Gl v
      let h ← lookL Gn v
      match o, h with
      | some e, some e' => do
        let b0 ← rb e.1.2.2.1 e.2 q
        let q1 ← TreeAlg.searchS (fun y => do
          let b ← rb e.1.2.2.1 e.2 y
          let r' ← prL y
          return decide (¬ r.val - b0 + b = r'.val)) (q + 1) (v.2.1.2 + 1)
        -- only a window with `k` has intervals: elsewhere the array is empty and must not be read
        return some (q :: (q1 - 1) :: (if v.2.1.1 < k ∧ k ≤ v.2.1.2 then
          (let I := e'.1.2.2.2[e'.2]!
           if max q I.1 ≤ min (q1 - 1) I.2 then [max q I.1] else []) else []), q1)
      | _, _ => return none

/-- The new copy keeps `H_p` for each pivot `p` of a window with `k*`: the columns where `b_p` changes. -/
def HOk (C : View Q) (c : ℕ × ℕ) (κl : ℕ) {σ1 σ2 : Type} (Gn : List (Array (Win Q σ1 σ2))) : Prop :=
  ∀ v : Piv Q, IsPiv C.S C.M C.Y C.P0 C.χ v → (∃ e, (lookL Gn v).val = some e ∧ (v.2.1.1 < c.2 → c.2 ≤ v.2.1.2 → ∀ z, v.2.2.2.2 ≤ z → z ≤ v.2.1.2 →
    (ch (insert c C.P) v.2.2.2 (C.M, z) ≠ ch C.P v.2.2.2 (C.M, z) ↔ e.1.2.2.2[e.2]!.1 ≤ z ∧ z ≤ e.1.2.2.2[e.2]!.2))) ∧ (lookL Gn v).cost ≤ κl

/-- The first window with `z ≤ β`. -/
theorem seek_first {α : Type} [Inhabited α] {W : α → ℕ × ℕ} {a : Array α} (h : WinArr W a) {z i : ℕ} (hi : i < a.size) (hz : z ≤ (W a[i]!).2) :
    (seek W a z).val ≤ i ∧ z ≤ (W a[(seek W a z).val]!).2 := by
  obtain ⟨s1, -⟩ := TreeAlg.searchS_spec (fun j => do tick; return decide (z ≤ (W a[j]!).2)) 0 a.size 1 a.size (fun _ _ _ => by simp) (by omega)
  obtain ⟨-, -, b3, b4⟩ := bsearch_spec (fun j => (do tick; return decide (z ≤ (W a[j]!).2) : Steps Bool).val) (Nat.zero_le a.size) fun x y _ hxy hy h1 => by
    simp only [val_bind, val_pure, decide_eq_true_iff] at h1 ⊢
    rcases hxy.eq_or_lt with rfl | h2
    · exact h1
    · exact h1.trans (h.hi x y h2 hy).le
  unfold seek; rw [s1]
  generalize (bsearch (fun j => (do tick; return decide (z ≤ (W a[j]!).2) : Steps Bool).val) 0 a.size).1 = q at *
  simp only [val_bind, val_pure, decide_eq_true_iff, decide_eq_false_iff_not] at b3 b4
  have hq : q ≤ i := by by_contra h3; exact b4 i (Nat.zero_le _) (not_le.1 h3) hz
  exact ⟨hq, b3 (by omega)⟩

/-- What a returned pivot is. -/
theorem piv_facts {z : ℕ} {r : Ans Q} (h : IsProbe C z r) {v : Piv Q} (hv : r.piv = some v) : IsPiv C.S C.M C.Y C.P0 C.χ v ∧ z ≤ v.2.1.2 ∧ v.2.2.2.2 ≤ z ∧
    sndVal C.M C.P C.K C.f v.2.1 z v.2.2.2 = r.val := by
  obtain ⟨a, a1, a2, a3⟩ := h.piv v hv
  cases a1 with
  | row => simp at a3
  | short => simp at a3
  | layer D W q p p' pb lo hi hD hD2 hW w1 w2 hp hpl hp' hpg hpb hlo hhi =>
    simp only [Option.some.injEq] at a3
    subst a3
    have b := mem_filter.1 hpb.1
    exact ⟨⟨hD, hD2, hW, b.1⟩, w2, b.2, (le_antisymm (hp.2 _ hpb.1) (hpb.2 _ hp.1)).trans a2⟩

/-- **One round of the walk**, as in `round_spec` and `walkEnd_spec`, on the stored copy, with its steps. -/
theorem roundT_spec (h : IsPair C c) {Gl Gn : List (Array (Win Q Sc.σ1 Sc.σ2))} (hG : IsCopy C Sc ag K0 lam Gl) (hN : HOk C c κl Gn) {prL : ℕ → Steps (Ans Q)} (hL : PrOk C prL κ)
    (hlam : C.Y + 1 ≤ 2 ^ lam) (hκl : Nat.log 2 C.M + Q + 4 * lam + 8 ≤ κl) {q : ℕ} (hq : q ≤ C.Y) (hk : c.2 ≤ q) :
    ((c.2 ≤ Cube.lam C.M C.P C.K C.f q ∧ (roundT Sc.rb prL Gl Gn C.S c.2 q).val = none) ∨
    (∃ (v : Piv Q) (q' : ℕ) (ts : List ℕ), v ∈ allPiv C.S C.M C.Y C.P0 C.χ ∧ q ≤ v.2.1.2 ∧ v.2.2.2.2 ≤ q ∧ sndVal C.M C.P C.K C.f v.2.1 q v.2.2.2 = fo C.M C.P C.f q ∧
      q ≤ q' ∧ (∀ y, q' < y → y ≤ v.2.1.2 → sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 ≠ fo C.M C.P C.f y) ∧
      (roundT Sc.rb prL Gl Gn C.S c.2 q).val = some (ts, q' + 1) ∧ ts.length ≤ 3 ∧ (∀ t ∈ ts, t ≤ C.Y) ∧ ∀ z, q ≤ z → z ≤ q' → InJ C c z → ∃ t ∈ ts, InJ C c t) ∨
    (∃ W ∈ windows C.M C.Y C.P0 C.S, W.1 ≤ Cube.lam C.M C.P C.K C.f q ∧ q ≤ W.2 ∧ (roundT Sc.rb prL Gl Gn C.S c.2 q).val = some ([], W.2 + 1))) ∧
    (roundT Sc.rb prL Gl Gn C.S c.2 q).cost ≤ κ + 2 * κl + τ + ((lam + 1) * (τ + κ + 1) + 1) := by
  have hC := h.dn
  have hp := hL q hq
  obtain ⟨p1, p2, -, p4⟩ := (lem_probe hC h.covDn hq).2 _ hp.1
  have p5 := hp.2
  unfold roundT
  simp only [val_bind, cost_bind, ← ite_and]
  have pf := fun v => piv_facts hp.1 (v := v)
  generalize prL q = r at *
  by_cases h1 : c.2 ≤ r.val.lo
  · simp only [ite_eq_left h1, val_pure, cost_pure]
    exact ⟨Or.inl ⟨by rw [← p2]; exact h1, trivial⟩, by omega⟩
  simp only [ite_eq_right h1]
  have lmin := lam_spec (M := C.M) hC.K hC.f hq
  rcases hv : r.val.piv with _ | v
  · -- no pivot
    dsimp only
    obtain ⟨W0, hW0, w1, w2⟩ := p4 hv _ (by omega) lmin.1
    obtain ⟨a1, a2, a3⟩ := findA_spec (D := C.S) hC.hS hW0 (fun a ha => by obtain ⟨D', -, h⟩ := hG.sound a ha; exact ⟨D', h⟩) (hG.full C.S ⟨0, by simp, hC.hSM⟩)
    simp only [val_bind, cost_bind, val_pure, cost_pure]
    generalize findA C.S Gl = a at *
    obtain ⟨i, hi, rfl⟩ := (a2.set W0).1 hW0
    obtain ⟨s1, s2⟩ := seek_first a2.arr hi w2
    have s3 := (seek_spec a2.arr q a2.size).2
    have hlen := hG.len
    generalize seek Win.W a.val q = s at *
    refine ⟨Or.inr (Or.inr ⟨a.val[s.val]!.W, (a2.set _).2 ⟨s.val, by omega, rfl⟩, ?_, s2, rfl⟩), by omega⟩
    rcases s1.eq_or_lt with e | e
    · rw [e]; exact w1
    · exact (a2.arr.lo _ _ e hi).trans w1
  · -- the pivot `v`
    dsimp only
    obtain ⟨v1, v2, v3, v4⟩ := pf v hv
    rw [p1] at v4
    have hβ := (windows_basic hC.P0 (v1.1.pos hC.hS).1 hC.hY v1.2.2.1).2.1
    obtain ⟨⟨e, j, l1, l2, l3, l4, -⟩, l5⟩ := lookL_spec hC hG v1 hlam
    obtain ⟨⟨e', h2, h3⟩, h4⟩ := hN v v1
    simp only [val_bind, cost_bind, l1, h2]
    generalize lookL Gl v = o at *; generalize lookL Gn v = o' at *
    have rd : ∀ y, v.2.2.2.2 ≤ y → y ≤ v.2.1.2 → (Sc.rb e.2.2.1 j y).val = ch C.P v.2.2.2 (C.M, y) ∧ (Sc.rb e.2.2.1 j y).cost ≤ τ := fun y y1 y2 => by
      have := Sc.rb_ok l4 j l2 y (by rw [l3]; exact y1) y2; rw [l3] at this; exact this
    have sv : ∀ y, q ≤ y → y ≤ v.2.1.2 → r.val.val - (Sc.rb e.2.2.1 j q).val + (Sc.rb e.2.2.1 j y).val = sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 := fun y y1 y2 => by
      rw [(rd y (by omega) y2).1, (rd q v3 v2).1, p1, ← v4]; unfold sndVal; ring
    obtain ⟨s1, s2, s3, s4, s5⟩ := search_spec (P := fun y => do
          let b ← Sc.rb e.2.2.1 j y
          let r' ← prL y
          return decide (¬ r.val.val - (Sc.rb e.2.2.1 j q).val + b = r'.val)) (p := fun y => sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 ≠ fo C.M C.P C.f y) (c := τ + κ)
      (by omega : q + 1 ≤ v.2.1.2 + 1) (fun y y1 y2 => by
        have b := hL y (by omega)
        refine ⟨?_, by simp only [cost_bind, cost_pure]; have := (rd y (by omega) (by omega)).2; have := b.2; omega⟩
        simp only [val_bind, val_pure, decide_eq_true_iff, sv y (by omega) (by omega), ((lem_probe hC h.covDn (by omega)).2 _ b.1).1])
      (fun a b ha hab hb h1 h2 => h1 (best_columns hC v1.2.2.2 v3 (by omega) hab (by omega) v4 h2)) (lam := lam) (by omega)
    have b0 := (rd q v3 v2).2
    simp only [val_pure, cost_pure]
    generalize TreeAlg.searchS (fun y => do
          let b ← Sc.rb e.2.2.1 j y
          let r' ← prL y
          return decide (¬ r.val.val - (Sc.rb e.2.2.1 j q).val + b = r'.val)) (q + 1) (v.2.1.2 + 1) = q1 at *
    have hb : ∀ y, q ≤ y → y ≤ q1.val - 1 → sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 = fo C.M C.P C.f y := fun y y1 y2 => by
      rcases y1.eq_or_lt with rfl | y3
      · exact v4
      · exact not_not.1 (s3 y y3 (by omega))
    refine ⟨Or.inr (Or.inl ⟨v, q1.val - 1, _, mem_allPiv.2 v1, v2, v3, v4, by omega, fun y y1 y2 => s4 y (by omega) (by omega), by rw [Nat.sub_add_cancel (by omega)],
      by simp only [List.length_cons]; split_ifs <;> simp, fun t ht => ?_, fun z z1 z2 hJ => ?_⟩), by omega⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact hq
      rcases List.mem_cons.1 ht with rfl | ht
      · omega
      split_ifs at ht with hc
      · rw [List.mem_singleton] at ht; omega
      · simp at ht
    · obtain ⟨t, t1, t2⟩ := pivot_round h hβ v1.2.2.2 v3 (by omega) hb z1 z2 hJ
      refine ⟨t, ?_, t2⟩
      rcases mem_union.1 t1 with t1 | t1
      · simp only [mem_insert, mem_singleton] at t1; rcases t1 with rfl | rfl <;> simp
      · obtain ⟨u1, u2, u3⟩ := mem_filter.1 t1
        have u1 := mem_Icc.1 u1
        have hkW : v.2.1.1 < c.2 ∧ c.2 ≤ v.2.1.2 := by
          by_contra hn
          have hlay := (mem_filter.1 (mem_layer v1.2.2.2).1).2
          have := (loc_none (M := C.M) (P := C.P) hn (x := v.2.1.1) le_rfl hlay.2).2.2 hlay.1.le t (by omega)
          change ch C.P _ _ < ch (insert c C.P) _ _ at u2; omega
        have hI := h3 hkW.1 hkW.2
        have hm : ∀ y, q ≤ y → y ≤ q1.val - 1 → (ch C.P v.2.2.2 (C.M, y) < ch (insert c C.P) v.2.2.2 (C.M, y) ↔ e'.1.2.2.2[e'.2]!.1 ≤ y ∧ y ≤ e'.1.2.2.2[e'.2]!.2) := fun y y1 y2 => by
          rw [← hI y (by omega) (by omega)]
          have := ch_mono_set (subset_insert c C.P) v.2.2.2 (C.M, y); omega
        have t3 := (hm t u1.1 u1.2).1 u2
        have hle : max q e'.1.2.2.2[e'.2]!.1 ≤ t := max_le u1.1 t3.1
        have t4 := u3 (max q e'.1.2.2.2[e'.2]!.1) (mem_Icc.2 ⟨le_max_left _ _, by omega⟩) ((hm _ (le_max_left _ _) (by omega)).2 ⟨le_max_right _ _, by omega⟩)
        have : t = max q e'.1.2.2.2[e'.2]!.1 := le_antisymm t4 hle
        rw [ite_eq_left ⟨hkW, le_min (by omega) (by omega)⟩]
        simp [← this]

end RangeLIS.PaperText.Cube
