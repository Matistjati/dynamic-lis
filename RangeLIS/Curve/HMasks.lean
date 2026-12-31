import RangeLIS.Curve.HWeights
import RangeLIS.Curve.HRow
import RangeLIS.Curve.HMain

/-!
# Letter H: the budgets come from the masks, and the final form (H)

**Paper:** `thm:ordered-maxima`.  `high_terms` belongs to `thm:ordered-maxima`.

`budget_of_masks`: `A_c = 2 k_c + 4 c_c` and `v_c = 2 h_c + 4 c_c`, with `Σ_c k_c ≤ 2 n m · k` and `Σ_c h_c ≤ n m · h` for a tree with `n` depths and at most `m` layers at a node.
`high_terms` is the conclusion of H: `1 + b₀ + h + k + Σ_c (c_c + P_c)` up to powers of logarithms.  No budget is assumed.  `HWitness.lean`: the hypotheses can hold together.

| step of the text | theorem |
|---|---|
| H1, orders; masks on chains; products of masks | `first_mono`, `Rising.prod`; `chain_two`; `Gain.between`, `Gain.sum` |
| H1/H3, "Start with one scalar and implement the internal jumps …" | `one_row` |
| H2, splitting, surviving layers | `splits_spec`, `few_lost`, `some_kept`, `node_step` |
| H3, monotone pieces of `R_i - W_k` | `rise_part`, `fall_part`, `cutAt_spec` |
| H4, (3) in the disjoint case and in the meeting case | `Group.Ok.trial_far`, `Group.Ok.trial_near` |
| H4, "The `k` charge is shared across layers" | `touch_count`, `weights_spec` |
| H5, one trial and its unit moves; rounds and doubling | `offer_spec`, `moves_le`; `rounds_spec` |
| H6, (4): change of the name, old exterior | `Group.Ok.rename_var`, `Group.Ok.ex_new`, `renew_new` |
| H6, sums over a depth | `Group.Ok.phi_split`, `charge_le`, `load_le` |
| one depth, all depths, the procedure | `level_spec`, `levels_spec`, `solve_spec`, `ordered_maxima` |
| clips and steep continuations | `weights_spec`, `low_rising`, `high_rising` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Rising Mat Shape)

theorem sum_le_cast {α : Type} {f : α → ℤ} {g : α → ℕ} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ ((sumL l g : ℕ) : ℤ)
  | [], _ => by simp [sumL]
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons, sumL_cons]
    rw [Nat.cast_add]
    exact add_le_add (h a List.mem_cons_self) (sum_le_cast fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Ordered windows: the variations of one function sum to at most its variation. -/
theorem vary_row (u : ℤ → ℤ) {b : ℤ} : ∀ {l : List Seg} {a : ℤ}, l.Pairwise (fun q q' => q.s1 ≤ q'.s0) → (∀ q ∈ l, a ≤ q.s0 ∧ q.s0 ≤ q.s1 ∧ q.s1 ≤ b) → sumL l (fun q => vary u q.s0 q.s1) ≤ vary u a b
  | [], _, _, _ => by rw [sumL_nil]; exact Nat.zero_le _
  | q :: l, a, o, h => by
    obtain ⟨o1, o2⟩ := List.pairwise_cons.1 o
    obtain ⟨h1, h2, h3⟩ := h q List.mem_cons_self
    have ih := vary_row u (a := q.s1) o2 fun q' hq' => ⟨o1 q' hq', (h q' (List.mem_cons_of_mem _ hq')).2⟩
    have e1 := vary_split (f := u) h1 (by omega : q.s0 ≤ b)
    have e2 := vary_split (f := u) h2 h3
    rw [sumL_cons]
    omega

variable {ι : Type} {G : Group ι} {T : Tree ι} {n m t k H : ℕ} {l : ℤ → ℤ} {Λ : ℤ} {ls : List (ℤ × ℤ)} {cc : ι → ℕ} {c : ι} {L : List Seg}

section

variable (h : G.Ok t) (hc : c ∈ G.vis) (hL : G.Fits c L) (hE : G.Events cc)
include h hc hL

/-- The leg changes of a layer. -/
theorem legs_spec (hE : G.Events cc) : swing L (plus G.f (G.leg c).A0) (plus G.f (G.leg c).A) ≤ 2 * cc c ∧ sumL L (fun q => vary (fun p => (G.leg c).C p (G.j q.i) - (G.leg c).C0 p (G.j q.i)) q.lo q.hi) ≤ 2 * cc c := by
  have g := h.cellX c hc
  have r := h.range c hc
  constructor
  · exact first_leg h.f g.1 g.2.2 hL.ord (fun q hq => by obtain ⟨o1, o2, o3⟩ := hL.ok q hq; exact ⟨⟨by omega, by omega⟩, o2, o3⟩) (hE c hc).1
  · refine second_leg hL.ord (fun q hq q' hq' le => ?_) (fun q hq => ?_) (hE c hc).2
    · have o := (hL.ok q hq).1
      have o' := (hL.ok q' hq').1
      exact h.ends _ _ (by omega) le (by omega)
    · obtain ⟨o1, -, o3⟩ := hL.ok q hq
      exact ⟨(r.2.2.2 q.i (by omega) (by omega)).1 o1, o3⟩

/-- The supplied corrections of a layer, on ordered windows. -/
theorem corr_spec (hS : G.Shared ls H) (hs : L.Pairwise fun q q' => q.s1 ≤ q'.s0) (hd : ∀ q ∈ L, G.dl q.i ≤ q.s0 ∧ q.s1 ≤ G.dh q.i) : swing L (plus G.fh (G.leg c).A0) (plus G.f (G.leg c).A0) ≤ 2 * G.corr ls c := by
  have r := h.range c hc
  have one : swing L (plus G.fh (G.leg c).A0) (plus G.f (G.leg c).A0) ≤ sumL L (fun q => vary (fun x => G.f q.i x - G.fh q.i x) q.s0 q.s1 * 2) := sumL_le fun q hq => by
    obtain ⟨-, o2, o3⟩ := hL.ok q hq
    have := one_row (f := G.fh q.i) (h.first c hc).2 o2.1 o2.2.1 o2.2.2 o3.1 o3.2.1 o3.2.2 _ (G.f q.i) rfl
    rw [Nat.mul_comm]; exact this
  refine one.trans ?_
  rw [sumL_mul, Nat.mul_comm]
  refine Nat.mul_le_mul_left _ ?_
  have two : sumL L (fun q => vary (fun x => G.f q.i x - G.fh q.i x) q.s0 q.s1) ≤ sumL L fun q => sumL ls fun w => if w.1 ≤ q.i ∧ q.i ≤ w.2 then vary (fun x => G.f w.1 x - G.fh w.1 x) q.s0 q.s1 else 0 := sumL_le fun q hq => by
    have o := (hL.ok q hq).1
    obtain ⟨w, w1, w2⟩ := hS.cover q.i (by omega) (by omega)
    refine le_trans (le_of_eq ?_) (le_sumL w1)
    rw [if_pos w2]
    have s := (hS.same w w1 q.i (by omega) (by omega) w2.1 w2.2).2
    have d := hd q hq
    exact vary_congr fun x x1 x2 => s x (by omega) (by omega)
  refine two.trans ?_
  rw [sumL_swap]
  refine sumL_le fun w hw => ?_
  rw [← sumL_filter (p := fun q : Seg => w.1 ≤ q.i ∧ q.i ≤ w.2)]
  refine vary_row _ (hs.sublist List.filter_sublist) fun q hq => ?_
  obtain ⟨q1, q2⟩ := List.mem_filter.1 hq
  have q2 := of_decide_eq_true q2
  obtain ⟨o1, o2, -⟩ := hL.ok q q1
  have e := (hS.same w hw q.i (by omega) (by omega) q2.1 q2.2).1
  have d := hd q q1
  exact ⟨max_le (by omega) o2.1, o2.2.1, le_min (by omega) o2.2.2⟩

end

/-- **The budgets of H4 from the masks.** -/
theorem budget_of_masks (h : G.Ok t) (hT : G.InTree T n m) (hl : G.Low l Λ) (hM : Way (G.dom l) k G.fh G.f) (hS : G.Shared ls H) (hE : G.Events cc) :
    ∃ kc hc : ι → ℕ, (∀ c ∈ G.vis, kc c ≤ k) ∧ G.Budget (fun c => 2 * kc c + 4 * cc c) (fun c => 2 * hc c + 4 * cc c) ∧ sumL G.vis kc ≤ 2 * (n * m) * k ∧ sumL G.vis hc ≤ n * m * H := by
  obtain ⟨kc, a1, a2, a3⟩ := weights_spec h hT hl hM
  refine ⟨kc, G.corr ls, a1, ⟨fun c hc L hL => ?_, fun c hc qs hq hqc => ?_⟩, a3, corr_sum h hT hS⟩
  · have g := h.cellX c hc
    set S : List Seg := L.map fun s => ⟨s.i, (G.box c).x0, (G.box c).x1, s.lo, s.hi⟩ with hS
    have fit : G.Fits c S := by
      constructor
      · rw [hS, List.pairwise_map]
        exact hL.1.imp fun o => ⟨o.1, ⟨le_rfl, le_rfl⟩, o.2⟩
      · intro q hq
        obtain ⟨s, s1, rfl⟩ := List.mem_map.1 hq
        obtain ⟨b1, b2, b3, b4, b5⟩ := hL.2 s s1
        exact ⟨((h.range c hc).2.2.2 s.i b1 b2).2 ⟨b3, b4⟩, ⟨le_rfl, g.2.1, le_rfl⟩, b5⟩
    obtain ⟨e1, e2⟩ := legs_spec h hc fit hE
    have e3 := a2 c hc S fit
    refine (sum_le_cast (g := fun s : Group.Strip => vary (G.g c s.i) s.lo s.hi) fun s hs => osc_le_vary (hL.2 s hs).2.2.2.2.2.1).trans ?_
    have e4 : sumL L (fun s => vary (G.g c s.i) s.lo s.hi) ≤ swing S (plus G.fh (G.leg c).A0) (plus G.f (G.leg c).A0) + swing S (plus G.f (G.leg c).A0) (plus G.f (G.leg c).A) + sumL S (fun q => vary (fun p => (G.leg c).C p (G.j q.i) - (G.leg c).C0 p (G.j q.i)) q.lo q.hi) := by
      unfold swing
      rw [hS, sumL_map, sumL_map, sumL_map, ← sumL_add, ← sumL_add]
      refine sumL_le fun s _ => ?_
      refine le_trans (le_of_eq ?_) (vary_add.trans (Nat.add_le_add_right vary_add _))
      refine vary_congr fun p _ _ => ?_
      unfold Group.g Group.V Group.W Seg.dif plus
      ring
    have : sumL L (fun s => vary (G.g c s.i) s.lo s.hi) ≤ 2 * kc c + 4 * cc c := by omega
    exact_mod_cast this
  · set S : List Seg := qs.map fun q => ⟨q.i, q.s0, q.s1, q.lo, q.hi⟩ with hS'
    have ok : ∀ q ∈ qs, 0 ≤ q.i ∧ q.i < G.b ∧ (G.box c).z0 ≤ G.j q.i ∧ G.j q.i ≤ (G.box c).z1 ∧ G.dl q.i ≤ q.s0 ∧ (G.box c).x0 ≤ q.s0 ∧ q.s0 ≤ q.s1 ∧ q.s1 ≤ G.dh q.i ∧ q.s1 ≤ (G.box c).x1 ∧ (G.box c).p0 ≤ q.lo ∧ q.lo ≤ q.hi ∧ q.hi ≤ (G.box c).p1 := fun q hq' => by
      have := (hq.2 q hq').2; rw [hqc q hq'] at this; exact this
    have ord : qs.Pairwise fun q q' => q.i ≤ q'.i ∧ q.s1 ≤ q'.s0 ∧ q.hi ≤ q'.lo := hq.1.imp_of_mem fun {a b} ha hb o => o ((hqc a ha).trans (hqc b hb).symm)
    have fit : G.Fits c S := by
      constructor
      · rw [hS', List.pairwise_map]
        refine ord.imp_of_mem fun {a b} ha hb o => ⟨o.1, ⟨?_, ?_⟩, o.2.2⟩
        · have := ok a ha; show a.s0 ≤ b.s0; omega
        · have := ok b hb; show a.s1 ≤ b.s1; omega
      · intro q hq
        obtain ⟨s, s1, rfl⟩ := List.mem_map.1 hq
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := ok s s1
        exact ⟨((h.range c hc).2.2.2 s.i b1 b2).2 ⟨b3, b4⟩, ⟨b6, b7, b9⟩, b10⟩
    obtain ⟨e1, e2⟩ := legs_spec h hc fit hE
    have e3 := corr_spec h hc fit hS (by rw [hS', List.pairwise_map]; exact ord.imp fun o => o.2.1) fun q hq => by
      obtain ⟨s, s1, rfl⟩ := List.mem_map.1 hq
      have := ok s s1; exact ⟨this.2.2.2.2.1, this.2.2.2.2.2.2.2.1⟩
    have e4 : sumL qs (fun q => vary (G.Y c q.i q.s0 q.s1) q.lo q.hi) ≤ swing S (plus G.fh (G.leg c).A0) (plus G.f (G.leg c).A0) + swing S (plus G.f (G.leg c).A0) (plus G.f (G.leg c).A) + sumL S (fun q => vary (fun p => (G.leg c).C p (G.j q.i) - (G.leg c).C0 p (G.j q.i)) q.lo q.hi) := by
      unfold swing
      rw [hS', sumL_map, sumL_map, sumL_map, ← sumL_add, ← sumL_add]
      refine sumL_le fun s _ => ?_
      refine le_trans (le_of_eq ?_) (vary_add.trans (Nat.add_le_add_right vary_add _))
      refine vary_congr fun p _ _ => ?_
      unfold Group.Y Group.B Group.R Seg.dif plus
      ring
    show _ ≤ 2 * G.corr ls c + 4 * cc c
    omega

/-- **(H), the theorem on corrected maxima.**  For matrices, cells and layers as in the text (`Ok`, `Dense`, `InTree`), weights with lower clips that come from the old weights by `k` signed unit masks (`Low`, `Way`), supplied corrections that cost `H` to list (`Shared`), legs with `cc c` events since the reference (`Events`), and reads with the laws and prices of `Reads.Good` with the allowance `F` of flags for one depth,
the procedure `solve` answers every request once and rightly (value, least site, first contacts in all but `(D+1)·miss` layers of the cell), for at most
`C · pr · (t+1)³ (L+1)³ (D+1)³ (n m + 1) · (1 + b + H + k + F + Σ_c (1 + cc_c))` steps. -/
theorem high_terms : ∃ C : ℕ, ∀ (ι σ : Type) [DecidableEq ι] (G : Group ι) (E : Reads ι σ) (I : ι → σ → (ℤ → ℤ) → Prop) (F : ℕ) (cc : ι → ℕ) (T : Tree ι) (l : ℤ → ℤ) (Λ : ℤ) (ls : List (ℤ × ℤ)) (t D L miss pr n m k H : ℕ),
    G.Ok t → G.Dense D miss → E.Good G I F pr → G.InTree T n m → G.Low l Λ → Way (G.dom l) k G.fh G.f → G.Shared ls H → G.Events cc → 1 ≤ pr → G.b < 2 ^ D →
    (∀ c ∈ G.vis, (G.box c).p1 - (G.box c).p0 + 2 ≤ 2 ^ L ∧ 100 * (D + 1) * (2 * k + 4 * cc c + 1) ≤ 2 ^ L) →
    let r := solve E G.box G.j L G.dl G.dh G.d G.e G.b G.vis D (t * (L + 2) + 1)
    (∀ a ∈ r.val, 0 ≤ a.i ∧ a.i < G.b ∧ G.Right D miss a) ∧ (∀ i, 0 ≤ i → i < G.b → ∃ a ∈ r.val, a.i = i) ∧ (r.val.length : ℤ) = max 0 G.b ∧
    r.cost ≤ C * pr * (t + 1) ^ 3 * (L + 1) ^ 3 * (D + 1) ^ 3 * (n * m + 1) * (1 + G.b.toNat + H + k + F + sumL G.vis fun c => 1 + cc c) := by
  obtain ⟨C, hC⟩ := ordered_maxima
  refine ⟨C * 9, fun ι σ _ G E I F cc T l Λ ls t D L miss pr n m k H h hD hE hT hl hM hS hc hp hb hL => ?_⟩
  obtain ⟨kc, hv, k1, hB, k2, k3⟩ := budget_of_masks h hT hl hM hS hc
  obtain ⟨r1, r2, r3, r4⟩ := hC ι σ G E I F _ _ t D L miss pr h hD hE hB hp hb fun c hc => ⟨(hL c hc).1, le_trans (Nat.mul_le_mul_left _ (by have := k1 c hc; omega)) (hL c hc).2⟩
  refine ⟨r1, r2, r3, r4.trans ?_⟩
  have e : (sumL G.vis fun c => 1 + (2 * kc c + 4 * cc c) + (2 * hv c + 4 * cc c)) = G.vis.length + (sumL G.vis kc * 2 + sumL G.vis cc * 4) + (sumL G.vis hv * 2 + sumL G.vis cc * 4) := by
    simp only [Nat.mul_comm 2, Nat.mul_comm 4]
    simp only [sumL_add, sumL_mul, sumL_const, Nat.mul_one]
  have e' : (sumL G.vis fun c => 1 + cc c) = G.vis.length + sumL G.vis cc := by simp only [sumL_add, sumL_const, Nat.mul_one]
  rw [e, e']
  set B := G.b.toNat
  set V := G.vis.length
  set g := sumL G.vis cc
  have q : 1 + B + F + (V + (sumL G.vis kc * 2 + g * 4) + (sumL G.vis hv * 2 + g * 4)) ≤ 9 * ((n * m + 1) * (1 + B + H + k + F + (V + g))) := by
    have x1 : 9 * ((n * m + 1) * (1 + B + H + k + F + (V + g))) = 9 * (n * m * (1 + B + F + (V + g))) + 9 * (n * m * H) + 9 * (n * m * k) + 9 * (1 + B + H + k + F + (V + g)) := by ring
    have x2 : 2 * (n * m) * k = 2 * (n * m * k) := by ring
    omega
  refine (Nat.mul_le_mul_left _ q).trans (le_of_eq (by ring))

end RangeLIS.Curve.High
