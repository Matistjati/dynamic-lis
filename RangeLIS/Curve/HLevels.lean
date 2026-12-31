import RangeLIS.Curve.HLevel

/-!
# Letter H, proofs 21: all depths

**Paper:** `thm:ordered-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps

variable {ι σ α β γ : Type}

theorem forall_left {R : α → β → Prop} {l : List α} {r : List β} (h : List.Forall₂ R l r) : ∀ a ∈ l, ∃ b ∈ r, R a b := by
  induction h with
  | nil => simp
  | @cons a b l r h _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_self, h⟩
    · obtain ⟨y, y1, y2⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ y1, y2⟩

theorem forall_right {R : α → β → Prop} {l : List α} {r : List β} (h : List.Forall₂ R l r) : ∀ b ∈ r, ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp
  | @cons a b l r h _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨y, y1, y2⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ y1, y2⟩

theorem sumL_comm {l : List α} {r : List β} {f : α → β → ℕ} : (sumL l fun x => sumL r fun y => f x y) = sumL r fun y => sumL l fun x => f x y := by
  induction l with
  | nil => simp only [sumL_nil]; rw [sumL_const, Nat.mul_zero]
  | cons a l ih => simp only [sumL_cons]; rw [sumL_add, ih]

variable [DecidableEq ι] {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {A v : ι → ℕ} {pr t L D miss d : ℕ}

/-- The number of requests of a block. -/
def Node.size (N : Node ι σ) : ℕ := (N.hi - N.lo).toNat

/-- A block has at most `t` layers for each of its requests. -/
theorem lay_len (h : G.Ok t) {N : Node ι σ} (hN : NodeOk G I d N) : N.lay.length ≤ t * N.size := by
  have g := hN.rng
  have one : ∀ Y ∈ N.lay, 1 ≤ sumL (List.range N.size) fun n => if (G.box Y.c).a ≤ N.lo + (n : ℤ) ∧ N.lo + (n : ℤ) < (G.box Y.c).e then 1 else 0 := fun Y hY => by
    have m := (hN.lay Y hY).meets
    have r := h.range Y.c (hN.lay Y hY).vis
    have k : (max N.lo (G.box Y.c).a - N.lo).toNat ∈ List.range N.size := by rw [List.mem_range]; unfold Node.size; omega
    refine le_trans ?_ (le_sumL k)
    rw [if_pos (by omega)]
  have a : N.lay.length ≤ sumL N.lay fun Y => sumL (List.range N.size) fun n => if (G.box Y.c).a ≤ N.lo + (n : ℤ) ∧ N.lo + (n : ℤ) < (G.box Y.c).e then 1 else 0 := by
    have := sumL_le one; rw [sumL_const, Nat.mul_one] at this; exact this
  refine a.trans ?_
  rw [sumL_comm]
  have b : ∀ n ∈ List.range N.size, (sumL N.lay fun Y => if (G.box Y.c).a ≤ N.lo + (n : ℤ) ∧ N.lo + (n : ℤ) < (G.box Y.c).e then 1 else 0) ≤ t := fun n hn => by
    rw [List.mem_range] at hn
    unfold Node.size at hn
    have i := h.incident (N.lo + n) (by omega) (by omega)
    have e : (sumL N.lay fun Y => if (G.box Y.c).a ≤ N.lo + (n : ℤ) ∧ N.lo + (n : ℤ) < (G.box Y.c).e then 1 else 0) = ((N.lay.map Lay.c).filter fun c => (G.box c).a ≤ N.lo + (n : ℤ) ∧ N.lo + (n : ℤ) < (G.box c).e).length := by
      have q : ∀ l : List ι, l.length = sumL l fun _ => 1 := fun l => by rw [sumL_const, Nat.mul_one]
      rw [q, sumL_filter, sumL_map]
    rw [e]
    refine le_trans (List.Subperm.length_le ((hN.nodup.filter _).subperm fun c hc => ?_)) i
    obtain ⟨c1, c2⟩ := List.mem_filter.1 hc
    obtain ⟨Y, y1, rfl⟩ := List.mem_map.1 c1
    exact List.mem_filter.2 ⟨(hN.lay Y y1).vis, c2⟩
  refine (sumL_le b).trans ?_
  rw [sumL_const, List.length_range, Nat.mul_comm]

/-! ### The children of a depth -/

section kids

variable {Ns : List (Node ι σ)} {rs : List (Ans ι × List (Node ι σ))} (h : List.Forall₂ (fun N r => StepOk G I D miss d N r.1 r.2) Ns rs)
include h

theorem kids_mem : ∀ K ∈ (rs.map Prod.snd).flatten, ∃ N ∈ Ns, ∃ r ∈ rs, K ∈ r.2 ∧ StepOk G I D miss d N r.1 r.2 := fun K hK => by
  obtain ⟨l, l1, l2⟩ := List.mem_flatten.1 hK
  obtain ⟨r, r1, rfl⟩ := List.mem_map.1 l1
  obtain ⟨N, n1, n2⟩ := forall_right h r r1
  exact ⟨N, n1, r, r1, l2, n2⟩

theorem kids_sum {f g : Node ι σ → ℕ} (k : ∀ (N : Node ι σ) (r : Ans ι × List (Node ι σ)), StepOk G I D miss d N r.1 r.2 → sumL r.2 f ≤ g N) : sumL (rs.map Prod.snd).flatten f ≤ sumL Ns g := by
  rw [sumL_flatten, sumL_map]
  induction h with
  | nil => exact le_rfl
  | cons h _ ih => rw [sumL_cons, sumL_cons]; exact Nat.add_le_add (k _ _ h) ih

theorem kids_count : rs.length + sumL (rs.map Prod.snd).flatten Node.size = sumL Ns Node.size := by
  rw [sumL_flatten, sumL_map]
  induction h with
  | nil => rfl
  | cons h _ ih =>
    have := h.count
    rw [sumL_cons, sumL_cons, List.length_cons]
    unfold Node.size at ih ⊢
    omega

theorem kids_apart (ord : Ns.Pairwise Before) : (rs.map Prod.snd).flatten.Pairwise Before := by
  induction h with
  | nil => exact .nil
  | @cons N r Ns rs h hs ih =>
    obtain ⟨o1, o2⟩ := List.pairwise_cons.1 ord
    rw [List.map_cons, List.flatten_cons, List.pairwise_append]
    refine ⟨h.apart, ih o2, fun K hK K' hK' => ?_⟩
    obtain ⟨N', n1, r', -, k1, k2⟩ := kids_mem hs K' hK'
    obtain ⟨b1, b2, b3⟩ := o1 N' n1
    obtain ⟨-, p1, p2, p3, -⟩ := h.kids K hK
    obtain ⟨-, q1, q2, q3, -⟩ := k2.kids K' k1
    refine ⟨by omega, by omega, fun Y hY Y' hY' e => ?_⟩
    obtain ⟨Z, z1, z2⟩ := p3 Y hY
    obtain ⟨Z', w1, w2⟩ := q3 Y' hY'
    obtain ⟨a, a', a1, a2, a3⟩ := b3 Z z1 Z' w1 (by rw [← z2.c, ← w2.c, e])
    obtain ⟨m, m1, m2⟩ := z2.r a a1
    obtain ⟨m', m3, m4⟩ := w2.l a' a2
    exact ⟨m, m', m1, m3, by omega⟩

end kids

/-! ### The invariant -/

/-- What holds of the blocks at depth `d`. -/
structure Inv (G : Group ι) (I : ι → σ → (ℤ → ℤ) → Prop) (A : ι → ℕ) (d : ℕ) (Ns : List (Node ι σ)) : Prop where
  ok : ∀ N ∈ Ns, NodeOk G I d N
  ord : Ns.Pairwise Before
  pot : ∀ c ∈ G.vis, sumL Ns (fun N => sumC c (Lay.pot G) N.lay) ≤ 9 * A c * d
  size : ∀ N ∈ Ns, (N.hi - N.lo) * 2 ^ d ≤ G.b
  tot : sumL Ns Node.size ≤ G.b.toNat

theorem Inv.load (h : G.Ok t) (hB : G.Budget A v) {Ns : List (Node ι σ)} (hI : Inv G I A d Ns) {c : ι} (hc : c ∈ G.vis) : sumL Ns (fun N => sumC c (Lay.load G N.mid) N.lay) ≤ 9 * A c * (d + 1) := by
  have := load_le h hB hc hI.ok hI.ord
  have := hI.pot c hc
  have e : 9 * A c * (d + 1) = 9 * A c * d + 9 * A c := by ring
  omega

theorem Inv.fuel (h : G.Ok t) (hB : G.Budget A v) (hd : d ≤ D) (hL : ∀ c ∈ G.vis, (G.box c).p1 - (G.box c).p0 + 2 ≤ 2 ^ L ∧ 100 * (D + 1) * (A c + 1) ≤ 2 ^ L) {Ns : List (Node ι σ)} (hI : Inv G I A d Ns) : ∀ N ∈ Ns, ∀ Y ∈ N.lay, Fuel G L N.mid Y := fun N hN Y hY => by
  have hc := ((hI.ok N hN).lay Y hY).vis
  obtain ⟨l1, l2⟩ := hL _ hc
  refine ⟨l1, le_trans ?_ l2⟩
  have a : Y.load G N.mid ≤ 9 * A Y.c * (d + 1) := by
    refine le_trans ?_ (hI.load h hB hc)
    refine le_trans (le_of_eq (sumC_eq (hI.ok N hN).nodup hY).symm) (le_sumL (f := fun N : Node ι σ => sumC Y.c (Lay.load G N.mid) N.lay) hN)
  have b : 9 * A Y.c * (d + 1) ≤ 9 * A Y.c * (D + 1) := Nat.mul_le_mul_left _ (by omega)
  have e : 100 * (D + 1) * (A Y.c + 1) = 100 * (A Y.c * (D + 1)) + 100 * D + 100 := by ring
  have e' : 9 * A Y.c * (D + 1) = 9 * (A Y.c * (D + 1)) := by ring
  omega

theorem Inv.mass (h : G.Ok t) (hB : G.Budget A v) {Ns : List (Node ι σ)} (hI : Inv G I A d Ns) : Ns.length ≤ G.b.toNat ∧ sumL Ns (Node.mass G) ≤ t * G.b.toNat + 9 * (d + 1) * sumL G.vis A := by
  have s1 : Ns.length ≤ sumL Ns Node.size := by
    have := sumL_le (l := Ns) (f := fun _ => 1) (g := Node.size) fun N hN => by have := (hI.ok N hN).rng; unfold Node.size; omega
    rw [sumL_const, Nat.mul_one] at this; exact this
  refine ⟨s1.trans hI.tot, ?_⟩
  have s2 : sumL Ns (fun N => N.lay.length) ≤ t * G.b.toNat := by
    refine (sumL_le fun N hN => lay_len h (hI.ok N hN)).trans ?_
    simp only [Nat.mul_comm t]
    rw [sumL_mul]
    exact Nat.mul_le_mul_right _ hI.tot
  have s3 : sumL Ns (fun N => sumL N.lay (Lay.load G N.mid)) ≤ 9 * (d + 1) * sumL G.vis A := by
    have e : sumL Ns (fun N => sumL N.lay (Lay.load G N.mid)) = sumL Ns fun N => sumL G.vis fun c => sumC c (Lay.load G N.mid) N.lay :=
      sumL_congr fun N hN => sumL_names (c := Lay.c) h.nodup fun Y hY => ((hI.ok N hN).lay Y hY).vis
    rw [e, sumL_comm]
    refine (sumL_le fun c hc => hI.load h hB hc).trans (le_of_eq ?_)
    have : ∀ c, 9 * A c * (d + 1) = A c * (9 * (d + 1)) := fun c => by ring
    simp only [this]
    rw [sumL_mul, Nat.mul_comm]
  have e : sumL Ns (Node.mass G) = sumL Ns (fun N => N.lay.length) + sumL Ns fun N => sumL N.lay (Lay.load G N.mid) := by
    rw [← sumL_add]
    exact sumL_congr fun N _ => by unfold Node.mass; rw [sumL_add, sumL_const, Nat.mul_one]
  omega

theorem Inv.next (h : G.Ok t) (hB : G.Budget A v) {Ns : List (Node ι σ)} (hI : Inv G I A d Ns) {rs : List (Ans ι × List (Node ι σ))} (hs : List.Forall₂ (fun N r => StepOk G I D miss d N r.1 r.2) Ns rs) : Inv G I A (d + 1) (rs.map Prod.snd).flatten where
  ok K hK := by obtain ⟨N, -, r, -, k1, k2⟩ := kids_mem hs K hK; exact (k2.kids K k1).1
  ord := kids_apart hs hI.ord
  pot c hc := by
    refine (kids_sum hs (g := fun N => sumC c (Lay.load G N.mid) N.lay) fun N r k => k.pot c).trans (hI.load h hB hc)
  size K hK := by
    obtain ⟨N, n1, r, -, k1, k2⟩ := kids_mem hs K hK
    have a := (k2.kids K k1).2.2.2.2
    have b := hI.size N n1
    have e : (K.hi - K.lo) * 2 ^ (d + 1) = 2 * (K.hi - K.lo) * 2 ^ d := by ring
    rw [e]
    exact (mul_le_mul_of_nonneg_right a (by positivity)).trans b
  tot := by have := kids_count hs; have := hI.tot; omega

end RangeLIS.Curve.High
