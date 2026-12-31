import RangeLIS.Short.TimeMoney
import RangeLIS.Short.TimeSweep

/-!
# Short proof, **the bill of a group for all prefixes** (lem:suspend, lem:structure-time)

**Paper:** `lem:structure-time`: "Then for every `k` the first `k` events of an epoch, with all saves, cost `≤ K k S` time".  Proof: "An event concerns `≤ K` units, and costs `≤ K S` in each … Suspensions and replacements are lem:suspend … By lem:units (c) all sweeps of one save cost `≤ K g² S R`".

| kind of work of the text | where it is paid here |
|---|---|
| an event in a leaf, bottom or suspended unit; the advance of a calculation (`≲ S k`) | `S` for each event of each job (`Job.money`) |
| suspension, `S²x + S + S k`; finishing a suspended unit | twice `base` of the job of lem:fixed and `S` for each of its events (`Job.money`) |
| replacing, line 5, with line 6, the preparation of new terms (cold desk) | `base` of the new job; the contract of the units counts the weights of new terms in the births and in the runs |
| sweep, line 7: `g² S x` at each save | `Job.sweep` |

* `sweeps_all`: after `q` saves at most `(2ℓ + 3) q ⌊(m + N)/S²⌋`;
* **`clock_bill`**: if everything that is built keeps the prices of the contracts with `K`, then all of it costs, after each prefix of the commands, at most `K Γ (1 + m + g|src| + N S + q g² S ⌊(m+N)/S²⌋)`: the form `birth + runB` of `GroupClaims`.  With `rootLife` and `runB_le` this is `≤ K' k S` for the first `k` events of an epoch (`TimeEpoch.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {b ℓ k : ℕ} {W : Truth} {r : Life}

def State.tolls (w : Kind → Given → ℕ) (s : State) : ℕ := Clock.tolls w s.old + s.tree.sum (Part.tolls w) + (s.start.toList.map (Part.tolls w)).sum

theorem jobs_tolls {w : Kind → Given → ℕ} (hw : ∀ G, w .fixTrans G = 0 ∧ w .fixLeg G = 0) (s : State) (D : ℕ) : Clock.tolls w (s.jobs D) = s.tolls w := by
  have key : ∀ Us : List Part, Clock.tolls w (Us.flatMap fun U => U.jobs D) = (Us.map (Part.tolls w)).sum := by
    intro Us
    induction Us with
    | nil => rfl
    | cons U Us ih => rw [List.flatMap_cons, tolls_append, List.map_cons, List.sum_cons, part_tolls hw, ih]
  unfold State.jobs State.tolls State.parts Tree.sum
  rw [tolls_append, key, List.map_append, List.sum_append, Nat.add_assoc]

/-- **Work at the saves**: if the present units never weigh more than `A` together, then `q` saves cost at most `q A`. -/
theorem renew_total {R : Rule} {w : Kind → Given → ℕ} (hw : ∀ G, w .fixTrans G = 0 ∧ w .fixLeg G = 0) {A : ℕ} : ∀ {k : ℕ}, k ≤ r.cs.length →
    (∀ j < k, (clock R r j).tree.sum (fun U => w U.kind U.G) + ((clock R r j).start.toList.map fun U => w U.kind U.G).sum ≤ A) → (clock R r k).tolls w ≤ r.finishes k * A
  | 0, _, _ => by
    have h1 : (State.birth r.G).tree.sum (Part.tolls w) = 0 := build_tolls _
    have h2 : ((State.birth r.G).start.toList.map (Part.tolls w)).sum = 0 := by
      unfold State.birth; dsimp only; split_ifs
      · rfl
      · simp only [Option.toList_some, List.map_singleton, List.sum_singleton]
        unfold startOf; split_ifs <;> exact new_tolls
    show 0 + (State.birth r.G).tree.sum _ + ((State.birth r.G).start.toList.map _).sum ≤ _
    rw [h1, h2]; exact Nat.zero_le _
  | k + 1, hk, hA => by
    have hc : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨⟨D', c⟩, hc'⟩ : ∃ c, c = r.cs[k] := ⟨_, rfl⟩
    rw [← hc'] at hc
    have ih := renew_total (R := R) hw (Nat.le_of_succ_le hk) fun j hj => hA j (by omega)
    have a := hA k (Nat.lt_succ_self k)
    rw [clock_succ hc, finishes_succ hc]
    obtain ⟨s, hs⟩ : ∃ s, s = clock R r k := ⟨_, rfl⟩
    rw [← hs] at ih a ⊢
    unfold State.tolls at ih ⊢
    cases c with
    | event v =>
      show Clock.tolls w s.old + (s.tree.event R s.save D' v).sum _ + ((s.start.map _).toList.map _).sum ≤ (_ + 0) * _
      rw [tree_event_tolls]
      cases hU : s.start with
      | none => rw [hU] at ih; exact ih
      | some U => rw [hU] at ih; simpa [event_tolls] using ih
    | finish =>
      show Clock.tolls w s.old + (s.tree.finish R s.save D').sum _ + ((s.start.map fun U => U.finish R s.save D').toList.map (Part.tolls w)).sum ≤ (r.finishes k + 1) * _
      rw [Nat.succ_mul]
      have t := tree_finish_tolls (w := w) (R := R) (τ := s.save) (D := D') s.tree
      have b : ((s.start.map fun U => U.finish R s.save D').toList.map (Part.tolls w)).sum ≤ (s.start.toList.map (Part.tolls w)).sum + (s.start.toList.map fun U => w U.kind U.G).sum := by
        cases hU : s.start with
        | none => exact le_rfl
        | some U => simp only [Option.map_some, Option.toList_some, List.map_singleton, List.sum_singleton]; exact finish_tolls U
      omega
    | renew =>
      show Clock.tolls w (s.old ++ deads D' (s.tree.parts ++ s.start.toList)) + (s.tree.renew D' r.G).sum _ + ((s.start.map (State.restart r.G D')).toList.map (Part.tolls w)).sum ≤ (_ + 0) * _
      rw [tolls_append, deads_append, tolls_append, Nat.add_zero]
      have t := tree_renew_tolls (D := D') (G := r.G) hw s.tree
      have b : Clock.tolls w (deads D' s.start.toList) + ((s.start.map (State.restart r.G D')).toList.map (Part.tolls w)).sum ≤ (s.start.toList.map (Part.tolls w)).sum := by
        cases hU : s.start with
        | none => exact le_rfl
        | some U =>
          simp only [Option.map_some, Option.toList_some, List.map_singleton, List.sum_singleton]
          rw [deads_tolls hw]
          unfold State.restart
          cases U.sus with
          | none => dsimp only; rw [renew_tolls]; simp [deads, Clock.tolls]
          | some q =>
            dsimp only
            have : (startOf r.G D' q.points).tolls w = 0 := by unfold startOf; split_ifs <;> exact new_tolls
            rw [this]; simp [deads, Clock.tolls]
      omega

theorem Tree.Ok.no_leg {u τ D : ℕ} {G : Given} {fin : Prop} : ∀ {t : Tree} {d e : ℤ}, t.Ok u W G τ D fin d e → t.sum (fun U => legW U.kind U.G) = 0
  | .leaf U, d, e, ⟨_, _, x, _⟩ => by rw [Tree.sum_leaf]; unfold legW; rw [x.1]; rfl
  | .cross U lo hi, d, e, ⟨_, _, x, _, a, a'⟩ => by rw [Tree.sum_cross, a.no_leg, a'.no_leg]; unfold legW; rw [x.1]; rfl

theorem events_mono (h : k + 1 ≤ r.cs.length) : r.events k ≤ r.events (k + 1) := by
  rw [events_succ (List.getElem?_eq_getElem (by omega))]; exact Nat.le_add_right _ _

theorem events_le {j : ℕ} (h : j ≤ k) (hk : k ≤ r.cs.length) : r.events j ≤ r.events k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (events_mono hk)

theorem told_sub {u τ D : ℕ} {G : Given} {fin : Prop} {U : Part} (f : Fit u W G τ D fin U) : told' W G.I D U.G.I.d U.G.I.e ≤ told' W G.I D G.I.d G.I.e := by
  have i := f.inside
  have a := told_split (W := W) (G := G) (D := D) (d := G.I.d) (m := G.I.d) (m' := U.G.I.d) (e := G.I.e) le_rfl i.1 (i.2.1.trans i.2.2)
  have b := told_split (W := W) (G := G) (D := D) (d := U.G.I.d) (m := U.G.I.e) (m' := G.I.e) (e := G.I.e) i.2.1 i.2.2 le_rfl
  omega

/-- The points that were ever in a job were ever in the group. -/
theorem jobs_mass (hW : W.Ok b) (hu : 1 ≤ quota W.n r.G.N.S) (hr : r.Right W) (hk : k ≤ r.cs.length) : ∀ J ∈ (clock (paper (quota W.n r.G.N.S)) r k).jobs (r.date k), J.kind = .leg → mass J.life J.len ≤ mass r k := by
  have h := jobs_all (W := W) (paper (quota W.n r.G.N.S)) hr (fun k J => J.kind = .leg → J.life.G.N = r.G.N ∧ J.life.G.Z.length + J.life.events J.len ≤ r.G.Z.length + r.events k)
    (fun k J hk h q => ⟨(h q).1, (h q).2.trans (Nat.add_le_add_left (events_mono hk) _)⟩) (fun k hk U hU J hJ q => by
      obtain ⟨f, g⟩ := (clock_ok hW hu hr hk).good U hU
      have t := (f.told hW).trans ((told_sub f).trans (told_all hr hk).le)
      have nf : ∀ L, (⟨U.fixKind, L⟩ : Job).kind ≠ .leg := fun L => by unfold Part.fixKind; dsimp only; split <;> simp
      unfold Part.jobs at hJ
      cases hs : U.sus with
      | none =>
        rw [hs] at hJ; rw [List.mem_singleton.1 hJ, job_events]; exact ⟨f.same.1, t⟩
      | some p =>
        rw [hs] at hJ
        rcases List.mem_cons.1 hJ with rfl | hJ
        · rw [job_events]; exact ⟨f.same.1, t⟩
        · rw [List.mem_singleton.1 hJ] at q; exact (nf _ q).elim) hk
  intro J hJ q
  obtain ⟨a, c⟩ := h J hJ q
  unfold mass; rw [a]; exact Nat.div_le_div_right c

/-- **All sweeps**: after `q` saves, `(2ℓ + 3) q ⌊(m + N)/S²⌋`. -/
theorem sweeps_all (hW : W.Ok b) (hn : Nice W.n r.G.N.S) (hr : r.Right W) (hl : r.G.I.e - r.G.I.d < 2 ^ ℓ) (hk : k ≤ r.cs.length) :
    (((clock (paper (quota W.n r.G.N.S)) r k).jobs (r.date k)).map Job.sweep).sum ≤ (2 * ℓ + 3) * (r.finishes k * mass r k) := by
  have hu := hn.quota.1
  have m := jobs_mass hW hu hr hk
  have split : ∀ Js : List Job, (∀ J ∈ Js, J.kind = .leg → mass J.life J.len ≤ mass r k) → (Js.map Job.sweep).sum ≤ tolls crossW Js + mass r k * tolls legW Js := by
    intro Js
    induction Js with
    | nil => intro _; exact Nat.zero_le _
    | cons J Js ih =>
      intro h
      have i := ih fun J' hJ' => h J' (List.mem_cons_of_mem _ hJ')
      have o : J.sweep ≤ J.tolls crossW + mass r k * J.tolls legW := by
        have h' := h J List.mem_cons_self
        unfold Job.sweep Job.tolls Job.y crossW legW
        cases hj : J.kind <;> simp only [reduceCtorEq, if_true, if_false, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero, le_refl]
        rw [Nat.mul_comm (mass r k)]; exact Nat.mul_le_mul_left _ (h' hj)
      unfold tolls at i ⊢
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, Nat.mul_add]
      omega
  refine (split _ m).trans ?_
  have ok := fun {j : ℕ} (hj : j ≤ r.cs.length) => clock_ok hW hu hr hj
  have h1 := renew_total (r := r) (R := paper (quota W.n r.G.N.S)) (w := crossW) (A := 2 * (ℓ + 1) * mass r k) (fun _ => ⟨rfl, rfl⟩) hk fun j hj => by
    have o := ok (hj.le.trans hk)
    have z := sizes_sum hW (by have := hn.two; omega) ℓ o.tree hl
    rw [told_all hr (hj.le.trans hk)] at z
    have s : (((clock (paper (quota W.n r.G.N.S)) r j).start.toList.map fun U => crossW U.kind U.G)).sum = 0 := by
      cases hU : (clock (paper (quota W.n r.G.N.S)) r j).start with
      | none => rfl
      | some U =>
        simp only [Option.toList_some, List.map_singleton, List.sum_singleton]
        unfold crossW; rcases (o.start U hU).kind with q | q <;> rw [q.1] <;> rfl
    rw [s, Nat.add_zero]
    exact z.trans (Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.add_le_add_left (events_le hj.le hk) _)))
  have h2 := renew_total (r := r) (R := paper (quota W.n r.G.N.S)) (w := legW) (A := 1) (fun _ => ⟨rfl, rfl⟩) hk fun j hj => by
    have o := ok (hj.le.trans hk)
    rw [o.tree.no_leg, Nat.zero_add]
    cases hU : (clock (paper (quota W.n r.G.N.S)) r j).start with
    | none => exact Nat.zero_le _
    | some U =>
      simp only [Option.toList_some, List.map_singleton, List.sum_singleton]
      unfold legW; split_ifs <;> omega
  rw [jobs_tolls fun _ => ⟨rfl, rfl⟩, jobs_tolls fun _ => ⟨rfl, rfl⟩]
  calc _ ≤ r.finishes k * (2 * (ℓ + 1) * mass r k) + mass r k * (r.finishes k * 1) := Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2)
    _ = _ := by ring

end RangeLIS.Short.Clock
