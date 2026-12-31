import RangeLIS.Curve.DoorSizeRects

/-!
# The size of the stored numbers, part 6: what the invariant of the logs does not say

**Paper:** `sec:formal`, "The size of the numbers".

`Logs.Inv` gives the meaning of the fields in use.  Three things are not in it, because no reading sees them: the entries of a shelf outside of its range, the counter `seen` of a closed generation,
and numbers below the last level of the tree of counts.  `Extra H m st` says them, and every event keeps it (`extra_at`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Logs

/-- Nothing below the level 0. -/
def Trim : ℕ → Count → Prop
  | _, .nil => True
  | 0, .node _ l r => l = .nil ∧ r = .nil
  | k + 1, .node _ l r => Trim k l ∧ Trim k r

theorem trim_add : ∀ (k : ℕ) (lo : ℤ) (T : Count) (y : ℤ), Trim k T → Trim k (Count.addT k lo T y).val
  | 0, _, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, lo, T, y, h => by
    have l : Trim k T.left := by cases T <;> [cases k <;> trivial; exact h.1]
    have r : Trim k T.right := by cases T <;> [cases k <;> trivial; exact h.2]
    simp only [Count.addT, val_bind, val_ite, val_pure]
    split_ifs <;> [exact ⟨trim_add k _ _ _ l, r⟩; exact ⟨l, trim_add k _ _ _ r⟩]

theorem trim_fill (k : ℕ) : ∀ (Z : List Point) (T : Count), Trim k T → Trim k (Count.fillT k Z T).val
  | [], _, h => h
  | c :: Z, T, h => by simp only [Count.fillT, val_bind]; exact trim_fill k Z _ (trim_add k 0 T c.2 h)

/-- One generation: every entry of the shelf, and the counter. -/
def LogIn (H : ℤ) (m : ℕ) (r : GenLog) : Prop := ShelfIn H r.shelf ∧ r.seen ≤ m

structure Extra (H : ℤ) (fx : Fix) (m : ℕ) (st : LogSt) : Prop where
  logs : ∀ (i : ℕ) r, st.gens[i]? = some r → LogIn H m r
  recs : Trim fx.b st.recs

variable {H : ℤ} {m : ℕ}

theorem see_in (z : Point) (up : Bool) (hz : |z.2| ≤ H) : ∀ (L : List ℕ) (G : Array GenLog), L.Nodup → (∀ (i : ℕ) r, G[i]? = some r → LogIn H (m + 1) r ∧ (i ∈ L → r.seen ≤ m)) →
    ∀ (i : ℕ) r, (seeT z up L G).val[i]? = some r → LogIn H (m + 1) r
  | [], G, _, h, i, r, e => (h i r e).1
  | j :: L, G, nd, h, i, r, e => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    cases q : G[j]? with
    | none =>
      simp only [seeT, val_bind, q] at e
      exact see_in z up hz L G n2 (fun i r e => ⟨(h i r e).1, fun hi => (h i r e).2 (List.mem_cons_of_mem _ hi)⟩) i r e
    | some r₀ =>
      simp only [seeT, val_bind, q, val_writeA] at e
      refine see_in z up hz L _ n2 (fun i r e => ?_) i r e
      by_cases c : j = i
      · subst c
        rw [Array.getElem?_setIfInBounds_self] at e
        split_ifs at e
        obtain rfl := Option.some.inj e
        have a := h j r₀ q
        exact ⟨⟨a.1.1.put z up hz, Nat.succ_le_succ (a.2 List.mem_cons_self)⟩, fun hi => absurd hi n1⟩
      · rw [Array.getElem?_setIfInBounds_ne c] at e
        exact ⟨(h i r e).1, fun hi => (h i r e).2 (List.mem_cons_of_mem _ hi)⟩

theorem end_in (b : ℤ) (n : ℕ) : ∀ (L : List Shut) (G : Array GenLog), (∀ (i : ℕ) r, G[i]? = some r → LogIn H m r) → ∀ (i : ℕ) r, (endT b n L G).val[i]? = some r → LogIn H m r
  | [], _, h, i, r, e => h i r e
  | x :: L, G, h, i, r, e => by
    cases q : G[x.i]? with
    | none => simp only [endT, val_bind, q] at e; exact end_in b n L G h i r e
    | some r₀ =>
      simp only [endT, val_bind, q, val_writeA] at e
      refine end_in b n L _ (fun i r e => ?_) i r e
      by_cases c : x.i = i
      · rw [c, Array.getElem?_setIfInBounds_self] at e
        split_ifs at e
        obtain rfl := Option.some.inj e
        exact h x.i r₀ q
      · rw [Array.getElem?_setIfInBounds_ne c] at e
        exact h i r e

theorem enters_in {fx : Fix} (Qs : ℕ) (ha : |fx.I.a| ≤ H) (hb : |fx.I.b| ≤ H) : ∀ (L : List Plan) (E : List Gen) (G : Array GenLog), (∀ P ∈ L, ∀ z ∈ P.pts, |z.2| ≤ H) → (∀ (i : ℕ) r, G[i]? = some r → LogIn H m r) →
    ∀ (i : ℕ) r, (entersT fx Qs L E G).val[i]? = some r → LogIn H m r
  | [], [], _, _, h, i, r, e => h i r e
  | [], _ :: _, _, _, h, i, r, e => h i r e
  | _ :: _, [], _, _, h, i, r, e => h i r e
  | P :: L, g :: E, G, hL, h, i, r, e => by
    refine enters_in Qs ha hb L E (G.push (enterT fx Qs P g).val) (fun P hP => hL P (List.mem_cons_of_mem _ hP)) (fun i r e => ?_) i r e
    rw [Array.getElem?_push] at e
    split_ifs at e
    · obtain rfl := Option.some.inj e
      exact ⟨shelf_fill ha hb P.pts (hL P List.mem_cons_self), Nat.zero_le _⟩
    · exact h i r e

variable {n N S Qs K : ℕ} {fx : Fix} {Q : ℕ → List Point} {v : ℕ → ℕ × Ev} {st : LogSt}

theorem pts_in (L : Live n N fx Q v) {s : ℕ} (h : s ≤ N) (hH : fx.I.e ≤ H) (b : Box) : ∀ z ∈ ptsOf b (Q s), |z.2| ≤ H := fun z hz => by
  have a := ((L.pts s h).1.inside z (mem_ptsOf.1 hz).1).2
  have := L.labels.1.1
  rw [abs_of_nonneg (by omega)]; omega

theorem extra_start (L : Live n N fx Q v) (hS : fx.N.S = S) (hH : (|fx.I.a| ≤ H ∧ |fx.I.b| ≤ H) ∧ fx.I.e ≤ H) (E : List Gen) : Extra H fx 0 (Logs.putT E (startT fx (Q 0)).val.1).val := by
  have F := fresh_start L hS
  obtain ⟨_, _, e, _⟩ := start_spec L hS
  rw [e] at F ⊢
  refine ⟨fun i r h => ?_, trim_fill fx.b (Q 0) .nil (by cases fx.b <;> trivial)⟩
  refine enters_in _ hH.1.1 hH.1.2 _ E #[] (fun P hP => ?_) (fun i r h => by simp at h) i r h
  rw [(F P hP).pts]; exact pts_in L (Nat.zero_le _) hH.2 _

theorem extra_step (L : Live n N fx Q v) (hm : m < N) (I : Inv n S Qs K fx Q v m st) (hS : fx.N.S = S) (hH : (|fx.I.a| ≤ H ∧ |fx.I.b| ≤ H) ∧ fx.I.e ≤ H) (X : Extra H fx m st) (E : List Gen) :
    Extra H fx (m + 1) (Logs.putT E (eventT fx (v m).1 (v m).2 st).val.1).val := by
  have F := fresh_step L hm I hS
  have nd := (I.fits m le_rfl).2.1
  have p := (mid_see L hm I).1
  have t := L.turn m hm
  have d0 := L.labels.1.1
  have hz : |(v m).2.c.2| ≤ H := by rw [abs_of_nonneg (by omega)]; omega
  rw [(event_val I).1] at F ⊢
  dsimp only at F p ⊢
  refine ⟨fun i r h => ?_, trim_add fx.b 0 _ _ X.recs⟩
  have fxe : st.fx = fx := I.fix.1
  simp only [Logs.putT, val_bind, val_pure] at h
  rw [fxe] at h
  refine enters_in _ hH.1.1 hH.1.2 _ E _ (fun P hP => ?_) (end_in _ _ _ _ (see_in _ _ hz _ _ (by rw [p]; exact nd.filter _) fun i r e => ⟨⟨(X.logs i r e).1, Nat.le_succ_of_le (X.logs i r e).2⟩, fun _ => (X.logs i r e).2⟩)) i r h
  rw [(F P hP).pts]; exact pts_in L hm hH.2 _

theorem extra_at {vs : List (ℕ × Ev)} {mk : ℕ → List Gen} (L : Live n N fx Q v) (hS : 1 ≤ S ∧ fx.N.S = S) (hQ : 1 ≤ Qs) (hq : Qs = S / (256 * fx.b ^ 6)) (hv : ∀ s < N, vs[s]? = some (v s))
    (hH : (|fx.I.a| ≤ H ∧ |fx.I.b| ≤ H) ∧ fx.I.e ≤ H) : ∀ m ≤ N, Comp.Named S K mk (logTool.plans fx (Q 0) vs mk) m → Extra H fx m (logTool.at fx (Q 0) vs mk m)
  | 0, _, _ => extra_start L hS.2 hH (mk 0)
  | s + 1, hm, nm => by
    have nm' := named_mono nm (Nat.le_succ s)
    have I := (play L hS hQ hq hv s (by omega) nm').1
    rw [at_succ (hv s hm)]
    exact extra_step L hm I hS.2 hH (extra_at L hS hQ hq hv hH s (by omega) nm') _

end RangeLIS.Curve.Size
