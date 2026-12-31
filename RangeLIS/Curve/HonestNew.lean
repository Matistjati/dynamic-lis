import RangeLIS.Curve.HonestCount

/-!
# D6: the price of a new family of names

**Paper:** `lem:setup`.

`Honest.expose` and `Honest.opened`, with explicit constants: a call of `set` for a generation that a change cuts, a call of `start` for each at the first family, and for each change what the table and the logs cost.
`size_le`: the number of generations until now, only for the logarithm in the price of the table.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.BelowHalf RangeLIS.BelowHalf.Store
open RangeLIS.PaperText.Below (Ev bits)
open DynLIS.CubeOuter (Price)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {m k D S κ₀ K w Qs : ℕ} {h : Hist} {Z : Spec (composeMake T B N A A')} {L : List Shift}

theorem length_units (L : List Shift) : L.length ≤ unitsOf L := by
  induction L with
  | nil => simp
  | cons u L ih => unfold unitsOf at ih ⊢; rw [List.map_cons, List.sum_cons, List.length_cons]; omega

/-! ### The number of generations -/

theorem recs_card {G : History} {R : ℕ → Finset ℤ} (hr : Ruled G S Qs R) : ∀ s, (R s).card ≤ (R 0).card + s
  | 0 => le_rfl
  | s + 1 => by
    have := (Finset.card_le_card (hr.add s)).trans (Finset.card_insert_le _ _)
    have := recs_card hr s
    omega

theorem V_len {G : History} {R : ℕ → Finset ℤ} (hG : G.Good w) (hr : Ruled G S Qs R) (s : ℕ) : (G.V s).length ≤ 1 + 3 * (G.levels * ((R 0).card + s)) := by
  have h1 := births_sum hG hr s
  have h2 : (G.V s).length * S ≤ ((G.V s).map fun g => S + held (R g.birth) g.dom).sum := by
    rw [← sum_map_const' S (G.V s)]; exact sum_map_le_sum_map fun g _ => Nat.le_add_right _ _
  have h3 := Nat.mul_le_mul_left G.levels (recs_card hr s)
  have h4 : 3 * (G.levels * ((R 0).card + s)) ≤ 3 * (G.levels * ((R 0).card + s)) * S := Nat.le_mul_of_pos_right _ hr.pos.1
  refine Nat.le_of_mul_le_mul_right (c := S) ?_ hr.pos.1
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem made_card {G : History} {R : ℕ → Finset ℤ} (hG : G.Good w) (hr : Ruled G S Qs R) (t : ℕ) : (G.made t).card ≤ (t + 1) * (1 + 3 * (G.levels * ((R 0).card + t))) := by
  classical
  have : G.made t ⊆ (Finset.range (t + 1)).biUnion fun s => (G.V s).toFinset := fun g hg => by
    obtain ⟨s, h1, h2⟩ := History.mem_made.1 hg
    exact Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 (by omega), List.mem_toFinset.2 h2⟩
  refine (Finset.card_le_card this).trans ((Finset.card_biUnion_le).trans ((Finset.sum_le_card_nsmul _ _ (1 + 3 * (G.levels * ((R 0).card + t))) fun s hs => ?_).trans (by simp)))
  have hs' : s ≤ t := by have := Finset.mem_range.1 hs; omega
  have := Nat.mul_le_mul_left G.levels (Nat.add_le_add_left hs' (R 0).card)
  exact (List.toFinset_card_le _).trans ((V_len hG hr s).trans (by omega))

theorem size_le {R : ℕ → Finset ℤ} (hG : (meaning₀ W r).G.Good w) (hr : Ruled (meaning₀ W r).G S Qs R) (hs : Stand W r k h) : (r.play W.seed k).gens.size ≤ (r.I.loc W (r.dateAt k) + 1) * (1 + 3 * ((meaning₀ W r).G.levels * ((R 0).card + r.I.loc W (r.dateAt k)))) := by
  classical
  refine le_trans ?_ (made_card hG hr _)
  have nd : ((bases (r.play W.seed k)).map Base.g).Nodup := List.Nodup.of_map Gen.name (by rw [List.map_map]; exact hs.all.gens_nodup)
  have e : ((bases (r.play W.seed k)).map Base.g).toFinset ⊆ (meaning₀ W r).G.made (r.I.loc W (r.dateAt k)) := fun g hg => (hs.made g).2 (List.mem_toFinset.1 hg)
  have := Finset.card_le_card e
  rw [List.toFinset_card_of_nodup nd, List.length_map] at this
  exact (bases_len (r.play W.seed k)) ▸ this

/-! ### The prices -/

/-- What a new family finds: the date, and the partition in use. -/
theorem change_at (hr : r.Right Z W S κ₀) {c : Cmd Took} (hc : r.cs[k]? = some (D, c)) (h0 : c.change = true) (hs : Stand W r k h) : r.I.loc W D = r.I.loc W (r.dateAt k) ∧
    (∀ g ∈ (meaning₀ W r).G.V (r.I.loc W D), ∃ b, (bases (r.play W.seed k))[g.name]? = some b ∧ b.g = g) := by
  have h1 := r.change_step hr hc h0
  have hl : k ≤ r.cs.length := (List.getElem?_eq_some_iff.1 hc).1.le
  have ge := (Script.dateAt_ge hr hl).1
  have lc : r.I.loc W D = r.I.loc W (r.dateAt k) := by rw [Script.loc_step ge h1.1, h1.2]; rfl
  exact ⟨lc, fun g hg => hs.all.find ((hs.made g).1 (History.mem_made.2 ⟨_, le_rfl, lc ▸ hg⟩))⟩

/-- **A later family.** -/
theorem price_next {P : Price} (hP : TableGood Table.Is P) (hr : r.Right Z W S κ₀) (hG : (meaning₀ W r).G.Good w) (hL : LogFacts K W r) (hw : (meaning₀ W r).G.levels ≤ w) (hs : Stand W r k h)
    (hc : r.cs[k]? = some (D, .expose L)) (hf : r.starts k ≠ []) :
    r.price W.seed k ≤ (((meaning₀ W r).G.V (r.I.loc W D)).map ((billOf W r).fed k)).sum + (L.length + 1) * dealK w K (P.unit (r.play W.seed k).gens.size 0) := by
  classical
  obtain ⟨lc, old⟩ := change_at hr hc rfl hs
  obtain ⟨f, hf'⟩ := Option.ne_none_iff_exists'.1 fun e => hf (hs.fam.1 e)
  have seer : Seer (r.play W.seed k) ((meaning₀ W r).G.V (r.I.loc W D)) w K := ⟨fun y => hL.sees k D L hc y, fun y => by rw [← List.countP_eq_length_filter]; exact (hG.path_length _ _).trans hw,
    ⟨names_nodup hG _, fun g hg => by
      obtain ⟨b, h1, _⟩ := old g hg
      have := (List.getElem?_eq_some_iff.1 h1).1
      exact (this.trans_eq (bases_len (r.play W.seed k))).le⟩, fun g hg => (hG.proper hg).1.2.2⟩
  obtain ⟨M, ⟨m1, m2⟩, m3, m4⟩ := expose_next hP seer (r.Q (k + 1)) D L hf'
  obtain ⟨p1, p2⟩ := play_succ (W := W) hc
  rw [p2]
  refine LE.le.trans m4 (Nat.add_le_add_right ?_ _)
  refine le_trans ?_ (sum_subset_le m1 (fun g hg => (m2 g hg).1) ((billOf W r).fed k))
  refine sum_map_le_sum_map fun g hg => ?_
  unfold billOf nameCost
  simp only [hc]
  rw [if_neg (fun h => (m2 g hg).2 h.2), if_neg hf, if_neg (m2 g hg).2, p1]
  exact Nat.le_add_right _ _

theorem add_eight (a b n : ℕ) : a + b + 2 * n + 1 ≤ b + n * 8 + (a + 1) := by omega

/-- **The first family.** -/
theorem price_first (hr : r.Right Z W S κ₀) (hs : Stand W r k h) {κ : ℕ} (hall : let G := (T.log.kit (GroupSt.logs (r.play W.seed k))).all D; G.val = (meaning₀ W r).G.V (r.I.loc W D) ∧ G.cost ≤ κ * (1 + G.val.length))
    (hc : r.cs[k]? = some (D, .expose L)) (hf : r.starts k = []) :
    r.price W.seed k ≤ (((meaning₀ W r).G.V (r.I.loc W D)).map ((billOf W r).fed k)).sum + (κ * (1 + ((meaning₀ W r).G.V (r.I.loc W D)).length) + 1) := by
  classical
  obtain ⟨a1, a2⟩ := expose_first (r.Q (k + 1)) D L (hs.fam.2 hf)
  obtain ⟨p1, p2⟩ := play_succ (W := W) hc
  obtain ⟨h1, h2⟩ := hall
  rw [h1] at a2 h2
  have e : (((meaning₀ W r).G.V (r.I.loc W D)).map ((billOf W r).fed k)).sum = (((meaning₀ W r).G.V (r.I.loc W D)).map fun g => (T.name.start (GroupSt.ask (r.play W.seed (k + 1)) (r.Q (k + 1))) true D g D).cost + 8).sum := by
    refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
    unfold billOf nameCost
    simp only [hc]
    rw [if_neg (fun h => h.1 hf), if_pos hf]
  rw [e, sum_map_add', sum_map_const', p2, p1]
  have a3 := a2.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h2 _) _) _)
  refine LE.le.trans a3 ?_
  exact add_eight _ _ _

/-- **An artificial family.** -/
theorem price_open {C : Took} {V : Low.Versions Low.Ver} (hG : (meaning₀ W r).G.Good w) (hc : r.cs[k]? = some (D, .open_ C V)) (hK : 1 ≤ K) :
    r.price W.seed k ≤ (((meaning₀ W r).G.V (r.I.loc W D)).map fun g => (billOf W r).fed k g + K).sum := by
  obtain ⟨p1, p2⟩ := play_succ (W := W) hc
  have c1 : r.price W.seed k = 1 := by rw [p2]; rfl
  have ne : (meaning₀ W r).G.V (r.I.loc W D) ≠ [] := fun e => by
    have := hG.parts (r.I.loc W D)
    rw [e] at this
    cases this
  obtain ⟨g, V', e⟩ := List.exists_cons_of_ne_nil ne
  rw [c1, e, List.map_cons, List.sum_cons]
  omega

end RangeLIS.Curve.Ind.Comp.Honest
