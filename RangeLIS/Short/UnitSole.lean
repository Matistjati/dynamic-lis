import RangeLIS.Short.UnitServed
import RangeLIS.Short.CrossSide

/-!
# Short proof, units, part 3: **`sole_served`**, the term of a suspended unit

**Paper:** `lem:suspend`: "In its place stands one ordinary term, on all pairs of the unit … prepared for the date `τ₀`".  The structure has the claims `FixedTransClaims`; the sites that lem:cold-desk needs are found by `rowsT` from the points at `τ₀`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (full)
open RangeLIS.Curve.Ind (Place Truth)
open Pass (Term Placed)

variable {b k ω K : ℕ} {W : Truth} {r : Life} {E : Env}

theorem seen_all (I : Place) (u D : ℕ) : seen W I u D I.d I.e = (I.own W u D).length := by
  unfold seen; congr 1
  refine List.filter_eq_self.2 fun v hv => ?_
  have := of_decide_eq_true (List.mem_filter.1 hv).2
  exact decide_eq_true ⟨this.2.2.1, this.2.2.2⟩

theorem one_mem {p : Prop} [Decidable p] (j : ℕ) : (if p then [0] else [] : List ℕ).Nodup ∧ (j ∈ (if p then [0] else [] : List ℕ) ↔ j = 0 ∧ p) := by
  split_ifs with h <;> simp [h]

/-- The term. -/
def soleTerm (A : SMaker) (r : Life) (k : ℕ) : TermView := ⟨soleBox r.G, decide (r.G.mid ≤ r.G.I.d), .ord (A.side (r.splay A k)), (rowsT (soleBox r.G).X₁ r.G.Z).val, 1, r.G.Z.length⟩

theorem sole_term (A : SMaker) (hk : k ≤ r.cs.length) (j : ℕ) (τ : TermView) : (((soleG A).view (r.gplay (soleG A) k)).term j).val = some τ ↔ j = 0 ∧ τ = soleTerm A r k := by
  rw [sole_play A r k hk]
  show (if j = 0 then some (soleTerm A r k) else none) = some τ ↔ _
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

/-- The term is new at each date with the points of the date `τ₀`. -/
theorem sole_fresh {A : SMaker} {u : ℕ} (ok : r.Ok W E) (_ : 0 ≤ k) (hm : r.G.mid ≤ r.G.I.e) (e : r.G.I.pop W u = r.G.I.pop W r.G.I.D₀) : Fresh W r.G.I u (soleTerm A r k) := by
  have hW := ok.truth
  have lab := ok.right.place.labels
  obtain ⟨⟨bi, bc⟩, bx, by'⟩ := box_in lab.2.1 hm
  have mem : ∀ c, c ∈ r.G.Z ↔ c ∈ r.G.I.pop W u := fun c => by rw [ok.right.list, mem_pts, e]
  have one := Curve.Ind.Tall.pop_single hW r.G.I u
  have rise : r.G.Z.Pairwise fun c c' => c.1 < c'.1 := by rw [ok.right.list]; exact pts_rise hW
  have nd : (r.G.Z.map Prod.snd).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy q => one x ((mem x).1 hx) y ((mem y).1 hy) (Or.inr q)) (rise.imp fun h q => by rw [q] at h; omega)
  obtain ⟨s1, s2⟩ := rowsT_spec (X₀ := (soleBox r.G).X₀) (X₁ := (soleBox r.G).X₁) bi.x nd fun q hq => by rw [bx]; exact (Curve.Ind.Logs.mem_pop.1 ((mem q).1 hq)).2.2.1
  refine ⟨⟨s1, fun x => (s2 x).trans (and_congr_right fun _ => or_congr_right (exists_congr fun q => and_congr_left fun _ => mem q))⟩, ?_⟩
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  show _ = r.G.Z.length
  rw [ok.right.list, pts_len, e]

theorem sole_served {A : SMaker} (H : FixedTransClaims E ω K A) (ok : r.Ok W E) (once : Once r) (src : r.G.src = []) (hm : r.G.mid ≤ r.G.I.e) (h1 : 1 ≤ ω) (h2 : 1 ≤ K) :
    Served (soleG A) W r (2 * ω) (2 * K) r.G.N.g (r.G.N.g ^ 2) (domOf r.G) := by
  classical
  have hW := ok.truth
  have lab := ok.right.place.labels
  obtain ⟨⟨bi, bc⟩, bx, by'⟩ := box_in lab.2.1 hm
  have dom := dom_box lab.2.1 hm
  have zlen : r.G.Z.length ≤ W.n := by
    have := pts_few (J := r.G.I) (D := r.G.I.D₀) hW lab.2.1
    rw [← ok.right.list] at this; omega
  have fresh₀ := fun k u e => sole_fresh (A := A) (k := k) (u := u) ok (by omega) hm e
  refine ⟨fun k hk => ?_, fun j τ h => ?_, fun k c hc => ?_, fun k D v hc j hj => (List.not_mem_nil (show j ∈ ([] : List ℕ) from hj)).elim, fun k hk j τ ls h e => ?_, fun k hk => ?_⟩
  · have s := H.side W r ok ⟨once, src⟩ k hk
    dsimp only at s
    have sn : seen W r.G.I (r.saved k) (r.date k) (soleBox r.G).X₀ (soleBox r.G).C₁ = (r.G.I.own W (r.saved k) (r.date k)).length := by rw [bx, by']; exact seen_all _ _ _
    have tv := sole_term (r := r) A hk
    have hit := hit_iff ok.right hk
    have T : (soleTerm A r k).Good W r.G.I (r.saved k) (r.date k) (2 * ω) (if r.fin k then 2 * ω else 2 * K) (if r.fin k then 2 * ω else 2 * K * r.G.N.g) (if r.fin k then 2 * ω else 2 * K * (2 * K) * r.G.N.g ^ 2) (r.fin k) := by
      refine ⟨⟨bi, bc⟩, ?_, fun q e => ?_, fun ls e => ?_, fun ls e => ?_, le_rfl, zlen.trans (by omega)⟩
      · show if decide (r.G.mid ≤ r.G.I.d) = true then (soleBox r.G).X₀ = (soleBox r.G).C₀ ∧ (soleBox r.G).X₁ = (soleBox r.G).C₁ else (soleBox r.G).X₁ < (soleBox r.G).C₀
        unfold soleBox
        by_cases q : r.G.mid ≤ r.G.I.d
        · simp [q]
        · simp [q]
      · cases e
        dsimp only
        rw [show seen W r.G.I (r.saved k) (r.date k) (soleTerm A r k).box.X₀ (soleTerm A r k).box.C₁ = _ from sn]
        refine s.cut bi.x₀ bi.x₁ bi.c₀ bi.c₁ (by omega) ?_ (Nat.mul_le_mul_right _ ?_) (Nat.mul_le_mul_right _ ?_)
        · split_ifs <;> omega
        · split_ifs
          · omega
          · exact Nat.mul_le_mul_right _ (by omega)
        · split_ifs
          · omega
          · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      · cases e
      · cases e
    refine ⟨⟨List.nodup_singleton 0, ?_⟩, fun j => ⟨?_, ?_, fun τ h => by rw [((tv j τ).1 h).2]; exact T⟩, fun x z h => ?_, fun j τ h x z a c d => ?_, ?_, fun z a c => ⟨?_, ?_, fun j => ?_⟩, fun z a c => ⟨?_, ?_, fun j => ?_⟩, ⟨?_, ?_, fun j => ?_⟩, ?_⟩
    · rw [sole_play A r k hk]; show 1 ≤ 2 * ω * (1 + 1); omega
    · rw [sole_play A r k hk]; show 1 ≤ 2 * ω; omega
    · rw [Option.ne_none_iff_exists']
      rw [show ((soleG A).view (r.gplay (soleG A) k)).all.val = [0] by rw [sole_play A r k hk]; rfl, List.mem_singleton]
      exact ⟨fun h => ⟨_, (tv j _).2 ⟨h, rfl⟩⟩, fun ⟨τ, h⟩ => ((tv j τ).1 h).1⟩
    · refine ⟨0, ⟨_, (tv 0 _).2 ⟨rfl, rfl⟩, (dom x z).1 h⟩, fun j ⟨τ, h, _⟩ => ((tv j τ).1 h).1⟩
    · rw [((tv j τ).1 h).2] at a c; exact (dom x z).2 a c d
    · refine ⟨fun _ => ⟨soleBox r.G, r.G.I.d, r.G.I.e, 0⟩, ⟨fun _ => ⟨⟨bi.x₀, bi.x₁⟩, bi.c₀, bi.c₁⟩, fun _ => ?_, fun _ _ _ => Or.inl rfl, fun s => ?_⟩, fun j τ h => by rw [((tv j τ).1 h).2]; rfl⟩
      · show 0 < 2 * ω; omega
      · refine le_trans (Finset.card_le_one.2 fun a _ c _ => Subtype.ext ?_) (by omega : 1 ≤ 2 * ω)
        have m : ∀ a : {j // j ∈ ((soleG A).view (r.gplay (soleG A) k)).all.val}, a.1 = 0 := fun a => by
          have := a.2
          have e0 : ((soleG A).view (r.gplay (soleG A) k)).all.val = [0] := by rw [sole_play A r k hk]; rfl
          exact List.mem_singleton.1 (e0 ▸ this)
        rw [m a, m c]
    · rw [sole_play A r k hk]; show 1 ≤ 2 * ω; omega
    · rw [sole_play A r k hk]; exact (one_mem 0).1
    · rw [sole_play A r k hk]
      refine (one_mem j).2.trans ⟨fun h => ⟨soleTerm A r k, (sole_play A r k hk ▸ tv j _).2 ⟨h.1, rfl⟩, h.2⟩, fun ⟨τ, h, q⟩ => ?_⟩
      obtain ⟨h1, h2⟩ := (sole_play A r k hk ▸ tv j τ).1 h
      exact ⟨h1, by rw [h2] at q; exact q⟩
    · rw [sole_play A r k hk]; show 1 ≤ 2 * ω; omega
    · rw [sole_play A r k hk]; exact (one_mem 0).1
    · rw [sole_play A r k hk]
      refine (one_mem j).2.trans ⟨fun h => ⟨soleTerm A r k, (sole_play A r k hk ▸ tv j _).2 ⟨h.1, rfl⟩, h.2⟩, fun ⟨τ, h, q⟩ => ?_⟩
      obtain ⟨h1, h2⟩ := (sole_play A r k hk ▸ tv j τ).1 h
      exact ⟨h1, by rw [h2] at q; exact q⟩
    · rw [sole_play A r k hk]; show 1 ≤ 2 * ω * (1 + _); exact Nat.mul_pos (by omega) (by omega)
    · rw [sole_play A r k hk]; exact (one_mem 0).1
    · rw [sole_play A r k hk]
      refine (one_mem j).2.trans ⟨fun h => ⟨soleTerm A r k, (sole_play A r k hk ▸ tv j _).2 ⟨h.1, rfl⟩, ?_⟩, fun ⟨τ, h, q⟩ => ?_⟩
      · show 0 < seen W r.G.I (r.saved k) (r.date k) (soleBox r.G).X₀ (soleBox r.G).C₁
        rw [sn]; exact hit.1 h.2
      obtain ⟨h1, h2⟩ := (sole_play A r k hk ▸ tv j τ).1 h
      refine ⟨h1, hit.2 ?_⟩
      rw [h2] at q
      rw [← sn]; exact q
    · rw [sole_play A r k hk, src, legs_none]
      exact idle_good (by split_ifs <;> omega)
  · rw [((sole_term A (Nat.zero_le _) j τ).1 h).2]; exact fresh₀ 0 _ rfl
  · intro new
    have hk : k + 1 ≤ r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
    have e : new = [] := rfl
    refine ⟨by rw [e]; exact List.nodup_nil, fun j τ h => ?_⟩
    rw [e, ite_eq_right List.not_mem_nil]
    obtain ⟨h1, h2⟩ := (sole_term A hk j τ).1 h
    exact ⟨_, (sole_term A (by omega) j _).2 ⟨h1, rfl⟩, by rw [h2]; exact ⟨rfl, rfl, rfl, rfl, trivial⟩⟩
  · rw [((sole_term A hk j τ).1 h).2] at e; cases e
  · have e : ((soleG A).view (r.gplay (soleG A) k)).all.val = [0] := by rw [sole_play A r k hk]; rfl
    rw [e, List.map_singleton, List.sum_singleton, (sole_term A hk 0 _).2 ⟨rfl, rfl⟩]
    show 1 ≤ 2 * K * (1 + (r.G.Z.length + r.events k) / r.G.N.S)
    exact Nat.mul_pos (by omega) (Nat.add_pos_left Nat.one_pos _)

end RangeLIS.Short.Clock
