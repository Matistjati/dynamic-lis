import RangeLIS.Curve.HonestBill
import RangeLIS.Curve.HonestNew
import RangeLIS.Curve.IInduct

/-!
# D6: every step of the composition is in one account

**Paper:** `lem:setup`.

`honest_part`: `HonestPart B (compose T B) (sense T B)` from `LogPart B T`, that is from `LogFacts` in every life at a place with large enough numbers; nothing is assumed of the state of the terms or of the searches.

| text (D6) | here |
|---|---|
| every step of a birth and of an event is in an account | `spent`, `accounts` |
| a new family, real or artificial | `price_next`, `price_first`, `price_open` |
| "`≲`" | everything is at most a power of `X = 2 bits n · K` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.BelowHalf RangeLIS.BelowHalf.Store
open RangeLIS.PaperText.Below (Ev bits NN)
open DynLIS.CubeOuter (Price lg)

/-- **What is needed from the logs**, in the form of the parts of the step. -/
def LogPart (B : ℕ) (T : Tools) : Prop := FromFacts B (compose T B) (sense T B) (fun N K _ _ Z Z' W r => Frame (sense T B) N K Z Z' W r) fun _ K _ _ _ _ W r => Honest.LogFacts K W r

namespace Honest

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {k D S κ₀ K : ℕ} {Z : Spec (composeMake T B N A A')}

theorem seven_bits (n : ℕ) : 7 ≤ bits n := by
  have h : 2 ^ 6 < NN n := by unfold NN; omega
  exact (Nat.lt_clog_iff_pow_lt (by norm_num)).2 h

theorem big_less {b b' : ℕ} {p : Par} {st : Stage} {K' : ℕ} (h : Big B b p st κ₀ K K') (hb : b' ≤ b) : Big B b' p st κ₀ K ((2 * bits p.n) ^ b' * K ^ b') := by
  have := seven_bits p.n
  have le : (2 * bits p.n) ^ b' ≤ (2 * bits p.n) ^ b := Nat.pow_le_pow_right (by omega) hb
  exact ⟨h.par.mono le, h.deep, h.place.mono le, ⟨le.trans h.read.1, h.read.2⟩, le_rfl⟩

theorem list_card (hr : r.Right Z W S κ₀) : r.Z.length = (r.I.pop W r.I.D₀).card := by
  classical
  have nd : r.Z.Nodup := hr.list.2.imp fun {a b} (q : a.1 < b.1) e => by rw [e] at q; exact lt_irrefl _ q
  rw [← List.toFinset_card_of_nodup nd]
  congr 1
  ext c; rw [List.mem_toFinset]; exact hr.list.1 c

/-- The number of generations is at most a power of the size of the file, times `K`; so its logarithm is a small factor. -/
theorem lg_size {s l h : ℕ} {n X : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hX : X = 2 * bits n * K) (hl : l ≤ n ^ B) (hh : h ≤ n) {lev : ℕ} (hv : lev ≤ K) (hs : s ≤ (l + 1) * (1 + 3 * (lev * (h + l)))) : lg s ≤ X ^ (B + 2) := by
  have b7 := seven_bits n
  have pn : 1 ≤ n ^ B := Nat.one_le_pow _ _ hn
  have p1 : n ≤ n ^ (B + 1) := Nat.le_self_pow (by omega) n
  have p2 : n ^ B ≤ n ^ (B + 1) := Nat.pow_le_pow_right hn (by omega)
  have two : n ≤ 2 ^ bits n := by have := RangeLIS.PaperText.Below.two_pow_bits n; unfold NN at this; omega
  have s1 : s + 2 ≤ 2 ^ (4 + K + (2 * B + 1) * bits n) := by
    have q1 : 1 + 3 * (lev * (h + l)) ≤ 7 * (K * n ^ (B + 1)) := by
      have a1 : lev * (h + l) ≤ K * (2 * n ^ (B + 1)) := Nat.mul_le_mul hv (by omega)
      have a2 : 1 ≤ K * n ^ (B + 1) := Nat.mul_pos hK (Nat.pow_pos hn)
      have a3 : K * (2 * n ^ (B + 1)) = 2 * (K * n ^ (B + 1)) := by ring
      omega
    have q2 := hs.trans (Nat.mul_le_mul (show l + 1 ≤ 2 * n ^ B by omega) q1)
    have q3 : 2 * n ^ B * (7 * (K * n ^ (B + 1))) = 14 * (K * n ^ (2 * B + 1)) := by ring
    have q4 : 1 ≤ K * n ^ (2 * B + 1) := Nat.mul_pos hK (Nat.pow_pos hn)
    calc s + 2 ≤ 16 * (K * n ^ (2 * B + 1)) := by omega
      _ ≤ 16 * (2 ^ K * (2 ^ bits n) ^ (2 * B + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left two _))
      _ = _ := by rw [← pow_mul, pow_add, pow_add, Nat.mul_comm (bits n)]; ring
  have s2 : lg s ≤ 5 + K + (2 * B + 1) * bits n := by
    have := Nat.log_mono_right (b := 2) s1
    rw [Nat.log_pow (by norm_num)] at this
    unfold lg; omega
  have x1 : 8 ≤ X := by rw [hX]; calc 8 ≤ 2 * bits n * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hK
  have x2 : K ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ (by omega)
  have x3 : bits n ≤ X := by rw [hX]; exact (show bits n ≤ 2 * bits n by omega).trans (Nat.le_mul_of_pos_right _ hK)
  have x4 : ∀ B : ℕ, 2 * B + 3 ≤ 8 ^ (B + 1) := fun B => by
    induction B with
    | zero => norm_num
    | succ B ih => rw [pow_succ]; omega
  calc lg s ≤ 5 + K + (2 * B + 1) * bits n := s2
    _ ≤ X + X + (2 * B + 1) * X := by have := Nat.mul_le_mul_left (2 * B + 1) x3; omega
    _ = (2 * B + 3) * X := by ring
    _ ≤ X ^ (B + 1) * X := Nat.mul_le_mul_right _ ((x4 B).trans (Nat.pow_le_pow_left x1 _))
    _ = _ := by rw [← pow_succ]

/-! ### The constants -/

section Constants

variable {X E U a u s q : ℕ}

theorem work_const (hX : 8 ≤ X) (hE : E ≤ X ^ a) (hK : K ≤ X) (hs : 1 ≤ s) (hb : q ≤ X) (m l : ℕ) : E * (m + s) + q + 3 + eventK E K K s * l ≤ X ^ (a + u + 4) * (m + s) + X ^ (a + u + 4) * s * l := by
  have x1 : X ^ a ≤ X ^ (a + u + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have x2 : X ^ 3 ≤ X ^ (a + u + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have x3 : 8 * X ^ (a + u + 3) ≤ X ^ (a + u + 4) := by rw [show a + u + 4 = (a + u + 3) + 1 from rfl, pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hX
  have x4 : 8 * X ^ 2 ≤ X ^ 3 := by rw [pow_succ X 2, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hX
  have x5 : 8 * X ≤ X ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hX
  have k2 : K * K ≤ X ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hK hK
  generalize X ^ (a + u + 4) = Y at *
  generalize X ^ (a + u + 3) = V at *
  have h1 : E * (m + s) + q + 3 ≤ Y * (m + s) := by
    calc _ ≤ E * (m + s) + 2 * X * (m + s) := by have : 2 * X * 1 ≤ 2 * X * (m + s) := Nat.mul_le_mul_left _ (by omega)
                                                 omega
      _ = (E + 2 * X) * (m + s) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have h2 : eventK E K K s ≤ Y * s := by
    unfold eventK slack
    calc _ ≤ E * s + 8 * X ^ 2 * s := by have : 8 * X ^ 2 * 1 ≤ 8 * X ^ 2 * s := Nat.mul_le_mul_left _ hs
                                         omega
      _ = (E + 8 * X ^ 2) * s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  exact Nat.add_le_add h1 (Nat.mul_le_mul_right _ h2)

theorem deal_const (hX : 8 ≤ X) (hE : E ≤ X ^ a) (hK : K ≤ X) (hU : U ≤ X ^ u) : dealK K E U ≤ X ^ (a + u + 4) := by
  have x1 : X ^ a ≤ X ^ (a + u + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have x2 : X ^ 3 ≤ X ^ (a + u + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have x3 : 8 * X ^ (a + u + 3) ≤ X ^ (a + u + 4) := by rw [show a + u + 4 = (a + u + 3) + 1 from rfl, pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hX
  have x4 : 8 * X ^ 2 ≤ X ^ 3 := by rw [pow_succ X 2, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hX
  have x5 : 8 * X ≤ X ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hX
  have k1 : K * U ≤ X ^ (u + 1) := by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul hU hK
  have k2 : 8 * X ^ (u + 1) ≤ X ^ (a + u + 3) := (by rw [pow_succ X (u + 1), Nat.mul_comm]; exact Nat.mul_le_mul_left _ hX : 8 * X ^ (u + 1) ≤ X ^ (u + 1 + 1)).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have k3 : X ^ u ≤ X ^ (a + u + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have e : dealK K E U = 2 * E + 8 * K + 8 + 6 * (K * U) + U := by unfold dealK; ring
  rw [e]
  omega

theorem first_const (hX : 8 ≤ X) (hK : K ≤ X) (hs : 1 ≤ s) {m l v : ℕ} (hv : l ≤ K) (h : v ≤ s + 3 * (l * m)) : K * (1 + v) + 1 ≤ X ^ (a + u + 4) * (m + s) := by
  have x2 : X ^ 3 ≤ X ^ (a + u + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have x4 : 8 * X ^ 2 ≤ X ^ 3 := by rw [pow_succ X 2, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hX
  have h1 : 1 + v ≤ 3 * X * (m + s) := by
    have : l * m ≤ X * m := Nat.mul_le_mul_right _ (hv.trans hK)
    have : 2 * s ≤ 3 * X * s := Nat.mul_le_mul_right _ (by omega)
    calc 1 + v ≤ 2 * s + 3 * (X * m) := by omega
      _ ≤ 3 * X * s + 3 * (X * m) := by omega
      _ = _ := by ring
  have h2 : 1 ≤ X ^ 2 * (m + s) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  calc K * (1 + v) + 1 ≤ X * (3 * X * (m + s)) + X ^ 2 * (m + s) := Nat.add_le_add (Nat.mul_le_mul hK h1) h2
    _ = 4 * X ^ 2 * (m + s) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Constants

theorem heights_card (hr : r.Right Z W S κ₀) : ((r.I.pop W r.I.D₀).image Prod.snd).card ≤ W.n := by
  have h : (r.I.pop W r.I.D₀).image Prod.snd ⊆ Finset.Ioc (0 : ℤ) W.n := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    have h1 := (Finset.mem_filter.1 hc).2.2
    have h2 := hr.place.labels
    rw [Finset.mem_Ioc]; omega
  refine (Finset.card_le_card h).trans ?_
  rw [Int.card_Ioc]; omega

theorem sum_up {w p s c e l l' m d K₂ : ℕ} (hl : l = l') (h1 : w ≤ p + s + c + e * l') (h2 : p + s ≤ m + d) (h3 : c + e * l ≤ K₂) : w ≤ m + d + K₂ := by subst hl; omega

/-- A command is given to a state that has done all before it. -/
theorem upto_cmd (hr : r.Right Z W S κ₀) {c : Cmd Took} (hc : r.cs[k]? = some (D, c)) (h0 : c.change = true) : r.Upto k D := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hc
  have ins := hr.inside _ (List.mem_of_getElem? hc)
  have ord := List.pairwise_iff_getElem.1 hr.order
  refine ⟨⟨h1.le, ins⟩, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, j1, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_take] at j1
    rw [List.getElem_take]
    have := (ord j k (by omega) h1 (by omega)).1
    rw [h2] at this; exact this
  · obtain ⟨j, j1, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_drop] at j1
    rw [List.getElem_drop]
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · simp only [Nat.add_zero, h2]
      exact ⟨le_rfl, fun h => absurd (h0.symm.trans h) (by decide)⟩
    · have := ord k (k + j) h1 (by omega) (by omega)
      rw [h2] at this
      exact ⟨this.1, fun _ => this.2 h0⟩

end Honest

open RangeLIS.Curve.Ind.Comp.Honest

/-- **`HonestPart` for the composition.** -/
theorem honest_part (T : Tools) (B : ℕ) (hL : LogPart B T) : HonestPart B (compose T B) (sense T B) := by
  classical
  obtain ⟨a, ha⟩ := hL
  obtain ⟨P, hP⟩ := tableGood
  refine ⟨a + (P.c + (B + 2) * P.e) + 4, fun p st κ₀ K K' A A' Z Z' W r hB hs F => ?_⟩
  have hB₁ := big_less hB (show a ≤ a + (P.c + (B + 2) * P.e) + 4 by omega)
  have L := ha p st κ₀ K _ A A' Z Z' W r hB₁ hs F
  have hW := hs.truth
  have hr := hs.right
  have hn : 1 ≤ p.n := hW.2 ▸ hW.1.pos.1
  have b7 := seven_bits p.n
  have hK : 1 ≤ K := (Nat.one_le_pow _ _ (by omega)).trans (hB.read.1.trans hB.read.2)
  obtain ⟨Qs, hQ, -, -⟩ := F.ruled
  have hS : 1 ≤ st.N.S := hQ.pos.1
  have start := F.start
  have G := F.good
  have lev := F.levels
  have sh := F.shows
  have few := fun s g hg hs => (F.few s g hg hs).1
  have log := F.log
  let X := 2 * bits p.n * K
  have eX : X = 2 * bits p.n * K := rfl
  have hX : 8 ≤ X := by
    calc 8 ≤ 2 * bits p.n * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hK
  have hKX : K ≤ X := Nat.le_mul_of_pos_left _ (by omega)
  have hbX : bits W.n ≤ X := by rw [hW.2]; exact (show bits p.n ≤ 2 * bits p.n by omega).trans (Nat.le_mul_of_pos_right _ hK)
  have hE : (2 * bits p.n) ^ a * K ^ a ≤ X ^ a := (Nat.mul_pow _ _ _).ge
  have hK' : X ^ (a + (P.c + (B + 2) * P.e) + 4) ≤ K' := (Nat.mul_pow _ _ _).trans_le hB.up
  have main := spent hr G sh L lev few hS
  have date : ∀ k D, r.Upto k D → r.I.loc W D = r.I.loc W (r.dateAt k) ∧ k ≤ r.cs.length := fun k D hk => by
    have hl := hk.le.1
    have hd := Script.rest_step hr hk
    exact ⟨by rw [Script.loc_step (Script.dateAt_ge hr hl).1 hd.1, hd.2]; rfl, hl⟩
  refine ⟨fun k D hk => ?_, fun k D L' hc => ?_, fun k D C V hc => ?_⟩
  · obtain ⟨lc, hl⟩ := date k D hk
    obtain ⟨h, a1, a2⟩ := main k hl
    have a3 := accounts hr G sh L hk a1
    have a4 := work_const (u := P.c + (B + 2) * P.e) hX hE hKX hS hbX r.Z.length (r.I.loc W D)
    rw [list_card hr] at a2 a4
    have a5 : X ^ (a + (P.c + (B + 2) * P.e) + 4) * ((r.I.pop W r.I.D₀).card + st.N.S) + X ^ (a + (P.c + (B + 2) * P.e) + 4) * st.N.S * r.I.loc W D ≤ K' * ((r.I.pop W r.I.D₀).card + st.N.S) + K' * st.N.S * r.I.loc W D :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hK') (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK'))
    exact sum_up lc a2 a3 (a4.trans a5)
  · have hl : k ≤ r.cs.length := (List.getElem?_eq_some_iff.1 hc).1.le
    obtain ⟨h, a1, -⟩ := main k hl
    by_cases h0 : r.starts k = []
    · rw [if_pos h0]
      have hD : D = r.I.D₀ := by
        rcases (hr.exposed k D L' hc).2 with ⟨-, -, h1⟩ | ⟨π, h1, -⟩
        · exact h1
        · rw [h0] at h1; cases h1
      have up : r.Upto k D := upto_cmd hr hc rfl
      have ha := (log k D up).all D (hD ▸ le_rfl) le_rfl
      have p1 := price_first (κ := K) hr a1 ⟨ha.1, ha.2.trans_eq (by rw [Nat.add_comm 1]; exact congrArg (fun l : List Gen => K * (l.length + 1)) ha.1.symm)⟩ hc h0
      have v1 : ((meaning₀ W r).G.V (r.I.loc W D)).length ≤ st.N.S + 3 * ((meaning₀ W r).G.levels * (r.I.pop W r.I.D₀).card) := by
        have h1 := births_sum G hQ (r.I.loc W D)
        have h3 : ((sense T B).m st.N Z Z' W r).recs (r.I.loc W D) = (r.I.pop W r.I.D₀).image Prod.snd := by rw [hD, Place.loc_birth]; exact start
        rw [h3] at h1
        have h4 := Nat.mul_le_mul_left (meaning₀ W r).G.levels (Finset.card_image_le (s := r.I.pop W r.I.D₀) (f := Prod.snd))
        refine le_trans ?_ (h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 h4) _))
        have h5 : ((meaning₀ W r).G.V (r.I.loc W D)).length = (((meaning₀ W r).G.V (r.I.loc W D)).map fun _ => 1).sum := by rw [sum_map_const', Nat.mul_one]
        exact h5.trans_le (sum_map_le_sum_map fun g _ => hS.trans (Nat.le_add_right _ _))
      have c1 := first_const (a := a) (u := P.c + (B + 2) * P.e) hX hKX hS lev v1
      exact p1.trans (Nat.add_le_add_left ((c1.trans (Nat.mul_le_mul_right _ hK')).trans (Nat.le_add_left _ _)) _)
    · rw [if_neg h0]
      have p1 := price_next hP hr G L lev a1 hc h0
      have sz := size_le G hQ a1
      have lz : r.I.loc W (r.dateAt k) ≤ p.n ^ B := by
        have := hW.1.short
        rw [← hW.2]
        refine le_trans ?_ this
        unfold Place.loc Place.own RangeLIS.PaperText.Below.evsAt
        refine (List.length_filter_le _ _).trans ?_
        split_ifs <;> simp only [List.length_map, List.length_drop, List.length_take] <;> omega
      have h0' : (((sense T B).m st.N Z Z' W r).recs 0).card ≤ p.n := by rw [start, ← hW.2]; exact heights_card hr
      have lg1 := lg_size (B := B) hn hK eX lz h0' lev sz
      have hU : P.unit (GroupSt.gens (r.play W.seed k)).size 0 ≤ X ^ (P.c + (B + 2) * P.e) := by
        unfold Price.unit
        rw [Nat.zero_add, Nat.mul_one, pow_add, pow_mul]
        exact Nat.mul_le_mul ((Nat.lt_pow_self (by norm_num : 1 < 8)).le.trans (Nat.pow_le_pow_left hX _)) (Nat.pow_le_pow_left lg1 _)
      have c1 := (deal_const hX hE hKX hU).trans hK'
      refine p1.trans (Nat.add_le_add_left ?_ _)
      rw [Nat.mul_comm, Nat.add_zero]
      exact Nat.mul_le_mul c1 (by have := length_units L'; omega)
  · exact price_open G hc ((Nat.one_le_pow _ _ (by omega)).trans hK')

end RangeLIS.Curve.Ind.Comp
