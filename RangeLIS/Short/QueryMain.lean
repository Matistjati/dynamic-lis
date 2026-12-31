import RangeLIS.Short.QueryNumbers
import RangeLIS.Short.QueryRoot

/-!
# lem:query

**Paper:** `lem:query`: "After preparations … a query takes `≤ K (√(n/S) + g⁴ R)` time.  The selectors do not change the bounds of lem:structure-time, lem:units."

**`query_ok`**: `QueryOk theAsker`, for every program of a group for which `GroupClaims` is true.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open RangeLIS.Curve.Ind (Truth Place rootPlace)
open RangeLIS.Curve.Above (aboveR aboveQ)
open RangeLIS.Curve.Text (L six_le one_le_pow)

variable {b n H K ω S g e m T : ℕ} {A : GMaker} {W : Truth}

/-- What is the same in the whole proof. -/
structure Root (b n H K ω S g e m T : ℕ) (A : GMaker) (W : Truth) : Prop where
  two : 2 ≤ n
  K1 : 1 ≤ K
  w1 : 1 ≤ ω
  G : GroupClaims ⟨b, n, H⟩ ω K H A
  z : Sizes g H n S
  hW : W.Ok b
  en : W.n = n
  he : e + S * aboveR n S ≤ W.es.length
  hm : m ≤ S * aboveR n S
  under : Under n ω T

/-- The life. -/
noncomputable def lifeOf (S g H n e m : ℕ) (W : Truth) : Life := rootLife ⟨S, g, H⟩ W (periodOf g S n) e m

section
variable (R : Root b n H K ω S g e m T A W)
include R

theorem Root.S1 : 1 ≤ S := le_trans (Nat.mul_pos (Curve.Sample.bins_pos n) (pow_pos (by have := R.z.g16; omega) 2)) R.z.bins

theorem Root.Sn : S ≤ n := le_trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ R.S1) R.z.root

theorem Root.len : (ptsOf W (rootPlace W e) e).length ≤ n := by
  unfold ptsOf; rw [List.length_mergeSort, Finset.length_toList, ← R.en]; exact root_pop' R.hW e

theorem Root.life : (lifeOf S g H n e m W).Ok W ⟨b, n, H⟩ := ⟨R.hW, R.en, ⟨rfl, R.z⟩, rootLife_right R.hW (by have := R.he; have := R.hm; omega)⟩

theorem Root.cap : ∀ D, Cap g S H ((rootPlace W e).pop W D).card := fun D => cap_root R.z (by rw [← R.en]; exact root_pop' R.hW D)

theorem Root.sight : Sight ⟨b, n, H⟩ b ω K (rootT n S).val A W (lifeOf S g H n e m W) where
  claims := ⟨_, _, _, _, _, R.G, fun D _ _ => R.cap D⟩
  ok := R.life
  hW := R.hW
  hω := R.w1
  hℓ := (rootT_ok R.S1 R.Sn).1
  steady := root_steady (by have := R.he; have := R.hm; omega)

/-- `|N| ≤ 3 K S R`: all pivots. -/
theorem Root.pivots : 1 ≤ K * (1 + (n + m) / S) ∧ K * (1 + (n + m) / S) ≤ 3 * (K * (aboveR n S * S)) ∧ ∀ k ≤ (lifeOf S g H n e m W).cs.length,
    ((names (A.view ((lifeOf S g H n e m W).gplay A k))).map (sizeIn (A.view ((lifeOf S g H n e m W).gplay A k)))).sum ≤ K * (1 + (n + m) / S) := by
  obtain ⟨r1, r2, -⟩ := root_sizes R.S1 R.z.root
  have hS := R.S1
  refine ⟨Nat.mul_pos R.K1 (Nat.le_add_right 1 _), ?_, fun k hk => ?_⟩
  · have h1 : (n + m) / S ≤ 2 * (aboveR n S * S) := by
      refine Nat.div_le_of_le_mul ?_
      have : S * aboveR n S ≤ S * (aboveR n S * S) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hS)
      calc n + m ≤ aboveR n S * S ^ 2 + S * (aboveR n S * S) := Nat.add_le_add r2 (R.hm.trans this)
        _ = _ := by ring
    have h2 : 1 ≤ aboveR n S * S := Nat.mul_pos r1 hS
    calc _ ≤ K * (3 * (aboveR n S * S)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · refine (R.G.size W _ R.life (fun D _ _ => R.cap D) k hk).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add R.len ?_)) 1))
    unfold Life.events
    refine ((List.take_sublist _ _).countP_le).trans (le_of_eq ?_)
    exact rootCmds_events (by have := R.he; have := R.hm; omega)

/-- What the group has paid. -/
theorem Root.group : ∑ i ∈ Finset.range (lifeOf S g H n e m W).cs.length, (lifeOf S g H n e m W).gprice A i ≤ 5 * (K * (m * S)) ∧ ∀ k ≤ (lifeOf S g H n e m W).cs.length, paid A (lifeOf S g H n e m W) k ≤ 12 * (K * n) := by
  obtain ⟨r1, r2, r3⟩ := root_sizes R.S1 R.z.root
  have hl : e + m ≤ W.es.length := by have := R.he; have := R.hm; omega
  have h1 := R.G.run W _ R.life (fun D _ _ => R.cap D) _ le_rfl
  have h2 : runB (lifeOf S g H n e m W) (lifeOf S g H n e m W).cs.length (mass (lifeOf S g H n e m W) (lifeOf S g H n e m W).cs.length) ≤ 5 * (m * S) := by
    have e1 : (lifeOf S g H n e m W).events (lifeOf S g H n e m W).cs.length = m := by
      unfold Life.events; exact (congrArg _ (List.take_length)).trans (rootCmds_events hl)
    have e2 : (lifeOf S g H n e m W).finishes (lifeOf S g H n e m W).cs.length = m / periodOf g S n := by
      unfold Life.finishes; exact (congrArg _ (List.take_length)).trans (rootCmds_finishes hl)
    unfold runB mass
    rw [e1, e2]
    exact runB_le R.S1 R.z.root R.len R.hm
  have h3 : ∑ i ∈ Finset.range (lifeOf S g H n e m W).cs.length, (lifeOf S g H n e m W).gprice A i ≤ 5 * (K * (m * S)) := h1.trans ((Nat.mul_le_mul_left _ h2).trans (le_of_eq (by ring)))
  refine ⟨h3, fun k hk => ?_⟩
  have b1 : (lifeOf S g H n e m W).gbirth A ≤ K * (1 + n) := by
    refine (R.G.birth W _ R.life fun D _ _ => R.cap D).trans (Nat.mul_le_mul_left _ ?_)
    have := R.len
    show 1 + (ptsOf W (rootPlace W e) e).length + g * 0 ≤ _
    omega
  have b2 : ∑ i ∈ Finset.range k, (lifeOf S g H n e m W).gprice A i ≤ ∑ i ∈ Finset.range (lifeOf S g H n e m W).cs.length, (lifeOf S g H n e m W).gprice A i :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hk)
  have b3 : m * S ≤ 2 * n := by
    calc _ ≤ S * aboveR n S * S := Nat.mul_le_mul_right _ R.hm
      _ = aboveR n S * S ^ 2 := by ring
      _ ≤ _ := r3
  have b4 : K * (m * S) ≤ K * (2 * n) := Nat.mul_le_mul_left _ b3
  have e1 : K * (2 * n) = 2 * (K * n) := by ring
  have e2 : K * (1 + n) = K + K * n := by ring
  have e3 : K ≤ K * n := Nat.le_mul_of_pos_right _ (by have := R.two; omega)
  unfold paid; omega

theorem Root.rebuild : ∀ k ≤ (lifeOf S g H n e m W).cs.length, paid A (lifeOf S g H n e m W) k / (rootT n S).val ≤ 12 * (K * ((rootT n S).val * S)) := fun k hk => by
  obtain ⟨-, l2, -⟩ := rootT_ok R.S1 R.Sn
  refine Nat.div_le_of_le_mul ((R.group.2 k hk).trans ?_)
  calc _ ≤ 12 * (K * ((rootT n S).val * (rootT n S).val * S)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l2)
    _ = _ := by ring

omit R in
/-- The steps of the birth, for any place and state.  (Without it the kernel con-leche unfolds the whole program on the concrete life, and needs more than 30 GB.) -/
theorem asker_birth (A : GMaker) (G : Given) (s : A.State) : ((theAsker A).birth G s).cost = 1 + ((rootT G.sd.n G.N.S).cost + ((A.view s).all.cost +
      ((scanT G.sd.n (rootT G.sd.n G.N.S).val 0 true (A.view s) (A.view s) (A.view s).all.val .nil).cost + 0))) := rfl

/-- **The birth.** -/
theorem Root.birth : ((theAsker A).birth (lifeOf S g H n e m W).G ((lifeOf S g H n e m W).gplay A 0)).cost ≤ 1000 * (T * T * T * (K * n)) := by
  obtain ⟨p1, p2, p3⟩ := R.pivots
  obtain ⟨r1, -, r3⟩ := root_sizes R.S1 R.z.root
  have hS := R.S1
  have s := all_cost R.sight (Nat.zero_le _) p1 (p3 0 (Nat.zero_le _)) (V := A.view ((lifeOf S g H n e m W).gplay A 0)) (R.sight.reads (Nat.zero_le _)) 0 .nil
  have hn : (lifeOf S g H n e m W).G.sd.n = n := by rw [← R.en]; rfl
  have c : ((theAsker A).birth (lifeOf S g H n e m W).G ((lifeOf S g H n e m W).gplay A 0)).cost = 1 + ((rootT n S).cost + ((A.view ((lifeOf S g H n e m W).gplay A 0)).all.cost +
      ((scanT W.n (rootT n S).val 0 true (A.view ((lifeOf S g H n e m W).gplay A 0)) (A.view ((lifeOf S g H n e m W).gplay A 0)) (A.view ((lifeOf S g H n e m W).gplay A 0)).all.val .nil).cost + 0))) := by
    refine (asker_birth A _ _).trans ?_
    rw [hn, R.en]; rfl
  have t := (rootT_ok R.S1 R.Sn).2.2.2
  have d := R.under.d
  have o := R.under.one
  have lgn := Curve.Text.lg_le_L n
  have q1 : paid A (lifeOf S g H n e m W) 0 / (rootT n S).val ≤ 12 * (K * n) := (Nat.div_le_self _ _).trans (R.group.2 0 (Nat.zero_le _))
  have q2 : K * (1 + (n + m) / S) ≤ 6 * (K * n) := by
    refine p2.trans ?_
    have : aboveR n S * S ≤ 2 * n := le_trans (Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hS)) r3
    calc _ ≤ 3 * (K * (2 * n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
      _ = _ := by ring
  have sv := save_poly R.under
  rw [R.en] at s c
  have s' := s.trans (Nat.mul_le_mul sv (Nat.add_le_add q2 q1))
  have e1 : 20 * (T * T * T) * (6 * (K * n) + 12 * (K * n)) = 360 * (T * T * T * (K * n)) := by ring
  have T3 : T ≤ T * T * T := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  have T4 : T * T * T ≤ T * T * T * (K * n) := Nat.le_mul_of_pos_right _ (Nat.mul_pos R.K1 (by have := R.two; omega))
  rw [c]; omega

/-- **All commands.** -/
theorem Root.run : ∑ k ∈ Finset.range (lifeOf S g H n e m W).cs.length, (lifeOf S g H n e m W).qprice (theAsker A) k ≤ 1000 * (T * T * T * (K * (m * S))) := by
  obtain ⟨p1, p2, p3⟩ := R.pivots
  obtain ⟨r1, -, -⟩ := root_sizes R.S1 R.z.root
  have hS := R.S1
  have hl : e + m ≤ W.es.length := by have := R.he; have := R.hm; omega
  obtain ⟨X, hX⟩ : ∃ X, X = saveC n ω := ⟨_, rfl⟩
  have M : ∀ k ≤ (lifeOf S g H n e m W).cs.length, saveC W.n ω * (paid A (lifeOf S g H n e m W) k / (rootT n S).val) ≤ X * (12 * (K * S)) * (rootT n S).val := fun k hk => by
    rw [R.en, ← hX]
    calc _ ≤ X * (12 * (K * ((rootT n S).val * S))) := Nat.mul_le_mul_left _ (R.rebuild k hk)
      _ = _ := by ring
  have B := bill R.sight (by rw [R.en]; rfl) p1 p3 M le_rfl
  have e1 : (lifeOf S g H n e m W).events (lifeOf S g H n e m W).cs.length = m := by
    unfold Life.events; exact (congrArg _ (List.take_length)).trans (rootCmds_events hl)
  have e2 : (lifeOf S g H n e m W).finishes (lifeOf S g H n e m W).cs.length = m / periodOf g S n := by
    unfold Life.finishes; exact (congrArg _ (List.take_length)).trans (rootCmds_finishes hl)
  have e3 : (lifeOf S g H n e m W).renews (lifeOf S g H n e m W).cs.length = m / periodOf g S n := by
    unfold Life.renews; exact (congrArg _ (List.take_length)).trans (rootCmds_renews hl)
  rw [e1, e2, e3, R.en, ← hX] at B
  obtain ⟨Y, hY⟩ : ∃ Y, Y = K * (m * S) := ⟨_, rfl⟩
  have g1 := R.group.1
  rw [← hY] at g1 ⊢
  have q1 : K * (1 + (n + m) / S) * (m / periodOf g S n + m / periodOf g S n) ≤ 6 * Y := by
    have per : m / periodOf g S n * aboveR n S ≤ m := by
      refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.div_mul_le_self m (periodOf g S n))
      unfold periodOf; rw [← aboveR_eq hS]
      exact Nat.le_mul_of_pos_left _ (pow_pos (by have := R.z.g16; omega) 2)
    calc _ ≤ 3 * (K * (aboveR n S * S)) * (m / periodOf g S n + m / periodOf g S n) := Nat.mul_le_mul_right _ p2
      _ = 6 * (K * (m / periodOf g S n * aboveR n S * S)) := by ring
      _ ≤ 6 * (K * (m * S)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ per))
      _ = _ := by rw [hY]
  have q2 : X * (K * (1 + (n + m) / S)) * (m / periodOf g S n + m / periodOf g S n) ≤ X * (6 * Y) := by rw [Nat.mul_assoc X]; exact Nat.mul_le_mul_left _ q1
  have q3 : (X * (12 * (K * S)) + 1) * m = 12 * (X * Y) + m := by rw [hY]; ring
  have q4 : m ≤ Y := by rw [hY]; exact (Nat.le_mul_of_pos_right _ hS).trans (Nat.le_mul_of_pos_left _ R.K1)
  have q5 := Nat.mul_le_mul_left X g1
  have q6 : X * Y ≤ 20 * (T * T * T * Y) := by
    calc _ ≤ 20 * (T * T * T) * Y := Nat.mul_le_mul_right _ (by rw [hX]; exact save_poly R.under)
      _ = _ := by ring
  have q7 : Y ≤ T * T * T * Y := Nat.le_mul_of_pos_left _ (by have := R.under.one; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have q8 : X * (6 * Y) = 6 * (X * Y) := by ring
  have q9 : X * (5 * Y) = 5 * (X * Y) := by ring
  omega

/-- **A question.** -/
theorem Root.ask {x z : ℤ} (h1 : 0 ≤ x) (h2 : x ≤ z) (h3 : z ≤ n) :
    let q := (theAsker A).ask ((lifeOf S g H n e m W).qplay (theAsker A) (lifeOf S g H n e m W).cs.length) ((lifeOf S g H n e m W).gplay A (lifeOf S g H n e m W).cs.length) x z
    q.val = (rootPlace W 0).score W (e + m) x z ∧ q.cost ≤ 1000 * (T * T * T * (K * K * askN g n S)) := by
  obtain ⟨r1, -, -⟩ := root_sizes R.S1 R.z.root
  obtain ⟨-, -, l3, -⟩ := rootT_ok R.S1 R.Sn
  have hS := R.S1
  have g1 : 1 ≤ g := by have := R.z.g16; omega
  have hl : e + m ≤ W.es.length := by have := R.he; have := R.hm; omega
  have per : periodOf g S n = g ^ 2 * aboveR n S := by unfold periodOf; rw [← aboveR_eq hS]
  obtain ⟨d1, d2, d3⟩ := root_recent (N := ⟨S, g, H⟩) (D := periodOf g S n) hl (by rw [per]; exact Nat.mul_pos (pow_pos g1 2) r1)
  obtain ⟨i1, i2, i3, i4, z', z1, z2, z3, I⟩ := inv_ok R.sight (by rw [R.en]; rfl) (k := (lifeOf S g H n e m W).cs.length) le_rfl
  have V := R.G.view W _ R.life (fun D _ _ => R.cap D) _ (le_refl (lifeOf S g H n e m W).cs.length)
  have nf : ¬ (lifeOf S g H n e m W).fin (lifeOf S g H n e m W).cs.length := d3
  have z4 := z3 nf
  have mk : mark (lifeOf S g H n e m W) (lifeOf S g H n e m W).cs.length = (lifeOf S g H n e m W).saved (lifeOf S g H n e m W).cs.length := by unfold mark; rw [if_neg nf]
  rw [mk] at z4 I
  simp only [if_neg nf] at V
  have dt : (lifeOf S g H n e m W).date (lifeOf S g H n e m W).cs.length = e + m := d1
  rw [dt] at V
  have dom : Pairs (lifeOf S g H n e m W).G.I x z := ⟨h1, h2, by show z ≤ (W.n : ℤ); rw [R.en]; exact h3⟩
  obtain ⟨a1, a2⟩ := ask_ok (c := (rootT n S).val) (k := periodOf g S n) R.hW R.life.right.place R.w1 V i1 (by omega) I (fun s hs j => by
    obtain ⟨i, hi, rfl⟩ := i4 s hs
    exact R.sight.reads hi j) (fun x y => (seen_le x y).trans d2) dom
  refine ⟨a1.trans (root_score R.hW e (e + m) dom), ?_⟩
  refine (show _ ≤ _ from a2).trans ?_
  rw [R.en, i2]
  have big : g ^ 4 * aboveR n S ≤ askN g n S := Nat.le_add_left _ _
  have g24 : g ^ 2 * g ^ 2 = g ^ 4 := by ring
  have gg : g * g ^ 2 ≤ g ^ 4 := by calc g * g ^ 2 = g ^ 3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right g1 (by omega)
  refine (ask_poly (X := askN g n S) R.under R.K1 ?_ (l3.trans (Nat.le_add_right _ _)) ?_ ?_).trans (Nat.mul_le_mul_right _ (by norm_num))
  · exact Nat.le_trans (Nat.mul_pos (pow_pos g1 4) r1) big
  · calc K * g * periodOf g S n = K * (g * g ^ 2 * aboveR n S) := by rw [per]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ gg).trans big)
  · calc K * K * g ^ 2 * periodOf g S n = K * K * (g ^ 2 * g ^ 2 * aboveR n S) := by rw [per]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by rw [g24]; exact big)
end

/-- **lem:query.** -/
theorem query_ok : QueryOk theAsker := by
  intro b a
  obtain ⟨p, hp⟩ := few_units a
  refine ⟨p + p + p + 4, fun n H K K' hn hK hK' A G S g z W hW en e he m hm => ?_⟩
  have R : Root b n H K (L n ^ a) S g e m (L n ^ p) A W := ⟨hn, hK, one_le_pow n a, G, z, hW, en, he, hm, hp n⟩
  obtain ⟨T, hT⟩ : ∃ T, T = L n ^ p := ⟨_, rfl⟩
  rw [← hT] at R
  have big : 1000 * (T * T * T * (K * K)) ≤ K' := by
    refine le_trans ?_ hK'
    rw [pow_add, pow_add, pow_add, ← hT]
    have : 1000 ≤ L n ^ 4 := (by norm_num : 1000 ≤ 6 ^ 4).trans (Nat.pow_le_pow_left (six_le n) 4)
    calc _ ≤ L n ^ 4 * (T * T * T * (K * K)) := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have big1 : 1000 * (T * T * T * K) ≤ K' := le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hK))) big
  -- the life by a name first: compared under the programs, it makes the kernel con-leche unfold them (more than 30 GB)
  suffices key : ∀ r : Life, r = lifeOf S g H n e m W → ((theAsker A).birth r.G (r.gplay A 0)).cost ≤ K' * n ∧ ∑ k ∈ Finset.range r.cs.length, r.qprice (theAsker A) k ≤ K' * (m * S) ∧
      ∀ x z : ℤ, 0 ≤ x → x ≤ z → z ≤ n → ((theAsker A).ask (r.qplay (theAsker A) r.cs.length) (r.gplay A r.cs.length) x z).val = (rootPlace W 0).score W (e + m) x z ∧
        ((theAsker A).ask (r.qplay (theAsker A) r.cs.length) (r.gplay A r.cs.length) x z).cost ≤ K' * askN g n S from key _ rfl
  rintro _ rfl
  refine ⟨R.birth.trans ?_, R.run.trans ?_, fun x z' h1 h2 h3 => ⟨(R.ask h1 h2 h3).1, (R.ask h1 h2 h3).2.trans ?_⟩⟩
  · calc _ = 1000 * (T * T * T * K) * n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ big1
  · calc _ = 1000 * (T * T * T * K) * (m * S) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ big1
  · calc _ = 1000 * (T * T * T * (K * K)) * askN g n S := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ big

end RangeLIS.Short.Query
