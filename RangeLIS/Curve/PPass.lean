import RangeLIS.Curve.PMids

/-!
# One passage of the middle requests through all groups and back

**Paper:** `lem:row`.

"At each depth and actual group make one ordered passage of all the middle requests … So each group is paid once for each depth."
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps
open RangeLIS.BelowHalf.Store (Splits)

variable {ν : Type} [Inhabited ν] {R : Row} {Note : ℕ → ℤ → ℤ → ν → Prop} {κ κ₀ φ D N₀ : ℕ}

/-- The price of one group in one passage of at most `b` names. -/
def groupC (d κ φ D b A : ℕ) : ℕ := 3000 * (d + 1) ^ 2 * ((κ + 1) * (φ + 1) * (b + D + 1) + A)

/-- The two calls of P2 on the way back. -/
theorem back_points {Q : Desk ν} {k m c PG : ℕ} (hR : R.Good D) (hk : k < R.g) (hQ : Q.Good R (Note k) k κ φ D c PG) {M : List Mid} {W : List (Way ν)} (hM : ∀ x ∈ M, SetOk R k (m + 1) x) (ord : M.Pairwise Mid.Before) (hl : M.length = W.length)
    (f : Way ν → ℤ) (hf : ∀ z ∈ M.zip W, R.a k ≤ z.1.i → (z.1.at 1).1 ≤ f z.2 ∧ f z.2 ≤ (z.1.at 1).2) :
    let r := Q.points (((M.zip W).filter fun z => z.1.runs.isSome).map fun z => ⟨z.1.i, f z.2, (z.1.at 0).1, (z.1.at 0).2, z.1.runs.getD []⟩)
    List.Forall₂ (fun (z : Mid × Way ν) a => R.From k z.1.i (f z.2) a.site ∧ Note k a.site (f z.2) a.note) ((M.zip W).filter fun z => z.1.runs.isSome) r.val ∧ r.cost ≤ κ * (2 * M.length + 5 * D + c + 1) + PG := by
  set Z := (M.zip W).filter fun z => z.1.runs.isSome with hZ
  have zfst : (M.zip W).map Prod.fst = M := List.map_fst_zip hl.le
  have Zm : ∀ z ∈ Z, z ∈ M.zip W ∧ z.1 ∈ M ∧ R.a k ≤ z.1.i := fun z hz => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hz
    have h3 : z.1 ∈ M := by rw [← zfst]; exact List.mem_map_of_mem h1
    exact ⟨h1, h3, (hM _ h3).some.1 h2⟩
  have Zo : Z.Pairwise fun z z' => z.1.Before z'.1 := (List.pairwise_map.1 (zfst.symm ▸ ord : ((M.zip W).map Prod.fst).Pairwise Mid.Before)).filter _
  have Zl : Z.length ≤ M.length := (List.length_filter_le _ _).trans (by rw [List.length_zip]; exact min_le_left _ _)
  have Zr : ∀ z ∈ Z, Runs (R.turn k z.1.i) (z.1.at 0).1 (z.1.at 0).2 (z.1.runs.getD []) := fun z hz => by
    obtain ⟨-, h2, h3⟩ := Zm z hz
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 ((hM _ h2).some.2 h3)
    rw [hP]; exact ((hM _ h2).ok.runs P hP).2
  have Zb : ∀ q ∈ Z, (R.a k ≤ q.1.i ∧ q.1.i ≤ R.n₁) ∧ R.l q.1.i ≤ (q.1.at 0).1 ∧ (q.1.at 0).1 ≤ (q.1.at 0).2 ∧ (q.1.at 0).2 ≤ R.e := fun z hz => by
    obtain ⟨-, h2, h3⟩ := Zm z hz
    exact ⟨⟨h3, (hM _ h2).ok.name.2⟩, (hM _ h2).ok.inside 0 (Nat.zero_le _)⟩
  have ord0 : Z.Pairwise fun p q => p.1.i ≤ q.1.i ∧ (p.1.at 0).2 ≤ (q.1.at 0).1 := Zo.imp fun h => ⟨h.1, h.2 0⟩
  obtain ⟨p1, p2⟩ := hQ.points (Z.map fun z => ⟨z.1.i, f z.2, (z.1.at 0).1, (z.1.at 0).2, z.1.runs.getD []⟩) (by
      refine List.pairwise_map.2 (Zo.imp_of_mem fun {z z'} hz hz' h => ?_)
      obtain ⟨a1, -, a3⟩ := Zm z hz
      obtain ⟨b1, -, b3⟩ := Zm z' hz'
      exact ⟨h.1, (hf z a1 a3).2.trans ((h.2 1).trans (hf z' b1 b3).1), h.2 0⟩) (fun p hp => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
      obtain ⟨a1, a2, a3⟩ := Zm z hz
      have h := (hM _ a2).ok
      have i1 := h.inside 1 (by omega)
      have j := hf z a1 a3
      exact ⟨feas_iff.2 ⟨⟨a3, h.name.2⟩, i1.1.trans j.1, j.2.trans i1.2.2⟩, h.inside 0 (Nat.zero_le _), fun x hx => h.steps 0 (Nat.succ_pos m) a3 _ x j.1 j.2 hx, (Zr z hz).1⟩)
  refine ⟨(List.forall₂_map_left_iff.1 p1).imp fun z a h => h.2, p2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)⟩
  rw [List.length_map, List.map_map]
  have w1 := hR.runs_few hk.le (L := Z) (i := fun z => z.1.i) (j₀ := fun z => (z.1.at 0).1) (j₁ := fun z => (z.1.at 0).2) ord0 Zb
  have w2 := lines_few hR hk.le (L := Z) (i := fun z => z.1.i) (j₀ := fun z => (z.1.at 0).1) (j₁ := fun z => (z.1.at 0).2) (A := Z.map fun z => z.1.runs.getD []) ord0 Zb (List.forall₂_map_right_iff.2 (List.forall₂_same.2 Zr))
  rw [List.map_map] at w2
  have w3 : (Z.map ((fun p : Probe => R.weight k p.i p.x₀ p.x₁ p.runs) ∘ fun z => (⟨z.1.i, f z.2, (z.1.at 0).1, (z.1.at 0).2, z.1.runs.getD []⟩ : Probe))).sum = (Z.map (List.length ∘ fun z => z.1.runs.getD [])).sum + (Z.map fun z => vary (R.turn k z.1.i) (z.1.at 0).1 (z.1.at 0).2).sum := by
    rw [← List.sum_map_add]; rfl
  rw [w3]; omega

/-- **One passage.** -/
theorem passT_spec {C : Crew ν} {c PG V : ℕ → ℕ} (hR : R.Good D) (hC : C.Fine R Note κ κ₀ φ D N₀ c PG V) (hc : ∀ k < R.g, c k ≤ D) {d b : ℕ} (hd : R.e - R.d < 2 ^ d) : ∀ (m k : ℕ) (M : List Mid), k + m = R.g → M.length ≤ N₀ → M.length ≤ b → (∀ x ∈ M, MidOk R k m x) → M.Pairwise Mid.Before →
    List.Forall₂ (fun (x : Mid) w => WayOk R Note k m x.i (x.at m) w) M (passT C d m k M).val ∧ (passT C d m k M).cost ≤ (∑ t ∈ Finset.range m, groupC d κ φ D b (PG (k + t))) + groupC d κ φ D b 0 + (κ₀ * waiting M + ∑ t ∈ Finset.range (m + 1), V (k + t))
  | 0, k, M, hg, hn, hb, hM, ord => by
    obtain rfl : k = R.g := hg
    obtain ⟨b1, w, w1, b2⟩ := beginT_spec hC le_rfl hn hM ord
    have ev : (passT C d 0 R.g M).val = (beginT C R.g M).val.map fun x => ⟨x.runs.getD [], [x.here.1], [x.here.2], [], []⟩ := rfl
    have ec : (passT C d 0 R.g M).cost = 1 + ((beginT C R.g M).cost + ((beginT C R.g M).val.length + 1)) := rfl
    constructor
    · rw [ev]
      refine List.forall₂_map_right_iff.2 (b1.imp fun x y h => ?_)
      have e0 : y.at 0 = x.at 0 := h.1.cuts 0
      rw [y.here_eq, e0]
      have hy : y.runs.isSome = true := h.2.some.2 h.2.ok.name.1
      obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hy
      have hr := (h.2.ok.runs P hP).2
      rw [h.1.name, e0] at hr
      have triv : ∀ j, R.Tail R.g 0 x.i j [j] := fun j => ⟨rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero t), fun t ht => absurd ht (Nat.not_lt_zero t)⟩
      have triv' : ∀ p, R.NTail Note R.g 0 x.i p [] := fun p => ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
      exact ⟨by rw [hP]; exact hr, triv _, triv _, triv' _, triv' _⟩
    · have hl := b1.length_eq
      have a1 : κ₀ * w ≤ κ₀ * waiting M := Nat.mul_le_mul_left _ (by omega)
      have a2 : b + D + 1 ≤ (κ + 1) * (φ + 1) * (b + D + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      have a3 : 3000 * ((κ + 1) * (φ + 1) * (b + D + 1)) ≤ groupC d κ φ D b 0 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
      have a9 : V (R.g + 0) = V R.g := rfl
      rw [ec, Finset.range_zero, Finset.sum_empty, zero_add, zero_add, Finset.sum_range_one, a9]
      omega
  | m + 1, k, M, hg, hn, hb, hM, ord => by
    have hk : k < R.g := by omega
    have hQ := hC.desk k hk
    have hck := hc k hk
    obtain ⟨b1, wk, wq, b2⟩ := beginT_spec hC hk.le hn hM ord
    set M' := (beginT C k M).val with hM'
    have l1 : M'.length = M.length := b1.length_eq.symm
    have set' : ∀ x ∈ M', SetOk R k (m + 1) x := forall₂_right (fun x y h => h.2) b1
    have carry : ∀ {s k m : ℕ} {L L' : List Mid}, List.Forall₂ (Same R k m s) L L' → L.Pairwise Mid.Before → L'.Pairwise Mid.Before := by
      intro s k m L L' h
      induction h with
      | nil => intro _; exact .nil
      | @cons x y L L' h1 h2 ih =>
        intro ho
        rw [List.pairwise_cons] at ho ⊢
        refine ⟨forall₂_right (fun x' y' h' => ?_) (forall₂_mem h2), ih ho.2⟩
        have q := ho.1 x' h'.1
        exact ⟨by rw [h1.name, h'.2.name]; exact q.1, fun t => by rw [h1.cuts, h'.2.cuts]; exact q.2 _⟩
    have ord' : M'.Pairwise Mid.Before := carry (b1.imp fun x y h => h.1) ord
    -- the lines
    set A := M'.filter fun x => x.runs.isSome with hA
    have Al : A.length ≤ M.length := (List.length_filter_le _ _).trans l1.le
    have Am : ∀ x ∈ A, x ∈ M' ∧ R.a k ≤ x.i ∧ Runs (R.turn k x.i) (x.at 0).1 (x.at 0).2 (x.runs.getD []) := fun x hx => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
      obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 h2
      refine ⟨h1, (set' x h1).some.1 h2, ?_⟩
      rw [hP]; exact ((set' x h1).ok.runs P hP).2
    have Ao := ord'.filter fun x : Mid => x.runs.isSome
    have askeq : ∀ x : Mid, x.ask = ⟨x.i, (x.at 0).1, (x.at 0).2, (x.at 1).1, (x.at 1).2, x.runs.getD []⟩ := fun x => by unfold Mid.ask; rw [x.here_eq, x.there_eq]
    obtain ⟨n1, n2⟩ := lineT_spec hR hk hQ hd (L := A.map Mid.ask) (List.pairwise_map.2 (Ao.imp fun {x y} h => by rw [askeq, askeq]; exact ⟨h.1, h.2 0, h.2 1⟩)) (fun q hq => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
      obtain ⟨h1, h2, h3⟩ := Am x hx
      have h := (set' x h1).ok
      rw [askeq]
      exact ⟨⟨h2, h.name.2⟩, h.inside 0 (Nat.zero_le _), h.inside 1 (by omega), fun j s j1 j2 hs => h.steps 0 (Nat.succ_pos m) h2 j s j1 j2 hs, h3.1⟩)
    set N := lineT (C.desk k) d (A.map Mid.ask) with hN
    have n1' : List.Forall₂ (fun (x : Mid) P => Runs (R.turn (k + 1) x.i) (x.at 1).1 (x.at 1).2 P) A N.val := (List.forall₂_map_left_iff.1 n1).imp fun x P h => by rw [askeq] at h; exact h
    have ord0 : A.Pairwise fun p q => p.i ≤ q.i ∧ (p.at 0).2 ≤ (q.at 0).1 := Ao.imp fun h => ⟨h.1, h.2 0⟩
    have Ab : ∀ q ∈ A, (R.a k ≤ q.i ∧ q.i ≤ R.n₁) ∧ R.l q.i ≤ (q.at 0).1 ∧ (q.at 0).1 ≤ (q.at 0).2 ∧ (q.at 0).2 ≤ R.e := fun x hx => by
      obtain ⟨h1, h2, -⟩ := Am x hx
      exact ⟨⟨h2, (set' x h1).ok.name.2⟩, (set' x h1).ok.inside 0 (Nat.zero_le _)⟩
    have w1 := hR.runs_few hk.le (L := A) (i := fun x => x.i) (j₀ := fun x => (x.at 0).1) (j₁ := fun x => (x.at 0).2) ord0 Ab
    have w2 := lines_few hR hk.le (L := A) (i := fun x => x.i) (j₀ := fun x => (x.at 0).1) (j₁ := fun x => (x.at 0).2) (A := A.map fun x => x.runs.getD []) ord0 Ab (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x hx => (Am x hx).2.2))
    have w3 : ((A.map Mid.ask).map fun q => R.weight k q.i q.x₀ q.x₁ q.runs).sum = ((A.map fun x => x.runs.getD []).map List.length).sum + (A.map fun x => vary (R.turn k x.i) (x.at 0).1 (x.at 0).2).sum := by
      rw [List.map_map, List.map_map, ← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      show R.weight k x.ask.i x.ask.x₀ x.ask.x₁ x.ask.runs = _
      rw [askeq]; rfl
    -- the next cut
    obtain ⟨s1, s2⟩ := stepT_spec M' N.val set' (hR.names k hk) n1'
    have w2' : waiting (stepT M' N.val).val = waiting M' := stepT_waiting M' N.val
    set M'' := (stepT M' N.val).val with hM''
    have l2 : M''.length = M.length := s1.length_eq.symm.trans l1
    obtain ⟨r1, r2⟩ := passT_spec hR hC hc hd m (k + 1) M'' (by omega) (l2.trans_le hn) (l2.trans_le hb) (forall₂_right (fun x y h => h.ok) s1) (carry s1 ord')
    set W := (passT C d m (k + 1) M'').val with hW
    have ways : List.Forall₂ (fun (x : Mid) w => WayOk R Note (k + 1) m x.i (x.at (m + 1)) w) M' W := (forall₂_trans s1 r1).imp fun x w h => by
      obtain ⟨y, h1, h2⟩ := h
      rw [h1.name, h1.cuts] at h2; exact h2
    have l3 : M'.length = W.length := ways.length_eq
    -- the way back
    have inJ : ∀ z ∈ M'.zip W, R.a k ≤ z.1.i → ((z.1.at 1).1 ≤ z.2.low.getD 0 0 ∧ z.2.low.getD 0 0 ≤ (z.1.at 1).2) ∧ (z.1.at 1).1 ≤ z.2.high.getD 0 0 ∧ z.2.high.getD 0 0 ≤ (z.1.at 1).2 := fun z hz ha => by
      have h := (List.forall₂_iff_zip.1 ways).2 hz
      have hz1 : z.1 ∈ M' := (List.of_mem_zip hz).1
      have o := (set' _ hz1).ok
      have i := (o.inside (m + 1) le_rfl).2.1
      have ha' := (hR.names k hk).trans ha
      exact ⟨o.path hR hg h.low ⟨le_rfl, i⟩ 0 (Nat.zero_le _) ha', o.path hR hg h.high ⟨i, le_rfl⟩ 0 (Nat.zero_le _) ha'⟩
    obtain ⟨v1, v2⟩ := back_points hR hk hQ set' ord' l3 (fun w => w.low.getD 0 0) fun z hz ha => (inJ z hz ha).1
    obtain ⟨v3, v4⟩ := back_points hR hk hQ set' ord' l3 (fun w => w.high.getD 0 0) fun z hz ha => (inJ z hz ha).2
    obtain ⟨p1, p2⟩ := backAskT_spec false M' W l3
    obtain ⟨p3, p4⟩ := backAskT_spec true M' W l3
    simp only [Bool.false_eq_true, ite_false] at p1
    simp only [ite_true] at p3
    rw [← p1] at v1 v2
    rw [← p3] at v3 v4
    obtain ⟨t1, t2⟩ := backT_spec M' W _ _ set' ways v1 v3
    have ev : (passT C d (m + 1) k M).val = (backT M' W ((C.desk k).points (backAskT false M' W).val).val ((C.desk k).points (backAskT true M' W).val).val).val := rfl
    have ec : (passT C d (m + 1) k M).cost = 1 + ((beginT C k M).cost + ((M'.length + 1) + ((A.length + 1) + (N.cost + ((stepT M' N.val).cost + ((passT C d m (k + 1) M'').cost + ((backAskT false M' W).cost + (((C.desk k).points (backAskT false M' W).val).cost +
        ((backAskT true M' W).cost + (((C.desk k).points (backAskT true M' W).val).cost + (backT M' W ((C.desk k).points (backAskT false M' W).val).val ((C.desk k).points (backAskT true M' W).val).val).cost)))))))))) := rfl
    constructor
    · rw [ev]
      refine (forall₂_trans b1 t1).imp fun x w h => ?_
      obtain ⟨y, h1, h2⟩ := h
      rw [h1.1.name, h1.1.cuts] at h2; exact h2
    · have e0 : (∑ t ∈ Finset.range (m + 1), groupC d κ φ D b (PG (k + t))) = (∑ t ∈ Finset.range m, groupC d κ φ D b (PG (k + 1 + t))) + groupC d κ φ D b (PG k) := by
        rw [Finset.sum_range_succ', Nat.add_zero]
        exact congrArg₂ _ (Finset.sum_congr rfl fun t _ => by rw [show k + (t + 1) = k + 1 + t by omega]) rfl
      have e1 : (∑ t ∈ Finset.range (m + 1 + 1), V (k + t)) = (∑ t ∈ Finset.range (m + 1), V (k + 1 + t)) + V k := by
        rw [Finset.sum_range_succ', Nat.add_zero]
        exact congrArg₂ _ (Finset.sum_congr rfl fun t _ => by rw [show k + (t + 1) = k + 1 + t by omega]) rfl
      have e2 : κ₀ * wk + κ₀ * waiting M' = κ₀ * waiting M := by rw [← mul_add, wq]
      rw [w2'] at r2
      rw [w3, List.length_map] at n2
      rw [ec, e0, e1]
      set B := b + D + 1 with hB
      set F := (κ + 1) * (φ + 1) * B with hF
      set U := (d + 1) ^ 2 with hU
      have u1 : 1 ≤ U := Nat.pos_of_ne_zero (by positivity)
      have a2 : B ≤ F := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      have a1 : κ * B ≤ F := by
        calc _ ≤ (κ + 1) * B := Nat.mul_le_mul_right _ (Nat.le_succ _)
          _ ≤ (κ + 1) * B * (φ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          _ = _ := by rw [hF]; ring
      have a4 : κ * (2 * M'.length + 5 * D + c k + 1) ≤ 6 * (κ * B) := by
        calc _ ≤ κ * (6 * B) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
      have a5 : N.cost ≤ 400 * U * (6 * F + PG k) := by
        refine n2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))
        calc _ ≤ (κ + 1) * (φ + 1) * (6 * B) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by rw [hF]; ring
      have a6 : F + PG k ≤ U * (F + PG k) := Nat.le_mul_of_pos_left _ u1
      have a7 : groupC d κ φ D b (PG k) = 400 * U * (6 * F + PG k) + 30 * (U * (F + PG k)) + U * (570 * F + 2570 * PG k) := by unfold groupC; rw [← hU, ← hB, ← hF]; ring
      rw [a7]
      omega

end RangeLIS.Curve.Pass
