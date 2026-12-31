import RangeLIS.Machine.BelowStartStores
import RangeLIS.Machine.BelowStartTree

/-!
# Start of the n^(4/9) structure: a new partition

`part_safe`: the condition of `partS` (`PartDefs.lean`) for any interval and any points, sorted or not, if the heights are at most `H`, there are at most `m` points, and `H`, `m`, `S` and the count of the terms are at most `Far σ`; `B` between 1 and 2^10. It is used for the outer partition of an epoch and for the partition of a small piece.
On the way: `runs_safe`, `bins_safe`, `cross_safe`, `entries_safe`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowStart

open RangeLIS.BelowHalf Steps WaveLIS BlocksSafe
open DynLIS.CubeOuter.O2 (push byKey)
open DynLIS.CubeBlock (Nums.pt)

variable {σ : Setting} {B S m : ℕ} {H : ℤ}

/-- All heights fit well. -/
def Lv (σ : Setting) (Z : List Point) : Prop := ∀ z ∈ Z, |z.2| ≤ 2 * Far σ

theorem runs_safe (hB : 1 ≤ B) (hB' : B ≤ 2 ^ 10) (hS : (S : ℤ) ≤ Far σ) (hm : (m : ℤ) ≤ Far σ) (hi st : ℤ) {ks : List Point} (hk : ks.length ≤ m) (hv : Lv σ ks) :
    C.RangeLIS.BelowHalf.runs.Safe σ B hi .nil 0 S st ks := by
  have hp := far_pos (σ := σ)
  refine ⟨fun B' _ t e wd _ ks => B' = B ∧ t.Valid ∧ t.size + ks.length ≤ m ∧ e + ks.length ≤ m ∧ wd ≤ S + m ∧ Lv σ ks, ⟨rfl, Ordnode.valid_nil, by simpa using hk, by simpa using hk, by omega, hv⟩, ?_⟩
  rintro B' hi t e wd st ks ⟨rfl, h1, h2, h3, h4, h5⟩
  have a1 : B' * e ≤ 2 ^ 10 * m := Nat.mul_le_mul hB' (by omega)
  have a2 : ∀ w, t.size / w ≤ m := fun w => (Nat.div_le_self _ _).trans (by omega)
  have f1 : σ.fits ((B' * e : ℕ) : ℤ) = true := nat_fit (by push_cast at *; omega)
  have f2 : σ.fits ((B' * e + t.size / wd : ℕ) : ℤ) = true := by have := a2 wd; exact nat_fit (by push_cast at *; omega)
  have f3 : 2 * B' * wd ≤ 2 ^ 11 * (S + m) := Nat.mul_le_mul (by omega) h4
  -- what one step does
  have step : ∀ (p : Point) (xs : List Point), ks = p :: xs → (push p.1 t).val.Valid ∧ (push p.1 t).val.size + xs.length ≤ m ∧ (∀ e', e' = (if decide (2 * B' * wd ≤ (push p.1 t).val.size) = true then e + 1 else e) → e' + xs.length ≤ m) ∧
      ∀ wd', wd' = (if decide (2 * B' * wd ≤ (push p.1 t).val.size) = true then 2 * wd else wd) → wd' ≤ S + m := by
    rintro p xs rfl
    obtain ⟨p1, p2⟩ := push_low (z := p.1) h1
    simp only [List.length_cons] at h2 h3
    refine ⟨p1, by omega, ?_, ?_⟩
    · rintro _ rfl; split_ifs <;> omega
    · rintro _ rfl
      split_ifs with h
      · have h := of_decide_eq_true h
        have : 2 * wd ≤ 2 * B' * wd := by nlinarith
        omega
      · exact h4
  have rest : ∀ (p : Point) (xs : List Point), ks = p :: xs → Lv σ xs := by rintro p xs rfl z hz; exact h5 z (List.mem_cons_of_mem _ hz)
  refine ⟨fun _ => f1, fun _ => f2, fun _ _ _ => f1, fun _ _ _ => f2, ?_, fun _ _ _ => nat_fit (by push_cast; omega), fun _ _ _ => nat_fit ((Int.ofNat_le.2 f3).trans (by push_cast; omega)), ?_, fun _ _ _ => nat_fit (by push_cast at *; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p xs rfl
    simp only [List.length_cons] at h2
    exact push_safe (N := m) (by have := nat_top (σ := σ) (a := 4 * m + 4) (by push_cast; omega); omega) _ h1 (by omega)
  · rintro p xs rfl
    simp only [List.length_cons] at h3
    exact nat_fit (by push_cast; omega)
  · rintro p xs rfl _ rfl _ rfl _ rfl e' he
    obtain ⟨-, -, s3, -⟩ := step p xs rfl
    have : B' * e' ≤ 2 ^ 10 * m := Nat.mul_le_mul hB' (by have := s3 e' he; omega)
    exact nat_fit (by push_cast at *; omega)
  · rintro p xs rfl _ rfl _ rfl _ rfl e' he wd' hw
    obtain ⟨-, s2, s3, -⟩ := step p xs rfl
    have : B' * e' ≤ 2 ^ 10 * m := Nat.mul_le_mul hB' (by have := s3 e' he; omega)
    have q : (push p.1 t).val.size / wd' ≤ m := (Nat.div_le_self _ _).trans (by omega)
    exact nat_fit (by push_cast at *; omega)
  · rintro p xs hk _ rfl _ rfl _ rfl _ rfl e' he wd' hw _
    obtain ⟨s1, s2, s3, s4⟩ := step p xs hk
    exact ⟨rfl, s1, s2, s3 e' he, s4 wd' hw, rest p xs hk⟩
  · rintro p xs hk _ rfl _ rfl _ rfl _ rfl e' he wd' hw _ _
    obtain ⟨s1, s2, s3, s4⟩ := step p xs hk
    exact ⟨rfl, s1, s2, s3 e' he, s4 wd' hw, rest p xs hk⟩
  · rintro p xs hk _ rfl _ rfl _ rfl _ rfl e' he wd' hw _ _
    obtain ⟨s1, s2, s3, s4⟩ := step p xs hk
    exact ⟨rfl, s1, s2, s3 e' he, s4 wd' hw, rest p xs hk⟩
  · rintro p xs rfl _ rfl _ rfl _ rfl _ rfl _ _ _ _ _ _
    have := h5 p List.mem_cons_self
    exact wd_fit (by rw [abs_le] at *; omega)

theorem bins_safe (hB : 1 ≤ B) (hB' : B ≤ 2 ^ 10) (hS : (S : ℤ) ≤ Far σ) (hm : (m : ℤ) ≤ Far σ) (lo hi : ℤ) {Z : List Point} (hk : Z.length ≤ m) (hv : Lv σ Z) :
    C.RangeLIS.BelowHalf.binsS.Safe σ B S lo hi Z := by
  have hp := far_pos (σ := σ)
  refine ⟨len_ok (by omega), ?_⟩
  rintro _ rfl _ rfl
  have p := msort_perm byKey (lenL Z).val Z
  exact runs_safe hB hB' hS hm _ _ (by rw [val_ofPair, p.length_eq]; exact hk) fun z hz => hv z (p.mem_iff.1 hz)

theorem turn_safe {X Y : ℤ} (hX : |X| ≤ 2 ^ 20 * Far σ) (hY : |Y| ≤ 2 ^ 20 * Far σ) {z : Point} (hz : Nums.pt (2 ^ 20 * Far σ) z) : C.RangeLIS.BelowHalf.turnP.Safe σ X Y z := by
  have hp := far_pos (σ := σ)
  obtain ⟨h1, h2⟩ := hz
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine wd_fit ?_ <;> rw [abs_le] at * <;> omega

/-- All coordinates fit well. -/
def Pts (σ : Setting) (Z : List Point) : Prop := ∀ z ∈ Z, Nums.pt (2 * Far σ) z

theorem Pts.sub {Z Z' : List Point} (h : Pts σ Z) (s : Z' ⊆ Z) : Pts σ Z' := fun z hz => h z (s hz)

theorem Pts.lv {Z : List Point} (h : Pts σ Z) : Lv σ Z := fun z hz => (h z hz).2

/-- The terms of one node. -/
theorem cross_safe (hB : 1 ≤ B) (hB' : B ≤ 2 ^ 10) (hS : (S : ℤ) ≤ Far σ) (hm : (m : ℤ) ≤ Far σ) {a c b : ℤ} (hc : |c| ≤ 2 * Far σ) {below above : List Point}
    (l1 : below.length ≤ m) (l2 : above.length ≤ m) (h1 : Pts σ below) (h2 : Pts σ above) (h3 : ∀ z ∈ below, |z.2 - 1| ≤ 2 * Far σ) : C.RangeLIS.BelowHalf.crossS.Safe σ B S a c b below above := by
  have hp := far_pos (σ := σ)
  have f1 : σ.fits (1 - c) = true := wd_fit (by rw [abs_le] at *; omega)
  refine ⟨mapL_safe σ fun z hz => turn_safe (by simp; omega) (by simp; omega) ⟨(h1 z hz).1.trans (by omega), (h1 z hz).2.trans (by omega)⟩, f1, ?_, bins_safe hB hB' hS hm _ _ l2 h2.lv, f1, ?_, wd_fit (by rw [abs_le] at *; omega)⟩
  · rintro _ rfl
    rw [val_mapL]
    refine bins_safe hB hB' hS hm _ _ (by simpa using l1) fun z hz => ?_
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hz
    have := h3 p hp'
    simp only [turnP]
    rw [abs_le] at *; omega
  · rintro _ rfl _ rfl; exact mapL_safe σ fun _ _ => trivial

theorem entries_safe {Z : List Point} {i : ℕ} {ts : List Term} (h : ((i + ts.length : ℕ) : ℤ) ≤ 2 * Far σ) : C.RangeLIS.BelowHalf.entriesS.Safe σ Z i ts := by
  have hp := far_pos (σ := σ)
  refine ⟨fun _ i ts => ((i + ts.length : ℕ) : ℤ) ≤ 2 * Far σ, h, ?_⟩
  intro Z i ts h
  refine ⟨fun _ _ _ => filterL_safe σ fun _ _ => trivial, ?_, ?_⟩
  · rintro x xs rfl; simp only [List.length_cons] at h; push_cast at *; omega
  · rintro x xs rfl; simp only [List.length_cons] at h; exact nat_fit (by push_cast at *; omega)

/-- **A new partition**, for any points. -/
theorem part_safe {P f : ℕ} (hB : 1 ≤ B) (hB' : B ≤ 2 ^ 10) (hS : (S : ℤ) ≤ Far σ) (hm : (m : ℤ) ≤ Far σ) (hH : 0 ≤ H ∧ H + 3 ≤ Far σ) {a b : ℤ} {id : ℕ} {Z : List Point} (ha : -H ≤ a ∧ a ≤ H + 1) (hb : -H - 1 ≤ b ∧ b ≤ H)
    (hZ : ∀ z ∈ Z, |z.1| ≤ 2 * Far σ ∧ |z.2| ≤ H) (hl : Z.length ≤ m) (hJ : ((id + 1 + 6 * f * m ^ 2 : ℕ) : ℤ) ≤ Far σ) : C.RangeLIS.BelowHalf.partS.Safe σ B S P f a b id Z := by
  have hp := far_pos (σ := σ)
  refine ⟨fun B' S' _ f a b id Z => B' = B ∧ S' = S ∧ (-H ≤ a ∧ a ≤ H + 1) ∧ (-H - 1 ≤ b ∧ b ≤ H) ∧ (∀ z ∈ Z, |z.1| ≤ 2 * Far σ ∧ |z.2| ≤ H) ∧ Z.length ≤ m ∧ ((id + 1 + 6 * f * Z.length ^ 2 : ℕ) : ℤ) ≤ Far σ,
    ⟨rfl, rfl, ha, hb, hZ, hl, le_trans (by exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)) _) hJ⟩, ?_⟩
  rintro B' S' P f a b id Z ⟨rfl, rfl, ha, hb, hZ, hl, hJ⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ, Far σ = F := ⟨2 ^ (σ.L / 2), by simp [Far]⟩
  rw [hF] at hJ
  have hJ : id + 1 + 6 * f * Z.length ^ 2 ≤ F := by exact_mod_cast hJ
  have nf : ∀ {a : ℕ}, a ≤ F → σ.fits (a : ℤ) = true := fun h => nat_fit (by have : ((_ : ℕ) : ℤ) ≤ F := Int.ofNat_le.2 h; omega)
  have g0 : σ.fits ((id + 1 : ℕ) : ℤ) = true := nf (by omega)
  obtain ⟨c, hc⟩ : ∃ c, c = (a + b + 1) / 2 := ⟨_, rfl⟩
  have c1 : -H ≤ c ∧ c ≤ H + 1 := by omega
  have c2 : |c| ≤ 2 * Far σ := by rw [abs_le]; omega
  have s1 : (Z.filter fun z => decide (z.2 ≤ c)).Sublist Z := List.filter_sublist
  have s2 : (Z.filter fun z => decide (c < z.2)).Sublist Z := List.filter_sublist
  have s3 : ((Z.filter fun z => decide (z.2 ≤ c)).filter fun z => decide (z.2 ≤ c - 1)).Sublist (Z.filter fun z => decide (z.2 ≤ c)) := List.filter_sublist
  have hp' : Pts σ Z := fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.trans (by omega)⟩
  have hc' := cross_safe (B := B') (S := S') (σ := σ) (a := a) (b := b) hB hB' hS hm c2 (s1.length_le.trans hl) (s2.length_le.trans hl) (hp'.sub s1.subset) (hp'.sub s2.subset) fun z hz => by
    have := (hZ z (s1.subset hz)).2; rw [abs_le] at *; omega
  -- the counts of the parts
  have sum : (Z.filter fun z => decide (z.2 ≤ c)).length + (Z.filter fun z => decide (c < z.2)).length = Z.length := by
    have := List.length_eq_length_filter_add (l := Z) fun z => decide (z.2 ≤ c)
    rw [this]; congr 2
    exact List.filter_congr fun z _ => by by_cases h : z.2 ≤ c <;> simp [h, not_lt.2, not_le.1]
  have low : ∀ {Z' : List Point}, List.Sublist Z' Z → Level H Z' := fun s z hz => (hZ z (s.subset hz)).2
  have x1 := (cross_size (H := H + 1) B' S' (a := a) (c := c) (b := b) (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    (below := Z.filter fun z => decide (z.2 ≤ c)) (above := Z.filter fun z => decide (c < z.2)) (fun z hz => (low s1 z hz).trans (by omega)) (fun z hz => (low s2 z hz).trans (by omega)) sum.le).1
  generalize hts : (crossS B' S' a c b (Z.filter fun z => decide (z.2 ≤ c)) (Z.filter fun z => decide (c < z.2))).val = ts at x1
  have e1 : (entriesS Z id ts).val.length = ts.length := by rw [← List.length_map (f := Entry.term), (entriesS_spec Z ts id).1]
  have q : ∀ k, f = k + 1 → 1 ≤ Z.length → id + ts.length + 1 + (1 + 6 * k * ((Z.filter fun z => decide (z.2 ≤ c)).filter fun z => decide (z.2 ≤ c - 1)).length ^ 2) + 6 * k * (Z.filter fun z => decide (c < z.2)).length ^ 2 ≤
      id + 1 + 6 * f * Z.length ^ 2 := by
    rintro k rfl h1
    have q1 : ((Z.filter fun z => decide (z.2 ≤ c)).filter fun z => decide (z.2 ≤ c - 1)).length ^ 2 + (Z.filter fun z => decide (c < z.2)).length ^ 2 ≤ Z.length ^ 2 := by
      have := s3.length_le
      rw [← sum]; nlinarith
    have q2 : 6 * k * ((Z.filter fun z => decide (z.2 ≤ c)).filter fun z => decide (z.2 ≤ c - 1)).length ^ 2 + 6 * k * (Z.filter fun z => decide (c < z.2)).length ^ 2 ≤ 6 * k * Z.length ^ 2 := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ q1
    have q3 : (Z.length + 1) ^ 2 + 2 ≤ 6 * Z.length ^ 2 := by nlinarith
    have q4 : 6 * (k + 1) * Z.length ^ 2 = 6 * k * Z.length ^ 2 + 6 * Z.length ^ 2 := by ring
    omega
  have hlen : (Z.length : ℤ) ≤ m := by exact_mod_cast hl
  refine ⟨fun _ => g0, fun _ _ => len_ok (by omega), fun _ _ _ _ _ => g0, fun _ _ _ _ _ => wd_fit (by rw [abs_le]; omega), fun _ _ _ _ _ => wd_fit (by rw [abs_le]; omega), fun _ _ _ _ _ _ _ => filterL_safe σ fun _ _ => trivial,
    fun _ _ _ _ _ _ _ => filterL_safe σ fun _ _ => trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro k rfl _ rfl _ _ rfl _ rfl _ rfl; simp only [val_filterL]; rw [← hc]; exact hc'
  · rintro k rfl _ rfl h _ rfl _ rfl _ rfl _ rfl
    rw [val_lenL] at h
    simp only [val_filterL]; rw [← hc, hts]
    have := q k rfl (by omega)
    exact entries_safe (by have : ((_ : ℕ) : ℤ) ≤ F := Int.ofNat_le.2 (show id + ts.length ≤ F by omega)
                           omega)
  · rintro k rfl _ rfl h _ rfl _ rfl _ rfl _ rfl _ rfl
    rw [val_lenL] at h
    simp only [val_filterL]; rw [← hc, hts]
    have := q k rfl (by omega)
    refine len_ok ?_
    rw [e1]
    have : ((_ : ℕ) : ℤ) ≤ F := Int.ofNat_le.2 (show ts.length ≤ F by omega)
    omega
  · rintro k rfl _ rfl h _ rfl _ rfl; exact filterL_safe σ fun _ _ => wd_fit (by rw [abs_le]; omega)
  · rintro k rfl _ rfl h _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    rw [val_lenL] at h
    simp only [val_filterL, val_lenL]; rw [← hc, hts, e1]
    have := q k rfl (by omega)
    refine ⟨by trivial, by trivial, ha, by omega, fun z hz => hZ z ((s3.trans s1).subset hz), (s3.trans s1).length_le.trans hl, ?_⟩
    rw [hF]; exact Int.ofNat_le.2 (by omega)
  · rintro k rfl _ rfl h _ rfl; exact wd_fit (by rw [abs_le]; omega)
  · rintro k rfl _ rfl h _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    rw [val_lenL] at h
    simp only [val_filterL, val_lenL]; rw [← hc, hts, e1]
    have := q k rfl (by omega)
    exact nf (by omega)
  · rintro k rfl _ rfl h _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    rw [val_lenL] at h
    simp only [val_filterL, val_lenL]; rw [← hc, hts, e1]
    have := q k rfl (by omega)
    have r := (part_size (H := H) B' S' P k a (c - 1) (id + ts.length) ((Z.filter fun z => decide (z.2 ≤ c)).filter fun z => decide (z.2 ≤ c - 1)) ha (by omega) (low (s3.trans s1))).2.1
    refine ⟨by trivial, by trivial, c1, hb, fun z hz => hZ z (s2.subset hz), s2.length_le.trans hl, ?_⟩
    rw [hF]; exact Int.ofNat_le.2 (by omega)

end RangeLIS.Machine.BelowStart
