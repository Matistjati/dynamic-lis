module

public import RangeLIS.BelowHalf.SizeHighMain
public import RangeLIS.BelowHalf.SizeLowAge

/-!
# The size of the numbers in the low terms of `rangeLisS`, on every tape

**`LowSize env m k L`**: the state `L` of `lowTerms` after `k ≤ m` phases, as `HighSize` (`SizeHighMain.lean`) for the high terms: vectors, names, versions and cells of both families and of
the capture (`LowK`), the grid of the term, at most `k` entries in the log, with columns in the grid and waves with bounded ends, the counter, and the ages of the pieces (at most `k`).

`low_new`: the birth. `low_push`: one phase. For any random words.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS Route
open Odds (gridN)

variable {env : Env} {m k : ℕ}

/-- **The state of a low term after `k` phases**, of at most `m`. -/
structure LowSize (env : Env) (m k : ℕ) (L : lowTerms.State) : Prop where
  runs : LowK (VecK env.n) (NameK env m) (VerG env m) (TktG env m) (gridN env.n) (gridN env.n) (highN env.n + m) m k L
  X : L.X = env.X
  Y : L.Y = 2 * env.n
  l : |L.l| ≤ gridN env.n
  c : |L.c| ≤ gridN env.n
  count : L.count ≤ k
  ages : L.Ages k
  log : ∀ E ∈ L.log, |E.x| ≤ gridN env.n ∧ E.dq.Near (waveN env.n m + 2 * gridN env.n)

section General

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν}

/-- What a capture does to the plain numbers. -/
theorem capture_plain (d : ℕ) (L : Low ρ γ τ ν) : let L' := (L.capture K d).val
    L'.X = L.X ∧ L'.Y = L.Y ∧ L'.l = L.l ∧ L'.c = L.c ∧ L'.count ≤ L.count ∧ ∀ E ∈ L'.log, E ∈ L.log := by
  simp only [Low.capture, val_bind]
  split
  · exact ⟨rfl, rfl, rfl, rfl, Nat.zero_le _, fun E h => by simp at h⟩
  · exact ⟨rfl, rfl, rfl, rfl, le_rfl, fun E h => h⟩

theorem build_plain {σ : Type} (S : Start σ ρ) (d : ℕ) (δ X Y l c w : ℤ) (Z : List Point) : let L := (Low.build K S d δ X Y l c w Z).val
    (L.l = l ∧ L.c = c) ∧ L.count ≤ 0 ∧ ∀ E, E ∉ L.log := by
  simp only [Low.build, val_bind]
  refine ⟨⟨(capture_plain (K := K) d _).2.2.1, (capture_plain (K := K) d _).2.2.2.1⟩, (capture_plain (K := K) d _).2.2.2.2.1, fun E h => ?_⟩
  have := (capture_plain (K := K) d _).2.2.2.2.2 E h
  simp at this

/-- What a phase does to them. -/
theorem push_plain (d D : ℕ) (L : Low ρ γ τ ν) (z : Point) (up : Bool) : let L' := (L.push K d D z up).val
    L'.X = L.X ∧ L'.Y = L.Y ∧ L'.l = L.l ∧ L'.c = L.c ∧ L'.count ≤ L.count + 1 ∧ ∀ E ∈ L'.log, E ∈ L.log ∨ E.x = z.1 ∧ ∃ es, E.dq = Low.turnsW L.Y L.l L.c es ∧ ∀ e ∈ es, e ∈ (L.rot.push K d (turnP L.X L.Y z) up []).val.2 := by
  have rest : ∀ b : Family ρ γ ν × List Wave, (∀ e ∈ b.2, e ∈ (L.rot.push K d (turnP L.X L.Y z) up []).val.2) → let L' := (do
      let f ← L.fwd.edit K z up []
      match f.2.1 with
      | none => return L
      | some e =>
        let L' := { L with fwd := f.1, rot := b.1, log := ⟨Low.turnsW L.Y L.l L.c b.2, z.1, e.1, e.2⟩ :: L.log, count := L.count + 1 }
        if D ≤ L.count + 1 then L'.capture K d else return L' : Steps (Low ρ γ τ ν)).val
      L'.X = L.X ∧ L'.Y = L.Y ∧ L'.l = L.l ∧ L'.c = L.c ∧ L'.count ≤ L.count + 1 ∧ ∀ E ∈ L'.log, E ∈ L.log ∨ E.x = z.1 ∧ ∃ es, E.dq = Low.turnsW L.Y L.l L.c es ∧ ∀ e ∈ es, e ∈ (L.rot.push K d (turnP L.X L.Y z) up []).val.2 := by
    intro b hb
    simp only [val_bind]
    cases (L.fwd.edit K z up []).val.2.1 with
    | none => exact ⟨rfl, rfl, rfl, rfl, Nat.le_succ _, fun E h => Or.inl h⟩
    | some e =>
      have key : ∀ E ∈ (⟨Low.turnsW L.Y L.l L.c b.2, z.1, e.1, e.2⟩ :: L.log : List (Route.Entry γ τ)), E ∈ L.log ∨ E.x = z.1 ∧ ∃ es, E.dq = Low.turnsW L.Y L.l L.c es ∧ ∀ e ∈ es, e ∈ (L.rot.push K d (turnP L.X L.Y z) up []).val.2 := fun E h => by
        rcases List.mem_cons.1 h with rfl | h
        · exact Or.inr ⟨rfl, _, rfl, hb⟩
        · exact Or.inl h
      simp only [val_ite]
      split_ifs
      · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := capture_plain (K := K) d { L with fwd := (L.fwd.edit K z up []).val.1, rot := b.1, log := ⟨Low.turnsW L.Y L.l L.c b.2, z.1, e.1, e.2⟩ :: L.log,
                                                                               count := L.count + 1 }
        exact ⟨a1, a2, a3, a4, a5, fun E h => key E (a6 E h)⟩
      · exact ⟨rfl, rfl, rfl, rfl, le_rfl, key⟩
  unfold Low.push
  by_cases hc : z.2 ≤ L.c
  · rw [if_pos hc]; exact rest _ fun e h => h
  · rw [if_neg hc]; exact rest (L.rot, []) (by simp)

end General

/-- No vector has a value above the bound. -/
theorem vec_top {r : Root} (t : ℤ) (h : VecK env.n m r) : ((kitS env).rd r t).val ≤ (highN env.n + m : ℕ) := by
  have := (abs_le.1 (root_rd h.1 t)).2
  push_cast; exact this

/-- **The birth**, for any random words. -/
theorem low_new (hW : env.Wide) {e : Entry} (he : Within env e) (hh : 0 ≤ e.term.h ∧ e.term.h ≤ 2 * env.n) (m : ℕ) :
    LowSize env m 0 (lowTerms.build env e).val := by
  have g := grid_two env.n
  have x := hW.X
  obtain ⟨s1, s2, s3⟩ := he.span
  have box : InBox (gridN env.n) 0 env.X e.pts := ⟨he.sorted, fun z hz => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.cols z hz; exact ⟨a1.le, a2, by rw [abs_le]; omega⟩⟩
  have few : e.pts.length ≤ gridN env.n := by have := box.length; omega
  have site : Site (gridN env.n) env.X (2 * env.n) e.pts := ⟨by omega, by positivity, box, fun z hz => by
    obtain ⟨-, a3, a4⟩ := he.cols z hz; rw [abs_le]; omega⟩
  have one : ∀ {y : ℤ}, |y| ≤ gridN env.n → Heads (gridN env.n) (gridN env.n) [((0 : ℤ), y)] := fun h => ⟨by simp only [List.length_singleton]; omega, fun p hp => by
    obtain rfl := List.mem_singleton.1 hp; exact ⟨by simp, h⟩⟩
  have all : Heads (gridN env.n) (gridN env.n) e.pts := ⟨few, fun z hz => by obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.cols z hz; rw [abs_le, abs_le]; omega⟩
  have l0 : |e.term.l| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have w0 : |e.term.w| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have c0 : |e.term.h| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have c1 : |2 * (env.n : ℤ) - e.term.h| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have l1 : |2 * (env.n : ℤ) - e.term.l| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have turned : Heads (gridN env.n) (gridN env.n) (turnS env.X (2 * env.n) (e.pts.filter fun z => decide (z.2 ≤ e.term.h))).val := by
    have t := turn_box (X := env.X) (Y := 2 * env.n) (box.sub (List.filter_sublist (p := fun z => decide (z.2 ≤ e.term.h)))) fun z hz => site.turned z (List.mem_filter.1 hz).1
    refine ⟨?_, fun p hp => ?_⟩
    · rw [(turnS_spec _ _ _).1]
      simp only [turn, List.length_reverse, List.length_map]
      exact (List.length_filter_le _ _).trans few
    · obtain ⟨a, b, c⟩ := t.2 p hp; exact ⟨by rw [abs_le]; omega, c⟩
  have st : LowStart (VecK env.n) (gridN env.n) (startS env) env.X (2 * env.n) e.term.l e.term.h e.term.w e.pts := ⟨starts env _ _ _ w0 (one l0) all, starts env _ _ _ l1 (one c1) turned⟩
  have life := low_life (term_meter env m) (Y := highN env.n + m) (fun t h => vec_top t h) (four env.R) (three env.R) env.P st site l0 w0 c1 l1 (by omega : 1 ≤ gridN env.n) (by omega) [] (by simp) (Nat.zero_le m)
  obtain ⟨p1, p2, p3⟩ := build_plain (K := kitS env) (startS env) (four env.R) env.P env.X (2 * env.n) e.term.l e.term.h e.term.w e.pts
  exact ⟨life.1, life.2.1, life.2.2, by change |(Low.build ..).val.l| ≤ _; rw [p1.1]; exact l0, by change |(Low.build ..).val.c| ≤ _; rw [p1.2]; exact c0, p2, low_age_new .., fun E hE => (p3 E hE).elim⟩

/-- **One phase**, at any point of the grid, right or wrong. -/
theorem low_push {L : lowTerms.State} (h : LowSize env m k L) (hk : k + 1 ≤ m)
    {z : Point} (hz : 0 < z.2 ∧ z.2 ≤ 2 * env.n) (hx : |z.1| ≤ gridN env.n) (up : Bool) : LowSize env m (k + 1) (lowTerms.edit env L z up).val := by
  have g := grid_two env.n
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := push_plain (K := kitS env) (four env.R) (three env.R) L z up
  have h1 : |z.2| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have h2 : |(turnP L.X L.Y z).2| ≤ (gridN env.n : ℤ) := by rw [h.X, h.Y]; simp only [turnP]; rw [abs_le]; omega
  have w := push_waves (term_waves env (Nat.le_of_succ_le hk)) (term_meter env m) h.runs.rot (four env.R) h2 up (es := []) (by simp)
  have b1 := (term_waves env (Nat.le_of_succ_le hk)).pos
  refine ⟨push_low (term_meter env m) (fun t h => vec_top t h) hk (four env.R) (three env.R) h.runs h1 h2 up,
    a1.trans h.X, a2.trans h.Y, (congrArg abs a3).trans_le h.l, (congrArg abs a4).trans_le h.c, a5.trans (Nat.succ_le_succ h.count), low_ages h.ages _ _ _ _, fun E hE => (a6 E hE).elim (h.log E) fun ⟨e, es, d, all⟩ => ⟨by rw [e]; exact hx, ?_⟩⟩
  rw [d]
  cases es with
  | nil => exact none_near (by omega)
  | cons e es =>
    obtain ⟨u, v⟩ := w e (all e List.mem_cons_self)
    have hl := h.l; have hc := h.c; have hY := h.Y
    rw [abs_le] at u v hl hc
    simp only [Low.turnsW, Low.turnW, Wave.Near, abs_le]
    omega

end RangeLIS.BelowHalf.Frame
