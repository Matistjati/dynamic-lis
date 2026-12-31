module

public import RangeLIS.BelowHalf.RouteEdit

/-!
# Part 8: new installations of pieces on their present vectors

* `cellAt_spec`, `inputsAt_spec`: the vectors before the piece `(s.a, s.b]`, for the lines that have begun: the scores from the source to the column `s.a`.
* `feeds_ok`: they satisfy what an installation asks for (`Feeds`): later sources start higher, no vector decreases, and the differences increase.
* `putAt_spec`, `renew_spec`: the new states go into the lines; everything after the piece stays, because the new version has the same outputs.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Point → List Point → Prop} {n T κ : ℕ}
  {x₀ X lo hi : ℤ} {N : Past} {𝓕 : Set Frame} {ps Z : List Point}

/-! ### One line -/

theorem cellAt_spec {l : ℤ} {s : Seg γ} {B : List (Seg γ)} : ∀ (A : List (Seg γ)) (w : ℤ → ℤ) (cs : List (Cell ρ γ ν)) (o : ρ), (∀ a ∈ A, a.b < s.b) →
    Carries V l hi (A ++ s :: B) w cs o → (∃ i, (cellAt s.b cs).val = some i ∧ V.vec i l hi (last l A w)) ∧ (cellAt s.b cs).cost ≤ cs.length + 1
  | [], w, cs, o, _, h => by
    obtain ⟨c, cs', rfl, ⟨h0, h1⟩, h2, -⟩ := h
    have hc : ¬ c.b < s.b := by omega
    simp only [cellAt, hc, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    exact ⟨⟨_, rfl, h2⟩, by omega⟩
  | a :: A, w, cs, o, hA, h => by
    obtain ⟨c, cs', rfl, ⟨h0, h1⟩, -, -, h4⟩ := h
    have hc : c.b < s.b := by rw [h0]; exact hA a (by simp)
    obtain ⟨⟨i, a1, a2⟩, a3⟩ := cellAt_spec A _ cs' o (fun a ha => hA a (by simp [ha])) h4
    simp only [cellAt, hc, ↓reduceIte, val_bind, cost_bind, cost_tick, List.length_cons]
    exact ⟨⟨i, a1, a2⟩, by omega⟩

theorem putAt_spec (G : K.Good V cov n T κ) {l : ℤ} {s s' : Seg γ} {B : List (Seg γ)} {y : ν} (hb : s'.b = s.b) (hm : ∀ i j, l ≤ i → i ≤ j → j ≤ hi → s.mat i j = s'.mat i j)
    (hB : ∀ p ∈ B, Live V lo hi p) : ∀ (A : List (Seg γ)) (w : ℤ → ℤ) (cs : List (Cell ρ γ ν)) (o : ρ), (∀ a ∈ A, a.b < s.b) → Carries V l hi (A ++ s :: B) w cs o →
    V.name s'.ver s'.Z y l (last l A w) → Carries V l hi (A ++ s' :: B) w (putAt s.b s'.ver y cs).val o ∧ (putAt s.b s'.ver y cs).cost ≤ cs.length + 1
  | [], w, cs, o, _, h, hy => by
    obtain ⟨c, cs', rfl, ⟨h0, h1⟩, h2, h3, h4⟩ := h
    have hc : ¬ c.b < s.b := by omega
    simp only [putAt, hc, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    exact ⟨⟨_, _, rfl, ⟨h0.trans hb.symm, rfl⟩, h2, hy, carries_congr G hB (fun t _ t2 => thru_congr (fun _ _ _ => rfl) hm t2) h4⟩, by omega⟩
  | a :: A, w, cs, o, hA, h, hy => by
    obtain ⟨c, cs', rfl, ⟨h0, h1⟩, h2, h3, h4⟩ := h
    have hc : c.b < s.b := by rw [h0]; exact hA a (by simp)
    obtain ⟨a1, a2⟩ := putAt_spec G hb hm hB A _ cs' o (fun a ha => hA a (by simp [ha])) h4 hy
    simp only [putAt, hc, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons]
    exact ⟨⟨_, _, rfl, ⟨h0, h1⟩, h2, h3, a1⟩, by omega⟩

/-! ### The vectors at a cut -/

/-- The vector of a source at the first column of a later piece. -/
theorem line_at {A B : List (Slab γ)} {s : Slab γ} (hZ : Sorted Z) (hP : Path x₀ (A ++ s :: B) X) {p : Point} (hp : lo ≤ p.2) (h : p.1 ≤ s.a) {j : ℤ} (j1 : p.2 ≤ j) (j2 : j ≤ hi) :
    last p.2 (after lo hi Z A p.1) (strip Z p.1 (entry (A ++ s :: B) X p.1) p.2) j = strip Z p.1 s.a p.2 j := by
  obtain ⟨p1, p2, p3⟩ := hP.split
  rw [entry_append (B := s :: B) (y := s.a) ⟨⟨rfl, p2⟩, p3⟩ p1 h]
  have a := p1.after h
  exact last_source hZ hp _ _ s.a a.1 (a.2.row Z) j j1 j2

/-- **The vectors at a cut may be installed.** -/
theorem feeds_ok (hZ : Sorted Z) {a b : ℤ} {ps : List Point} (h1 : ps.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2) (h2 : ∀ p ∈ ps, lo ≤ p.2 ∧ p.2 ≤ hi) (h3 : ∀ p ∈ ps, p.1 ≤ a) :
    Feeds ⟨a, b, lo, hi⟩ (ps.map fun p => (p.2, strip Z p.1 a p.2)) where
  range q hq := by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; exact h2 p hp
  rise q hq t _ _ := by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; exact (strip_end hZ p.1 a p.2 t).1
  pair := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {p q} hp hq h => ⟨h.2.le, fun t u t1 t2 _ => ?_⟩) h1
    have := (grid_monge (X := Z) (p := p) (u := q) (q := (a, t)) (v := (a, u)) hZ ⟨h.1.le, h.2.le⟩ ⟨le_rfl, t2⟩
      ⟨h3 p hp, (h.2.le.trans t1).trans t2⟩ ⟨h3 q hq, t1⟩).2.2
    exact this

/-- The sources that have begun at `a`. -/
def begun (a : ℤ) (ps : List Point) : List Point := ps.filter fun p => decide (p.1 ≤ a)

theorem inputsAt_spec {A B : List (Slab γ)} {s : Slab γ} (G : K.Good V cov n T κ) (hZ : Sorted Z) (hP : Path x₀ (A ++ s :: B) X) : ∀ Ls : List (Line ρ γ ν),
    (∀ l ∈ Ls, l.Is V X lo hi Z (A ++ s :: B)) → (∀ l ∈ Ls, lo ≤ l.src.2) → let r := inputsAt s.a s.b Ls
    Match (fun (i : ℤ × ρ) (p : Point) => i.1 = p.2 ∧ V.vec i.2 p.2 hi (strip Z p.1 s.a p.2)) r.val (begun s.a (Ls.map Line.src)) ∧
      r.cost ≤ ((A ++ s :: B).length + 2) * Ls.length + 1
  | [], _, _ => ⟨.nil, by simp [inputsAt]⟩
  | l :: Ls, h, hc => by
    obtain ⟨a1, a2⟩ := inputsAt_spec G hZ hP Ls (fun l hl => h l (by simp [hl])) (fun l hl => hc l (by simp [hl]))
    have hl := h l (by simp)
    have hcl := hc l (by simp)
    have hA : ∀ a ∈ A, a.b < s.b := fun a ha => by have := hP.split; have := this.1.between a ha; omega
    by_cases c : l.src.1 ≤ s.a
    · have hl' := hl
      rw [Line.Is, after_append, if_pos c] at hl'
      obtain ⟨⟨i, b1, b2⟩, b3⟩ := cellAt_spec _ _ _ _ (fun a ha => by obtain ⟨p, p1, rfl⟩ := after_mem ha; exact hA p p1) hl'
      have b1' : (cellAt s.b l.run.cells).val = some i := b1
      have b3' : (cellAt s.b l.run.cells).cost ≤ l.run.cells.length + 1 := b3
      have hlen := carries_length hl
      have hle := after_length (lo := lo) (hi := hi) (x := l.src.1) (Z := Z) (A ++ s :: B)
      simp only [inputsAt, c, ↓reduceIte, val_bind, cost_bind, cost_tick, b1', val_pure, cost_pure, List.map_cons, List.length_cons, begun, List.filter_cons, decide_true]
      refine ⟨.cons ⟨rfl, G.vec_congr b2 fun t t1 t2 => line_at hZ hP hcl c t1 t2⟩ a1, ?_⟩
      rw [Nat.mul_succ]; omega
    · simp only [inputsAt, c, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.map_cons, List.length_cons, begun, List.filter_cons, decide_false, Bool.false_eq_true]
      exact ⟨a1, by rw [Nat.mul_succ]; omega⟩

/-- **The new states go into the lines.** `s'` is the piece `s`, installed anew for the same points. -/
theorem renew_spec {A B : List (Slab γ)} {s s' : Slab γ} (G : K.Good V cov n T κ) (hZ : Sorted Z) (hP : Path x₀ (A ++ s :: B) X) (hab : s'.a = s.a ∧ s'.b = s.b)
    (hB : ∀ p ∈ B, p.Is V n T lo hi N 𝓕 Z) : ∀ (Ls : List (Line ρ γ ν)) (ys : List ν), (∀ l ∈ Ls, l.Is V X lo hi Z (A ++ s :: B)) →
    (∀ l ∈ Ls, lo ≤ l.src.2) →
    Match (fun (y : ν) (p : Point) => V.name s'.ver ((s.frame lo hi).box Z) y p.2 (strip Z p.1 s.a p.2)) ys (begun s.a (Ls.map Line.src)) →
    (∀ {y l w w'}, V.name s'.ver ((s.frame lo hi).box Z) y l w → (∀ t, l ≤ t → t ≤ hi → w t = w' t) → V.name s'.ver ((s.frame lo hi).box Z) y l w') →
    let r := renew s.a s.b s'.ver ys Ls
    (r.val.map Line.src = Ls.map Line.src ∧ ∀ l ∈ r.val, l.Is V X lo hi Z (A ++ s' :: B)) ∧ r.cost ≤ ((A ++ s :: B).length + 2) * Ls.length + 1
  | [], ys, _, _, _, _ => by cases ys <;> exact ⟨⟨rfl, by simp [renew]⟩, by simp [renew]⟩
  | l :: Ls, ys, h, hc, hy, cg => by
    have hl := h l (by simp)
    have hcl := hc l (by simp)
    have hA : ∀ a ∈ A, a.b < s.b := fun a ha => by have := hP.split; have := this.1.between a ha; omega
    have hf : s'.frame lo hi = s.frame lo hi := by simp only [Slab.frame, hab.1, hab.2]
    have ih := fun ys => renew_spec G hZ hP hab hB Ls ys (fun l hl => h l (by simp [hl])) (fun l hl => hc l (by simp [hl]))
    by_cases c : l.src.1 ≤ s.a
    · simp only [begun, List.map_cons, List.filter_cons, c, decide_true, ↓reduceIte] at hy
      cases hy with
      | @cons y _ ys _ hy1 hy2 =>
        obtain ⟨⟨a1, a2⟩, a3⟩ := ih ys hy2 cg
        have hl' := hl
        rw [Line.Is, after_append, if_pos c] at hl'
        have hseg : s'.seg lo hi Z = ⟨s.a, s.b, s'.ver, (s.frame lo hi).box Z⟩ := by simp only [Slab.seg, hf, hab.1, hab.2]
        obtain ⟨b1, b2⟩ := putAt_spec G (s := s.seg lo hi Z) (s' := s'.seg lo hi Z) (y := y) (lo := lo) (by rw [hseg]; rfl) (fun i j _ _ _ => by rw [hseg]; rfl)
          (after_live hB) _ _ _ _ (fun a ha => by obtain ⟨p, p1, rfl⟩ := after_mem ha; exact hA p p1) hl'
          (by rw [hseg]; exact cg hy1 fun t t1 t2 => (line_at hZ hP hcl c t1 t2).symm)
        have b2' : (putAt s.b s'.ver y l.run.cells).cost ≤ l.run.cells.length + 1 := b2
        have hlen := carries_length hl
        have hle := after_length (lo := lo) (hi := hi) (x := l.src.1) (Z := Z) (A ++ s :: B)
        simp only [renew, c, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.map_cons, List.length_cons]
        refine ⟨⟨by rw [a1], fun m hm => ?_⟩, by rw [Nat.mul_succ]; omega⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · rw [Line.Is, after_append, if_pos (by rw [hab.1]; exact c), entry_swap hab.1]; exact b1
        · exact a2 m hm
    · simp only [begun, List.map_cons, List.filter_cons, c, decide_false, Bool.false_eq_true, ↓reduceIte] at hy
      have hl2 : l.Is V X lo hi Z (A ++ s' :: B) := by
        rw [Line.Is, after_append, if_neg (by rw [hab.1]; exact c), entry_swap hab.1]
        rwa [Line.Is, after_append, if_neg c] at hl
      cases ys with
      | nil =>
        have hno : ∀ m ∈ Ls, ¬ m.src.1 ≤ s.a := fun m hm hm' => by
          have : m.src ∈ (Ls.map Line.src).filter fun p => decide (p.1 ≤ s.a) := List.mem_filter.2 ⟨List.mem_map_of_mem hm, by simpa using hm'⟩
          rw [List.forall₂_nil_left_iff.1 hy] at this; simp at this
        refine ⟨⟨rfl, fun m hm => ?_⟩, by simp [renew]⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hl2
        · have := h m (by simp [hm])
          rw [Line.Is, after_append, if_neg (by rw [hab.1]; exact hno m hm), entry_swap hab.1]
          rwa [Line.Is, after_append, if_neg (hno m hm)] at this
      | cons y ys =>
        obtain ⟨⟨a1, a2⟩, a3⟩ := ih (y :: ys) hy cg
        simp only [renew, c, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.map_cons, List.length_cons]
        refine ⟨⟨by rw [a1], fun m hm => ?_⟩, by rw [Nat.mul_succ]; omega⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hl2
        · exact a2 m hm

end RangeLIS.BelowHalf.Route
