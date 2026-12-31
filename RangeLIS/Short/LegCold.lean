import RangeLIS.Short.LegSum

/-!
# Short proof, leg calculations, 9: preparing the new terms

**Paper:** `lem:cold-desk`, line 6 of *Save*.  `coldsT` goes through the new names of all groups.  `Iv T s`: the state is right, and the terms with `T` are prepared (`Inv` of the kit for fixed dates and views).
**`colds_ok`**: afterwards all new terms are prepared, for a constant times the weights of the new names.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps

section
variable {A : GMaker} {St : Type} {cold : St → (f j : ℕ) → TermView → Steps St} {Iv : (ℕ → ℕ → Prop) → St → Prop} {G : ℕ → GView} {New : ℕ → ℕ → Prop} {t c ω : ℕ}

theorem weight_pos {V : GView} (h : ∀ j τ, (V.term j).val = some τ → 1 ≤ τ.size) (j : ℕ) : 1 ≤ Life.weight V j := by
  unfold Life.weight
  cases q : (V.term j).val with
  | none => exact le_rfl
  | some τ => exact (h j τ q).trans (Nat.le_add_right _ _)

theorem go_cons (x : Seat A) (f j : ℕ) (js : List ℕ) (s : St) : coldsT.go cold x f (j :: js) s = (tick >>= fun _ => (A.view x.s).term j >>= fun o => match o with
    | some τ => cold s f j τ >>= fun s => coldsT.go cold x f js s
    | none => coldsT.go cold x f js s) := by
  conv_lhs => unfold coldsT.go
  refine congrArg _ (funext fun _ => congrArg _ (funext fun o => ?_))
  cases o <;> rfl

theorem go_ok (step : ∀ T s f j τ, Iv T s → 1 ≤ f → f ≤ t → ((G f).term j).val = some τ → New f j → let r := cold s f j τ; Iv (fun f' j' => T f' j' ∨ f' = f ∧ j' = j) r.val ∧ r.cost ≤ c * (1 + τ.size + τ.points))
    (mono : ∀ T T' s, Iv T s → (∀ f j, T' f j → T f j) → Iv T' s) (reads : ∀ f j, 1 ≤ f → f ≤ t → ((G f).term j).cost ≤ ω) (x : Seat A) (f : ℕ) (hf : 1 ≤ f ∧ f ≤ t) (hx : A.view x.s = G f) :
    ∀ (js : List ℕ) (T : ℕ → ℕ → Prop) (s : St), (∀ j ∈ js, New f j) → Iv T s → let r := coldsT.go cold x f js s
      Iv (fun f' j' => T f' j' ∨ f' = f ∧ j' ∈ js ∧ ((G f').term j').val ≠ none) r.val ∧ r.cost ≤ 1 + (js.map fun j => 1 + ω + c + c * Life.weight (G f) j).sum
  | [], T, s, _, h => ⟨mono _ _ _ h fun f' j' q => q.elim id fun q => (List.not_mem_nil q.2.1).elim, le_rfl⟩
  | j :: js, T, s, hn, h => by
    have rd := reads f j hf.1 hf.2
    cases q : ((G f).term j).val with
    | none =>
      obtain ⟨a, b⟩ := go_ok step mono reads x f hf hx js T s (fun j' m => hn j' (List.mem_cons_of_mem _ m)) h
      have e1 : (coldsT.go cold x f (j :: js) s).val = (coldsT.go cold x f js s).val := by rw [go_cons, hx]; simp only [val_bind, q]
      have e2 : (coldsT.go cold x f (j :: js) s).cost = 1 + (((G f).term j).cost + (coldsT.go cold x f js s).cost) := by rw [go_cons, hx]; simp only [val_bind, cost_bind, cost_tick, q]
      refine ⟨?_, ?_⟩
      · rw [e1]
        refine mono _ _ _ a fun f' j' p => ?_
        rcases p with p | ⟨p1, p2, p3⟩
        · exact .inl p
        · rcases List.mem_cons.1 p2 with e | m
          · exact absurd (by rw [p1, e]; exact q) p3
          · exact .inr ⟨p1, m, p3⟩
      · rw [e2, List.map_cons, List.sum_cons]
        have w : Life.weight (G f) j = 1 := by unfold Life.weight; rw [q]
        rw [w]; omega
    | some τ =>
      obtain ⟨p1, p2⟩ := step T s f j τ h hf.1 hf.2 q (hn j List.mem_cons_self)
      obtain ⟨a, b⟩ := go_ok step mono reads x f hf hx js _ _ (fun j' m => hn j' (List.mem_cons_of_mem _ m)) p1
      have e1 : (coldsT.go cold x f (j :: js) s).val = (coldsT.go cold x f js (cold s f j τ).val).val := by rw [go_cons, hx]; simp only [val_bind, q]
      have e2 : (coldsT.go cold x f (j :: js) s).cost = 1 + (((G f).term j).cost + ((cold s f j τ).cost + (coldsT.go cold x f js (cold s f j τ).val).cost)) := by rw [go_cons, hx]; simp only [val_bind, cost_bind, cost_tick, q]
      refine ⟨?_, ?_⟩
      · rw [e1]
        refine mono _ _ _ a fun f' j' p => ?_
        rcases p with p | ⟨r1, r2, r3⟩
        · exact .inl (.inl p)
        · rcases List.mem_cons.1 r2 with e | m
          · exact .inl (.inr ⟨r1, e⟩)
          · exact .inr ⟨r1, m, r3⟩
      rw [e2, List.map_cons, List.sum_cons]
      have w : Life.weight (G f) j = τ.size + τ.points := by unfold Life.weight; rw [q]
      rw [w]
      have : c * (1 + τ.size + τ.points) = c + c * (τ.size + τ.points) := by ring
      omega

/-- What the new terms of one group cost. -/
def coldPrice (c ω : ℕ) (x : Seat A) : ℕ := 1 + (x.new.map fun j => 1 + ω + c + c * Life.weight (A.view x.s) j).sum

/-- **All new terms of all groups.** -/
theorem colds_ok (step : ∀ T s f j τ, Iv T s → 1 ≤ f → f ≤ t → ((G f).term j).val = some τ → New f j → let r := cold s f j τ; Iv (fun f' j' => T f' j' ∨ f' = f ∧ j' = j) r.val ∧ r.cost ≤ c * (1 + τ.size + τ.points))
    (mono : ∀ T T' s, Iv T s → (∀ f j, T' f j → T f j) → Iv T' s) (reads : ∀ f j, 1 ≤ f → f ≤ t → ((G f).term j).cost ≤ ω) :
    ∀ (xs : List (Seat A)) (f₀ : ℕ) (T : ℕ → ℕ → Prop) (s : St), 1 ≤ f₀ → f₀ + xs.length ≤ t + 1 → (∀ (i : ℕ) x, xs[i]? = some x → A.view x.s = G (f₀ + i) ∧ ∀ j ∈ x.new, New (f₀ + i) j) → Iv T s → let r := coldsT cold f₀ xs s
      Iv (fun f' j' => T f' j' ∨ ∃ (i : ℕ) (x : Seat A), xs[i]? = some x ∧ f' = f₀ + i ∧ j' ∈ x.new ∧ ((G f').term j').val ≠ none) r.val ∧ r.cost ≤ 1 + (xs.map (coldPrice c ω)).sum
  | [], f₀, T, s, _, _, _, h => ⟨mono _ _ _ h fun f' j' q => q.elim id fun q => by obtain ⟨i, x, a, -⟩ := q; simp at a, le_rfl⟩
  | x :: xs, f₀, T, s, h1, h2, hx, h => by
    rw [List.length_cons] at h2
    obtain ⟨v, n⟩ := hx 0 x rfl
    obtain ⟨a, b⟩ := go_ok step mono reads x f₀ ⟨h1, by omega⟩ v x.new T s n h
    obtain ⟨a', b'⟩ := colds_ok step mono reads xs (f₀ + 1) _ _ (by omega) (by omega) (fun i y q => by
      have := hx (i + 1) y q
      rwa [show f₀ + (i + 1) = f₀ + 1 + i by omega] at this) a
    refine ⟨mono _ _ _ a' fun f' j' p => ?_, ?_⟩
    · rcases p with p | ⟨i, y, p1, p2, p3, p4⟩
      · exact .inl (.inl p)
      · cases i with
        | zero =>
          have e : x = y := Option.some.inj p1
          exact .inl (.inr ⟨p2, by rw [e]; exact p3, p4⟩)
        | succ i => exact .inr ⟨i, y, p1, by omega, p3, p4⟩
    · show (coldsT.go cold x f₀ x.new s).cost + _ ≤ _
      rw [List.map_cons, List.sum_cons]
      unfold coldPrice at b' ⊢
      rw [show A.view x.s = G f₀ from v]
      show _ + (coldsT cold (f₀ + 1) xs (coldsT.go cold x f₀ x.new s).val).cost ≤ _
      omega
end

end RangeLIS.Short
