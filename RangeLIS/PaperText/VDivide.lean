import RangeLIS.PaperText.VTree

/-!
# The division of `VTree.lean` as a counted program

* `divideV f k P X a`: the list of all pieces of the paths of the sources with the slots `a`: first the main pieces behind the main piece of the least slot, then the intervals of the trees; a piece that is there already is not added.
  `divideV_spec`: they are the pieces of the paths (`mem`), each once, by right ends; at most `k + r (f+1)` pieces.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps

/-- `treeV` with its steps; `r` is the part of the path behind it. -/
def treeT : ℕ → ℤ → ℤ → ℤ → List (ℤ × ℤ) → Steps (List (ℤ × ℤ))
  | 0, a, b, _, r => do tick; return (a, b) :: r
  | f + 1, a, b, s, r => do
    tick
    if s ≤ a then return (a, b) :: r
    else if (a + b) / 2 ≤ s then treeT f ((a + b) / 2) b s r
    else treeT f a ((a + b) / 2) s (((a + b) / 2, b) :: r)

/-- `mainsV` with its steps. -/
def mainsT (P X : ℤ) : ℕ → ℤ → Steps (List (ℤ × ℤ))
  | 0, _ => do tick; return []
  | k + 1, a => do
    tick
    if a < X then
      let r ← mainsT P X k (a + P)
      return (a, min X (a + P)) :: r
    else return []

/-- The least of `m` and the slots. -/
def leastT : ℤ → List ℤ → Steps ℤ
  | m, [] => do tick; return m
  | m, s :: a => do tick; leastT (min m s) a

/-- Is the piece in the list? -/
def seenT (L : ℤ × ℤ) : List (ℤ × ℤ) → Steps Bool
  | [] => do tick; return false
  | M :: Ms => do
    tick
    if L = M then return true else seenT L Ms

/-- "A piece that several sources need is built once": pieces that are not in the list are put into it, by right ends. -/
def shareT : List (ℤ × ℤ) → List (ℤ × ℤ) → Steps (List (ℤ × ℤ))
  | [], Ms => do tick; return Ms
  | L :: Ls, Ms => do
    tick
    let b ← seenT L Ms
    if b then shareT Ls Ms
    else do
      let Ms ← putP L Ms
      shareT Ls Ms

/-- The trees of all sources. -/
def treesT (f : ℕ) (P X : ℤ) : List ℤ → List (ℤ × ℤ) → Steps (List (ℤ × ℤ))
  | [], Ms => do tick; return Ms
  | s :: a, Ms => do
    tick
    if s < X then do
      let T ← treeT f (leftV P s) (min X (leftV P s + P)) s []
      let Ms ← shareT T Ms
      treesT f P X a Ms
    else treesT f P X a Ms

/-- **The pieces of a route**: the main and the fine pieces that some source needs, each once, as in the text: "We build only those main and fine pieces that some source needs." -/
def divideV (f k : ℕ) (P X : ℤ) (a : List ℤ) : Steps (List (ℤ × ℤ)) := do
  let m ← leastT X a
  let M ← mainsT P X k (leftV P m + P)
  treesT f P X a M

variable {f k : ℕ} {a b c s P X : ℤ} {L : ℤ × ℤ} {A : List ℤ}

theorem treeT_spec : ∀ (f : ℕ) (a b s : ℤ) (r : List (ℤ × ℤ)), (treeT f a b s r).val = treeV f a b s ++ r ∧ (treeT f a b s r).cost ≤ f + 1
  | 0, a, b, s, r => by simp [treeT, treeV]
  | f + 1, a, b, s, r => by
    unfold treeV
    simp only [treeT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    obtain ⟨h1, h2⟩ := treeT_spec f ((a + b) / 2) b s r
    obtain ⟨h3, h4⟩ := treeT_spec f a ((a + b) / 2) s (((a + b) / 2, b) :: r)
    split_ifs
    · exact ⟨rfl, by omega⟩
    · exact ⟨h1, by omega⟩
    · exact ⟨by rw [h3, List.append_assoc]; rfl, by omega⟩

theorem mainsT_spec : ∀ (k : ℕ) (a : ℤ), (mainsT P X k a).val = mainsV P X k a ∧ (mainsT P X k a).cost ≤ k + 1
  | 0, a => by simp [mainsT, mainsV]
  | k + 1, a => by
    obtain ⟨h1, h2⟩ := mainsT_spec k (a + P)
    unfold mainsV
    simp only [mainsT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, h1]
    split_ifs
    · exact ⟨trivial, by omega⟩
    · exact ⟨trivial, by omega⟩

theorem leastT_spec : ∀ (m : ℤ) (a : List ℤ), ((leastT m a).val = m ∨ (leastT m a).val ∈ a) ∧ (leastT m a).val ≤ m ∧ (∀ s ∈ a, (leastT m a).val ≤ s) ∧ (leastT m a).cost = a.length + 1
  | m, [] => by simp [leastT]
  | m, s :: a => by
    obtain ⟨h1, h2, h3, h4⟩ := leastT_spec (min m s) a
    simp only [leastT, val_bind, cost_bind, cost_tick, List.length_cons, h4]
    refine ⟨?_, by omega, fun x hx => ?_, by omega⟩
    · rcases h1 with h | h
      · rcases min_choice m s with e | e
        · exact .inl (h.trans e)
        · exact .inr (by rw [h, e]; exact List.mem_cons_self)
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact h3 x hx

theorem seenT_spec (L : ℤ × ℤ) : ∀ Ms : List (ℤ × ℤ), (seenT L Ms).val = decide (L ∈ Ms) ∧ (seenT L Ms).cost ≤ Ms.length + 1
  | [] => by simp [seenT]
  | M :: Ms => by
    obtain ⟨h1, h2⟩ := seenT_spec L Ms
    simp only [seenT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, List.length_cons, List.mem_cons]
    split_ifs with c
    · exact ⟨by simp [c], by omega⟩
    · exact ⟨by rw [h1]; simp [c], by omega⟩

/-- Each piece once, by right ends. -/
def Listed (Ms : List (ℤ × ℤ)) : Prop := Ms.Nodup ∧ Ms.Pairwise fun L L' => L.2 ≤ L'.2

theorem shareT_spec : ∀ (Ls Ms : List (ℤ × ℤ)), Listed Ms → let q := shareT Ls Ms
    Listed q.val ∧ (∀ L, L ∈ q.val ↔ L ∈ Ls ∨ L ∈ Ms) ∧ q.val.length ≤ Ls.length + Ms.length ∧ q.cost ≤ 1 + Ls.length * (2 * (Ls.length + Ms.length) + 3)
  | [], Ms, h => by simp [shareT, h]
  | L :: Ls, Ms, h => by
    obtain ⟨a1, a2⟩ := seenT_spec L Ms
    simp only [shareT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, a1, decide_eq_true_eq, List.length_cons]
    split_ifs with c
    · obtain ⟨b1, b2, b3, b4⟩ := shareT_spec Ls Ms h
      refine ⟨b1, fun x => ?_, by omega, by nlinarith⟩
      rw [b2, List.mem_cons, or_assoc]
      exact ⟨.inr, fun h => h.elim (fun e => .inr (e ▸ c)) id⟩
    · obtain ⟨p1, p2, p3⟩ := putP_spec L h.2
      have l := p2.length_eq
      rw [List.length_cons] at l
      obtain ⟨b1, b2, b3, b4⟩ := shareT_spec Ls (putP L Ms).val ⟨p2.nodup_iff.2 (List.nodup_cons.2 ⟨c, h.1⟩), p1⟩
      rw [l] at b3 b4
      refine ⟨b1, fun x => ?_, by omega, by nlinarith⟩
      rw [b2, p2.mem_iff, List.mem_cons, List.mem_cons]
      tauto

theorem treesT_spec : ∀ (A : List ℤ) (Ms : List (ℤ × ℤ)) (G : ℕ), Listed Ms → Ms.length + A.length * (f + 1) ≤ G → let q := treesT f P X A Ms
    Listed q.val ∧ (∀ L, L ∈ q.val ↔ (∃ s ∈ A, s < X ∧ L ∈ treeV f (leftV P s) (min X (leftV P s + P)) s) ∨ L ∈ Ms) ∧ q.val.length ≤ Ms.length + A.length * (f + 1) ∧
      q.cost ≤ 1 + A.length * (3 * (f + 1) * (G + 2))
  | [], Ms, G, h, _ => by simp [treesT, h]
  | s :: A, Ms, G, h, hG => by
    obtain ⟨a1, a2⟩ := treeT_spec f (leftV P s) (min X (leftV P s + P)) s []
    rw [List.append_nil] at a1
    have tl := treeV_len (f := f) (a := leftV P s) (b := min X (leftV P s + P)) (s := s)
    rw [List.length_cons, Nat.succ_mul] at hG
    simp only [treesT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, a1, List.length_cons]
    have e1 : (A.length + 1) * (f + 1) = A.length * (f + 1) + (f + 1) := by ring
    have e2 : (A.length + 1) * (3 * (f + 1) * (G + 2)) = A.length * (3 * (f + 1) * (G + 2)) + 3 * (f + 1) * (G + 2) := by ring
    rw [e1, e2]
    split_ifs with c
    · obtain ⟨b1, b2, b3, b4⟩ := shareT_spec (treeV f (leftV P s) (min X (leftV P s + P)) s) Ms h
      obtain ⟨c1, c2, c3, c4⟩ := treesT_spec A _ G b1 (by omega)
      refine ⟨c1, fun L => ?_, by omega, ?_⟩
      · rw [c2, b2]
        constructor
        · rintro (⟨x, h1, h2, h3⟩ | h1 | h1)
          · exact .inl ⟨x, List.mem_cons_of_mem _ h1, h2, h3⟩
          · exact .inl ⟨s, List.mem_cons_self, c, h1⟩
          · exact .inr h1
        · rintro (⟨x, h1, h2, h3⟩ | h1)
          · rcases List.mem_cons.1 h1 with rfl | h1
            · exact .inr (.inl h3)
            · exact .inl ⟨x, h1, h2, h3⟩
          · exact .inr (.inr h1)
      · have m1 : (treeV f (leftV P s) (min X (leftV P s + P)) s).length * (2 * ((treeV f (leftV P s) (min X (leftV P s + P)) s).length + Ms.length) + 3) ≤ (f + 1) * (2 * G + 3) :=
          Nat.mul_le_mul tl (by omega)
        have m2 : (f + 1) * (2 * G + 3) + 2 * (f + 1) + 1 ≤ 3 * (f + 1) * (G + 2) := by nlinarith
        omega
    · obtain ⟨c1, c2, c3, c4⟩ := treesT_spec A Ms G h (by omega)
      refine ⟨c1, fun L => ?_, by omega, ?_⟩
      · rw [c2]
        refine or_congr_left ⟨fun ⟨x, h1, h2⟩ => ⟨x, List.mem_cons_of_mem _ h1, h2⟩, fun ⟨x, h1, h2⟩ => ⟨x, ?_, h2⟩⟩
        rcases List.mem_cons.1 h1 with rfl | h1
        · exact absurd h2.1 c
        · exact h1
      · have : 1 ≤ 3 * (f + 1) * (G + 2) := Nat.mul_pos (by omega) (by omega)
        omega

theorem mainsV_listed (hP : 0 < P) : ∀ {k : ℕ} {a : ℤ}, X - a ≤ k * P → Listed (mainsV P X k a)
  | 0, _, _ => ⟨List.nodup_nil, List.Pairwise.nil⟩
  | k + 1, a, h => by
    push_cast at h
    unfold mainsV
    split_ifs with c
    swap
    · exact ⟨List.nodup_nil, List.Pairwise.nil⟩
    obtain ⟨h1, h2⟩ := mainsV_listed hP (k := k) (a := a + P) (by linarith)
    have far : ∀ L ∈ mainsV P X k (a + P), a + P ≤ L.1 ∧ min X (a + P) ≤ L.2 := fun L hL => by
      obtain ⟨j, e1, e2, e3⟩ := (mem_mainsV (by linarith) hP).1 hL
      have : 0 ≤ (j : ℤ) * P := by positivity
      omega
    exact ⟨List.nodup_cons.2 ⟨fun h => by have := (far _ h).1; change a + P ≤ a at this; omega, h1⟩, List.pairwise_cons.2 ⟨fun L hL => (far L hL).2, h2⟩⟩

/-- What the program returns: the pieces of all paths, each once, by right ends. -/
structure DividedV (f k : ℕ) (P X : ℤ) (A : List ℤ) (Ps : List (ℤ × ℤ)) : Prop where
  nodup : Ps.Nodup
  order : Ps.Pairwise fun L L' => L.2 ≤ L'.2
  mem : ∀ L, L ∈ Ps ↔ ∃ s ∈ A, L ∈ pathV f k P X s
  len : Ps.length ≤ k + A.length * (f + 1)

/-- **The division**: `O(k + r (f+1) (k + r (f+1)))` steps for `r` sources. -/
theorem divideV_spec (hP : 0 < P) (hk : X ≤ k * P) (hA : ∀ s ∈ A, 0 ≤ s ∧ s ≤ X) (h0 : 0 ≤ X) : let q := divideV f k P X A
    DividedV f k P X A q.val ∧ q.cost ≤ A.length + k + 3 + A.length * (3 * (f + 1) * (k + A.length * (f + 1) + 2)) := by
  intro q
  obtain ⟨a1, a2, a3, a4⟩ := leastT_spec X A
  set m := (leastT X A).val with hm
  have m0 : 0 ≤ m := a1.elim (fun e => e ▸ h0) fun h => (hA _ h).1
  have l0 : ∀ s : ℤ, 0 ≤ s → 0 ≤ leftV P s := fun s h => mul_nonneg hP.le (Int.ediv_nonneg h hP.le)
  obtain ⟨b1, b2⟩ := mainsT_spec (P := P) (X := X) k (leftV P m + P)
  have fuel : ∀ s : ℤ, 0 ≤ s → X - (leftV P s + P) ≤ k * P := fun s h => by have := l0 s h; omega
  have ml := mainsV_len (P := P) (X := X) (k := k) (a := leftV P m + P)
  obtain ⟨c1, c2, c3, c4⟩ := treesT_spec (f := f) (P := P) (X := X) A (mainsV P X k (leftV P m + P)) (k + A.length * (f + 1)) (mainsV_listed hP (fuel m m0)) (by omega)
  have ev : q.val = (treesT f P X A (mainsV P X k (leftV P m + P))).val := by simp only [q, divideV, val_bind, ← hm, b1]
  have ec : q.cost = A.length + 1 + ((mainsT P X k (leftV P m + P)).cost + (treesT f P X A (mainsV P X k (leftV P m + P))).cost) := by simp only [q, divideV, cost_bind, ← hm, b1, a4]
  refine ⟨?_, by rw [ec]; omega⟩
  rw [ev]
  refine ⟨c1.1, c1.2, fun L => ?_, by omega⟩
  rw [c2]
  constructor
  · rintro (⟨s, h1, h2, h3⟩ | h)
    · exact ⟨s, h1, by unfold pathV; rw [ite_eq_left h2]; exact List.mem_append_left _ h3⟩
    · obtain ⟨j, e1, e2, e3⟩ := (mem_mainsV (fuel m m0) hP).1 h
      have jp : 0 ≤ (j : ℤ) * P := by positivity
      have mX : m < X := by have := (leftV_spec (s := m) hP).2; omega
      exact ⟨m, a1.resolve_left mX.ne, by unfold pathV; rw [ite_eq_left mX]; exact List.mem_append_right _ h⟩
  · rintro ⟨s, h1, h2⟩
    unfold pathV at h2
    split_ifs at h2 with c
    swap
    · exact absurd h2 List.not_mem_nil
    rcases List.mem_append.1 h2 with h2 | h2
    · exact .inl ⟨s, h1, c, h2⟩
    · obtain ⟨j, e1, e2, e3⟩ := (mem_mainsV (fuel s (hA s h1).1) hP).1 h2
      have d : m / P ≤ s / P := Int.ediv_le_ediv hP (a3 s h1)
      refine .inr ((mem_mainsV (fuel m m0) hP).2 ⟨j + (s / P - m / P).toNat, ?_, e2, e3⟩)
      push_cast
      rw [Int.toNat_of_nonneg (by omega), e1]
      unfold leftV; ring

end RangeLIS.PaperText.Below
