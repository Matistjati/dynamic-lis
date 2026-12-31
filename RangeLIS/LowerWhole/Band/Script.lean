module

public import RangeLIS.LowerWhole.Band.Read

/-!
# Whole-array lower bound, combinatorial core 20: lists of point assignments

`Writes`: assignments `(position, value)`. `fill`: their effect. `select`, `evaluate`: a table of
positions made once, and its values. `template`: the array with the row and the vector left open
(`CellSpec`); `materialize`: filling in both gives `queryArray`.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

abbrev Writes := List (ℕ × ℤ)
def fill : List ℤ → Writes → List ℤ
  | xs, [] => xs
  | xs, (i,z) :: more => fill (xs.set i z) more

def Legal (n : ℕ) (ops : Writes) := ∀ p ∈ ops, p.1 < n

theorem fill_append (xs : List ℤ) (a b : Writes) :
    fill xs (a++b) = fill (fill xs a) b := by
  induction a generalizing xs with
  | nil => rfl
  | cons p a ih =>
    cases p; rw [List.cons_append, fill, fill, ih]

theorem Legal.append {n : ℕ} {a b : Writes} (x : Legal n a) (y : Legal n b) :
    Legal n (a++b) := by
  intro p h
  exact (List.mem_append.mp h).elim (x p) (y p)

def shift {α : Type} (p : ℕ × α) : ℕ × α := (p.1+1,p.2)

theorem fill_cons (x : ℤ) (xs : List ℤ) (edits : Writes) :
    fill (x::xs) (edits.map shift) = x :: fill xs edits := by
  induction edits generalizing xs with
  | nil => rfl
  | cons a ops ih =>
    obtain ⟨i,z⟩ := a
    simp only [List.map_cons, shift, fill, List.set_cons_succ]
    exact ih _

/-- Preprocessing. Positions are zero-based in the emitted arrays. -/
def select {α : Type} (take : α → Bool) : List α → List (ℕ × α)
  | [] => []
  | a::xs => (if take a then [(0,a)] else []) ++ (select take xs).map shift

/-- Online instantiation. -/
def evaluate {α : Type} (toKey : α → ℤ) (table : List (ℕ × α)) : Writes :=
  table.map (fun p => (p.1, toKey p.2))

section
variable {α : Type} (p : α → Bool) (x y : α → ℤ) (xs : List α)

theorem evaluate_select :
    (evaluate y (select p xs)).length = (xs.filter p).length := by
  unfold evaluate
  rw [List.length_map]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [select, List.length_append, List.length_map, ih]
    by_cases h : p a <;> simp [h, Nat.add_comm]

theorem valid_table : Legal xs.length (evaluate y (select p xs)) := by
  unfold Legal evaluate
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  suffices hh : ∀ z ∈ select p xs, z.1 < xs.length from hh b hb
  clear ha hb b
  induction xs with
  | nil => simp [select]
  | cons c us ih =>
    intro z hz
    rw [select] at hz
    rcases List.mem_append.mp hz with h | h
    · have h' : z = (0, c) := by
        by_cases hc : p c
        · simpa [hc] using h
        · simp [hc] at h
      rw [h']; simp
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact Nat.succ_lt_succ (ih w hw)

theorem use_table (same : ∀ i, ¬p i → x i = y i) :
    fill (xs.map x) (evaluate y (select p xs)) = xs.map y := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have eq : evaluate y ((select p xs).map shift) =
        (evaluate y (select p xs)).map shift := by
      simp only [evaluate,List.map_map,Function.comp_def,shift]
    rw [List.map_cons,List.map_cons,select]
    have app (a b : List (ℕ × α)) : evaluate y (a++b) = evaluate y a ++ evaluate y b :=
      List.map_append
    rw [app,eq,fill_append]
    by_cases h : p i
    · rw [ite_eq_left h]
      change fill (y i :: xs.map x) ((evaluate y (select p xs)).map shift) = _
      rw [fill_cons, ih]
    · rw [ite_eq_right h]
      change fill (x i :: xs.map x) ((evaluate y (select p xs)).map shift) = _
      rw [fill_cons, ih, same i h]

theorem on_table (same : ∀ i, p i → x i = y i) :
    evaluate x (select p xs) = evaluate y (select p xs) := by
  apply List.map_congr_left
  intro a h
  have hh : ∀ z ∈ select p xs, p z.2 = true := by
    clear h a
    induction xs with
    | nil => simp [select]
    | cons i xs ih =>
      intro z hz
      rw [select] at hz
      rcases List.mem_append.mp hz with m | m
      · by_cases e : p i
        · have m' : z = (0, i) := by simpa [e] using m
          rw [m']; exact e
        · simp [e] at m
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
        exact ih w hw
  change (a.1,x a.2) = (a.1,y a.2)
  rw [same _ (hh a h)]

end

inductive CellSpec
  | fixed (k : ℤ)
  | slot (z i k cap : ℤ)
  | input (a z lo step : ℤ)
  deriving Repr

namespace Block
open CellSpec
variable (b : Block) (v : Vector) {j : ℤ}

def zeros : Vector := fun _ _ => false
def config := b.paid zeros (j := 1) ⟨le_rfl,b.cp⟩ b.first_group
def amount (r : ℤ) := 8*r+4+0
def value (r : ℤ) : CellSpec → ℤ
  | fixed k => k
  | slot _ i k c => if i ≤ amount r then k else c
  | input a z lo step => lo+step*b.get v a z

def stopKeys (f : ℤ → ℤ → ℤ) :=
  (ints 1 b.config.Z).flatMap (fun z =>
    (ints 1 b.config.capacity).map (fun i => slot z i (f z i) b.config.cap))
def runKeys (a : ℤ) := (b.config.bodyArr a).map fixed
def optionKeys (a : ℤ) := (b.config.gateBins a).map
  (fun z => input a z (b.config.num z 0) b.config.q)
def stageKeys (a : ℤ) := b.optionKeys a ++ b.runKeys a
def template := b.stopKeys b.config.leftKeys ++
  (b.runKeys 0 ++ (ints 1 b.A).flatMap b.stageKeys) ++ b.stopKeys b.config.rightKeys
  ++ [fixed b.config.cap]

theorem materialize (hj : b.row j) : b.template.map (b.value v j) = b.queryArray v hj := by
  let d := b.paid v hj b.first_group
  have h (a : ℤ) (ha : 1 ≤ a) : (b.stageKeys a).map (b.value v j) = d.stageArr a := by
    simp only [stageKeys, optionKeys, runKeys, List.map_append, List.map_map,
      Function.comp_def, value, List.map_id', Data.stageArr, Data.high, Data.bit,
      show a ≠ 0 by omega, ite_false, Data.num, add_zero]
    rfl
  have g : ((ints 1 b.A).flatMap b.stageKeys).map (b.value v j) = d.restArr := by
    rw [List.map_flatMap]
    apply congrArg List.flatten
    exact List.map_congr_left (fun a ha => h a (mem_ints.mp ha).1)
  rw [queryArray, Data.paid_split, template]
  simp only [List.map_append,g,runKeys,stopKeys,List.map_flatMap,List.map_map,
    Function.comp_def,value,List.map_id', List.map_cons,List.map_nil]
  rfl

end Block
end RangeLIS.Lower.Whole
