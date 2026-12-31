import Tests.Short.LowRun

/-! # Equal cuts in a low calculation

The tests of `LowRun.lean` never had two equal cuts.  This is no accident:
* **`cuts_rise`**: with at most one point in a slot, and `a < b`, the cuts `a = c_0 < c_1 < … < c_t = b` rise strictly.
* So only a place without slots, `a = b`, has equal cuts (`c_0 = c_1`, one empty slab).  `emptyLife` runs `lowOf` with toy parts on such places, through saves; every answer must be 0 or "no pair", as in the brute force.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LowT

open RangeLIS.Steps Toy

/-- The cuts behind `a` rise strictly. -/
theorem cuts_rise {b : ℤ} : ∀ (Zs : List (List PaperText.Below.Pt)) (a : ℤ), a < b → (∀ p ∈ Zs, p ≠ []) → Zs.flatten.Pairwise (fun c c' => c.1 < c'.1) → (∀ c ∈ Zs.flatten, a < c.1 ∧ c.1 ≤ b) →
    (a :: (cutsOf b Zs).val).Pairwise (· < ·)
  | [], a, h, _, _, _ => by simpa [cutsOf] using h
  | [_], a, h, _, _, _ => by simpa [cutsOf] using h
  | p :: q :: l, a, h, ne, pw, hc => by
    have np := ne p (by simp)
    have e : (cutsOf b (p :: q :: l)).val = (p.getLast np).1 :: (cutsOf b (q :: l)).val := by
      simp only [cutsOf, val_bind, val_pure, val_lenL, val_dropL]
      rw [List.drop_length_sub_one np]; rfl
    rw [List.flatten_cons, List.pairwise_append] at pw
    have m := List.getLast_mem np
    have m' : p.getLast np ∈ (p :: q :: l).flatten := List.mem_flatten.2 ⟨p, by simp, m⟩
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil q (ne q (by simp))
    have y' : y ∈ (q :: l).flatten := List.mem_flatten.2 ⟨q, by simp, hy⟩
    have last : (p.getLast np).1 < b := (pw.2.2 _ m _ y').trans_le (hc y (by rw [List.flatten_cons]; exact List.mem_append_right _ y')).2
    have r := cuts_rise (q :: l) (p.getLast np).1 last (fun x hx => ne x (List.mem_cons_of_mem _ hx)) pw.2.1 fun c h' => ⟨pw.2.2 _ m _ h', (hc c (by rw [List.flatten_cons]; exact List.mem_append_right _ h')).2⟩
    rw [e, List.pairwise_cons]
    refine ⟨fun x hx => ?_, r⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (hc _ m').1
    · exact (hc _ m').1.trans ((List.pairwise_cons.1 r).1 x hx)

/-- A life on the place `(a, a]`: events of other slabs are not told, so there are only saves. -/
def emptyLife (seed : ℕ) : Seen := Id.run do
  let s := next (next seed)
  let n := 3 + draw s 3
  let g := 2 + draw (next s) 2
  let a : ℤ := draw (next (next s)) 4
  let e : ℤ := n
  let μ : ℤ := 1 + (draw (next (next (next s))) n : ℕ)
  let G : Given := ⟨⟨100, g, 1⟩, ⟨n + 2, n, #[]⟩, ⟨false, a, a, 0, e, 0⟩, [], [], 0, 1, μ⟩
  let low := lowWith toySolvers toyLowKit toyGroup (legWith toySolvers toyLegKit toyGroup)
  let t := tr n [] a a
  let mut st := (low.birth G).val
  let C := (cutT g G.I [] false [] 0 μ).val.1
  let cs := (List.range (C.t + 1)).map C.cut
  let mut T : Seen := ⟨0, 0, 0, 0, 1, 0, ((cs.zip cs.tail).filter fun p => p.1 == p.2).length, 1, 0, 0⟩
  for D in List.range 3 do
    for c in [Cmd.finish, Cmd.renew] do
      let r := check (low.side st) (ints 0 (μ - 1)) (ints μ e) t t false
      T := T.add ⟨if r.1 then 0 else 1, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
      st := (low.act st (D + 1) c).val
  return T

def empties (N : ℕ) : Seen := (List.range N).foldl (fun t i => t.add (emptyLife (i * 7919 + 13))) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

end RangeLIS.Short.LowT

#print axioms RangeLIS.Short.LowT.cuts_rise
#eval! RangeLIS.Short.LowT.empties 60
