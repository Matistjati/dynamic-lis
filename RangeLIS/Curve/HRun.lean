import RangeLIS.Curve.HAsk

/-!
# Letter H, proofs 18: the value and the cost of one depth, block by block

**Paper:** `thm:ordered-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps

variable {ι σ α β : Type}

/-- The work of one block at its depth: the runs, the candidate of the other terms and the sites that the common reads give it. -/
structure Wk (ι σ : Type) where
  N : Node ι σ
  rs : List (List Piece)
  o : Option (ℤ × ℤ)
  xs : List ℤ

section

variable [DecidableEq ι] (E : Reads ι σ) (bx : ι → LayerBox) (jt : ℤ → ℤ) (L : ℕ) (dl dh : ℤ → ℤ) (fuel : ℕ)

def Node.js (N : Node ι σ) : Steps (List (Job ι σ)) := jobs E bx jt N.mid (N.s0 dl) (N.s1 dh) N.lay
def Node.slot (N : Node ι σ) : ℤ × ℤ × ℤ := (N.mid, N.s0 dl, N.s1 dh)
def Wk.ts (w : Wk ι σ) : List (Trial ι σ) := trials E L (w.N.js E bx jt dl dh).val w.rs
def Wk.v (w : Wk ι σ) : Steps (ℤ × List (Offer ι σ)) := rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)
def Wk.ps (w : Wk ι σ) : List (Ask ι) := (w.v E bx jt L dl dh fuel).val.2.map Offer.ask
def Wk.r (w : Wk ι σ) : Steps (Ans ι × List (Node ι σ)) := finish E bx jt L w.N w.N.mid (w.v E bx jt L dl dh fuel).val.1 w.o (w.v E bx jt L dl dh fuel).val.2 w.xs

/-- The runs, asked with the boxes of the jobs. -/
def runsOf (l : List (Job ι σ)) : Steps (List (List Piece)) := do let q ← mapL Job.ask l; E.runs q

/-- The cost that one block causes, without the common reads. -/
def Wk.own (w : Wk ι σ) : ℕ := (w.N.js E bx jt dl dh).cost + ((w.N.js E bx jt dl dh).val.length * 2 + 2 + sumL ((w.N.js E bx jt dl dh).val.zip w.rs) fun q => (trial E L q.1 q.2).cost) + (w.v E bx jt L dl dh fuel).cost + ((w.v E bx jt L dl dh fuel).val.2.length + 1) +
  (w.r E bx jt L dl dh fuel).cost + (w.r E bx jt L dl dh fuel).val.2.length

set_option maxHeartbeats 1000000 in
theorem zips_eq (Ns : List (Node ι σ)) (rsv : List (List (List Piece))) (osv : List (Option (ℤ × ℤ))) (h1 : rsv.length = Ns.length) (h2 : osv.length = Ns.length) (hr : rsv = (ask (runsOf E) (Ns.map fun N => (N.js E bx jt dl dh).val)).val)
    (ho : osv = (E.other (Ns.map (Node.slot dl dh))).val) :
    let W₀ : List (Wk ι σ) := (Ns.zip (rsv.zip osv)).map fun q => ⟨q.1, q.2.1, q.2.2, []⟩
    ∀ xsv : List (List ℤ), xsv = (ask E.sites (W₀.map (Wk.ps E bx jt L dl dh fuel))).val → xsv.length = Ns.length →
      let W : List (Wk ι σ) := (Ns.zip (rsv.zip (osv.zip xsv))).map fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
      (W.map Wk.N = Ns ∧ W.map Wk.rs = rsv ∧ W.map Wk.o = osv ∧ W.map Wk.xs = xsv ∧ W₀.map (Wk.ps E bx jt L dl dh fuel) = W.map (Wk.ps E bx jt L dl dh fuel)) ∧
      (level E bx jt L dl dh fuel Ns).val = (W.map (fun w => (w.r E bx jt L dl dh fuel).val.1), (W.map fun w => (w.r E bx jt L dl dh fuel).val.2).flatten) ∧
      (level E bx jt L dl dh fuel Ns).cost ≤ sumL W (Wk.own E bx jt L dl dh fuel) + (ask (runsOf E) (Ns.map fun N => (N.js E bx jt dl dh).val)).cost + (E.other (Ns.map (Node.slot dl dh))).cost +
        (ask E.sites (W.map (Wk.ps E bx jt L dl dh fuel))).cost + 20 * Ns.length + 20 := by
  intro W₀ xsv hx h3 W
  have lW : W.length = Ns.length := by simp only [W, List.length_map, List.length_zip, h1, h2, h3, min_self]
  have lW₀ : W₀.length = Ns.length := by simp only [W₀, List.length_map, List.length_zip, h1, h2, min_self]
  have g : ∀ (n : ℕ) (a : n < W.length), W[n] = ⟨Ns[n]'(by omega), rsv[n]'(by omega), osv[n]'(by omega), xsv[n]'(by omega)⟩ := fun n a => by simp only [W, List.getElem_map, List.getElem_zip]
  have g₀ : ∀ (n : ℕ) (a : n < W₀.length), W₀[n] = ⟨Ns[n]'(by omega), rsv[n]'(by omega), osv[n]'(by omega), []⟩ := fun n a => by simp only [W₀, List.getElem_map, List.getElem_zip]
  have ex : ∀ {γ : Type} (l : List γ) (f : Wk ι σ → γ) (hl : l.length = Ns.length), (∀ (n : ℕ) (a : n < Ns.length), l[n]'(by omega) = f ⟨Ns[n], rsv[n]'(by omega), osv[n]'(by omega), xsv[n]'(by omega)⟩) → l = W.map f := fun l f hl H =>
    List.ext_getElem (by rw [List.length_map, lW, hl]) fun n a b => by rw [List.getElem_map, g]; exact H n (by omega)
  have w1 : Ns = W.map Wk.N := ex _ _ rfl fun n a => rfl
  have w2 : rsv = W.map Wk.rs := ex _ _ h1 fun n a => rfl
  have w3 : osv = W.map Wk.o := ex _ _ h2 fun n a => rfl
  have w4 : xsv = W.map Wk.xs := ex _ _ h3 fun n a => rfl
  have w5 : W₀.map (Wk.ps E bx jt L dl dh fuel) = W.map (Wk.ps E bx jt L dl dh fuel) := ex _ _ (by rw [List.length_map, lW₀]) fun n a => by rw [List.getElem_map, g₀]; rfl
  refine ⟨⟨w1.symm, w2.symm, w3.symm, w4.symm, w5⟩, ?_⟩
  have zv : ∀ {γ δ : Type} (l : List γ) (r : List δ), (zipL l r).val = l.zip r := fun l r => (zipL_spec l r).1
  have zc : ∀ {γ δ : Type} (l : List γ) (r : List δ), (zipL l r).cost ≤ l.length + 1 := fun l r => (zipL_spec l r).2
  -- the lists of the program
  have a1 : (Ns.map fun N => (N.js E bx jt dl dh).val) = W.map fun w => (w.N.js E bx jt dl dh).val := ex _ _ (by rw [List.length_map]) fun n a => by rw [List.getElem_map]
  have zz : ∀ {γ δ : Type} (f : Wk ι σ → γ) (f' : Wk ι σ → δ), (W.map f).zip (W.map f') = W.map fun w => (f w, f' w) := fun f f' => by rw [List.zip_map', ]
  have hr' : (ask (fun l => do let q ← mapL Job.ask l; E.runs q) (W.map fun w => (w.N.js E bx jt dl dh).val)).val = W.map Wk.rs := by rw [← a1, ← w2, hr]; rfl
  have ho' : (E.other (Ns.map fun N => (N.mid, N.s0 dl, N.s1 dh))).val = W.map Wk.o := by rw [← w3, ho]; rfl
  have hx' : (ask E.sites (W.map (Wk.ps E bx jt L dl dh fuel))).val = W.map Wk.xs := by rw [← w5, ← w4, hx]
  -- the program with its values
  have run : level E bx jt L dl dh fuel Ns = (do
      let js ← traverseL (fun N => N.js E bx jt dl dh) Ns
      let rs ← ask (fun l => do let q ← mapL Job.ask l; E.runs q) js
      let q ← mapL (fun N => (N.mid, N.s0 dl, N.s1 dh)) Ns
      let os ← E.other q
      let z₁ ← zipL js rs
      let ts ← traverseL (fun p => do let z ← zipL p.1 p.2; traverseL (fun q => trial E L q.1 q.2) z) z₁
      let z₂ ← zipL os ts
      let z₃ ← zipL Ns z₂
      let vs ← traverseL (fun p => rounds E bx L (jt p.1.mid) (p.2.1.map Prod.fst) fuel p.2.2) z₃
      let ps ← traverseL (fun v => mapL Offer.ask v.2) vs
      let xs ← ask E.sites ps
      let z₄ ← zipL vs xs
      let z₅ ← zipL os z₄
      let z₆ ← zipL Ns z₅
      let r ← traverseL (fun p => finish E bx jt L p.1 p.1.mid p.2.2.1.1 p.2.1 p.2.2.1.2 p.2.2.2) z₆
      let a ← mapL Prod.fst r
      let b ← mapL Prod.snd r
      let n ← joinL b
      return (a, n)) := by
    rfl
  clear ex g g₀
  clear_value W W₀
  have n1 : Ns.length = W.length := lW.symm
  have ts' : (W.map fun w => ((w.N.js E bx jt dl dh).val.zip w.rs).map fun q => (trial E L q.1 q.2).val) = W.map (Wk.ts E bx jt L dl dh) := rfl
  have zn : ∀ {γ : Type} (f : Wk ι σ → γ), Ns.zip (W.map f) = W.map fun w => (w.N, f w) := fun f => by rw [w1]; exact zz _ _
  have hx'' : (ask E.sites (W.map fun w => List.map Offer.ask (rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)).val.2)).val = W.map Wk.xs := hx'
  rw [run]
  simp only [val_bind, cost_bind, val_traverseL, cost_traverseL, val_mapL, cost_mapL, val_pure, cost_pure, zv, a1, hr', ho', zz, zn, hx'', List.map_map, Function.comp_def, ts', List.length_map, (joinL_spec _).1, (joinL_spec _).2]
  refine ⟨rfl, ?_⟩
  have b1 : ((Ns.map fun x => (x.js E bx jt dl dh).cost)).sum = sumL W fun w => (w.N.js E bx jt dl dh).cost := by rw [w1, List.map_map]; rfl
  have c1 := zc (W.map fun w => (w.N.js E bx jt dl dh).val) (W.map Wk.rs)
  have c2 := zc (W.map Wk.o) (W.map (Wk.ts E bx jt L dl dh))
  have c3 := zc Ns (W.map fun w => (w.o, w.ts E bx jt L dl dh))
  have c4 := zc (W.map fun w => (rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)).val) (W.map Wk.xs)
  have c5 := zc (W.map Wk.o) (W.map fun w => ((rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)).val, w.xs))
  have c6 := zc Ns (W.map fun w => (w.o, (rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)).val, w.xs))
  have d : sumL W (fun w => (zipL (w.N.js E bx jt dl dh).val w.rs).cost + (sumL ((w.N.js E bx jt dl dh).val.zip w.rs) (fun q => (trial E L q.1 q.2).cost) + ((w.N.js E bx jt dl dh).val.zip w.rs).length + 1)) ≤
      sumL W fun w => (w.N.js E bx jt dl dh).val.length * 2 + 2 + sumL ((w.N.js E bx jt dl dh).val.zip w.rs) fun q => (trial E L q.1 q.2).cost := sumL_le fun w _ => by
    have := zc (w.N.js E bx jt dl dh).val w.rs
    have : ((w.N.js E bx jt dl dh).val.zip w.rs).length ≤ (w.N.js E bx jt dl dh).val.length := by rw [List.length_zip]; exact min_le_left _ _
    omega
  have o : sumL W (Wk.own E bx jt L dl dh fuel) = sumL W (fun w => (w.N.js E bx jt dl dh).cost) + (sumL W fun w => (w.N.js E bx jt dl dh).val.length * 2 + 2 + sumL ((w.N.js E bx jt dl dh).val.zip w.rs) fun q => (trial E L q.1 q.2).cost) +
      sumL W (fun w => (rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)).cost) + sumL W (fun w => (rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)).val.2.length + 1) +
      sumL W (fun w => (finish E bx jt L w.N w.N.mid (rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)).val.1 w.o (rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)).val.2 w.xs).cost) +
      sumL W (fun w => (finish E bx jt L w.N w.N.mid (rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)).val.1 w.o (rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)).val.2 w.xs).val.2.length) := by
    rw [← sumL_add, ← sumL_add, ← sumL_add, ← sumL_add, ← sumL_add]; rfl
  have e : sumL (W.map fun w => (finish E bx jt L w.N w.N.mid (rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)).val.1 w.o (rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)).val.2 w.xs).val.2) List.length =
      sumL W (fun w => (finish E bx jt L w.N w.N.mid (rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)).val.1 w.o (rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)).val.2 w.xs).val.2.length) := sumL_map
  have k1 : (ask (runsOf E) (W.map fun w => (w.N.js E bx jt dl dh).val)).cost = (ask (fun l => do let q ← mapL Job.ask l; E.runs q) (W.map fun w => (w.N.js E bx jt dl dh).val)).cost := rfl
  have k2 : (E.other (Ns.map (Node.slot dl dh))).cost = (E.other (Ns.map fun N => (N.mid, N.s0 dl, N.s1 dh))).cost := rfl
  have k3 : (ask E.sites (W.map (Wk.ps E bx jt L dl dh fuel))).cost = (ask E.sites (W.map fun w => List.map Offer.ask (rounds E bx L (jt w.N.mid) (w.o.map Prod.fst) fuel (w.ts E bx jt L dl dh)).val.2)).cost := rfl
  rw [o, k1, k2, k3, b1, e]
  simp only [List.length_map, n1] at c1 c2 c3 c4 c5 c6 ⊢
  simp only [sumL] at d ⊢
  omega

end

end RangeLIS.Curve.High
