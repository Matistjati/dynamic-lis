module

public import RangeLIS.LowerWhole.Band.Rounds

/-!
# Whole-array lower bound, combinatorial core 24: a square matrix in tiles

`Grid`: an `n × n` matrix covered by `X × Y` tiles with `C` rows and `A·B` columns, padded with
zeros. `stream`: the answers of one tile to a sequence of vectors. `product_iff`: a bit of the
product of the large matrix is the OR of the bits of the tiles in its row. Rows and columns are
numbered from 1, tiles and rounds from 0.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole
open Request

abbrev Input := ℤ → Bool
abbrev Matrix := ℤ → Input

def Product (n : ℤ) (M : Matrix) (v : Input) (i : ℤ) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ n ∧ M i k ∧ v k

def tile (w i : ℤ) := (i-1)/w
def localId (w i : ℤ) := (i-1)%w+1

theorem locate {m w i : ℤ} (hw : 1 ≤ w) (hi : 1 ≤ i) (h : i ≤ m * w) :
    0 ≤ tile w i ∧ tile w i < m ∧ 1 ≤ localId w i ∧ localId w i ≤ w ∧
      tile w i * w + localId w i = i := by
  unfold tile localId
  have p := Int.emod_nonneg (i-1) (show w ≠ 0 by omega)
  have q := Int.emod_lt_of_pos (i-1) (show 0 < w by omega)
  have eq := Int.ediv_mul_add_emod (i-1) w
  exact ⟨Int.ediv_nonneg (by omega) (by omega),
    (Int.ediv_lt_iff_lt_mul (by omega)).mpr (by omega),by omega,by omega,by omega⟩

structure Grid where
  n : ℤ
  C : ℤ
  A : ℤ
  B : ℤ
  X : ℤ
  Y : ℤ
  np : 1 ≤ n
  cp : 1 ≤ C
  ap : 1 ≤ A
  bp : 1 ≤ B
  rows : n ≤ X*C
  cols : n ≤ Y*(A*B)

namespace Grid
variable (g : Grid) (M : Matrix) (x y i : ℤ) (v : Input) (vs ts : List Input)

def R := g.A*g.B
def coord (a r : ℤ) := y*g.R+(a-1)*g.B+r

def vector : Vector := fun a r =>
  decide (1 ≤ g.coord y a r ∧ g.coord y a r ≤ g.n) && v (g.coord y a r)

def block : Block where
  C := g.C
  A := g.A
  B := g.B
  M j a r := M (x*g.C+j) (g.coord y a r)
  cp := g.cp
  ap := g.ap
  bp := g.bp

def requests := (g.block M x y).plans (vs.map (g.vector y))
def run := play ((g.block M x y).state Block.zeros) (g.requests M x y vs)

theorem stream : g.run M x y vs = vs.map (fun v =>
    (g.block M x y).answers (g.vector y v) g.C.toNat) := by
  rw [run,requests,Block.play_plans,List.map_map]; rfl

theorem rows_of (hi : 1 ≤ i) (hn : i ≤ g.n) :
    0 ≤ tile g.C i ∧ tile g.C i < g.X ∧ 1 ≤ localId g.C i ∧ localId g.C i ≤ g.C ∧
      tile g.C i*g.C + localId g.C i = i := locate g.cp hi (hn.trans g.rows)

theorem cover {k : ℤ} (hk : 1 ≤ k) (hn : k ≤ g.n) :
    ∃ z a r, 0 ≤ z ∧ z < g.Y ∧ 1 ≤ a ∧ a ≤ g.A ∧ 1 ≤ r ∧ r ≤ g.B ∧ g.coord z a r = k := by
  have p : 1 ≤ g.R := Int.mul_pos g.ap g.bp
  obtain ⟨h0,h1,h2,h3,h4⟩ := locate p hk (hn.trans g.cols)
  obtain ⟨u0,u1,u2,u3,u4⟩ := locate g.bp h2 (show localId g.R k ≤ g.A*g.B from h3)
  refine ⟨tile g.R k,tile g.B (localId g.R k)+1,localId g.B (localId g.R k),
    h0,h1,by omega,by omega,u2,u3,?_⟩
  rw [coord,add_sub_cancel_right,add_assoc,u4,h4]

def observed (t : ℕ) :=
  ((((g.run M (tile g.C i) y vs)[t]?).getD [])[(localId g.C i-1).toNat]?).getD false

def answer (t : ℕ) :=
  (ints 0 (g.Y-1)).any (fun z => g.observed M z i vs t)

theorem observed_iff {t : ℕ} (ht : t < vs.length) (hi : 1 ≤ i) (hn : i ≤ g.n) :
    g.observed M y i vs t ↔
      (g.block M (tile g.C i) y).product (g.vector y vs[t]) (localId g.C i) := by
  obtain ⟨_,_,p,q,_⟩ := g.rows_of i hi hn
  have h : (localId g.C i-1).toNat < (g.block M (tile g.C i) y).C.toNat := by
    change (localId g.C i-1).toNat < g.C.toNat
    omega
  have qn := (g.block M (tile g.C i) y).get_answer (g.vector y vs[t]) h
  have e : (((localId g.C i-1).toNat:ℤ)+1) = localId g.C i := by omega
  rw [e] at qn
  rw [observed,stream,List.getElem?_map,List.getElem?_eq_getElem ht]
  rw [← qn]
  have aux (z : Option Bool) : z.getD false = true ↔ z = some true := by
    cases z <;> simp
  exact aux _

theorem product_iff {t : ℕ} (ht : t < vs.length) (hi : 1 ≤ i) (hn : i ≤ g.n) :
    g.answer M i vs t ↔ Product g.n M vs[t] i := by
  obtain ⟨_,_,_,_,eq⟩ := g.rows_of i hi hn
  rw [answer,List.any_eq_true]
  constructor
  · rintro ⟨z,_,hz⟩
    obtain ⟨a,r,_,m,w⟩ := (g.observed_iff M z i vs ht hi hn).mp hz
    change M (tile g.C i*g.C+localId g.C i) (g.coord z a r) = true at m
    rw [eq] at m
    simp only [vector,Bool.and_eq_true,decide_eq_true_eq] at w
    exact ⟨_,w.1.1,w.1.2,m,w.2⟩
  · rintro ⟨k,hk,hkn,m,w⟩
    obtain ⟨z,a,r,z0,z1,a0,a1,r0,r1,e⟩ := g.cover hk hkn
    refine ⟨z,mem_ints.mpr ⟨z0,by omega⟩,(g.observed_iff M z i vs ht hi hn).mpr
      ⟨a,r,⟨a0,a1,r0,r1⟩,?_,?_⟩⟩
    · change M (tile g.C i*g.C+localId g.C i) (g.coord z a r) = true
      rw [eq,e]; exact m
    · simp [vector,e,hk,hkn,w]

end Grid
end RangeLIS.Lower.Whole
