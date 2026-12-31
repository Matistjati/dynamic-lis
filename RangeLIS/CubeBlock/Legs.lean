module

public import RangeLIS.CubeBlock.LegsBuild

/-!
# All legs on one side of a layer: the contract

`legsGood`: `SideGood` for the program `legsOps`, from the contracts of the parts 2 to 6 and the statements of parts 1 and 2 about grids.

How the program works. The points are cut by rank into pieces of `T` ranks; the highest cut below a piece separates it from the pieces before, so
between two neighbouring cuts lies one piece, of height at most `T` at the build and `2T` after `T` changes. The first cut goes through the
sources and is computed from them. Each piece has a transfer, a selector, and a store with what changed in the scores to its lower
cut since the build; the scores at the build come from one snapshot. A change enters one strip, which tells for each source
which vertices of the upper cut gain; then it passes the later strips one after another. The last cut is the line `position = X`, where the
queries end.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter RangeLIS Steps K3
open DirectLIS (Grid)

namespace K8

variable {γ τ σ δ : Type} {A : Parts γ τ σ δ}

/-- The state `L` is right for the points `Z`, `age` changes after its build. -/
def legsInv (K : Kit A) (n T H : ℕ) (X Y : ℤ) (_ : ℤ → ℤ) (src : List Point) (L : Leg γ τ σ δ) (Z : Grid) (age : ℕ) : Prop :=
  (∃ Zb, LegOk K Zb Z (T + age) L) ∧ (L.env.n = n ∧ L.env.X = X ∧ L.env.Y = Y ∧ L.env.src = src) ∧ L.rest.length ≤ H / T

theorem flip_cases {Z Z' : Grid} {z : Point} {X Y : ℤ} (f : Flip Z Z' z) (g : InGrid X Y (if z ∈ Z then Z else Z')) :
    ∃ up lo hi, Step X Y lo hi z ∧ Z = old up lo hi ∧ Z' = old up hi lo ∧ (if z ∈ Z then Z else Z') = hi ∧ (if z ∈ Z then Z' else Z) = lo := by
  rcases f with ⟨a, b, c⟩ | ⟨a, b⟩
  · rw [ite_eq_right a] at g
    exact ⟨true, Z, Z', ⟨g, b, c⟩, rfl, rfl, ite_eq_right a, ite_eq_right a⟩
  · rw [ite_eq_left a] at g
    exact ⟨false, Z', Z, ⟨g, a, b⟩, rfl, rfl, ite_eq_left a, ite_eq_left a⟩

/-- All prices together. -/
def Kit.all (K : Kit A) (n : ℕ) : ℕ := 4 * K.bc n + 2 * K.zc n + (1 + K.pN.unit n 0 + K.pD.unit (n + 1) 0)

def Kit.all_cheap (K : Kit A) : Cheap fun n _ => K.all n := by
  have d : Cheap fun n _ => K.pD.unit (n + 1) 0 :=
    (Cheap.unit_affine K.pD 1 1 (Cheap.const 0)).mono fun n _ => le_of_eq (by rw [Nat.one_mul])
  have r : Cheap fun n _ => rc n := (Cheap.lg.mul (Cheap.const 2)).add (Cheap.const 1)
  have e : Cheap fun n _ => K.ec n := ((r.add (Cheap.unit K.pN (Cheap.const 0))).add d).add (Cheap.unit K.pT r)
  have s : Cheap fun n _ => K.pS.unit n (K.ec n) := Cheap.unit K.pS e
  have t : Cheap fun n _ => K.pT.unit n (rc n) := Cheap.unit K.pT r
  have p : Cheap fun n _ => K.pc n := Cheap.unit K.pW (s.add r)
  have l : Cheap fun n _ => K.lc n := ((Cheap.const 1).add ((Cheap.const 4).mul d)).add s
  have x : Cheap fun n _ => K.xc n := (l.add p).add (Cheap.const 6)
  have y : Cheap fun n _ => K.yc n := (Cheap.const 40).mul ((((t.add s).add p).add Cheap.lg).add (Cheap.const 1))
  have z : Cheap fun n _ => K.zc n := (((x.add r).add y).add ((Cheap.const 10).mul d)).add (Cheap.const 20)
  have b : Cheap fun n _ => K.bc n := (((t.add d).add ((Cheap.const 2).mul s)).add ((Cheap.const 3).mul (Cheap.unit K.pN (Cheap.const 0)))).add
    (Cheap.const 40)
  exact (((Cheap.const 4).mul b).add ((Cheap.const 2).mul z)).add (((Cheap.const 1).add (Cheap.unit K.pN (Cheap.const 0))).add d)

def side_good (K : Kit A) : {R : Price // SideGood (legsOps A.dom A.snap A.sel A.strip A.wave) (legsInv K) R} := by
  obtain ⟨R, hR⟩ := K.all_cheap
  refine ⟨R, fun n T H X Y V src hT hX hY hn hV ha hs ho => ⟨fun v Z κ _ hZ hp hH => ?_, fun L Z age ⟨⟨Zb, ok⟩, ⟨e1, e2, e3, e4⟩, len⟩ => ⟨?_, ?_⟩⟩⟩
  · have b := build_ok (K := K) v hT hX hY hn hV ha hs ho hZ hp hH
    exact ⟨⟨⟨Z, b.1⟩, b.2.1, b.2.2.1⟩, b.2.2.2.trans (Nat.mul_le_mul_right _ ((show _ ≤ K.all n by unfold Kit.all; omega).trans (hR n 0)))⟩
  · intro i p j hp h1 h2
    subst e1 e2 e3 e4
    have r := read_ok ok hp h1 h2
    exact ⟨r.1, r.2.trans ((show _ ≤ K.all L.env.n by unfold Kit.all; omega).trans (hR _ 0))⟩
  · intro Z' z hage fl gr pz
    obtain ⟨up, lo, hi, st, rfl, rfl, i1, i2⟩ := flip_cases fl gr
    subst e1 e2 e3 e4
    have r := toggle_ok up ok st (low_past ho hV (st.grid.box z st.mem) pz)
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := r
    dsimp only
    rw [i1, i2]
    refine ⟨⟨⟨Zb, r1⟩, ?_, r3.trans_le len⟩, r4, r5, ?_⟩
    · change (toggleS A L z).val.1.env.n = _ ∧ (toggleS A L z).val.1.env.X = _ ∧ (toggleS A L z).val.1.env.Y = _ ∧ (toggleS A L z).val.1.env.src = _
      rw [r2]; exact ⟨rfl, rfl, rfl, rfl⟩
    · refine r6.trans ?_
      have a1 : (L.env.src.length + 1) * (L.rest.length + 1) + (T + age) ≤ 2 * (T + (L.env.src.length + 1) * (1 + H / T)) := by
        have : (L.env.src.length + 1) * (L.rest.length + 1) ≤ (L.env.src.length + 1) * (1 + H / T) := Nat.mul_le_mul_left _ (by omega)
        omega
      refine (Nat.mul_le_mul_left _ a1).trans ?_
      rw [← mul_assoc, Nat.mul_comm (K.zc _) 2]
      exact Nat.mul_le_mul_right _ ((show _ ≤ K.all L.env.n by unfold Kit.all; omega).trans (hR _ 0))

end K8

/-- **Part 7**: the five counted structures together answer the legs of all sources, and tell the spans that change, in the time of `SideGood`. -/
def legsGood {γ τ σ δ : Type} {D : DomOps δ} {N : SnapOps γ} {S : SelOps σ} {T : StripOps τ} {W : WaveOps} {iD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop}
    {iS : σ → Shelf → Prop} {iT : ℕ → ℕ → ℤ → ℤ → (ℤ → ℤ) → (ℤ → ℤ) → τ → Grid → Prop} {PD PN PS PT PW : Price} (hD : DomGood D iD PD)
    (hN : SnapGood N PN) (hS : SelGood S iS PS) (hT : StripGood T iT PT) (hW : WaveGood W PW) (g1 : StripStmt) (g2 : SplitStmt) (g3 : UnitStmt)
    (g4 : ReadStmt) (g5 : ToggleStmt) (g6 : RankCutStmt) (g7 : HeightStmt) :
    {R : Price // ∃ inv : ℕ → ℕ → ℕ → ℤ → ℤ → (ℤ → ℤ) → List Point → K8.Leg γ τ σ δ → Grid → ℕ → Prop, SideGood (legsOps D N S T W) inv R} :=
  let K : K8.Kit ⟨D, N, S, T, W⟩ := ⟨iD, iS, iT, PD, PN, PS, PT, PW, hD, hN, hS, hT, hW, g1, g2, g3, g4, g5, g6, g7⟩
  ⟨(K8.side_good K).1, K8.legsInv K, (K8.side_good K).2⟩

end DynLIS.CubeBlock
