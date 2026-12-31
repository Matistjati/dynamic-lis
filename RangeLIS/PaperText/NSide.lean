import RangeLIS.PaperText.NBuild
import RangeLIS.PaperText.NToggle
import RangeLIS.PaperText.NContract
import RangeLIS.CubeBlock.BlockAssembly

/-! # One side of a layer with the programs of the text (lem:layer)

`legsT`: the build `buildT`, the reading of a value `b_i(z)` ("a stored value plus a sum over a search tree", `K8.readS` of the library), and `Legs(c, ±)` = `toggleT`, for the strips
`stripOps domOps`, the static scores `snapOps` and the selectors `selOps mapOps` of the library.

**`sideGoodT`**: `legsT` fulfils `SideGoodT`, that is, the contract `SideGood` of the library and a build in `Õ(m + r + 1 + H/T)` steps. So it can be put in place of
`legsOps domOps snapOps (K5.selOps mapOps) (stripOps domOps) waveOps` everywhere. -/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube

open RangeLIS RangeLIS.Steps WaveLIS DirectLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K8 DynLIS.CubeBlock.K3

namespace Layer

variable {γ τ σ δ : Type} {A : Parts γ τ σ δ}

/-- The three programs. -/
def sideOpsT (A : Parts γ τ σ δ) (mk : Array Point → ℤ → ℤ → Eyes → Cells → Steps σ) : SideOps (Leg γ τ σ δ) := ⟨buildT A mk, readS A, toggleT A⟩

/-- All prices together. -/
def allC (K : Kit A) (PM : Price) (n : ℕ) : ℕ := 4 * stageC K PM n + 2 * sideC K n + (1 + K.pN.unit n 0 + K.pD.unit (n + 1) 0)

def allC_cheap (K : Kit A) (PM : Price) : Cheap fun n _ => allC K PM n := by
  have d : Cheap fun n _ => K.pD.unit (n + 1) 0 :=
    (Cheap.unit_affine K.pD 1 1 (Cheap.const 0)).mono fun n _ => le_of_eq (by rw [Nat.one_mul])
  have r : Cheap fun n _ => rc n := (Cheap.lg.mul (Cheap.const 2)).add (Cheap.const 1)
  have e : Cheap fun n _ => K.ec n := ((r.add (Cheap.unit K.pN (Cheap.const 0))).add d).add (Cheap.unit K.pT r)
  have s : Cheap fun n _ => K.pS.unit n (K.ec n) := Cheap.unit K.pS e
  have m : Cheap fun n _ => PM.unit n (K.ec n) := Cheap.unit PM e
  have t : Cheap fun n _ => K.pT.unit n (rc n) := Cheap.unit K.pT r
  have kp : Cheap fun n _ => K.kp n := s.add r
  have p : Cheap fun n _ => K.pc n := Cheap.unit K.pW kp
  have l : Cheap fun n _ => K.lc n := ((Cheap.const 1).add ((Cheap.const 4).mul d)).add s
  have x : Cheap fun n _ => K.xc n := (l.add p).add (Cheap.const 6)
  have a : Cheap fun n _ => askC K n := (kp.add t).add (Cheap.const 1)
  have q : Cheap fun n _ => searchC K n := (((Cheap.const 200).mul (Cheap.lg.mul Cheap.lg)).mul (a.add (Cheap.const 1))).mono fun n _ => le_of_eq (by
    unfold searchC; rw [pow_two])
  have y : Cheap fun n _ => stripC K n := (Cheap.const 40).mul ((((t.add s).add q).add Cheap.lg).add (Cheap.const 1))
  have z : Cheap fun n _ => sideC K n := (((x.add r).add y).add ((Cheap.const 10).mul d)).add (Cheap.const 20)
  have b : Cheap fun n _ => stageC K PM n := (((t.add d).add ((Cheap.const 2).mul m)).add ((Cheap.const 3).mul (Cheap.unit K.pN (Cheap.const 0)))).add
    (Cheap.const 40)
  exact (((Cheap.const 4).mul b).add ((Cheap.const 2).mul z)).add (((Cheap.const 1).add (Cheap.unit K.pN (Cheap.const 0))).add d)

/-- The programs of the text fulfil the contract, for any parts that fulfil theirs. -/
def side_goodT (K : Kit A) {mk : Array Point → ℤ → ℤ → Eyes → Cells → Steps σ} {PM : Price} (hmk : MakeGood mk K.iS PM) :
    {R : Price // SideGoodT (sideOpsT A mk) (legsInv K) R} := by
  obtain ⟨R, hR⟩ := allC_cheap K PM
  have built := fun (n T H : ℕ) (X Y : ℤ) (V : ℤ → ℤ) (src : List Point) (hT : 1 ≤ T) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n) (hV : IsCut X Y V)
    (ha : Antichain src) (hs : src.length ≤ n) (ho : ∀ p ∈ src, vertex V (p.2 - p.1) = p ∧ 0 ≤ p.1 ∧ p.1 ≤ X ∧ 0 ≤ p.2 ∧ p.2 ≤ Y) (v : ℤ → Steps ℤ)
    (Z : Grid) (hZ : InGrid X Y Z) (hp : ∀ z ∈ Z, Past V z ∧ ∀ p ∈ src, z.1 ≠ p.1 ∧ z.2 ≠ p.2) (hH : DynLIS.lis (Z.map Prod.snd) ≤ H) =>
      buildT_ok (K := K) hmk v hT hX hY hn hV ha hs ho hZ hp hH
  have dear : ∀ n, 4 * stageC K PM n ≤ R.unit n 0 := fun n => (show _ ≤ allC K PM n by unfold allC; omega).trans (hR n 0)
  refine ⟨R, ⟨fun n T H X Y V src hT hX hY hn hV ha hs ho => ⟨fun v Z κ _ hZ hp hH => ?_, fun L Z age ⟨⟨Zb, ok⟩, ⟨e1, e2, e3, e4⟩, len⟩ => ⟨?_, ?_⟩⟩,
    fun n T H X Y V src hT hX hY hn hV ha hs ho v Z hZ hp hH =>
      (built n T H X Y V src hT hX hY hn hV ha hs ho v Z hZ hp hH).2.2.2.trans (Nat.mul_le_mul_right _ (dear n))⟩⟩
  · have b := built n T H X Y V src hT hX hY hn hV ha hs ho v Z hZ hp hH
    refine ⟨⟨⟨Z, b.1⟩, b.2.1, b.2.2.1⟩, b.2.2.2.trans (Nat.mul_le_mul (dear n) ?_)⟩
    generalize H / T = q
    nlinarith [Nat.zero_le (src.length * q)]
  · intro i p j hp h1 h2
    subst e1 e2 e3 e4
    have r := read_ok ok hp h1 h2
    exact ⟨r.1, r.2.trans ((show _ ≤ allC K PM L.env.n by unfold allC; omega).trans (hR _ 0))⟩
  · intro Z' z hage fl gr pz
    obtain ⟨up, lo, hi, st, rfl, rfl, i1, i2⟩ := flip_cases fl gr
    subst e1 e2 e3 e4
    have r := toggleT_ok up ok st (low_past ho hV (st.grid.box z st.mem) pz)
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := r
    dsimp only
    rw [i1, i2]
    refine ⟨⟨⟨Zb, r1⟩, ?_, r3.trans_le len⟩, r4, r5, ?_⟩
    · change (toggleT A L z).val.1.env.n = _ ∧ (toggleT A L z).val.1.env.X = _ ∧ (toggleT A L z).val.1.env.Y = _ ∧ (toggleT A L z).val.1.env.src = _
      rw [r2]; exact ⟨rfl, rfl, rfl, rfl⟩
    · refine r6.trans ?_
      have a1 : (L.env.src.length + 1) * (L.rest.length + 1) + (T + age) ≤ 2 * (T + (L.env.src.length + 1) * (1 + H / T)) := by
        have : (L.env.src.length + 1) * (L.rest.length + 1) ≤ (L.env.src.length + 1) * (1 + H / T) := Nat.mul_le_mul_left _ (by omega)
        omega
      refine (Nat.mul_le_mul_left _ a1).trans ?_
      rw [← mul_assoc, Nat.mul_comm (sideC K _) 2]
      exact Nat.mul_le_mul_right _ ((show _ ≤ allC K PM L.env.n by unfold allC; omega).trans (hR _ 0))

end Layer

/-- **The legs of a layer on one side, with the programs of the text.** -/
def legsT := Layer.sideOpsT ⟨domOps, snapOps, K5.selOps mapOps, stripOps domOps, waveOps⟩ (Layer.makeT mapOps)

/-- **(F2) for one side, as a contract**: every operation with its steps, no hypothesis left. -/
def sideGoodT : {R // ∃ inv, SideGoodT legsT inv R} := by
  obtain ⟨PD, hD⟩ := domGood
  obtain ⟨PN, hN⟩ := snapGood
  obtain ⟨PW, hW⟩ := waveGood stripStmt unitStmt
  obtain ⟨PT, hT⟩ := stripGood hD (toggleStmt unitStmt)
  obtain ⟨PM, hM⟩ := mapGood
  obtain ⟨PS, hS⟩ := K5.selGood hM cornerStmt laterStmt eventStmt (toggleStmt unitStmt) unitStmt labelStmt
  obtain ⟨PB, hB⟩ := Layer.makeGoodT hM cornerStmt laterStmt eventStmt unitStmt labelStmt
  let K : Kit ⟨domOps, snapOps, K5.selOps mapOps, stripOps domOps, waveOps⟩ :=
    ⟨_, _, _, PD, PN, PS, PT, PW, hD, hN, hS, hT, hW, stripStmt, splitStmt, unitStmt, readStmt, toggleStmt unitStmt, rankCutStmt, heightStmt⟩
  exact ⟨(Layer.side_goodT K hB).1, legsInv K, (Layer.side_goodT K hB).2⟩

end RangeLIS.PaperText.Cube
