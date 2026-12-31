import RangeLIS.PaperText.NBuild

/-!
# The build of the legs reads no cell outside of the array of the pieces

`piecesT` makes the cells `0 … h/T+1`. `buildT` reads the cells 0 and 1, and `stagesT`, for the strips `1 … h/T`, reads the cells `a` and `a+1`. The programs read with `getD`, which gives the empty list for a cell that does not exist,
without a sign. Here is the proof that this never happens: `layerI`, `stagesI`, `buildI` are the same programs with `B[a]`, which can only be written with a proof that the cell exists, and they are equal to `layerS`, `stagesT`, `buildT`,
with the same steps (`Steps` is the pair of the value and the number of steps).
-/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Layer

open RangeLIS RangeLIS.Steps WaveLIS DynLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K8 DynLIS.CubeBlock.K3

variable {γ τ σ δ : Type} (A : Parts γ τ σ δ) (E : Env γ) (mk : Array Point → ℤ → ℤ → Eyes → Cells → Steps σ)

/-- `layerS` with a proof. -/
def layerI (T : ℕ) (B : Array (List Ranked)) (a : ℕ) (h : a < B.size) : Steps Cut := do
  let l ← filterL (fun r => decide (r.1 = a * T)) B[a]
  let l ← mapL Prod.snd l
  toArrayL l

/-- `stagesT` with proofs. -/
def stagesI (T : ℕ) (B : Array (List Ranked)) (src : Array Point) : (c a : ℕ) → a + c < B.size → Cut → Steps (List (Stage τ σ δ))
  | 0, _, _, _ => do
    tick
    return []
  | c + 1, a, h, lo => do
    tick
    let hi ← layerI T B (a + 1) (by omega)
    let Z ← mapL Prod.snd (B[a]'(by omega))
    let t ← A.strip.build E.n E.X E.Y (cutS E.X E.Y lo) (cutS E.X E.Y hi) Z
    let log ← A.dom.empty (E.n + 1)
    let s ← mk src E.X E.Y (eyes A E lo hi t.1 log) t.2
    let r ← stagesI T B src c (a + 1) (by omega) hi
    return ⟨lo, hi, t.1, s, log⟩ :: r

/-- `buildT` after the pieces are made, with proofs. -/
def restI (n T : ℕ) (X Y : ℤ) (src Z : List Point) (lo : Cut) (arr : Array Point) (B : ℕ × Array (List Ranked)) (h : B.2.size = B.1 + 2) : Steps (Leg γ τ σ δ) := do
  let snap ← A.snap.build n src Z
  let live ← A.dom.empty (n + 1)
  let live ← liveS A Z live
  let E : Env γ := ⟨n, X, Y, src, snap⟩
  let hi ← layerI T B.2 1 (by omega)
  let Z ← mapL Prod.snd (B.2[0]'(by omega))
  let t ← A.strip.build n X Y (cutS X Y lo) (cutS X Y hi) Z
  let rest ← stagesI A E mk T B.2 arr B.1 1 (by omega) hi
  let log ← A.dom.empty (n + 1)
  return ⟨E, live, hi, t.1, rest, log⟩

/-- `m`, and then `f`, which also gets the proof that its argument is the value of `m`. -/
def bindI {α β : Type} (m : Steps α) (f : (a : α) → a = m.val → Steps β) : Steps β := ⟨(f m.val rfl).val, m.cost + (f m.val rfl).cost⟩

/-- `buildT` with proofs. -/
def buildI (n T : ℕ) (X Y : ℤ) (src Z : List Point) : Steps (Leg γ τ σ δ) := do
  tick
  let c ← cornersS src 0 []
  let lo ← toArrayL c
  let arr ← toArrayL src
  bindI (piecesT A n T Z) fun B e => restI A mk n T X Y src Z lo arr B (e ▸ (piecesT_same A n T Z).2.2.1)

theorem bindI_eq {α β : Type} {m : Steps α} {g : α → Steps β} {f : (a : α) → a = m.val → Steps β} (h : g m.val = f m.val rfl) : m >>= g = bindI m f := by
  change (⟨(g m.val).val, m.cost + (g m.val).cost⟩ : Steps β) = _
  rw [h]; rfl

theorem getD_in {B : Array (List Ranked)} {a : ℕ} (h : a < B.size) : B.getD a [] = B[a] := by simp [Array.getD, h]

theorem layerS_inside (T : ℕ) {B : Array (List Ranked)} {a : ℕ} (h : a < B.size) : layerS T B a = layerI T B a h := by
  unfold layerS layerI; rw [getD_in h]

theorem stagesT_inside (T : ℕ) (B : Array (List Ranked)) (src : Array Point) : ∀ (c a : ℕ) (h : a + c < B.size) (lo : Cut), stagesT A E mk T B src c a lo = stagesI A E mk T B src c a h lo
  | 0, _, _, _ => rfl
  | c + 1, a, h, lo => by
    unfold stagesT stagesI
    rw [layerS_inside T (show a + 1 < B.size by omega), getD_in (show a < B.size by omega)]
    simp only [stagesT_inside T B src c (a + 1) (by omega)]

/-- **All reads of the array of the pieces are inside**: `buildT` is the program whose reads carry a proof. (`v` is not used by either.) -/
theorem buildT_inside (n T : ℕ) (X Y : ℤ) (v : ℤ → Steps ℤ) (src Z : List Point) : buildT A mk n T X Y v src Z = buildI A mk n T X Y src Z := by
  have h := (piecesT_same A n T Z).2.2.1
  unfold buildT buildI
  congr 1; funext _; congr 1; funext c; congr 1; funext lo; congr 1; funext arr
  refine bindI_eq ?_
  unfold restI
  simp only [layerS_inside T (show 1 < (piecesT A n T Z).val.2.size by omega), getD_in (show 0 < (piecesT A n T Z).val.2.size by omega),
    stagesT_inside A _ mk T _ _ _ 1 (show 1 + (piecesT A n T Z).val.1 < (piecesT A n T Z).val.2.size by omega)]

end RangeLIS.PaperText.Cube.Layer
