import RangeLIS.Machine.BelowStoreBig
import RangeLIS.CubeBlock.SizeNums

/-!
# On a large enough machine every value can be stored (2): the functions

As `CubeFinalEyes.lean`, with the constants `fk`, `fK` of the n^(4/9) structure, and with one code for all settings. A strip keeps two functions. By `Nums.eye` (`CubeBlock/SizeNums.lean`) these are closures of one of three programs. Each such
closure can be stored in every large setting, and it is right at all numbers of at most half a word.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowStore

open V Filter Steps Below
open DynLIS.CubeBlock.K9 (Frame)
open DynLIS.CubeBlock

/-- How a strip keeps a function. -/
abbrev eyeTy (σ : Setting) : Ty (ℤ → Steps ℤ) := Ty.fn σ fk fK (Ty.int σ) σ.Half fun _ => (Ty.int σ).steps

/-- A closure of the program `c`. -/
theorem closure {σ : Setting} {f : ℤ → Steps ℤ} {ρ c : V} {k : ℕ} (hk : k + 1 ≤ fk)
    (h : ∀ m ≤ σ.lim, ∀ (z : V) (s : ℤ), σ.fits s = true → σ.Half s → Cert σ m fK (pair (pair z ρ) (V.int s)) (f s) c (Ty.int σ).steps k) : (eyeTy σ).R σ.lim f (pair c ρ) := fun m hm s u hu hd _ hc => by
  obtain ⟨rfl, fs⟩ := hu
  obtain ⟨v, h1, h2⟩ := h m hm c s fs hd hm hc
  exact ⟨v, h1, (Ev.call h2).mono (tm1 σ.one hk le_rfl)⟩

theorem low_eye : ∃ v, ∀ᶠ σ in large, (eyeTy σ).R σ.lim K9.lowS v :=
  ⟨_, Eventually.of_forall fun σ => closure (ρ := V.int 0) (show _ + _ + 2 + 1 ≤ _ from (by decide +kernel : 1000 + C.DynLIS.CubeBlock.K9.lowS.k + 2 + 1 ≤ fk)) fun m _ z s fs _ =>
    (C.DynLIS.CubeBlock.K9.lowS.cert s ((Cert.var (n := m) (A := Ty.int σ) (v := V.int s) ⟨rfl, fs⟩ [true] rfl rfl rfl).mono (by decide) le_rfl) (by decide +kernel))⟩

/-- Everything that is made from `z` and numbers up to `N` fits. -/
theorem fits_of {N : ℕ} {σ : Setting} (g : Big N σ) {s : ℤ} (hs : σ.Half s) {y : ℤ} (h : y.natAbs ≤ N + s.natAbs) : σ.fits y = true := hs.use fun hs => g.near (by omega)

unseal RangeLIS.Machine.C.DynLIS.CubeBlock.K9.Frame.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K9.Frame.R in
theorem high_eye (F : Frame) : ∃ v, ∀ᶠ σ in large, (eyeTy σ).R σ.lim (K9.highS F) v := by
  refine ⟨pair (seq (both (path [false, true]) (path [true])) C.DynLIS.CubeBlock.K9.highS.code) (pair (V.int F.M) (pair (V.int F.U) (V.int F.l))), ?_⟩
  filter_upwards [small F.M, small F.U, small F.l, small (2 * F.M), small (2 * F.M + 1), small (2 * (2 * F.M + 1)), small (2 * F.U), small (2 * F.U + 1), small F.Y, large_of F.Y.natAbs]
    with σ h1 h2 h3 h4 h5 h6 h7 h8 h9 g
  refine closure (ρ := pair (V.int F.M) (pair (V.int F.U) (V.int F.l))) (show _ + _ + 3 + _ + 2 + 1 ≤ _ from (by decide +kernel : 1000 + 1000 + 3 + C.DynLIS.CubeBlock.K9.highS.k + 2 + 1 ≤ fk)) fun m _ z s fs hs => C.DynLIS.CubeBlock.K9.highS.cert F s
    ((Cert.var (n := m) (A := C.DynLIS.CubeBlock.K9.Frame.ty σ) (v := pair (V.int F.M) (pair (V.int F.U) (V.int F.l))) ⟨_, _, _, rfl, ⟨rfl, h1⟩, ⟨rfl, h2⟩, ⟨rfl, h3⟩⟩ [false, true] rfl rfl rfl).mono (by decide) le_rfl)
    ((Cert.var (n := m) (A := Ty.int σ) (v := V.int s) ⟨rfl, fs⟩ [true] rfl rfl rfl).mono (by decide) le_rfl) (by decide +kernel)
    ⟨h4, ⟨h4, h5, h6, h7, h8, h9⟩, ?_⟩
  exact fits_of g hs (by omega)

/-- The search in the array. -/
theorem first_ok {σ : Setting} {N : ℕ} (g : Big N σ) (p : ℤ → Steps Bool) (D : ℤ → Prop) (hD : ∀ x, D x) {k : ℕ} (hk : 2 * k + 2 ≤ N) : C.DynLIS.CubeBlock.K3.first.Safe σ 0 ((k : ℤ) - 1) p D := by
  refine ⟨fun a b => 0 ≤ a ∧ a ≤ k ∧ -1 ≤ b ∧ b < k, by omega, fun a b h => ⟨fun e => ?_, fun _ => hD _, fun e => ?_, fun e => ?_, fun e => ?_, fun e _ _ _ => ?_, fun e _ _ _ => ?_, fun e _ _ _ => ?_, fun e => ?_⟩⟩
  all_goals first | (refine g.fits ?_; omega) | omega

theorem cut_eye (X Y : ℤ) (a : Array WaveLIS.Point) : ∃ v, ∀ᶠ σ in large, (eyeTy σ).R σ.lim (K8.cutS X Y a) v := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i, (a.getD i (0, 0)).1.natAbs ≤ m ∧ (a.getD i (0, 0)).2.natAbs ≤ m := by
    refine ⟨(a.toList.map fun p => p.1.natAbs + p.2.natAbs).sum, fun i => ?_⟩
    rw [Array.getD_eq_getD_getElem?]
    cases e : a[i]? with
    | none => simp
    | some p =>
      have := List.single_le_sum (l := a.toList.map fun p => p.1.natAbs + p.2.natAbs) (by simp) _ (List.mem_map_of_mem (Array.mem_toList_iff.2 (Array.mem_of_getElem? e)))
      simp only [Option.getD_some]
      omega
  obtain ⟨w, arr⟩ : Rep (fun σ => Ty.array σ ((Ty.int σ).prod (Ty.int σ))) a := Rep.array fun p _ => (Rep.int p.1).prod (Rep.int p.2)
  refine ⟨pair (seq (both (path [false, true, false]) (both (path [false, true, true, false]) (both (path [false, true, true, true]) (path [true])))) C.DynLIS.CubeBlock.K8.cutS.code) (pair (V.int X) (pair (V.int Y) w)), ?_⟩
  filter_upwards [small X, small Y, arr, large_of (2 * a.size + 2 + Y.natAbs + m + 1)] with σ h1 h2 hw g
  have codes : ∀ (j : ℕ) (z : V) (s : ℤ), σ.fits s = true → let ρ := pair (pair z (pair (V.int X) (pair (V.int Y) w))) (V.int s)
      Cert σ j fK ρ X (path [false, true, false]) (Ty.int σ) 20 ∧ Cert σ j fK ρ Y (path [false, true, true, false]) (Ty.int σ) 20 ∧
        Cert σ j fK ρ a (path [false, true, true, true]) (Ty.array σ ((Ty.int σ).prod (Ty.int σ))) 20 ∧ Cert σ j fK ρ s (path [true]) (Ty.int σ) 20 := fun j z s fs =>
    ⟨(Cert.var (A := Ty.int σ) (v := V.int X) ⟨rfl, h1⟩ [false, true, false] rfl rfl rfl).mono (by decide) le_rfl,
      (Cert.var (A := Ty.int σ) (v := V.int Y) ⟨rfl, h2⟩ [false, true, true, false] rfl rfl rfl).mono (by decide) le_rfl,
      (Cert.var (A := Ty.array σ ((Ty.int σ).prod (Ty.int σ))) (v := w) (hw j) [false, true, true, true] rfl rfl rfl).mono (by decide) le_rfl,
      (Cert.var (A := Ty.int σ) (v := V.int s) ⟨rfl, fs⟩ [true] rfl rfl rfl).mono (by decide) le_rfl⟩
  refine closure (ρ := pair (V.int X) (pair (V.int Y) w)) (k := 20 + (20 + (20 + 20 + 3) + 3) + 3 + C.DynLIS.CubeBlock.K8.cutS.k + 2) (by decide +kernel) fun j _ z s fs hs =>
    C.DynLIS.CubeBlock.K8.cutS.cert (g.slow.mono rfl) X Y a s (codes j z s fs).1 (codes j z s fs).2.1 (codes j z s fs).2.2.1 (codes j z s fs).2.2.2 (by decide +kernel) ?_
  have at1 := fun i => (hm i).1
  have at2 := fun i => (hm i).2
  refine ⟨g.fits (by omega), first_ok g _ _ (fun x => fits_of g hs ?_) (by omega), fits_of g hs (by omega), fun x _ _ => g.fits ?_, fun x _ _ => g.fits ?_, fun x _ _ => fits_of g hs ?_⟩
  · have := at1 x.toNat; omega
  · have := at1 x.toNat; omega
  · have := at2 (x.toNat - 1); omega
  · have := at2 (x.toNat - 1); omega

/-- **Every function that a strip keeps can be stored.** -/
theorem eye_rep {B : ℤ} {p : ℤ → Steps ℤ} (h : DynLIS.CubeBlock.Nums.eye B p) : ∃ v, ∀ᶠ σ in large, (eyeTy σ).R σ.lim p v := by
  rcases h with rfl | ⟨F, -, rfl⟩ | ⟨X, Y, a, -, -, -, rfl⟩
  · exact low_eye
  · exact high_eye F
  · exact cut_eye X Y a

end RangeLIS.Machine.BelowStore
