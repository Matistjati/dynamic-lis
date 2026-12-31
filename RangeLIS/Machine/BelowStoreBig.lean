import RangeLIS.Machine.BelowTypes
import RangeLIS.Machine.BelowSetting

/-!
# On a large enough machine every value can be stored (1): the parts

The way of `CubeFinalBig.lean`, with one difference: here a value has **one** code for all large settings. An epoch is stored with a code that is right in the present setting and in all settings above it (`Ty.above`).

`large` is the filter of the large settings: `∀ᶠ σ in large, P σ` says that there is a number `N` such that `P` holds in every setting whose word size and `lim` are at least `N` (`large_iff`). `Rep E a`: the value `a` has a code
`v` with `(E σ).R n a v` in all large settings `σ`. `parts [h₀, h₁, …]`: a value of a structure, from its parts.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowStore

open V Filter

/-- Word size and `lim` are at least `N`. -/
structure Big (N : ℕ) (σ : Setting) : Prop where
  slow : σ.Slow 2
  size : N ≤ σ.L
  lim : N ≤ σ.lim

def large : Filter Setting := ⨅ N, 𝓟 {σ | Big N σ}

theorem large_iff {P : Setting → Prop} : (∀ᶠ σ in large, P σ) ↔ ∃ N, ∀ σ, Big N σ → P σ := by
  have h : Directed (· ⊇ ·) fun N => {σ | Big N σ} := fun a b =>
    ⟨max a b, fun _ h => ⟨h.1, (le_max_left a b).trans h.2, (le_max_left a b).trans h.3⟩, fun _ h => ⟨h.1, (le_max_right a b).trans h.2, (le_max_right a b).trans h.3⟩⟩
  exact (hasBasis_iInf_principal h).eventually_iff.trans ⟨fun ⟨N, _, k⟩ => ⟨N, fun _ g => k g⟩, fun ⟨N, k⟩ => ⟨N, trivial, fun _ g => k _ g⟩⟩

theorem large_of (N : ℕ) : ∀ᶠ σ in large, Big N σ := large_iff.2 ⟨N, fun _ h => h⟩

theorem word_le (σ : Setting) : σ.L ≤ 2 ^ (σ.L - 1) := by have := σ.pos; have : σ.L - 1 < 2 ^ (σ.L - 1) := Nat.lt_two_pow_self; omega

theorem half_large (σ : Setting) : σ.L ≤ 2 ^ (σ.L / 2) := by
  have := σ.pos
  have key : ∀ m : ℕ, 5 ≤ m → 2 * m + 1 ≤ 2 ^ m := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  have := key (σ.L / 2) (by omega)
  omega

/-- A number and half a word fit together. -/
theorem Big.near {N : ℕ} {σ : Setting} (h : Big N σ) {z : ℤ} (hz : z.natAbs ≤ N + 2 ^ (σ.L / 2)) : σ.fits z = true := by
  have a := σ.half_room (c := 2) (Nat.le_self_pow (by norm_num) 2)
  have b := half_large σ
  exact σ.small z (by have := h.size; omega)

theorem Big.fits {N : ℕ} {σ : Setting} (h : Big N σ) {z : ℤ} (hz : z.natAbs ≤ N) : σ.fits z = true := h.near (hz.trans (Nat.le_add_right _ _))

theorem small (z : ℤ) : ∀ᶠ σ in large, σ.fits z = true := (large_of z.natAbs).mono fun _ h => h.fits le_rfl

variable {α β : Type} {A : Setting → Ty α} {B : Setting → Ty β}

/-- `a` has **one** code that is right in every large setting, at every budget. -/
def Rep (E : Setting → Ty α) (a : α) : Prop := ∃ v, ∀ᶠ σ in large, ∀ n, (E σ).R n a v

theorem Rep.nat (a : ℕ) : Rep Ty.nat a := ⟨_, (small a).mono fun _ h _ => ⟨rfl, h⟩⟩
theorem Rep.int (a : ℤ) : Rep Ty.int a := ⟨_, (small a).mono fun _ h _ => ⟨rfl, h⟩⟩
theorem Rep.bool (a : Bool) : Rep (fun _ => Ty.bool) a := ⟨_, Eventually.of_forall fun _ _ => rfl⟩

theorem Rep.prod {a : α} {b : β} : Rep A a → Rep B b → Rep (fun σ => (A σ).prod (B σ)) (a, b)
  | ⟨x, hx⟩, ⟨y, hy⟩ => ⟨pair x y, (hx.and hy).mono fun _ h n => ⟨x, y, rfl, h.1 n, h.2 n⟩⟩

theorem Rep.opt : ∀ {o : Option α}, (∀ a, o = some a → Rep A a) → Rep (fun σ => (A σ).opt) o
  | none, _ => ⟨_, Eventually.of_forall fun _ _ => rfl⟩
  | some a, h => let ⟨x, hx⟩ := h a rfl; ⟨_, hx.mono fun _ h n => ⟨x, rfl, h n⟩⟩

theorem Rep.list : ∀ {l : List α}, (∀ a ∈ l, Rep A a) → Rep (fun σ => (A σ).list) l
  | [], _ => ⟨_, Eventually.of_forall fun _ _ => rfl⟩
  | a :: _, h => let ⟨x, hx⟩ := h a List.mem_cons_self; let ⟨y, hy⟩ := Rep.list fun b m => h b (List.mem_cons_of_mem a m)
    ⟨pair x y, (hx.and hy).mono fun _ h n => ⟨x, y, rfl, h.1 n, h.2 n⟩⟩

unseal RangeLIS.Machine.C.RangeLIS.Machine.Tr.ty RangeLIS.Machine.C.RangeLIS.Machine.Tr.R in
theorem Rep.leaves : ∀ (t : Tr α), (∀ a ∈ t.list, Rep A a) → Rep (fun σ => C.RangeLIS.Machine.Tr.ty σ (A σ)) t
  | .leaf a, h => let ⟨x, hx⟩ := h a (List.mem_singleton.2 rfl); ⟨_, hx.mono fun _ h n => ⟨x, rfl, h n⟩⟩
  | .node l r, h => let ⟨x, hx⟩ := Rep.leaves l fun a m => h a (List.mem_append_left _ m); let ⟨y, hy⟩ := Rep.leaves r fun a m => h a (List.mem_append_right _ m)
    ⟨_, (hx.and hy).mono fun _ h n => ⟨x, y, rfl, h.1 n, h.2 n⟩⟩

theorem Rep.array {a : Array α} (h : ∀ x ∈ a, Rep A x) : Rep (fun σ => Ty.array σ (A σ)) a := by
  obtain ⟨p, hp, v, hv⟩ : ∃ p : Arr α, p.Is a ∧ Rep (fun σ => (Ty.nat σ).prod (C.RangeLIS.Machine.Tr.ty σ (A σ)).opt) p := by
    by_cases e : a.size = 0
    · exact ⟨(0, none), ⟨e.symm, e⟩, (Rep.nat 0).prod (Rep.opt fun _ h => by cases h)⟩
    · obtain ⟨t, -, t1, t2, -⟩ := Tr.build_eq a.size a.toList (by omega) (by simp)
      have e2 : t.list = a.toList := t2.trans (List.take_of_length_le (by simp))
      refine ⟨(a.size, some t), ⟨rfl, t1, e2⟩, (Rep.nat _).prod (Rep.opt fun t' ht => ?_)⟩
      cases ht
      exact Rep.leaves t fun x m => h x (by rw [e2] at m; exact Array.mem_toList_iff.1 m)
  exact ⟨v, (hv.and (large_of a.size)).mono fun σ h n => ⟨h.2.size.trans (word_le σ), p, hp, h.1 n⟩⟩

/-! ### Structures -/

theorem constant {E : Setting → Ty α} {a : α} (v : V) (h : ∀ σ n, (E σ).R n a v) : Rep E a := ⟨v, Eventually.of_forall h⟩

open Lean in
/-- A value of a structure, from its parts. -/
macro "parts" "[" hs:term,* "]" : tactic => do
  let hs := hs.getElems
  let k := hs.size
  let vs := (Array.range k).map fun i => mkIdent (.mkSimple s!"v{i}")
  let rs := (Array.range k).map fun i => mkIdent (.mkSimple s!"r{i}")
  let gets ← ((hs.zip vs).zip rs).mapM fun ((h, v), r) => `(tactic| obtain ⟨$v, $r⟩ := $h)
  let mut all ← `(term| $(rs[k-1]!))
  let mut pat ← `(term| $(rs[k-1]!))
  for i in (List.range (k-1)).reverse do
    all ← `(term| Filter.Eventually.and $(rs[i]!) $all)
    pat ← `(term| ⟨$(rs[i]!), $pat⟩)
  let ends ← rs.mapM fun r => `(term| $r n)
  let parts := vs.map (fun v => (⟨v.raw⟩ : Term)) ++ #[← `(term| rfl)] ++ ends
  `(tactic| ($[$gets]*; exact ⟨_, Filter.Eventually.mono $all fun _ $pat n => ⟨$parts,*⟩⟩))

end RangeLIS.Machine.BelowStore
