import RangeLIS.Machine.CubeTop

/-!
# On a large enough machine every value can be stored

`big` is the filter of the large settings: `∀ᶠ σ in big, P σ` says that there is a number `N` such that `P` holds in every setting whose word size and `lim` are at least `N` (`big_iff`).
`Rep E a`: in all large settings the value `a` has a code, that is a tree `v` with `(E σ).R n a v`. Here this is proved for numbers, pairs, lists, arrays and stopped jobs. A job (`Later`) needs no program: its result, already
computed, is a code of it.

Functions are in `CubeFinalEyes.lean`, the types of the program in `CubeFinalKept.lean`. The use: `step_possible` in `CubeFinalStep.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeFinal

open V Filter

/-- Word size and `lim` are at least `N`. -/
structure Big (N : ℕ) (σ : Setting) : Prop where
  slow : σ.Slow 2
  size : N ≤ σ.L
  lim : N ≤ σ.lim

def big : Filter Setting := ⨅ N, 𝓟 {σ | Big N σ}

theorem big_iff {P : Setting → Prop} : (∀ᶠ σ in big, P σ) ↔ ∃ N, ∀ σ, Big N σ → P σ := by
  have h : Directed (· ⊇ ·) fun N => {σ | Big N σ} := fun a b =>
    ⟨max a b, fun _ h => ⟨h.1, (le_max_left a b).trans h.2, (le_max_left a b).trans h.3⟩, fun _ h => ⟨h.1, (le_max_right a b).trans h.2, (le_max_right a b).trans h.3⟩⟩
  exact (hasBasis_iInf_principal h).eventually_iff.trans ⟨fun ⟨N, _, k⟩ => ⟨N, fun _ g => k g⟩, fun ⟨N, k⟩ => ⟨N, trivial, fun _ g => k _ g⟩⟩

theorem big_of (N : ℕ) : ∀ᶠ σ in big, Big N σ := big_iff.2 ⟨N, fun _ h => h⟩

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

theorem small (z : ℤ) : ∀ᶠ σ in big, σ.fits z = true := (big_of z.natAbs).mono fun _ h => h.fits le_rfl

variable {α β : Type} {A : Setting → Ty α} {B : Setting → Ty β}

/-- `a` can be stored in every large setting, at every budget. -/
def Rep (E : Setting → Ty α) (a : α) : Prop := ∀ᶠ σ in big, ∃ v, ∀ n, (E σ).R n a v

theorem Rep.nat (a : ℕ) : Rep Ty.nat a := (small a).mono fun _ h => ⟨_, fun _ => ⟨rfl, h⟩⟩
theorem Rep.int (a : ℤ) : Rep Ty.int a := (small a).mono fun _ h => ⟨_, fun _ => ⟨rfl, h⟩⟩
theorem Rep.bool (a : Bool) : Rep (fun _ => Ty.bool) a := Eventually.of_forall fun _ => ⟨_, fun _ => rfl⟩

theorem Rep.prod {a : α} {b : β} (ha : Rep A a) (hb : Rep B b) : Rep (fun σ => (A σ).prod (B σ)) (a, b) := by
  filter_upwards [ha, hb] with σ ⟨x, hx⟩ ⟨y, hy⟩
  exact ⟨_, fun n => ⟨x, y, rfl, hx n, hy n⟩⟩

theorem Rep.opt : ∀ {o : Option α}, (∀ a, o = some a → Rep A a) → Rep (fun σ => (A σ).opt) o
  | none, _ => Eventually.of_forall fun _ => ⟨_, fun _ => rfl⟩
  | some a, h => (h a rfl).mono fun _ ⟨x, hx⟩ => ⟨_, fun n => ⟨x, rfl, hx n⟩⟩

theorem Rep.list : ∀ {l : List α}, (∀ a ∈ l, Rep A a) → Rep (fun σ => (A σ).list) l
  | [], _ => Eventually.of_forall fun _ => ⟨_, fun _ => rfl⟩
  | a :: l, h => by
    filter_upwards [h a List.mem_cons_self, Rep.list fun b m => h b (List.mem_cons_of_mem a m)] with σ ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨_, fun n => ⟨x, y, rfl, hx n, hy n⟩⟩

unseal RangeLIS.Machine.C.RangeLIS.Machine.Tr.ty RangeLIS.Machine.C.RangeLIS.Machine.Tr.R in
theorem Rep.leaves : ∀ (t : Tr α), (∀ a ∈ t.list, Rep A a) → Rep (fun σ => C.RangeLIS.Machine.Tr.ty σ (A σ)) t
  | .leaf a, h => (h a (List.mem_singleton.2 rfl)).mono fun _ ⟨x, hx⟩ => ⟨_, fun n => ⟨x, rfl, hx n⟩⟩
  | .node l r, h => by
    filter_upwards [Rep.leaves l fun a m => h a (List.mem_append_left _ m), Rep.leaves r fun a m => h a (List.mem_append_right _ m)] with σ ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨_, fun n => ⟨x, y, rfl, hx n, hy n⟩⟩

theorem Rep.array {a : Array α} (h : ∀ x ∈ a, Rep A x) : Rep (fun σ => Ty.array σ (A σ)) a := by
  obtain ⟨p, hp, hr⟩ : ∃ p : Arr α, p.Is a ∧ Rep (fun σ => (Ty.nat σ).prod (C.RangeLIS.Machine.Tr.ty σ (A σ)).opt) p := by
    by_cases e : a.size = 0
    · exact ⟨(0, none), ⟨e.symm, e⟩, (Rep.nat 0).prod (Rep.opt fun _ h => by cases h)⟩
    · obtain ⟨t, -, t1, t2, -⟩ := Tr.build_eq a.size a.toList (by omega) (by simp)
      have e2 : t.list = a.toList := t2.trans (List.take_of_length_le (by simp))
      refine ⟨(a.size, some t), ⟨rfl, t1, e2⟩, (Rep.nat _).prod (Rep.opt fun t' ht => ?_)⟩
      cases ht
      exact Rep.leaves t fun x m => h x (by rw [e2] at m; exact Array.mem_toList_iff.1 m)
  filter_upwards [hr, big_of a.size] with σ ⟨v, hv⟩ g
  exact ⟨v, fun n => ⟨(g.size.trans (word_le σ)), p, hp, hv n⟩⟩

/-- **A stopped job**: the machine that has halted with the result. -/
theorem Rep.later (lK : ℕ) {d : Corridor.Later α} (h : Rep A d.result) : Rep (fun σ => Ty.later σ lK (A σ)) d := by
  filter_upwards [h, big_of d.unpaid] with σ ⟨w, hw⟩ g
  exact ⟨_, fun _ => ⟨State.ret (pair w (V.int d.unpaid)) bot, 0, 0, d.unpaid, w, rfl, Stk.bot, Nat.zero_le _, rfl, hw _, rfl, Nat.zero_le _, g.lim⟩⟩

end RangeLIS.Machine.CubeFinal
