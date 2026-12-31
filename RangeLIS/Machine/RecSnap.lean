import RangeLIS.Machine.RecPut

/-!
# The snapshot of the corridor: build and query

`Snap` holds a block whose type depends on another field (its height), so `encode` cannot write its rules; they are here by hand, in the form that
`encode` gives them. Then the translator does the rest: `Alg.build`, `Alg.ask` and what they call.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
set_option compiler.extract_closed false

namespace RangeLIS.Machine

open V RangeLIS.Corridor.Alg

/-- A key is a pair of integers under another name; the instances do not see this. -/
instance {σ : Setting} : Free (α := Array RangeLIS.Key) (Ty.array σ (Ty.prod (Ty.int σ) (Ty.int σ))) := ⟨fun _ => rfl⟩
instance {σ : Setting} : Flat (α := Array RangeLIS.Key) (Ty.array σ (Ty.prod (Ty.int σ) (Ty.int σ))) :=
  inferInstanceAs (Flat (Ty.array σ (Ty.prod (Ty.int σ) (Ty.int σ))))

/-- A snapshot is stored as its five fields in nested pairs. -/
def Snap.R (σ : Setting) (n : ℕ) (s : Snap) (v : V) : Prop := ∃ v₀ v₁ v₂ v₃ v₄, v = pair v₀ (pair v₁ (pair v₂ (pair v₃ v₄))) ∧
  (Ty.nat σ).R n s.n v₀ ∧ (Ty.array σ (Ty.opt (Ty.int σ))).R n s.arr v₁ ∧ (Ty.array σ (Ty.prod (Ty.int σ) (Ty.int σ))).R n s.keys v₂ ∧
  (Ty.nat σ).R n s.j v₃ ∧ (blkTy σ (s.j + 1)).R n s.root v₄

@[cert_ty] def Snap.ty (σ : Setting) : Ty Snap := ⟨Snap.R σ, fun h ⟨v₀, v₁, v₂, v₃, v₄, e, h₀, h₁, h₂, h₃, h₄⟩ =>
  ⟨v₀, v₁, v₂, v₃, v₄, e, Ty.mono _ h h₀, Ty.mono _ h h₁, Ty.mono _ h h₂, Ty.mono _ h h₃, Ty.mono _ h h₄⟩, fun _ => 0⟩

variable {σ : Setting} {N K : ℕ} {ρ c c₀ c₁ c₂ c₃ c₄ : V} {q k₀ k₁ k₂ k₃ k₄ : ℕ} {s : Snap}

instance : Free (Snap.ty σ) := ⟨fun _ => rfl⟩
instance : Flat (Snap.ty σ) := ⟨fun ⟨v₀, v₁, v₂, v₃, v₄, e, h₀, h₁, h₂, h₃, h₄⟩ =>
  ⟨v₀, v₁, v₂, v₃, v₄, e, Flat.flat h₀, Flat.flat h₁, Flat.flat h₂, Flat.flat h₃, Flat.flat h₄⟩⟩

namespace Snap

@[cert] theorem mk_rule {n : ℕ} {arr : Array (Option ℤ)} {keys : Array RangeLIS.Key} {j : ℕ} {root : Blk (j + 1)}
    (h₀ : Cert σ N K ρ n c₀ (Ty.nat σ) k₀) (h₁ : Cert σ N K ρ arr c₁ (Ty.array σ (Ty.opt (Ty.int σ))) k₁)
    (h₂ : Cert σ N K ρ keys c₂ (Ty.array σ (Ty.prod (Ty.int σ) (Ty.int σ))) k₂) (h₃ : Cert σ N K ρ j c₃ (Ty.nat σ) k₃)
    (h₄ : Cert σ N K ρ root c₄ (blkTy σ (j + 1)) k₄) :
    Cert σ N K ρ (Snap.mk n arr keys j root) (both c₀ (both c₁ (both c₂ (both c₃ c₄)))) (Snap.ty σ) (k₀ + k₁ + k₂ + k₃ + k₄ + 12) := Cert.of_free fun hn => by
  obtain ⟨v₀, r₀, e₀⟩ := h₀.free hn
  obtain ⟨v₁, r₁, e₁⟩ := h₁.free hn
  obtain ⟨v₂, r₂, e₂⟩ := h₂.free hn
  obtain ⟨v₃, r₃, e₃⟩ := h₃.free hn
  obtain ⟨v₄, r₄, e₄⟩ := h₄.free hn
  exact ⟨_, ⟨v₀, v₁, v₂, v₃, v₄, rfl, r₀, r₁, r₂, r₃, r₄⟩, (e₀.both (e₁.both (e₂.both (e₃.both e₄)))).mono (by tb σ)⟩

@[cert] theorem n_rule (h : Cert σ N K ρ s c (Snap.ty σ) q) : Cert σ N K ρ s.n (seq c (path [false])) (Ty.nat σ) (q + 15) := Cert.of_free fun hn => by
  obtain ⟨_, ⟨v₀, v₁, v₂, v₃, v₄, rfl, h₀, h₁, h₂, h₃, h₄⟩, e⟩ := h.free hn
  exact ⟨_, h₀, (e.seq (Ev.path [false] _ rfl)).mono (by simp only [List.length_cons, List.length_nil]; tb σ)⟩

@[cert] theorem arr_rule (h : Cert σ N K ρ s c (Snap.ty σ) q) : Cert σ N K ρ s.arr (seq c (path [true, false])) (Ty.array σ (Ty.opt (Ty.int σ))) (q + 15) := Cert.of_free fun hn => by
  obtain ⟨_, ⟨v₀, v₁, v₂, v₃, v₄, rfl, h₀, h₁, h₂, h₃, h₄⟩, e⟩ := h.free hn
  exact ⟨_, h₁, (e.seq (Ev.path [true, false] _ rfl)).mono (by simp only [List.length_cons, List.length_nil]; tb σ)⟩

@[cert] theorem keys_rule (h : Cert σ N K ρ s c (Snap.ty σ) q) : Cert σ N K ρ s.keys (seq c (path [true, true, false])) (Ty.array σ (Ty.prod (Ty.int σ) (Ty.int σ))) (q + 15) := Cert.of_free fun hn => by
  obtain ⟨_, ⟨v₀, v₁, v₂, v₃, v₄, rfl, h₀, h₁, h₂, h₃, h₄⟩, e⟩ := h.free hn
  exact ⟨_, h₂, (e.seq (Ev.path [true, true, false] _ rfl)).mono (by simp only [List.length_cons, List.length_nil]; tb σ)⟩

@[cert] theorem j_rule (h : Cert σ N K ρ s c (Snap.ty σ) q) : Cert σ N K ρ s.j (seq c (path [true, true, true, false])) (Ty.nat σ) (q + 15) := Cert.of_free fun hn => by
  obtain ⟨_, ⟨v₀, v₁, v₂, v₃, v₄, rfl, h₀, h₁, h₂, h₃, h₄⟩, e⟩ := h.free hn
  exact ⟨_, h₃, (e.seq (Ev.path [true, true, true, false] _ rfl)).mono (by simp only [List.length_cons, List.length_nil]; tb σ)⟩

@[cert] theorem root_rule (h : Cert σ N K ρ s c (Snap.ty σ) q) : Cert σ N K ρ s.root (seq c (path [true, true, true, true])) (blkTy σ (s.j + 1)) (q + 15) := Cert.of_free fun hn => by
  obtain ⟨_, ⟨v₀, v₁, v₂, v₃, v₄, rfl, h₀, h₁, h₂, h₃, h₄⟩, e⟩ := h.free hn
  exact ⟨_, h₄, (e.seq (Ev.path [true, true, true, true] _ rfl)).mono (by simp only [List.length_cons, List.length_nil]; tb σ)⟩

end Snap

end RangeLIS.Machine

auto RangeLIS.Corridor.Alg.buildK
auto RangeLIS.Corridor.Alg.build
auto RangeLIS.Corridor.Alg.edited
auto RangeLIS.Corridor.Alg.rootPair
auto RangeLIS.Corridor.Alg.ask
