import RangeLIS.Machine.CubeOrder

/-!
# Why the domains of a result must not be empty: a certificate that says nothing

An operation that is given a function has in its type the arguments at which it calls this function (the domain of the function). If the translation of
another definition leaves such a domain open, the translator could take "nowhere" (`False`). This would be sound, but then the operation that calls the function has
an empty domain itself, so its certificate is about no input at all. `void` shows it for the table of ranks: with the domain `False` the search for a random layer
(`O2.row`, called in every build of a block) is only allowed for 0 repetitions. So the certificate of the preprocessing of `cubeSlow` would be empty for `R ≥ 1`.

Therefore `Translate.lean` (`closeResult`) takes: numbers of at most half a word, and everywhere for other types.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open DirectLIS

/-- With an empty domain for the table of ranks the certificate of `O2.row` is about `R = 0` only. -/
theorem void {σ : Setting} {M R : ℕ} {ω : Tape (Shared.Scale M) R} {k : Shared.Scale M}
    (h : C.DynLIS.CubeOuter.O2.row.Safe σ M R ω k R le_rfl (fun _ _ => False)) : R = 0 := by
  obtain ⟨Pre, h, H⟩ := h
  cases R with
  | zero => rfl
  | succ R => exact ((H k (R + 1) le_rfl h).2.2 R le_rfl rfl).elim

end RangeLIS.Machine
