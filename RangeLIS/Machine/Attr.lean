import Lean

/-! Rules for the translator (`Tactic.lean`): theorems whose conclusion is a `Cert`, and the types that it knows. -/

register_label_attr cert
register_label_attr cert_ty

/-- Equations `f x = …` that are translated in place of the definition of `f`. -/
register_label_attr cert_eqn
