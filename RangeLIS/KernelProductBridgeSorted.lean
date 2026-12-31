module

public import RangeLIS.KernelProductBridge

/-!
# RangeLIS.KernelProductBridgeSorted

A part of a larger file of the development: only what the theorems and tests of this project use, `label_inj`,
`raw_labels_nodup`, `raw_mids`.
-/

@[expose] public section

namespace RangeLIS.KP

theorem label_inj {q i j u v : ℕ} (hi : i < q) (hj : j < q)
    (h : label q u i = label q v j) : i = j := by
  have hm := congrArg (fun x => x % (q + 1)) h
  simpa [label, Nat.add_mod, Nat.mod_eq_of_lt (show i < q+1 by omega),
    Nat.mod_eq_of_lt (show j < q+1 by omega)] using hm

theorem raw_labels_nodup (q : ℕ) (v : ℕ → ℕ) :
    ((raw q v).map Prod.fst).Nodup := by
  simp only [raw, List.map_map, Function.comp_def]
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj h
  exact label_inj (List.mem_range.mp hi) (List.mem_range.mp hj) h

theorem raw_mids (q : ℕ) (v : ℕ → ℕ) :
    (raw q v).filterMap Prod.snd = List.range q := by
  simp [raw, List.filterMap_map]

end RangeLIS.KP
