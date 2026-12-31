import Tests.Short.WholeRun

/-! The native program of the whole test. -/
def main (args : List String) : IO Unit := RangeLIS.Short.Whole.main' args
