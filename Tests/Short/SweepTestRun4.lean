import Tests.Short.SweepTest

/-! Test runs (see `SweepTest.lean`).  Wrong: rectangles and profiles, number of rectangles, sweep desks, cold desks, inputs; then: questions, questions to layers, cases with more than one rectangle, flags, boxes, cases without a change. -/

#eval RangeLIS.Short.SweepTest.run 1 3 60 7
#eval RangeLIS.Short.SweepTest.run 1 5 12 8
#eval RangeLIS.Short.SweepTest.run 1 3 6 10 true -- the mutant: a divider profile without the first point; must be wrong
