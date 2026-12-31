-- The statement
import RangeLIS.Machine.Statement
-- What the statement means
import RangeLIS.Machine.Facts
import RangeLIS.Machine.Safe
import RangeLIS.Machine.RunFacts
import RangeLIS.Machine.Addresses
import RangeLIS.Machine.Rename
import RangeLIS.Machine.Reuse
import RangeLIS.Machine.Locality
import RangeLIS.Machine.Problem
import RangeLIS.Machine.MustRead
import RangeLIS.Machine.Empty
-- The machine on trees, and certificates
import RangeLIS.Machine.Basic
import RangeLIS.Machine.Attr
import RangeLIS.Machine.Cert
import RangeLIS.Machine.Rules
import RangeLIS.Machine.Arith
import RangeLIS.Machine.Switch
-- The translator
import RangeLIS.Machine.TacBase
import RangeLIS.Machine.TacTypes
import RangeLIS.Machine.TacConst
import RangeLIS.Machine.TacTerm
import RangeLIS.Machine.Tactic
import RangeLIS.Machine.Args
import RangeLIS.Machine.Translate
import RangeLIS.Machine.Derive
import RangeLIS.Machine.Auto
-- Arrays, passes, logarithm, deferred work
import RangeLIS.Machine.Arr
import RangeLIS.Machine.ArrRules
import RangeLIS.Machine.Passes
import RangeLIS.Machine.PassSafe
import RangeLIS.Machine.Pairs
import RangeLIS.Machine.Log
import RangeLIS.Machine.Interp
import RangeLIS.Machine.Later
-- Functions with a count written by hand
import RangeLIS.Machine.HandPass
import RangeLIS.Machine.HandAnt
import RangeLIS.Machine.HandKer
-- The range-LIS structure
import RangeLIS.Machine.Body
import RangeLIS.Machine.Rec
import RangeLIS.Machine.TypeRec
import RangeLIS.Machine.RecPut
import RangeLIS.Machine.RecSnap
import RangeLIS.Machine.RecWorst
import RangeLIS.Machine.RecFinal
-- The numbers fit into words
import RangeLIS.Machine.SafeKer
import RangeLIS.Machine.SafeKerBuild
import RangeLIS.Machine.SafeKerSw
import RangeLIS.Machine.SafeBuildNum
import RangeLIS.Machine.SafeKerSnap
import RangeLIS.Machine.SafeBuild
import RangeLIS.Machine.SafeAssign
import RangeLIS.Machine.SafeTop
import RangeLIS.Machine.SafeAskSel
import RangeLIS.Machine.SafeAskConv
import RangeLIS.Machine.SafeAskPaths
import RangeLIS.Machine.SafeAskTest
import RangeLIS.Machine.SafeAskScreen
import RangeLIS.Machine.SafeAskPoints
import RangeLIS.Machine.SafeAskProf
import RangeLIS.Machine.SafeAskLeaf
import RangeLIS.Machine.SafeAskSweep
import RangeLIS.Machine.SafeAskNode
import RangeLIS.Machine.SafeAskPut
import RangeLIS.Machine.SafeAsk
import RangeLIS.Machine.SafeAskTop
-- From trees to the heap
import RangeLIS.Machine.HeapDefs
import RangeLIS.Machine.HeapMatch
import RangeLIS.Machine.HeapStep
import RangeLIS.Machine.HeapInv
import RangeLIS.Machine.HeapSpace
import RangeLIS.Machine.HeapRun
-- The run, and the theorem about time
import RangeLIS.Machine.FinalProg
import RangeLIS.Machine.FinalParts
import RangeLIS.Machine.FinalNum
import RangeLIS.Machine.FinalRun
import RangeLIS.Machine.FinalCore
import RangeLIS.Machine.FinalTime
import RangeLIS.Machine.FinalMainTime
-- Memory between two operations
import RangeLIS.Machine.SpaceReach
import RangeLIS.Machine.SpaceBox
import RangeLIS.Machine.SpaceLogic
import RangeLIS.Machine.SpaceAssign
import RangeLIS.Machine.SpaceTree
import RangeLIS.Machine.SpaceOp
import RangeLIS.Machine.SpaceKeep
import RangeLIS.Machine.SpaceNum
import RangeLIS.Machine.SpaceMain
import RangeLIS.Machine.SpaceOrder
-- The final theorem, with memory
import RangeLIS.Machine.FinalSpace
import RangeLIS.Machine.FinalMainSpace
import RangeLIS.Machine.SpaceFinal
import RangeLIS.Machine.FinalNumbers
-- The word RAM: machine, input, statement
import RangeLIS.Machine.Ram
import RangeLIS.Machine.RamIO
import RangeLIS.Machine.RamStatement
-- Its programs, and the arithmetic
import RangeLIS.Machine.RamCells
import RangeLIS.Machine.RamCode
import RangeLIS.Machine.RamProg
import RangeLIS.Machine.RamArith
import RangeLIS.Machine.RamPair
-- The heap machine as a program of the RAM, with reference counts
import RangeLIS.Machine.RcCount
import RangeLIS.Machine.RcReuse
import RangeLIS.Machine.RcOwn
import RangeLIS.Machine.RcOps
import RangeLIS.Machine.RcSpec
import RangeLIS.Machine.RcNew
import RangeLIS.Machine.RcProg
import RangeLIS.Machine.RcPrim
import RangeLIS.Machine.RcStep
import RangeLIS.Machine.RcRun
import RangeLIS.Machine.RcOp
import RangeLIS.Machine.RcTurn
import RangeLIS.Machine.RcBuild
import RangeLIS.Machine.HeapShare
import RangeLIS.Machine.RcImage
import RangeLIS.Machine.RcTable
import RangeLIS.Machine.RcTab
import RangeLIS.Machine.RcFill
import RangeLIS.Machine.RcMake
import RangeLIS.Machine.RcBoot
import RangeLIS.Machine.RcInput
import RangeLIS.Machine.RcStart
import RangeLIS.Machine.RcPlay
import RangeLIS.Machine.RcSize
import RangeLIS.Machine.RcMain
import RangeLIS.Machine.RcFinal
-- The final theorem on the word RAM
import RangeLIS.Machine.RamTable
import RangeLIS.Machine.RamMain
-- Translations that several programs use
import RangeLIS.Machine.Shared
-- More of the translator: functions as arguments, and free conditions
import RangeLIS.Machine.CubeHalf
import RangeLIS.Machine.FreeSafe
import RangeLIS.Machine.StripBits
-- More functions with a count written by hand
import RangeLIS.Machine.HandSearch
import RangeLIS.Machine.HandTree
import RangeLIS.Machine.HandProd
import RangeLIS.Machine.HandBounds
-- The block indices, translated once
import RangeLIS.Machine.BlocksTree
import RangeLIS.Machine.BlocksStore
import RangeLIS.Machine.BlocksSel
import RangeLIS.Machine.BlocksStrip
import RangeLIS.Machine.BlocksSnap
import RangeLIS.Machine.BlocksWave
import RangeLIS.Machine.BlocksLegs
import RangeLIS.Machine.BlocksFace
import RangeLIS.Machine.Blocks
import RangeLIS.Machine.BlocksOps
import RangeLIS.Machine.BlocksFree
-- Their numbers fit
import RangeLIS.Machine.BlocksSafeStore
import RangeLIS.Machine.BlocksRoom
import RangeLIS.Machine.BlocksSafeK5
import RangeLIS.Machine.BlocksSafeK5b
import RangeLIS.Machine.BlocksSafeK5c
import RangeLIS.Machine.BlocksSafeK6
import RangeLIS.Machine.BlocksSafeK6b
import RangeLIS.Machine.BlocksSafeK6c
import RangeLIS.Machine.BlocksSafeK6d
import RangeLIS.Machine.BlocksSafeK6e
import RangeLIS.Machine.BlocksSafeSnap
import RangeLIS.Machine.BlocksSafeWave
import RangeLIS.Machine.BlocksSafeLegs
import RangeLIS.Machine.BlocksSafePass
import RangeLIS.Machine.BlocksSafeToggle
import RangeLIS.Machine.BlocksSafeEvent
import RangeLIS.Machine.BlocksSafeK4
import RangeLIS.Machine.BlocksSafeK6f
import RangeLIS.Machine.BlocksSafeK6g
import RangeLIS.Machine.BlocksSafeK6h
import RangeLIS.Machine.BlocksSafeLegsBuild
import RangeLIS.Machine.BlocksSafeFrame
import RangeLIS.Machine.BlocksSafeK9leg
import RangeLIS.Machine.BlocksSafeK9event
import RangeLIS.Machine.BlocksSafeK9short
import RangeLIS.Machine.BlocksClaims
-- Examples on a real machine
import RangeLIS.Machine.BlocksTest
import RangeLIS.Machine.BlocksTestClaims
import RangeLIS.Machine.BlocksTestK4
import RangeLIS.Machine.BlocksTestK6
import RangeLIS.Machine.BlocksTestK5
import RangeLIS.Machine.BlocksTestK9short
import RangeLIS.Machine.BlocksTestStore
-- The program for the whole array, translated; the parameters that it computes
import RangeLIS.Machine.CubeTree
import RangeLIS.Machine.CubeOrder
import RangeLIS.Machine.CubeTypes
import RangeLIS.Machine.CubePrep
import RangeLIS.Machine.CubePrepSafe
import RangeLIS.Machine.CubeWidth
import RangeLIS.Machine.CubeTop
import RangeLIS.Machine.CubeMachine
-- On a good tape its jobs are cheap
import RangeLIS.Machine.CubeJobs
-- Its numbers fit: one block
import RangeLIS.Machine.CubeOwn
import RangeLIS.Machine.CubeSpot
import RangeLIS.Machine.CubeSafeNums
import RangeLIS.Machine.CubeSafeTree
import RangeLIS.Machine.CubeSafeRows
import RangeLIS.Machine.CubeSafeCut
import RangeLIS.Machine.CubeSafeLayer
import RangeLIS.Machine.CubeSafeLayerOps
import RangeLIS.Machine.CubeSafeLayerReal
import RangeLIS.Machine.CubeSafePart
import RangeLIS.Machine.CubeSafePartReal
import RangeLIS.Machine.CubeSafeTidy
import RangeLIS.Machine.CubeSafeTidyBlock
import RangeLIS.Machine.CubeSafeCalmTab
import RangeLIS.Machine.CubeSafeCalmGen
import RangeLIS.Machine.CubeSafeCalm
import RangeLIS.Machine.CubeSafeCalmFound
import RangeLIS.Machine.CubeSafeEventGen
import RangeLIS.Machine.CubeSafeEvent
-- Its numbers fit: the chain of blocks, and the outer structure
import RangeLIS.Machine.CubeSafeChain
import RangeLIS.Machine.CubeStartSafe
import RangeLIS.Machine.CubeSafeSlow
import RangeLIS.Machine.CubeSafeWalk
import RangeLIS.Machine.CubeSafeAssign
import RangeLIS.Machine.CubeFit
import RangeLIS.Machine.CubeSafeSpace
-- Its memory
import RangeLIS.Machine.CubeRoomRules
import RangeLIS.Machine.CubeRoomShape
import RangeLIS.Machine.CubeRoomDefs
import RangeLIS.Machine.CubeRoomProg
import RangeLIS.Machine.CubeRoomStep
import RangeLIS.Machine.CubeRoomKeep
import RangeLIS.Machine.CubeRoom
import RangeLIS.Machine.CubeRoomPlay
import RangeLIS.Machine.CubeRoomRun
import RangeLIS.Machine.CubeRoomReal
-- The second theorem
import RangeLIS.Machine.CubeFinalStmt
import RangeLIS.Machine.CubeFinalInit
import RangeLIS.Machine.CubeFinalProg
import RangeLIS.Machine.CubeFinalTape
import RangeLIS.Machine.CubeFinalLim
import RangeLIS.Machine.CubeFinalReal
import RangeLIS.Machine.CubeFinalRun
import RangeLIS.Machine.CubeFinal
import RangeLIS.Machine.CubeFinalFar
import RangeLIS.Machine.CubeFinalGround
import RangeLIS.Machine.CubeFinalJoin
import RangeLIS.Machine.CubeFinalWhole
-- More about its statement; its hypotheses can hold for the states that the program reaches
import RangeLIS.Machine.CubeFinalFacts
import RangeLIS.Machine.CubeFinalBig
import RangeLIS.Machine.CubeFinalEyes
import RangeLIS.Machine.CubeFinalKept
import RangeLIS.Machine.CubeFinalState
import RangeLIS.Machine.CubeFinalStep
-- The second theorem with its constant, and on the word RAM
import RangeLIS.Machine.CubeRoomNumbers
import RangeLIS.Machine.CubeFinalNumbers
import RangeLIS.Machine.RamStatementWhole
import RangeLIS.Machine.RamTableWhole
import RangeLIS.Machine.RamMainWhole
-- Examples, and why the conditions are as they are
import RangeLIS.Machine.CubeSafeSpot
import RangeLIS.Machine.CubeSafeTest
import RangeLIS.Machine.CubeSafeCalmTest
import RangeLIS.Machine.CubeSafeEventTest
import RangeLIS.Machine.CubeNever
import RangeLIS.Machine.CubeSafeNever
import RangeLIS.Machine.CubeSafeMakeNever
import RangeLIS.Machine.CubeVoid
-- The third theorem. A loop over a list that keeps nothing on the stack: program and memory
import RangeLIS.Machine.HandLoop
import RangeLIS.Machine.HandUnder
import RangeLIS.Machine.HandFrame
import RangeLIS.Machine.HandWords
import RangeLIS.Machine.HandReach
import RangeLIS.Machine.HandLoopWords
import RangeLIS.Machine.HandLoopSpace
import RangeLIS.Machine.HandLoopMain
-- The program for n^(4/9), translated: an epoch, and the loop over the phases of an assignment
import RangeLIS.Machine.BelowLayers
import RangeLIS.Machine.BelowLoop
import RangeLIS.Machine.HandPush
-- A job that is stopped, however expensive it is
import RangeLIS.Machine.BelowAbove
import RangeLIS.Machine.BelowStep
import RangeLIS.Machine.BelowRun
import RangeLIS.Machine.BelowFree
import RangeLIS.Machine.BelowStop
import RangeLIS.Machine.BelowGuard
import RangeLIS.Machine.BelowSetting
-- The frame around an epoch, how a state is stored, and the three operations
import RangeLIS.Machine.BelowTypes
import RangeLIS.Machine.BelowUp
import RangeLIS.Machine.BelowJobs
import RangeLIS.Machine.BelowWith
import RangeLIS.Machine.BelowTop
import RangeLIS.Machine.BelowTape
import RangeLIS.Machine.BelowFinal
-- Its memory, and the theorem from the conditions of the programs
import RangeLIS.Machine.BelowRoomRules
import RangeLIS.Machine.BelowRoomTree
import RangeLIS.Machine.BelowRoomHead
import RangeLIS.Machine.BelowRoomPush
import RangeLIS.Machine.BelowRoomTurn
import RangeLIS.Machine.BelowRoomFold
import RangeLIS.Machine.BelowRoomLoop
import RangeLIS.Machine.BelowRoomAssign
import RangeLIS.Machine.BelowRoomProg
import RangeLIS.Machine.BelowRoomStep
import RangeLIS.Machine.BelowRoomRun
import RangeLIS.Machine.BelowRoomInit
import RangeLIS.Machine.BelowRoomPlay
import RangeLIS.Machine.BelowRoomClaim
import RangeLIS.Machine.BelowRoomCost
import RangeLIS.Machine.BelowRoomNum
import RangeLIS.Machine.BelowRoom
import RangeLIS.Machine.BelowConst
import RangeLIS.Machine.BelowRoomSizes
import RangeLIS.Machine.BelowRoomWords
-- Its numbers fit: the place of an epoch, and its parts when they are new
import RangeLIS.Machine.BelowPlace
import RangeLIS.Machine.BelowStartPlace
import RangeLIS.Machine.BelowStartOwn
import RangeLIS.Machine.BelowStartTree
import RangeLIS.Machine.BelowStartStores
import RangeLIS.Machine.BelowStartSel
import RangeLIS.Machine.BelowStartTwo
import RangeLIS.Machine.BelowStartLayers
import RangeLIS.Machine.BelowStartMake
import RangeLIS.Machine.BelowStartPart
import RangeLIS.Machine.BelowStartPiece
import RangeLIS.Machine.BelowStartLeaf
-- Its numbers fit: what is read (indices, vectors, selectors)
import RangeLIS.Machine.BelowAskSpace
import RangeLIS.Machine.BelowAskKit
import RangeLIS.Machine.BelowAskRoot
import RangeLIS.Machine.BelowAskSel
import RangeLIS.Machine.BelowAskSeed
import RangeLIS.Machine.BelowSafeSetup
import RangeLIS.Machine.BelowSpaceOf
-- Its numbers fit: one maximum and its changes
import RangeLIS.Machine.BelowSafeDualStore
import RangeLIS.Machine.BelowSafeDualRows
import RangeLIS.Machine.BelowSafeDualEdit
import RangeLIS.Machine.BelowSafeDual
import RangeLIS.Machine.BelowSafeDualEvent
-- Its numbers fit: one name, a ticket, a wave, a query
import RangeLIS.Machine.BelowSafeCell
import RangeLIS.Machine.BelowSafeTermCtx
import RangeLIS.Machine.BelowSafeTerm
import RangeLIS.Machine.BelowAskView
import RangeLIS.Machine.BelowAskName
import RangeLIS.Machine.BelowSafeTicketEyes
import RangeLIS.Machine.BelowAskLeaf
import RangeLIS.Machine.BelowSafeTicket
import RangeLIS.Machine.BelowAskTop
-- Its numbers fit: one phase of an assignment, at every term
import RangeLIS.Machine.BelowReady
import RangeLIS.Machine.BelowStartKit
import RangeLIS.Machine.BelowRoute
import RangeLIS.Machine.BelowRouteTop
import RangeLIS.Machine.BelowSafeLowOwn
import RangeLIS.Machine.BelowSafeLowMask
import RangeLIS.Machine.BelowSafeLow
import RangeLIS.Machine.BelowSafeLowLeaf
import RangeLIS.Machine.BelowSafeLowKit
import RangeLIS.Machine.BelowEvent
-- Its numbers fit: a new epoch, the file, the frame
import RangeLIS.Machine.BelowStartRoute
import RangeLIS.Machine.BelowStartHigh
import RangeLIS.Machine.BelowStartTerm
import RangeLIS.Machine.BelowSafeRenew
import RangeLIS.Machine.BelowSafeEpoch
import RangeLIS.Machine.BelowStartEpoch
import RangeLIS.Machine.BelowSafeRenewEpoch
import RangeLIS.Machine.BelowFileGap
import RangeLIS.Machine.BelowFileStep
import RangeLIS.Machine.BelowJoinWide
import RangeLIS.Machine.BelowFileWide
import RangeLIS.Machine.BelowFileBuild
import RangeLIS.Machine.BelowTurn
-- The third theorem on the machine with pairs
import RangeLIS.Machine.BelowJoinParts
import RangeLIS.Machine.BelowJoinStart
import RangeLIS.Machine.BelowJoin
-- The third theorem on the word RAM
import RangeLIS.Machine.RamStatementBelow
import RangeLIS.Machine.RamSame
import RangeLIS.Machine.RamMainBelow
import RangeLIS.Machine.RamBelowJoin
import RangeLIS.Machine.RamBelowNumbers
import RangeLIS.Machine.RamTableBelow
import RangeLIS.Machine.RamProgBelow
import RangeLIS.Machine.RamBelowPaper
-- For states that the program reaches: every number of the state can be stored, and every assignment works
import RangeLIS.Machine.BelowStoreBig
import RangeLIS.Machine.BelowStoreEyes
import RangeLIS.Machine.BelowStoreKept
import RangeLIS.Machine.BelowStoreTerm
import RangeLIS.Machine.BelowStoreState
import RangeLIS.Machine.BelowWork
import RangeLIS.Machine.BelowPossible
-- Examples on real machines, and why one condition is as it is
import RangeLIS.Machine.BelowRoomTest
import RangeLIS.Machine.BelowFileTest
import RangeLIS.Machine.BelowSpaceTest
import RangeLIS.Machine.BelowSafeTicketTest
import RangeLIS.Machine.BelowSafeDualTest
import RangeLIS.Machine.BelowSafeDualFalse

/-!
# All files of the machine theorems

Not imported by `RangeLIS.lean`: the translator is meta code, which `scripts/check.sh` refuses there. See `README.md` in this folder.
-/
