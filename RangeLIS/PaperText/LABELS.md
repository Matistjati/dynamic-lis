# From the papers to Lean

Generated. The labels are those in the sources of the papers; Lean names follow them. All names are in `RangeLIS.PaperText`.

* **Paper 1**: its numbered lemmas, theorems and corollaries, without the part on the lower bound, which has theorems of its own: see `README.md` of the project.
* **Paper 2**: only the lemmas that have their theorem in this folder. **†**: the label stands in paper 2 for another form of the statement, or for another one, and the theorem for that is in `RangeLIS/Short/` or `RangeLIS/Curve/`. `RangeLIS/Short/SHORT.md` has the complete list for paper 2.
* **No number**: a lemma of an earlier version of the text, for the older result with `n^(4/9)`, which the papers do not have any more.

| Paper 1 | Paper 2 | Label | Title | Lean theorems |
|---|---|---|---|---|
| 1.1 | – | `thm:cube` | Whole array | `thm_cube` (CCube.lean:68), `thm_cube_a` (CCubeText.lean:69), `thm_cube_a_coins` (CCoins.lean:51), `thm_cube_a_text` (CParams.lean:151), `thm_cube_counts` (CCountCube.lean:73), `thm_cube_program` (DBackCube.lean:74), `thm_cube_steps` (CTimeThm.lean:31), `thm_cube_steps_text` (CTimeText.lean:49), `thm_cube_text` (MWhole.lean:60), `thm_cube_uniform` (UniformCube.lean:195), `thm_cube_empty` (YGap.lean:44), `thm_cube_empty_small` (YGapSize.lean:43), `thm_cube_grow` (YGrow.lean:161), `thm_cube_grow_small` (YGrow.lean:81), `thm_cube_grow_uniform` (UniformGrowCube.lean:76), `thm_cube_list` (YGapList.lean:122), `thm_cube_list_small` (YGapListSize.lean:115), `thm_cube_list_uniform` (UniformList.lean:187), `thm_cube_ops` (YGapOps.lean:114), `thm_cube_single` (SweepCube.lean:103), `thm_cube_single_uniform` (SingleCube.lean:180) |
| 1.3 | – | `cor:line` | Ranges | `cor_line` (BMain.lean:111), `cor_line_half` (BMain.lean:130), `cor_line_half_uniform` (UniformLine.lean:184), `cor_line_uniform` (UniformLine.lean:172) |
| 1.4 | 1.1 † | `thm:main` | Ranges, precise form | `thm_main` (BMain.lean:56) |
| 1.5 | – | `thm:worst` | Ranges, worst-case assignments | `thm_worst` (BMain.lean:86) |
| 2.2 | 3.3 | `lem:transfer` |  | `lem_transfer_a` (ATransfer.lean:15), `lem_transfer_b` (ATransfer.lean:31), `lem_transfer_c` (ATransfer.lean:47) |
| 2.3 | 3.4 | `lem:winners` | Winners | `lem_winners` (AWinners.lean:31) |
| 2.4 | 3.5 | `lem:interval` | Interval | `lem_interval` (AWinners.lean:124) |
| 2.5 | – | `lem:switch` | Switch tree | `lem_switch_build` (ASwitch.lean:48), `lem_switch_column` (ASwitch.lean:60), `lem_switch_interval` (ASwitch.lean:77), `lem_switch_repair` (ASwitch.lean:106), `lem_switch_up_build` (ASwitchUp.lean:90), `lem_switch_up_column` (ASwitchUp.lean:147), `lem_switch_up_interval` (ASwitchUp.lean:101), `lem_switch_up_repair` (ASwitchUp.lean:183) |
| 2.6 | – | `lem:static` | Static range-LIS | `lem_static` (AStatic.lean:39), `lem_static_Y` (AStatic.lean:51), `lem_static_ranks` (AStatic.lean:157) |
| 3.1 | 3.6 | `lem:cut-split` | Split | `lem_cut_split` (CStaircases.lean:166) |
| 3.2 | – | `lem:kernel` | Kernel | `lem_kernel` (CKernelThm.lean:17) |
| 3.3 | 3.1 | `lem:cut-monge` | Monge | `lem_cut_monge` (CKernelThm.lean:181) |
| 3.4 | 3.7 | `lem:one-point` | One point | `lem_one_point` (COnePoint.lean:166) |
| 4.1 | – | `lem:profile-interval` |  | `lem_profile_interval` (CChain.lean:126) |
| 4.2 | – | `thm:block` | One block | `thm_block` (CBlock.lean:69) |
| 4.3 | – | `thm:sampling` | Sampling | `thm_sampling` (CSampling.lean:221) |
| 5.1 | – | `lem:windows` | Windows | `lem_windows` (CWindows.lean:175) |
| 5.3 | – | `lem:true-history` |  | `Cube.lem_true_history_background` (DBackTrue.lean:174), `lem_true_history` (CTrueHistory.lean:89), `lem_true_history_text` (CParams.lean:142) |
| 6.1 | – | `lem:rows` | Rows | `lem_rows` (CRows.lean:79) |
| 6.2 | – | `lem:probe` | Probe | `lem_probe` (CProbe.lean:201) |
| 7.1 | – | `lem:J` |  | `lem_J` (CLocal.lean:57) |
| 7.2 | – | `lem:bands` | Bands | `lem_bands` (CLocal.lean:181) |
| 7.3 | – | `lem:walk` | Walk | `lem_walk` (CWalk.lean:175) |
| 8.1 | 7.1 | `lem:static-scores` | Static scores | `Cube.Static.lem_static_scores_text` (MStaticRead.lean:95), `lem_static_scores` (DStatic.lean:90) |
| 8.2 | – | `lem:strip` | Strip | `lem_strip_all` (DStrip.lean:122), `lem_strip_count` (DStripCount.lean:83), `lem_strip_r0` (DStrip.lean:86), `lem_strip_r1` (DStrip.lean:100), `lem_strip_steps` (DStripSteps.lean:191) |
| 8.3 | – | `lem:switches` | Switches | `lem_switches_a` (DSwitch.lean:150), `lem_switches_b` (DSwitch.lean:195), `lem_switches_c1` (DSwitchEvent.lean:26), `lem_switches_c2` (DSwitchEvent.lean:48), `lem_switches_c3` (DSwitchEvent.lean:73) |
| 8.4 | – | `lem:strip-selector` | Selector of a strip | `lem_strip_selector_build` (DSelector.lean:87), `lem_strip_selector_count` (DSelPoint.lean:116), `lem_strip_selector_level` (DSelector.lean:177), `lem_strip_selector_point` (DSelPoint.lean:53), `lem_strip_selector_source` (DSelector.lean:132), `lem_strip_selector_steps` (DSelectorSteps.lean:28) |
| 8.5 | – | `lem:full` | Search with full columns | `lem_full` (DFullLayer.lean:79) |
| 8.6 | – | `lem:layer` |  | `lem_layer_i` (DLayer.lean:73), `lem_layer_ii` (DLayer.lean:39), `lem_layer_printed` (DLayerPrinted.lean:39), `lem_layer_steps` (DLayerSteps.lean:107), `lem_layer_time` (DLayer.lean:114) |
| 9.1 | – | `thm:cube-amortised` | Amortised version | `thm_cube_amortised` (CCube.lean:87), `thm_cube_amortised_program` (CPlanThm.lean:88), `thm_cube_amortised_text` (MWhole.lean:93), `thm_cube_amortised_uniform` (UniformCube.lean:231), `thm_cube_amortised_empty` (YGap.lean:64), `thm_cube_amortised_ops` (YGapOps.lean:159) |
| 10.1 | – | `lem:background` |  | `Background.lem_background` (DBackgroundProof.lean:203) |
| 10.2 | – | `thm:space` | Space | `thm_space` (DSpace.lean:35), `thm_space_uniform` (UniformSpace.lean:121), `thm_space_empty` (YGapSpace.lean:61), `thm_space_grow` (YGrowSpaceMain.lean:113), `thm_space_grow_uniform` (UniformGrowSpace.lean:225), `thm_space_list` (YGapSpaceList.lean:40), `thm_space_list_uniform` (UniformSpaceList.lean:28), `thm_space_single` (SweepSpace.lean:41), `thm_space_single_uniform` (SingleSpace.lean:119) |
| 12.1 | – | `lem:uncross` | Uncrossing | `lem_uncross` (AIndex.lean:93) |
| 12.2 | – | `lem:selector` | Selector | `lem_selector` (ASelector.lean:29), `lem_selector_candidates` (ASelector.lean:108), `lem_selector_reverse` (ASelector.lean:67), `lem_selector_rise` (ASelector.lean:120) |
| 12.3 | – | `lem:build` | Cost of the index | `lem_build` (ABuild.lean:223), `lem_build_index` (ABuild.lean:149) |
| 13.1 | – | `lem:one-edit` | One edit | `lem_one_edit_a` (AEdits.lean:85), `lem_one_edit_b` (AEdits.lean:111), `lem_one_edit_c` (AEdits.lean:125) |
| 13.3 | – | `lem:count` | Counting | `lem_count_a` (ACount.lean:21), `lem_count_b` (ACount.lean:34), `lem_count_c` (ACount.lean:51) |
| 14.1 | – | `lem:between` | Between | `lem_between_pairs` (ACertificate.lean:102), `lem_between_weights` (ACertificate.lean:90) |
| 14.2 | – | `lem:meet` |  | `lem_meet_pairs` (ACertificate.lean:135), `lem_meet_weights` (ACertificate.lean:148) |
| 14.3 | – | `lem:apart-feasible` |  | `lem_apart_feasible` (ACertificate.lean:163) |
| 14.4 | – | `lem:exchange` | Exchange | `lem_exchange_pairs` (ACertificateMain.lean:91), `lem_exchange_weights` (ACertificateMain.lean:66) |
| 14.5 | – | `thm:certificate` | Certificate | `thm_certificate_a` (ACertificateMain.lean:137), `thm_certificate_b` (ACertificateMain.lean:160) |
| 15.2 | – | `thm:contract` | Contract | `thm_contract_a` (BContract.lean:105), `thm_contract_b` (BContract.lean:122), `thm_contract_c` (BContract.lean:136), `thm_contract_d` (BContract.lean:167) |
| 15.3 | – | `lem:reqsel` | Request selector | `lem_reqsel` (BConv.lean:167) |
| 15.4 | – | `lem:monotone` |  | `lem_monotone_greatest` (BPaths.lean:29), `lem_monotone_least` (BPaths.lean:19) |
| 15.5 | – | `lem:split` |  | `lem_split` (BPaths.lean:40), `lem_split_exists` (BPaths.lean:46) |
| 15.7 | – | `lem:order` | Order | `lem_order` (BPaths.lean:103) |
| 15.8 | – | `lem:neighbour` | Neighbours | `lem_neighbour` (BPaths.lean:174) |
| 15.9 | – | `lem:step` | One step | `lem_step` (BStepMain.lean:151), `lem_step_runs` (BStepMain.lean:131) |
| 15.10 | – | `lem:back` | Paths | `lem_back` (BBack.lean:125), `lem_back_calls` (BBack.lean:144) |
| 16.1 | – | `lem:test` |  | `lem_test` (BScreen.lean:54) |
| 16.2 | – | `lem:screen` |  | `lem_screen` (BScreen.lean:66) |
| 17.1 | – | `lem:rounds` |  | `lem_rounds` (BRounds.lean:189) |
| 17.2 | – | `lem:conversion` |  | `lem_conversion` (BConv.lean:67) |
| 17.3 | – | `lem:gain-runs` |  | `lem_gain_runs` (BConv.lean:112) |
| 18.1 | – | `lem:recursion` |  | `lem_recursion_a` (BCost.lean:91), `lem_recursion_b` (BCost.lean:118), `lem_recursion_constants` (BCost.lean:152) |
| 18.2 | – | `lem:height` |  | `lem_height` (BPhi.lean:152) |
| 18.3 | – | `thm:snapshot` | One snapshot | `thm_snapshot` (BMain.lean:23) |
| 20.3 | – | `lem:gaps` |  | `XGap.lem_gaps` (XGapText.lean:127) |
| 20.4 | – | `cor:indel` |  | `XGap.cor_indel` (XGapLine.lean:83), `XGap.cor_indel_sized` (XGapSizeLine.lean:48), `XGap.cor_indel_uniform` (UniformIndel.lean:80) |
| 20.5 | – | `lem:sweeps` |  | `Sweep.lem_sweeps` (SweepText.lean:66) |
| 20.6 | – | `cor:single` |  | `Sweep.cor_single` (SweepLine.lean:89), `Sweep.cor_single_uniform` (SingleLine.lean:92) |
| A.1 | – | `lem:jump` |  | `lem_jump` (ATransfer.lean:77) |
| B.1 | – | `lem:product` |  | `Cube.Strip.lem_product` (NProduct.lean:111) |
| C.1 | – | `lem:grid` |  | `lem_grid` (AGrid.lean:106), `lem_grid_of` (MSide.lean:71), `lem_grid_quad` (MSide.lean:144) |
| C.2 | – | `lem:side` |  | `lem_side` (MSide.lean:241), `lem_side_a` (MSide.lean:176), `lem_side_b` (MSide.lean:197) |
| – | 4.1 | `lem:file` | File | `Below.TextFile.lem_file_T` (GFile.lean:24), `lem_file` (EFile.lean:164) |
| – | 5.1 | `lem:event-mask` |  | `lem_event_mask_a` (EEventMask.lean:80), `lem_event_mask_b` (EEventMask.lean:86), `lem_event_mask_c` (EEventMask.lean:93) |
| – | 5.2 | `lem:ends` | Ends | `Below.lem_ends_program` (IEnds.lean:76), `lem_ends` (EEnds.lean:80), `lem_ends_pieces` (EEnds.lean:157) |
| – | 5.3 | `lem:change` | Change of maxima | `lem_change` (EChange.lean:112) |
| – | 5.4 | `lem:shared` | Shared selector | `lem_shared` (ESharedMain.lean:82) |
| – | 6.2 † | `lem:terms` | Terms | `lem_terms_a` (ETerms.lean:154), `lem_terms_a_leaf` (ETermsD.lean:30), `lem_terms_b` (ETermsB.lean:82), `lem_terms_c` (ETermsD.lean:47), `lem_terms_d` (ETermsTime.lean:55), `lem_terms_d_event` (HSearch.lean:52), `lem_terms_d_heights` (HHeights.lean:37) |
| – | 7.2 | `lem:general` | Short transfers and legs | `Below.lem_general_a_full` (IGeneral.lean:34), `Below.lem_general_b_full` (ILegsFast.lean:69), `Below.lem_general_b_text` (IText.lean:34), `lem_general_a` (EGeneralMain.lean:100), `lem_general_a_time` (EGeneralTime.lean:93), `lem_general_b` (EGeneralMain.lean:113), `lem_general_b_time` (EGeneralTime.lean:134) |
| – | 10.1 | `lem:contact` | Contact | `lem_contact_a` (EContact.lean:123), `lem_contact_b` (EContact.lean:131), `lem_contact_c` (EContact.lean:143) |
| – | 10.2 | `lem:live` | Live maximum | `Below.lem_liveT` (JLive.lean:23), `lem_live` (ELiveTime.lean:130), `lem_live_ask` (ELive.lean:65), `lem_live_base` (ELiveBase.lean:92), `lem_live_change` (ELive.lean:127), `lem_live_start` (EStart.lean:102) |
| – | 14.1 † | `lem:artificial` |  | `Below.lem_artificial` (FArt.lean:47) |
| – | 16.3 † | `thm:below` | Ranges, both operations below $\sqrt n$ | `Below.All.thm_below_all` (LAll.lean:41), `Below.All.thm_below_lib` (LAll.lean:96), `Below.All.thm_below_text` (LFinal.lean:49), `Below.thm_below_program` (FWhole.lean:40), `thm_below` (EBelow.lean:77), `thm_below_coins` (EBelow.lean:139) |
| – | 17.1 | `lem:two-cells` |  | `XGap.lem_two_cells` (XGapText.lean:38) |
| – | – | `lem:bad-ranks` | Bad ranks | `Below.lem_bad_ranks` (FRanks.lean:165) |
| – | – | `lem:below-history` | All pairs | `Below.lem_below_history` (FHistoryMain.lean:63) |
| – | – | `lem:drops` |  | `Below.lem_drops` (FArt.lean:66) |
| – | – | `lem:eight` |  | `lem_eight_a` (EEight.lean:71), `lem_eight_b` (EEight.lean:120) |
| – | – | `lem:input-change` |  | `Below.lem_input_change` (FArt.lean:106) |
| – | – | `lem:meeting` | Meeting | `lem_meeting_a` (EMeeting.lean:37), `lem_meeting_b` (EMeeting.lean:101) |
| – | – | `lem:one-leg` | One leg | `lem_one_leg` (EOneLeg.lean:19) |
| – | – | `lem:one-level` |  | `Below.Trade.lem_one_level` (HOneLevel.lean:92), `Below.Trade.lem_one_level_leaf` (HOneLevel.lean:117) |
| – | – | `lem:one-pair` | One pair | `Below.lem_one_pair` (FOnePair.lean:116) |
| – | – | `lem:piece` | Small piece | `Below.lem_piece_c` (FPiece.lean:106), `Below.lem_piece_cT` (KTies.lean:151), `Below.lem_piece_d` (FPiece.lean:75), `Below.lem_piece_e` (FPiece.lean:64), `Below.lem_piece_f` (FPiece.lean:142), `Below.lem_piece_life` (HPieceLife.lean:119), `Below.lem_piece_numbers` (FSizes.lean:227), `Below.lem_piece_text` (KText.lean:65), `Below.lem_piece_time` (FPieceTime.lean:60), `Below.lem_piece_timeT` (KTime.lean:105) |
| – | – | `lem:replay` | Replay | `Below.lem_replay` (FReplayMain.lean:88), `Below.lem_replay_time` (FTimeLowMain.lean:114), `Below.lem_replay_time_sizes` (FTimeLowSizes.lean:15) |
| – | – | `lem:route` | Routes | `Below.lem_route` (FRouteMain.lean:185), `Below.lem_route_event` (FRouteMain.lean:198), `Below.lem_route_text` (HRouteSum.lean:119), `Below.lem_route_text_side` (HRouteSum.lean:136), `Below.lem_route_time` (FTimeMain.lean:78), `Below.lem_route_time_event` (FTimeTiling.lean:17), `Below.lem_route_time_tiling` (FTimeFit.lean:23) |
| – | – | `lem:route-inputs` |  | `Below.lem_route_inputs` (FRoute.lean:40) |
| – | – | `lem:sizes` |  | `Below.Trade.lem_sizes` (HSizes.lean:40) |
| – | – | `lem:ties` | Ties | `Below.lem_ties` (FUnion.lean:100), `Below.lem_ties_interval` (FUnion.lean:162) |
| – | – | `lem:tiling` | Division | `Below.lem_tiling` (FTilingMain.lean:119), `Below.lem_tiling_single` (FTilingMain.lean:168), `Below.lem_tiling_text` (HTilingMain.lean:156) |
| – | – | `lem:union` | Union | `Below.lem_union` (FUnion.lean:72) |
| – | – | `thm:trade` |  | `Below.Trade.thm_trade` (QFinal.lean:181), `Below.Trade.thm_trade_lib` (QFinal.lean:202), `Below.Trade.thm_trade_text` (QFinal.lean:203) |
