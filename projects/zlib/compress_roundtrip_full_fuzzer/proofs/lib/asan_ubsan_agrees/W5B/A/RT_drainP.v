(* w5b-carry (          ): A/RT_drainP.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (          section 2):                  , NEW: drain_stmt_p's twin of drain_ok.
   Cut by                    from RT_drain_xfer.v                                  and RT_drain_fin.v                                  (            's fj1 texts). *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmkeep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmtK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.R_sizeclass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_glue_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_m2s.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_thread.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_poison.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_depot_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_quar_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qrec_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qput.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qrecycle.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qdorec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qcbrec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cdealloc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_trans.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freelift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_geo0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_led.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_start.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_geo.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_ldefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_istmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_art4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_loop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_itemp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_batch.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_xfer.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_rhead.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestmt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_fsb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbmiss OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_fsbr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_fin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Ltac2 kr_t_RT_drain_fin () := "I47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells8cells_atC45stdpp9bitvector;definitions;bv_unsignedI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem8bytes_atK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC47Corelib4Init5Peano2ltC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem3mrdC46Stdlib5Lists4List9nth_errorC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells:cells_sizeK47Corelib4Init9Datatypes6option02C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5CellsBcells_bytes_lengthC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem2waI47Corelib4Init5Logic3and00C56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07K47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees6Common8PropExec7seg_romK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega7Formula01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem;wa_unsignedK47Corelib4Init5Logic3and01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<find_segmentC4ELinuxProcessSemantics?LinuxProcessSem<MemImageType<seg_writableC4ELinuxProcessSemantics?LinuxProcessSem<MemImageType9seg_bytesC4ELinuxProcessSemantics?LinuxProcessSem<MemImageType8seg_baseC56Stdlib6ZArith6BinInt1Z4of_NC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z4to_NC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics?segment_byte_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem5wr_atC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC47Corelib4Init5Logic3notC46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega5Tauto8GFormula05C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees4ZL2W8RtImageA9rta_psegsK47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes3nat00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01C56Stdlib6ZArith4Znat5Nat2Z6inj_ltK46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive03I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell00I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state5batchC46Stdlib5Lists4List2hdC46Stdlib5Lists4List8nil_consC46Stdlib7Sorting;Permutation>Permutation_inC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs5dl_m0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs6dl_uspC45stdpp9bitvector;definitions7Z_to_bvC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs6dl_Σ0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state3layC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state3l_TC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A:R_qrecycle:qrec_frameK47Corelib7Numbers7BinNums1Z03C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A6R_qput:qput_frameC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state4liveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state6framesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_iface7rt_presC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_defs6rt_wfPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs6dl_sigC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_istmt5dl_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs6dl_PMcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_iface9fdfs_onlyC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS:mat_stableC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state7l_ACEILC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs5dl_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A7RT_geo06geo_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs5dl_gpC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs5dl_r7C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs5dl_r8C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs5dl_r9C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs6dl_s10C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs6dl_s11c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A<RT_drain_fin7dr_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_loop7dl_numsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state4l_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A<R_cache_defs5SB_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A;R_quar_defs3r24I47Corelib4Init9Datatypes4prod00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state6creditC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state2qlC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_loop:geo_of_wfPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state9layout_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state7regs_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state7live_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state6sec_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_defs8quar_wfPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state3depC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state5fs_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state5l_DNBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state5l_SSBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state9budget_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_loop:hqb_of_wfPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state2prC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state4r_stC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state6p_abegI47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state2qgC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState<unsigned_litK46Stdlib9micromega5Tauto8GFormula03C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs4dl_RC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs5dl_r0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs5dl_r1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs5dl_r2C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs5dl_r3C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs5dl_r4C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs5dl_r5C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs5dl_r6C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3mkRC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs4dl_FC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState6ret_pcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs5dl_fcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState2MSC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs7dl_goneC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A;R_glue_defs:qcache_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A<RT_freestate4ARTcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs9wmono_outK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_iface=client_staticC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_iface7in_liveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_iface9in_fframeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_iface@in_fframe_shadowI47Corelib4Init5Logic2or00C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses9and_morphK47Corelib4Init5Logic2or01c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A<RT_drain_finArw_cells_agree_nwC47Corelib5Lists7ListDef3mapC46Stdlib5Lists4List4lastC47Corelib4Init9Datatypes3sndC46Stdlib5Lists4List:fold_rightC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A;R_glue_defs6qchainC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A:R_qrecycle=qrec_ret_postC35stdpp7tactics<f_equal_helpC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A:R_qrecycle=qrec_ret_specC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec8evt_monoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState;ret_pc_evenC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_loop6dl_evtC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5munchK47Corelib5Lists7ListDef6Forall01K47Corelib5Lists7ListDef6Forall02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_art48artc_stkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_art4:client_stkC46Stdlib9micromega;ZifyClasses8or_morphK46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula01C46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5FrameBrw_cells_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A6R_qput=qput_ret_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A6R_qput;qput_C_specC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_iface4ASTAI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8ShapeAlg8realizes00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_iface8rt_allowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_iface4ARTMC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A6RT_rep5ART_AC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_defs:rt_wfP_nilC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A<RT_freestate5c_ARTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_itemp<rt_pres_monoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_itemp=rt_pres_transC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS:AST_conseqK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS7cps_seqC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_itemp=cps_pointwiseC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS3cpsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state7ca_initC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state7dep_invC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_defs9rt_countPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A<R_depot_defs3d_nC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A<R_depot_defs5d_totC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A<R_depot_defs8depot_okK46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3stkC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec3evtK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5wmonoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A6RT_rep3RTAI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state4rtsA00I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state7layoutA00I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state4ckst00K:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state4ckst04C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8R_thread3tpAC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3ivlC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_iface:USTACK_TOPC46Stdlib9micromega8ZifyInst7Inj_Z_ZC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_iface8SEGTOP_AI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_istmt=item_sec_stmtC47Corelib5Lists7ListDef3nthC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state7qent_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state6qbytesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_defs5qallPI47Corelib4Init5Peano2le00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_defs6qentsPC46Stdlib5Lists4List8flat_mapC46Stdlib5Lists4List2InC47Corelib5Lists7ListDef5skipnC46Stdlib5Lists4List=Forall_forallC46Stdlib5Lists4List;in_flat_mapC46Stdlib5Lists4List:in_app_iffK47Corelib4Init5Logic2or02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_itemp>skipn_nth_consC47Corelib4Init5Logic5proj1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state3secC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state6s_quarC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state3s_nC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs4dl_QC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_istmt9item_postC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7rz_sizeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_itemp<item_prim_okC46Stdlib5Lists4List<In_nth_errorC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_istmt9item_stmtI35stdpp4base5NoDup00K:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state4ckst03C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state4s_mbI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state5secst00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A;RT_sys_stmtAfixed_commit_nodeI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs3dlp00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state6QMAX_LC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state6QMAX_GC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state8rt_eagerC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state2awC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state5l_al0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state:allow_mainC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state9rtA_allowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A6RT_rep6ARTM_AC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS3ASTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_freeE7artm_eqC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A;RT_freestmt6rt_wfxC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state8rt_countC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A;R_quar_defs6qbytesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_xfer6xr_geoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_xfer4xms0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_start<rt_wfP_startC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_rhead7rh_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_rhead6rr_evtc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A<RT_drain_fin9dd_switchC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_rhead8rh_entryK:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs3dlp01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A;RT_freestmt8quar_wfxC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state5qentsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state2caC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state4r_flC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass8MaxCountC56Stdlib6ZArith6BinInt1Z6to_natC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state6reg_wfC47Corelib4Init5Logic5proj2C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_defs5set_qC46Stdlib7Sorting;PermutationDPermutation_app_commC47Corelib4Init5Logic9False_indc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A<RT_drain_fin7item_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_batch8batch_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_istmt:batch_stmtC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs6dl_finC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A<RT_drain_rec4dl_EC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A<RT_drain_rec9dl_from_EC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame:wmono_reflC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_ldefs=wmono_out_nilC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_iface7aclientC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS:cps_conseqc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A<RT_drain_fin:rec_from_RC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_loop9dl_cps_exC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A:R_qrecycle5rec_rC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A:R_qrecycle5rec_xC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A>RT_drain_start4QMINC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow3SHBK47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic5False00K:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state4ckst01I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state5regst00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A8RT_state4reg0K47Corelib4Init5Logic4True01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A:R_qrecycle<qdorec_entryC46Stdlib6ZArith:ZArith_dec;Z_le_gt_decC56Stdlib6ZArith6BinInt1Z2gtI47Corelib4Init6Specif7sumbool00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_xfer6dfinalC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_xfer:drain_xferC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A=RT_drain_xfer5dpostc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5A1A<RT_drain_fin9drain_recK46Stdlib9micromega=RingMicromega3Op206".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** *                         (          section 2): the drain from Put's OTHER return point,        .

    Put's two return points run the same test on the local cache's byte count (cell 24(s1)) against
    max_cache_size (s6 =         ):
                                                                                                 
    When the cache holds more than s6 bytes, both reach the SAME state at         (the Drain call) in two steps.
                's drain_ok (RT_drain_fin) starts at         (RT_drain_xfer.xms0).  Its two evt heads, xfer_evt
    and rr_evt, end at Put's return (       ) and at Recycle's entry (qdorec_entry).  Here they move to        :
    - [dpz_back]: by step determinism (RiscvSemantics.step is a function), an evt from         whose post holds at neither        
      nor         is an evt from the common state at        ;
    - [dpz_fwd]: two forward steps from         reach that state;
    - drain_xfer_p / drain_rec_p / drain_ok_p (below): drain_xfer / drain_rec / drain_ok with xms0 -> xms0_p and
      each evt head moved by [xms0_rebase]; word for word otherwise (cut by                   ). *)

From LinuxProcessSemantics.Riscv Require DecodeC.

Lemma dpz_mstep_r : forall ms a b, Exec.mstep asegs ms a -> a = b -> Exec.mstep asegs ms b.
Proof. intros ms a b H E. rewrite <- E. exact H. Qed.

Lemma dpz_evt_back : forall (P : machine_state -> Prop) ms ms1, Exec.mstep asegs ms ms1 -> ~ P ms ->
  evt asegs P ms -> evt asegs P ms1.
Proof.
  intros P ms ms1 S NP (x & H & HP). revert S NP. destruct H as [y|y y1 y2 S1 H1]; intros S NP.
  - exfalso. exact (NP HP).
  - (* step determinism: [Exec.mstep] is [RiscvSemantics.step segs ms = MachineOk ms'] *)
    destruct S1 as (_ & E1). destruct S as (_ & E2). rewrite E1 in E2. injection E2 as <-.
    exists y2. exact (conj H1 HP).
Qed.

(** one machine step as an [Exec.mstep] fact: the first branch of Lib/StepFast's step_core_old *)
Local Ltac dpz_mstep :=
  unfold Exec.mstep;
  lazymatch goal with
  | |- _ /\ RiscvSemantics.step ?segs (MS ?R ?F (Z_to_bv 64 ?pc) ?fc ?rv ?m ?ro) = _ =>
    let fw := eval vm_compute in (fetch_word segs (Z_to_bv 64 pc)) in
    lazymatch fw with
    | Some ?w =>
      let d := eval vm_compute in (DecodeC.decode_any w) in
      lazymatch d with
      | Some (?i, ?sz) =>
        split; [reflexivity|];
        rewrite (step_gen segs R F (Z_to_bv 64 pc) fc rv m ro w i sz) by (vm_compute; reflexivity);
        exec_pre i; exec_cbv; simp_is_x0; simp_regs; vnorm_for i; try solve_load; try solve_store;
        reflexivity
      end
    end
  end.

Local Ltac dpz_close :=
  repeat match goal with |- context [if ?b then _ else _] => replace b with true by (symmetry; solve_cond_u); cbv iota end;
  first [ reflexivity
        | match goal with |- ?g => idtac "DPZ-CLOSE-GOAL:" g end; fail 1 ].

Section DPZ.
Variables (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
  (F : bvmap 5 word) (fc : bv 32) (m : mem) (c bytes : Z) (x0 x1 x2 : word).
Hypothesis QC : rw_cells asegs m c [C8 x0; C8 x1; C8 x2; C8 (Z_to_bv 64 bytes)].
Hypothesis HB : 0x100000 < bytes < 9223372036854775808.

Definition dpz_at (pc : Z) (v : word) : machine_state :=
  MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 c) v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 0x100000) s7 s8 s9 s10
          s11 t3 t4 t5 t6) F (Z_to_bv 64 pc) fc None m (seg_rom asegs).

(**         ->        : the load, then bgeu not taken *)
Lemma dpz_fwd : forall Q, evt asegs Q (dpz_at 0x3a29c (Z_to_bv 64 bytes)) -> evt asegs Q (dpz_at 0x3a294 a0).
Proof using QC HB.
  intros Q K. unfold dpz_at in *. zstep. zstep. ifF. exact K.
Qed.

(**         ->         ->        : the load, then bltu taken, as two single steps *)
Lemma dpz_s1 : Exec.mstep asegs (dpz_at 0x3a378 a0) (dpz_at 0x3a37c (Z_to_bv 64 bytes)).
Proof using QC.
  unfold dpz_at. eapply dpz_mstep_r; [dpz_mstep | dpz_close].
Qed.

Lemma dpz_s2 : Exec.mstep asegs (dpz_at 0x3a37c (Z_to_bv 64 bytes)) (dpz_at 0x3a29c (Z_to_bv 64 bytes)).
Proof using HB.
  unfold dpz_at. eapply dpz_mstep_r; [dpz_mstep | dpz_close].
Qed.

Lemma dpz_back : forall P : machine_state -> Prop,
  (forall ms, P ms -> ms_pc ms <> Z_to_bv 64 0x3a378 /\ ms_pc ms <> Z_to_bv 64 0x3a37c) ->
  evt asegs P (dpz_at 0x3a378 a0) -> evt asegs P (dpz_at 0x3a29c (Z_to_bv 64 bytes)).
Proof using QC HB.
  intros P NP H.
  apply (dpz_evt_back P _ _ dpz_s2); [intros X; exact (proj2 (NP _ X) eq_refl)|].
  apply (dpz_evt_back P _ _ dpz_s1); [intros X; exact (proj1 (NP _ X) eq_refl)|].
  exact H.
Qed.

Lemma dpz_rebase : forall P : machine_state -> Prop,
  evt asegs P (dpz_at 0x3a378 a0) ->
  (forall ms, P ms -> ms_pc ms <> Z_to_bv 64 0x3a378 /\ ms_pc ms <> Z_to_bv 64 0x3a37c) ->
  evt asegs P (dpz_at 0x3a294 a0).
Proof using QC HB.
  intros P H NP. exact (dpz_fwd P (dpz_back P NP H)).
Qed.
End DPZ.

(** Put's state at its other return point (       ): RT_drain_xfer.xms0 with that pc *)
Definition xms0_p (Σ : rtsA) (ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (usp : Z) : machine_state :=
  MS (mkR ra0 (Z_to_bv 64 (usp + -2208)) gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 QUAR) (Z_to_bv 64 (l_T (lay Σ) + 80))
          a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 t3 t4 t5 t6)
     F (Z_to_bv 64 0x3a294) fc None m (seg_rom asegs).

Lemma xms0_rebase : forall (Σ : rtsA) (ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (usp : Z) (P : machine_state -> Prop),
  ARTc Σ m -> rt_wfx Σ -> 0x100000 < RT_state.qbytes (ql Σ) ->
  evt asegs P (xms0 Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m usp) ->
  (forall ms, P ms -> ms_pc ms <> Z_to_bv 64 0x3a378 /\ ms_pc ms <> Z_to_bv 64 0x3a37c) ->
  evt asegs P (xms0_p Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m usp).
Proof.
  intros Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m usp P HA HW HBY H NP.
  pose proof (xq_cells Σ m HA) as (QT & _).
  pose proof (xr_bytes Σ HW HBY) as HB.
  assert (HB' : 0x100000 < R_quar_defs.qbytes (ql Σ) < 9223372036854775808) by (clear - HB; lia).
  exact (dpz_rebase ra0 (Z_to_bv 64 (usp + -2208)) gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 QUAR) a0 a1 a2 a3 a4 a5 a6 a7
           s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (l_T (lay Σ) + 80) (R_quar_defs.qbytes (ql Σ)) _ _ _
           (proj1 QT) HB' P H NP).
Qed.

(** a drain head's post (dpost / rh_post) pins its pc away from         and         *)
Local Ltac dpz_np :=
  let ms := fresh "ms" in let X := fresh "X" in let E := fresh "E" in
  intros ms X; cbv beta delta [dpost rh_post] in X;
  repeat lazymatch type of X with
    | @ex _ _ => destruct X as [? X]
    | _ /\ _ => destruct X as [X _]
    end;
  subst ms; cbv [ms_pc rh_entry];
  split; intros E; apply (f_equal bv_unsigned) in E; vm_compute in E; discriminate E.

(** ** drain_xfer at         (RT_drain_xfer.drain_xfer) *)
Theorem drain_xfer_p : forall (Σ : rtsA) (PMc : Model -> Prop) (ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11
         t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo usp : Z) (w0 w1 w2 w3 w4 w5 s6 : word),
  vmkeep_stable PMc -> mat_stable PMc ->
  ARTc Σ m -> rt_wfx Σ -> rt_count Σ -> 0x100000 < RT_state.qbytes (ql Σ) ->
  qput_frame m (usp + -2208) (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 0x57aa0) w0 w1 w2 w3 w4 w5 s6 ->
  stk asegs m lo (usp + -2208) -> l_ACEIL (lay Σ) <= lo -> lo + 0x4000 <= usp + -2208 -> usp <= 2 ^ 47 ->
  mem_inv asegs m ->
  R_quar_defs.qbytes (qg Σ ++ ql Σ) <= 0x10000000 ->
  cps asegs (ASTA RTA Σ PMc (eq (xms0_p Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m usp)))
    (dfinal Σ PMc gp s7 s8 s9 s10 s11 w0 w1 w2 w3 w4 w5 s6 fc lo usp m).
Proof.
  intros Σ PMc ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo usp w0 w1 w2 w3 w4 w5 s6
    FDO MST HA HW HC HBY FR ST HLO HLO2 HSP MI HBYg.
  intros TT cf Hc0 Hk.
  pose proof (xms0_rebase Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m usp _ HA HW HBY (xfer_evt Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo usp
                w0 w1 w2 w3 w4 w5 s6 HA HW HC HBY FR ST HLO HLO2 HSP MI HBYg)) as W1.
  lazymatch type of W1 with ?NPT -> _ => assert (NP : NPT) by dpz_np; specialize (W1 NP); clear NP end.
  lazymatch type of W1 with evt asegs _ ?X => assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (fl_ASTA_mat_stable Σ PMc MST) W1') Hc0).
  intros c1 Hc1. apply Hk. exists (set_q Σ [] (qg Σ ++ ql Σ)).
  split; [|split; [reflexivity | split; [reflexivity | split; reflexivity]]].
  unfold ASTA. eapply AST_conseq; [exact Hc1| |].
  - intros ms P. exact P.
  - intros mo (HM & HP). split; [|exact HP]. cbn [ARTM RTA]. apply (artm_eq Σ); [reflexivity | reflexivity | reflexivity | exact HM].
Qed.

(** ** drain_rec at         (RT_drain_fin.drain_rec) *)
Theorem drain_rec_p : fixed_commit_nodeK -> (forall p, dl_ok p -> item_sec_stmt p) ->
  forall (Σ : rtsA) (PMc : Model -> Prop) (ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo usp : Z) (w0 w1 w2 w3 w4 w5 s6 : word),
  vmkeep_stable PMc -> mat_stable PMc ->
  ARTc Σ m -> rt_wfx Σ -> rt_count Σ -> 0x100000 < RT_state.qbytes (ql Σ) ->
  qput_frame m (usp + -2208) (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 0x57aa0) w0 w1 w2 w3 w4 w5 s6 ->
  stk asegs m lo (usp + -2208) -> l_ACEIL (lay Σ) <= lo -> lo + 0x4000 <= usp + -2208 -> usp <= 2 ^ 47 ->
  mem_inv asegs m ->
  0x10000000 < R_quar_defs.qbytes (qg Σ ++ ql Σ) ->
  cps asegs (ASTA RTA Σ PMc (eq (xms0_p Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m usp)))
    (dr_post Σ PMc gp s7 s8 s9 s10 s11 w0 w1 w2 w3 w4 w5 s6 fc lo usp m).
Proof.
  intros FC ISEC Σ PMc ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo usp w0 w1 w2 w3 w4 w5 s6
    FDO MST HA HW HC HBY FR ST HLO HLO2 HSP MI HBYr.
  pose proof (xr_geo Σ HW) as (HG & _).
  pose proof (rt_wfP_start Σ HW HC) as HWP1.
  eapply (cps_seq asegs).
  { eapply (dl_evt Σ PMc _ _ MST). intros ms <-.
    refine (xms0_rebase Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m usp _ HA HW HBY (rr_evt Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo usp w0 w1 w2 w3 w4 w5 s6
             HA HW HC HBY FR ST HLO HLO2 HSP MI HBYr) _). dpz_np. }
  eapply (cps_seq asegs); [exact (dd_switch Σ (set_q Σ [] (rec_r (qg Σ ++ ql Σ) QMIN)) PMc _ eq_refl eq_refl eq_refl eq_refl)|].
  apply cps_pointwise.
  intros ms (t0' & t1' & t2' & s0' & s1' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & t3' & t4' & t5' & t6' & m3 & -> & A3 & QR3 & QF3 & PF3
             & ST3 & MI3 & WM3 & RP3 & FK3).
  pose (p := mkDLP Σ m3 usp lo PMc gp s10 s11 F fc s0' s1' s2' s3' s4' s5 (Z_to_bv 64 0x100000) s7 s8 s9).
  assert (HOK : dl_ok p) by (split; [exact FDO|]; split; [exact MST|]; split; [exact HLO|]; split; [exact HLO2|]; split; [exact HSP | exact HG]).
  assert (Einit : ca_init Σ = true).
  { destruct (ca_init Σ) eqn:E; [reflexivity|]. exfalso.
    pose proof HW as (_ & HR & _ & _ & (_ & _ & Q4 & _) & _). pose proof (proj2 (proj2 (proj2 (proj2 (proj2 HR)))) E 24) as E24.
    destruct (qg Σ ++ ql Σ) as [|b0 bs] eqn:EG.
    - cbn in HBYr. lia.
    - assert (Hb0 : In b0 (ql Σ ++ qg Σ)) by (apply (Permutation_in _ (Permutation_app_comm (qg Σ) (ql Σ))); rewrite EG; left; reflexivity).
      destruct (proj1 (Forall_forall _ _) Q4 b0 Hb0) as (ib & Hib & _). rewrite E24 in Hib. destruct ib; discriminate. }
  assert (HS1 : dl_sig p (set_q Σ [] (rec_r (qg Σ ++ ql Σ) QMIN))) by (repeat split; [exact Einit]).
  pose proof (item_ok FC ISEC p HOK) as ITEM. pose proof (batch_ok p FC HOK) as BATCH.
  eapply (cps_seq asegs).
  { eapply (cps_conseq asegs); [exact (dl_from_E p HOK ITEM BATCH _ (rec_x (qg Σ ++ ql Σ) QMIN) HWP1 HS1) | | intros cf Hcf; exact Hcf].
    intros cf Hcf. unfold ASTA in *. eapply AST_conseq; [exact Hcf | | intros mo X; exact X].
    intros ms E. rewrite <- E. exists t0', t1', t2', a4', a5', a6', a7', t3', t4', t5', t6', m3. split; [reflexivity|].
    split; [exact A3|]. split; [exact QR3|]. split; [exact ST3|]. split; [exact MI3|].
    split; [exists []; split; [exact (wmono_out_nil m3 m3 (wmono_refl asegs m3))
                              | split; [constructor | exact (RT_drain_fsb.dl_fsbk_init p)]]|].
    intros a _. reflexivity. }
  apply dl_cps_ex. intros Σ' (HWP' & HS').
  exact (rec_from_R p HOK Σ' m s2 s3 s4 w0 w1 w2 w3 w4 w5 s6 QF3 PF3 RP3 WM3 FK3 HWP' HS').
Qed.

(** ** drain_ok at         (RT_drain_fin.drain_ok) *)
Theorem drain_ok_p : fixed_commit_nodeK -> (forall p, dl_ok p -> item_sec_stmt p) ->
  forall (Σ : rtsA) (PMc : Model -> Prop) (ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo usp : Z) (w0 w1 w2 w3 w4 w5 s6 : word),
  vmkeep_stable PMc -> mat_stable PMc ->
  ARTc Σ m -> rt_wfx Σ -> rt_count Σ -> 0x100000 < RT_state.qbytes (ql Σ) ->
  qput_frame m (usp + -2208) (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 0x57aa0) w0 w1 w2 w3 w4 w5 s6 ->
  stk asegs m lo (usp + -2208) -> l_ACEIL (lay Σ) <= lo -> lo + 0x4000 <= usp + -2208 -> usp <= 2 ^ 47 ->
  mem_inv asegs m ->
  cps asegs (ASTA RTA Σ PMc (eq (xms0_p Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m usp)))
    (dr_post Σ PMc gp s7 s8 s9 s10 s11 w0 w1 w2 w3 w4 w5 s6 fc lo usp m).
Proof.
  intros FC ISEC Σ PMc ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo usp w0 w1 w2 w3 w4 w5 s6
    FDO MST HA HW HC HBY FR ST HLO HLO2 HSP MI.
  destruct (Z_le_gt_dec (R_quar_defs.qbytes (qg Σ ++ ql Σ)) 0x10000000) as [Hx|Hr].
  - eapply (cps_conseq asegs);
      [exact (drain_xfer_p Σ PMc ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo usp
                w0 w1 w2 w3 w4 w5 s6 FDO MST HA HW HC HBY FR ST HLO HLO2 HSP MI Hx) | intros cf X; exact X |].
    intros cf (Σ' & Hcf & E1 & E2 & E3 & E4). exists Σ'. split; [|exact (conj E1 (conj E2 (conj E3 E4)))].
    unfold ASTA in *. eapply AST_conseq; [exact Hcf | | intros mo X; exact X].
    intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & m' & -> & X1 & X2 & WMx & X4 & X5 & FKx).
    exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', m'.
    split; [reflexivity | exact (conj X1 (conj X2 (conj X4 (conj X5
                                   (fsb_run_of_keep _ m m' WMx (eq_rect _ (fun L => fsb_keep L m m') FKx _ E3))))))].
  - exact (drain_rec_p FC ISEC Σ PMc ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo usp
             w0 w1 w2 w3 w4 w5 s6 FDO MST HA HW HC HBY FR ST HLO HLO2 HSP MI ltac:(lia)).
Qed.
