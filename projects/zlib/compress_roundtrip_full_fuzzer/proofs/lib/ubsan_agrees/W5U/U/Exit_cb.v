(* w5u-carry (       ): U/Exit_cb.v, source md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* reloc-w5rtu                                  *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Arr Bytes ITree Nodes Decode SysStep RegsEquiv Image MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio Driver.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Layout.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.F_atexit.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Stdio_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.F_stdio_write.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.F_stdout_write.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.F_stdio_exit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import StoreFast.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Ltac2 kr_t_Exit_cb () := "C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Monad5implMC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U;Stdio_iface:implM_rdsoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U<F_stdio_exit?implM_post_evt'C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5StdioAstdout_exit_flushC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U>F_stdout_writeDstdout_writefn_proofC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells4cell01K47Corelib4Init9Datatypes4list01C45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells4cell02c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Exit_cb<adp_cells_cbK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells4cell04C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Step8rw_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U4Exit;stdout_fileI47Corelib4Init5Logic2eq00C45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame3mkRK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib6MState2MSK47Corelib7Numbers7BinNums1Z02C45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Stdio9so_activeC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Stdio6so_bufC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Stdio8so_firstC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Stdio9so_lbf_nlC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U6Layout:file_cellsK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Stdio8to_bytesI47Corelib4Init5Logic2ex00K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells4cell05K47Corelib4Init5Logic2eq01K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Nodes4node07C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Monad4msysK47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Monad1MC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Stdio>stdout_writefnC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Monad4mretI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame5munchC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame:wmono_reflC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame9stk_carveC45stdpp9bitvector;definitions9bv_signedC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem3le8C45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec9b_addsextC56Stdlib6ZArith6BinInt1Z9add_assocC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast@sf_store8_directC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Step7zhandleC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Tac5dfactC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells5csizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3TacAstore_lb_of_boundC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3TacAstore_ub_of_boundC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Step5zsizeC46Stdlib9micromega;ZifyClasses6eq_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Tac4zsepC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Tac:zsep_storeI47Corelib4Init5Logic2or00C47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame6insideC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Tac4zinsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Tac:zins_storeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib9StoreFast=munch_write_nC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Step4ztgtC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec6v_addiC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast8sf_congTC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem4sx32C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem3le4C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem@sext_extract_le4C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Step@rw_cells_read_atC45stdpp9bitvector;definitions8bv_swrapK46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr06C56Stdlib6ZArith6BinInt1Z3oppC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib7SysStep=swrap32_smallC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib6MState<unsigned_litC35stdpp7tactics<f_equal_helpC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec7v_auipcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec7b_auipcK4ELinuxProcessSemantics5Riscv5Instr5instr02C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepK4ELinuxProcessSemantics5Riscv5Instr5instr0DK4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics5Riscv3Sem4execC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib6MState:interp_effC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib6MState;lift_resultC4ELinuxProcessSemantics5Riscv3Sem5is_x0C4ELinuxProcessSemantics5Riscv3Sem7reg_getC4ELinuxProcessSemantics5Riscv3Sem;amo_alignedK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC47Corelib4Init9Datatypes4negbK4ELinuxProcessSemantics5Riscv3Sem3eff06K4ELinuxProcessSemantics5Riscv3Sem3eff01K4ELinuxProcessSemantics5Riscv3Sem3eff07C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem2waC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib6MState8step_genK47Corelib4Init5Logic3and01K4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3eqbC46Stdlib4Bool4Bool>negb_false_iffC47Corelib4Init5Logic5proj2K4ELinuxProcessSemantics5Riscv5Instr5instr0EC4ELinuxProcessSemantics5Riscv3Sem5low32K4ELinuxProcessSemantics5Riscv3Sem3eff08C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4StepDrw_cells_store_ok_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Step>store_bytes_4'I47Corelib4Init5Logic3and00C46Stdlib9micromega;ZifyClasses7rew_iffC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec7v_addiwC4ELinuxProcessSemantics5Riscv3Sem5alu32C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec7w_addiwK4ELinuxProcessSemantics5Riscv5Instr5instr0;C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib7ZBridgeBinr64_unsigned_litC56Stdlib6ZArith6BinInt1Z6eqb_eqK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC56Stdlib6ZArith6BinInt1Z7add_0_rK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast:sf_transMRC47Corelib5Lists7ListDef6firstnC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem3sxbC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3MemAsext_extract_byteK4ELinuxProcessSemantics5Riscv5Instr5instr06C45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andC45stdpp9bitvector;definitions5bv_eqC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib6MState6ret_pcC47Corelib4Init5Logic6eq_indK4ELinuxProcessSemantics5Riscv5Instr5instr04C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast6sf_ad4K4ELinuxProcessSemantics5Riscv5Instr5instr07C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltsC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec6v_slliC4ELinuxProcessSemantics5Riscv7Prelude4zextC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec8alu_slliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec5v_addC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0:K47Corelib4Init9Datatypes4prod01C47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem3zxbC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3MemAzext_extract_byteC46Stdlib4Bool4Bool=negb_true_iffC46Stdlib5Lists4List:length_mapC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z7testbitC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C47Corelib4Init5Logic7f_equalC56Stdlib6ZArith6BinInt1Z9land_specC56Stdlib6ZArith6BinInt1Z6bits_0C56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00C47Corelib4Init9Datatypes4andbC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib4Bool4Bool<andb_false_rC56Stdlib6ZArith6BinInt1Z=pow2_bits_eqbC56Stdlib6ZArith6BinInt1Z9bits_inj'C56Stdlib6ZArith6BinInt1Z6ltb_ltC47Corelib4Init5Logic5proj1K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula01K46Stdlib9micromega5Tauto8GFormula0:C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U;Stdio_ifaceCstdout_writefn_postC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem8bytes_atC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U<F_stdio_exitBCB_prefix_bytes_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem<bytes_at_nilC46Stdlib9micromega;ZifyClasses5mkrelK47Corelib4Init5Logic2or01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U;Stdio_iface8so_afterC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U;Stdio_iface<stdout_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U6Layout9ssp_cellsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Tac4zdisC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame7outsideC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame;wmono_transC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U;Stdio_iface6wfn_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U;Stdio_iface6lbf_ofC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells8cell_updC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame;stk_releaseC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Exec8evt_doneC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib9LiaTuning9zify_doneK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib6MState;ret_pc_evenC56Stdlib6ZArith6BinInt1Z6ltb_geC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Monad9implM_retC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U=F_stdio_write;bv_eqb_reflC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Exec8evt_stepC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Monad9implM_evtC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Nodes7at_nodeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib6Decode8dec_exitC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5ITree4nretC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib6MState5MSsvcK47Corelib4Init5Logic2or02C4ELinuxProcessSemantics5Riscv7Prelude4tgetC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_regsK45stdpp9bitvector;definitions2bv01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Nodes4aregC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib7SysStep9evt_ecallC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Monad9implM_sysC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Monad:implM_bindC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame3stkC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec6Prelim7zlengthC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame5wmonoC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula08C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Exec3evtK46Stdlib9micromega7EnvRing5PExpr03K4ELinuxProcessSemantics5Riscv5Instr5instr08C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C47Corelib5Lists7ListDef5skipnC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4StepArw_cells_cb_splitC47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells;cb_split_okC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells8cb_splitC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4StepDmem_inv_store_cbytesC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Step>rw_cells_writeC46Stdlib9micromega;ZifyClasses9and_morphK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Tac@rw_cells_frame_sK46Stdlib9micromega5Tauto8GFormula05C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib9StoreFast;stk_write_nC45stdpp9bitvector;definitions:bv_extractC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast<sf_load_goalC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Step=wa_of_Z_to_bvC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast=sf_store_goalC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast?sf_load8_directK46Stdlib9micromega5Tauto8GFormula07C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3TacDrw_cells_transport_sC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFastAsf_store8_direct0K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast:sf_evt_memC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4ZL2W8RtImageU9rtu_psegsI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells4cell00K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes9Empty_set00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Exit_cb<cb_exit_progC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U8F_atexit6RIN_CBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U8F_atexit8RATX_FINC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U8F_atexit9RATX_LOCKC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U8F_atexit9RATX_HEADC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U8F_atexit7RATX_A0I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I47Corelib4Init9Datatypes4unit00C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes3nat00C46Stdlib9micromega5Tauto5eKindK46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op201K4ELinuxProcessSemantics5Riscv5Instr5aluop01I4ELinuxProcessSemantics5Riscv5Instr5instr00K4ELinuxProcessSemantics5Riscv5Instr5msize04I4ELinuxProcessSemantics5Riscv3Sem4core00K47Corelib4Init5Logic4True01K47Corelib4Init9Datatypes3nat01C4ELinuxProcessSemantics5Riscv3Sem2w0K47Corelib7Numbers7BinNums1N01K4ELinuxProcessSemantics5Riscv5Instr5msize03K46Stdlib9micromega=RingMicromega3Op205K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Stdio9stdout_st00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U;Stdio_ifaceBSTDOUT_WRITE_DEPTHI47Corelib4Init5Logic4True00C56Stdlib6ZArith4Znat5Nat2Z8inj_succK47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U8F_atexit:RLIBC_HEADc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Exit_cb<RGOT_STDOUTPc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Exit_cb8RSTDOUTPc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Exit_cb<EXITCB_DEPTHC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U8F_atexit:RINIT_FLAGC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U8F_atexit<RATX_BUILTINC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U8F_atexit6R_CALLC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U8F_atexit;R_AEF_GUARDc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Exit_cb?AEF_EXIT_STATUSI47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init5Logic5False00K4ELinuxProcessSemantics5Riscv5Instr6awidth01I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00I4ELinuxProcessSemantics5Riscv3Sem3eff00I47Corelib7Numbers7BinNums1N00I47Corelib7Numbers7BinNums8positive00K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02C4ELinuxProcessSemantics5Riscv3Sem2w1K4ELinuxProcessSemantics5Riscv5Instr5msize01K4ELinuxProcessSemantics5Riscv5Instr;branch_cond04K4ELinuxProcessSemantics5Riscv5Instr5aluop03K4ELinuxProcessSemantics5Riscv5Instr;branch_cond03K46Stdlib9micromega5Tauto4kind02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U6Layout7got_sspC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U6Layout9ssp_guardK47Corelib4Init9Datatypes:comparison02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5ITree4respc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Exit_cb:at_exit_cbc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Exit_cb<exit_cb_specc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Exit_cb?exit_cb_from_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Monad5mbind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(* w5u-carry: usegs is the header's Local Notation (the round trip's UBSan image) *)

Definition ALLOCINJ_EXIT_STATUS : Z := 77.

Definition RGOT_STDOUTP : Z := (symaddr (Symbols.Ubsan.Sec.s_got + 0x50)%Z).
Definition RSTDOUTP : Z := (symaddr Symbols.Ubsan.s_stdout).
Definition R_FFLUSH : Z := (symaddr Symbols.Ubsan.s_fflush).
Definition R__EXIT : Z := (symaddr Symbols.Ubsan.s__exit).

Definition EXITCB_DEPTH : Z := 256.

Definition adp_cells_cb (m : mem) : Prop :=
     rw_cells usegs m RINIT_FLAG [C1 (Z_to_bv 8 1)]
  /\ rw_cells usegs m RIN_CB [C1 (Z_to_bv 8 1)]
  /\ rw_cells usegs m RATX_FIN [C1 (Z_to_bv 8 0)]
  /\ rw_cells usegs m RATX_LOCK [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 1)]
  /\ rw_cells usegs m RATX_HEAD [C8 (Z_to_bv 64 RATX_BUILTIN); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 R_CALL)]
  /\ rw_cells usegs m RATX_A0 [C8 (Z_to_bv 64 R_ALLOCINJ_GUARD)].

Section ExitCb.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis get_set : forall s so, get_so (set_so so s) = so.
  Hypothesis set_set : forall s so so', set_so so' (set_so so s) = set_so so' s.

  Definition cb_exit_prog : M St Empty_set :=
    stdout_exit_flush get_so set_so ;;; msys (NExit ALLOCINJ_EXIT_STATUS) dec_exit.

  Lemma exit_cb_spec : forall (s : St) (Q : Empty_set -> St -> machine_state -> Prop)
      ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (code t : Z) (td0 td1 td2 td3 guard : word)
      (cdt thr sec : byte) (tm1 : word),
    stk usegs m lo (bv_unsigned sp) ->
    rw_cells usegs m RTD [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)] ->
    rw_cells usegs m (symaddr Symbols.Ubsan.s_exit_exit_lock) [C4 z64] ->
    adp_cells_cb m ->
    rw_cells usegs m RLIBC_HEAD [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    rw_cells usegs m RGOT_STDOUTP [C8 (Z_to_bv 64 RSTDOUTP)] ->
    rw_cells usegs m RSTDOUTP [C8 (Z_to_bv 64 RSTDOUT)] ->
    stdout_file m (get_so s) ->
    rw_cells usegs m (symaddr (Symbols.Ubsan.Sec.s_got + 0x88)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___stack_chk_guard))] -> rw_cells usegs m (symaddr Symbols.Ubsan.s___stack_chk_guard) [C8 guard] ->
    mem_inv usegs m ->
    tp = Z_to_bv 64 RTP -> a0 = Z_to_bv 64 code ->
    (0 < t < 4194304)%Z -> (lo <= bv_unsigned sp - EXITCB_DEPTH)%Z -> (0x40000 <= lo)%Z ->
    implM usegs cb_exit_prog s Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_exit)) fc None m (seg_rom usegs)).
Proof using St get_so set_so get_set set_set.
    intros until tm1. intros ST TDa EXL ATX LCH GSO PSO SOF GG GU MI -> -> Ht LO LOLO.
    destruct ATX as (AL & ACB & AFIN & ALCK & AHD & AA0).
    unfold RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0, RATX_BUILTIN, R_CALL, R_ALLOCINJ_GUARD, RLIBC_HEAD,
           RGOT_STDOUTP, RSTDOUTP, EXITCB_DEPTH in *.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    destruct SOF as (flags & mode & tail & bufbytes & FC & FL72 & BUF & BUFP & BUFL & INACT).
    unfold file_cells in FC.
    remember (get_so s) as so eqn:ESO.
    unfold cb_exit_prog.
    eapply (implM_bind usegs _ _ s
              (fun _ s' ms' => exists ra' gp' x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m',
                 ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp' (Z_to_bv 64 RTP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                          F (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_oft_exit_guard + 0x28)%Z)) fc None m' (seg_rom usegs)
                 /\ stk usegs m' lo (bv_unsigned sp + -80) /\ mem_inv usegs m')).
    -
      unfold stdout_exit_flush. apply (implM_rdso get_so). rewrite <- ESO.
      eapply (implM_evt usegs). 2:{ intros ms' H; exact H. } cbv beta.
      pose proof (munch_refl [(bv_unsigned sp - 256, bv_unsigned sp); ((symaddr Symbols.Ubsan.s_exit_exit_lock), (symaddr (Symbols.Ubsan.Sec.s_bss + 0x1043c)%Z)); ((symaddr Symbols.Ubsan.s_finished_atexit), (symaddr Symbols.Ubsan.s_builtin)); (RSTDOUT, RSTDOUT + 232)]%Z m) as MU.
      pose proof (wmono_refl usegs m) as WM.

      carve_frame 16%nat ST.
      do 6 lstep.
      replace (sx32 (Z_to_bv 64 t)) with (Z_to_bv 64 t)
        by (unfold sx32; f_equal; rewrite unsigned_lit by lia; symmetry; apply swrap32_small; lia).
      lstep. lstep.
      amo_step. replace (sx32 z64) with z64 by (vm_compute; reflexivity).
      lstep. if_false. amo_step. lstep. if_false.
      lstep. change (bv_swrap 32 (0 + 0)) with 0%Z.
      lstep. if_cases K; zify_cond K; [exfalso; lia|]. clear K. lstep. if_true.
      lstep. lstep.

      carve_frame 48%nat ST.
      xsteps_to (symaddr Symbols.Ubsan.s___lock)%Z. xstep. xstep. xstep.
      xsteps_to (symaddr Symbols.Ubsan.s_oft_exit_guard)%Z.
      xsteps_to (symaddr (Symbols.Ubsan.s_oft_exit_guard + 0x10)%Z)%Z.
      carve_frame 16%nat ST.
      xsteps_to (symaddr Symbols.Ubsan.s_fflush)%Z.

      carve_frame 32%nat ST.
      xsteps_to (symaddr (Symbols.Ubsan.s_fflush_unlocked + 0x54)%Z)%Z.
      assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -112)) = bv_unsigned sp + -112) by (apply unsigned_lit; clear - RSP LO LOLO; lia).
      assert (LTB : length (to_bytes (so_buf so)) = length (so_buf so)) by (unfold to_bytes; apply length_map).
      assert (FL64 : Z.land (bv_unsigned flags) 64 = 0).
      { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
        destruct (Z.eq_dec i 6) as [->|NE].
        - pose proof (f_equal (fun z => Z.testbit z 6) FL72) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
          change (Z.testbit 64 6) with true in T |- *. change (Z.testbit 72 6) with true in T. exact T.
        - change 64 with (2^6). rewrite Z.pow2_bits_eqb by lia.
          destruct (Z.eqb_spec 6 i); [lia|]. apply Bool.andb_false_r. }

      step. step.
      destruct (0 <? zlength (so_buf so)) eqn:CF.
      +
        pose proof (proj1 (Z.ltb_lt _ _) CF) as CF'.
        assert (ACT : so_active so = true).
        { destruct (so_active so) eqn:E; [reflexivity|]. exfalso. rewrite (INACT eq_refl) in CF'. unfold zlength in CF'. cbn in CF'. clear - CF'. lia. }
        rewrite ACT in FC |- *.
        step. if_cases Hq; zify_cond Hq. 1:{ exfalso. unfold zlength in *. clear - Hq CF'. lia. }
        do 4 step. step.
        rewrite (ret_pc_even _) by (destruct (so_first so); cbn; lia).
        replace (Z_to_bv 64 (if so_first so then (symaddr Symbols.Ubsan.s___stdout_write) else (symaddr Symbols.Ubsan.s___stdio_write)) : word) with (Z_to_bv 64 (wfn_of (get_so s)) : word)
          by (rewrite <- ESO; reflexivity).
        apply evt_done.
        eapply implM_post_evt'.
        { eapply (stdout_writefn_proof get_so set_so get_set set_set) with (lo := lo) (S := 0) (s := []) (flags := flags) (mode := mode) (tail := tail) (canary := guard);
            [ rewrite <- ESO; exact ACT
            | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite <- ESO; exact FC
            | exact FL64
            | rewrite <- ESO; eapply CB_prefix_bytes_at; [exact BUF| rewrite LTB; exact BUFP]
            | rewrite <- ESO; exact BUFL
            | apply bytes_at_nil; clear; lia
            | reflexivity | reflexivity | reflexivity
            | rewrite ESP; exact ST | rewrite ESP; unfold STDOUT_WRITE_DEPTH; clear - LO; lia | exact LOLO
            | split; [exact GG | exact GU] | exact MI
            | unfold zlength; cbn; clear; lia | clear; lia | unfold zlength; cbn; clear; lia
            | left; reflexivity
            | left; reflexivity ]. }
        cbv beta. intros [] st2 ms2 PO2.
        destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
        rewrite ESP in MU2, ST2. unfold STDOUT_WRITE_DEPTH in MU2. rewrite <- ESO in FC2. try rewrite <- ESO.
        rewrite (ret_pc_even (symaddr (Symbols.Ubsan.s_fflush_unlocked + 0x74)%Z)) by (cbn; lia).
        transport_after_call usegs m1 m2 MU2 WM2.
        unfold stdout_cells, file_cells in FC2. cbn [so_buf so_after zlength length Z.of_nat] in FC2. rewrite Z.add_0_r in FC2.
        xsteps_to (symaddr (Symbols.Ubsan.s_fflush_unlocked + 0x108)%Z)%Z.
        xstep. xstep. xstep. xstep. xstep. xstep. xstep.
        release_frame FR2 ST2 (bv_unsigned sp + -80).
        apply evt_done. do 30 eexists. split; [ | split; [exact ST2 | exact MI2] ].
        reflexivity.
      +
        pose proof (proj1 (Z.ltb_ge _ _) CF) as CF'.
        assert (E0 : so_buf so = []).
        { destruct (so_buf so); [reflexivity|]. exfalso. unfold zlength in CF'. cbn [length] in CF'. clear - CF'. lia. }
        rewrite E0 in *. unfold zlength. cbn [length Z.of_nat]. rewrite Z.add_0_r.
        unfold zlength in FC. cbn [length Z.of_nat] in FC. rewrite Z.add_0_r in FC.
        step. if_refl.

        xsteps_to (symaddr (Symbols.Ubsan.s_fflush_unlocked + 0x108)%Z)%Z.
        xstep. xstep. xstep. xstep. xstep. xstep. xstep.
        release_frame FR2 ST (bv_unsigned sp + -80).
        apply evt_done. first [apply implM_ret | idtac]. apply evt_done.
        do 30 eexists. split; [ | split; [exact ST | exact MI] ].
        reflexivity.
    -
      cbv beta. intros [] s' ms' PO.
      destruct PO as (ra' & gp' & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20 & x21 & x22 &
                      x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & m' & -> & ST' & MI').
      pose proof (munch_refl [(bv_unsigned sp - 256, bv_unsigned sp)]%Z m') as MU'.
      pose proof (wmono_refl usegs m') as WM'.
      apply implM_sys.
      lstep. lstep.
      carve_frame 16%nat ST'.
      lstep. lstep. lstep. lstep. lstep.
      step_ecall.
      split; [ at_node_red; split; [right; reflexivity | reflexivity] | intros rsp a H; cbn in H; discriminate H ].
  Qed.
End ExitCb.

Definition at_exit_cb {St : Type} (get_so : St -> stdout_st) (s : St) (ms : machine_state) : Prop :=
  exists (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo code t : Z) (td0 td1 td2 td3 guard : word)
         (cdt thr sec : byte) (tm1 : word),
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_exit)) fc None m (seg_rom usegs)
    /\ stk usegs m lo (bv_unsigned sp)
    /\ rw_cells usegs m RTD [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)]
    /\ rw_cells usegs m (symaddr Symbols.Ubsan.s_exit_exit_lock) [C4 z64]
    /\ adp_cells_cb m
    /\ rw_cells usegs m RLIBC_HEAD [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1]
    /\ rw_cells usegs m RGOT_STDOUTP [C8 (Z_to_bv 64 RSTDOUTP)]
    /\ rw_cells usegs m RSTDOUTP [C8 (Z_to_bv 64 RSTDOUT)]
    /\ stdout_file m (get_so s)
    /\ rw_cells usegs m (symaddr (Symbols.Ubsan.Sec.s_got + 0x88)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___stack_chk_guard))] /\ rw_cells usegs m (symaddr Symbols.Ubsan.s___stack_chk_guard) [C8 guard]
    /\ mem_inv usegs m
    /\ tp = Z_to_bv 64 RTP /\ a0 = Z_to_bv 64 code
    /\ (0 < t < 4194304)%Z /\ (lo <= bv_unsigned sp - EXITCB_DEPTH)%Z /\ (0x40000 <= lo)%Z.

Lemma exit_cb_from_at {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St) :
  (forall s so, get_so (set_so so s) = so) -> (forall s so so', set_so so' (set_so so s) = set_so so' s) ->
  forall (s : St) (Q : Empty_set -> St -> machine_state -> Prop) ms,
    at_exit_cb get_so s ms -> implM usegs (cb_exit_prog get_so set_so) s Q ms.
Proof.
  intros GS SS s Q ms H.
  destruct H as (ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
                 s2 & s3 & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & code & t &
                 td0 & td1 & td2 & td3 & guard & cdt & thr & sec & tm1 & -> & H).
  destruct H as (ST & TD & EXL & ATX & LCH & GSO & PSO & SOF & GG & GU & MI & Htp & Ha0 & Ht & LO & LOLO).
  eapply (exit_cb_spec get_so set_so GS SS s Q);
    [exact ST | exact TD | exact EXL | exact ATX | exact LCH | exact GSO | exact PSO | exact SOF | exact GG | exact GU | exact MI
    | exact Htp | exact Ha0 | exact Ht | exact LO | exact LOLO].
Qed.

Lemma exit_cb_bind_from_at {St A : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St) (k : Empty_set -> M St A) :
  (forall s so, get_so (set_so so s) = so) -> (forall s so so', set_so so' (set_so so s) = set_so so' s) ->
  forall (s : St) (Q : A -> St -> machine_state -> Prop) ms,
    at_exit_cb get_so s ms -> implM usegs (mbind (cb_exit_prog get_so set_so) k) s Q ms.
Proof.
  intros GS SS s Q ms H.
  eapply implM_bind; [eapply (exit_cb_from_at get_so set_so GS SS s (fun _ _ _ => False)); exact H | intros [] ].
Qed.
