(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (             ) *)
(* kreplay: replayed numerals moved to the unpatched link (zl14-ubsan-got2) *)
(* kreplay: replayed numerals moved to the unpatched link (zl14-ubsan-got) *)
(* kreplay: replayed numerals moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* kreplay: replayed numerals moved to the unpatched link (0004-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(* u2_text_fix_mu: image module and pc module moved to minigzip-ubsan (MU) *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (gu-mu) *)
(* kreplay (earlier pass, note): replayed numerals moved to the unpatched link *)
(* reloc_lits (earlier pass, note): moved to the unpatched link (gzio-ubsan5) *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Arr Bytes ITree Nodes Decode SysStep RegsEquiv Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim StrFun Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Str_tac InitMem Startup_glue.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import F_memset F_memcpy Startup_B Startup_A Startup_C Exit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Export Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Usegs.
(* u2_fix_libimage: t3k-ue-1's Lib.Image.usegs is GzU.Usegs.usegs here (k1r's Lib.Image has no usegs) *)
Ltac2 kr_t_Startup () := "C47Corelib4Init9Datatypes2IDC4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathI47Corelib5Lists7ListDef6Forall00C46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic6eq_indC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List6nth_okC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem7raw_lenC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem7pad_lenC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00C47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natI47Corelib4Init5Logic3and00C4ELinuxProcessSemantics?LinuxProcessSem3Run?total_arg_bytesC45stdpp9bitvector;definitions7Z_to_bvC46Stdlib5Lists4List2InC47Corelib4Init5Logic3notC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs5Namei>path_has_slashI47Corelib4Init5Logic2eq00C4ELinuxProcessSemantics?LinuxProcessSem2Fs8path_eqbC46Stdlib5Lists4List2tlC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P3Rnd6run_hwC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P3Rnd8run_drawC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem>raw_len_nonnegC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem;struct_sizeC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr05C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3mulC4ELinuxProcessSemantics?LinuxProcessSem;StackLayoutAbuild_stack_bytesC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMemHbuild_stack_bytes_lengthK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01I47Corelib7Numbers7BinNums1Z00K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs5Namei;dotdot_pathC79OSSVerify4zlib?minigzip_fuzzer6images5Ubsan1M5phdrsI46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4bool01C45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega7EnvRing5PExpr07C4ELinuxProcessSemantics?LinuxProcessSem5State<sp_window_loC4ELinuxProcessSemantics?LinuxProcessSem5State<sp_window_hiC4ELinuxProcessSemantics?LinuxProcessSem5State>stack_max_sizec99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1U7Startup=img_len_boundI47Corelib4Init5Logic4True00K46Stdlib9micromega=RingMicromega3Op201C4ELinuxProcessSemantics?LinuxProcessSem3Run>entry_page_topC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit6Common8PropExecLentry_page_top_within_windowC4ELinuxProcessSemantics?LinuxProcessSem3RunAentry_stack_imageC4ELinuxProcessSemantics?LinuxProcessSem3RunEentry_stack_image_topC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Mem4UTOPC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Nodes7at_nodeI:9OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5ITree3Exc3exc00C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5ITree5enodec99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1U7Startup7at_mainC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5ITree5epostC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib9RegsEquiv7init_msC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit6Common8PropExec8wrap_memI47Corelib4Init9Datatypes6option00C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem9init_noneC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem8init_stkC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem=init_mem_inv'C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem@init_stack_bytesC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem7init_wrC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem;init_piecesC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem4argcC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Mem3le8C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem9argv_ptrsC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Arr4u64sC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem9envp_ptrsC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem4envcC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem:auxv_wordsC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem8str_baseC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout?flatten_stringsC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem8env_baseC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem8rnd_addrC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout9ed_randomC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout?at_random_bytesC4ELinuxProcessSemantics5Riscv7Prelude;bvmap_emptyC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib6MState2MSC4ELinuxProcessSemantics?LinuxProcessSem3Run:valid_argvC4ELinuxProcessSemantics?LinuxProcessSem3Run@entry_stack_fitsK47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2ex00C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem@init_argv_stringC46Stdlib5Lists4List=Forall_forallC46Stdlib5Lists4List<nth_error_InC47Corelib4Init5Logic5proj1C45stdpp9bitvector;definitions5bv_eqC46Stdlib5Lists4List<In_nth_errorC46Stdlib5Lists4List9nth_errorC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem?envp_ptr_boundsC45stdpp9bitvector;definitions:bv_extractC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMemEat_random_bytes_splitC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Mem<bytes_at_appC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P3Rnd7run_rndC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P3Rnd6rnd_loK99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Cells4cell01K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P<Startup_glue:libc_cellsC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P<Startup_glue8td_cellsC47Corelib5Lists7ListDef6repeatC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Cells4cell04K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame:wmono_reflC45stdpp9bitvector;definitions9bv_signedC56Stdlib6ZArith6BinInt1Z6shiftlK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions9bv_concatK4ELinuxProcessSemantics5Riscv7Prelude4tree01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast8sf_congTC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit6Common8PropExec8alu_addiC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit6Common8PropExec6v_addiC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfC56Stdlib6ZArith6BinInt1Z7add_0_rC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit6Common8PropExec6v_andiC56Stdlib6ZArith6BinInt1Z4landC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit6Common8PropExec8alu_andiK4ELinuxProcessSemantics5Riscv5Instr5instr08K4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z6to_natC47Corelib4Init3Nat3addI47Corelib4Init5Peano2le00C56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Mem:length_le8C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Mem=bytes_at_readC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Mem2waC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib6MStateCZ_to_bv_bv_unsignedC47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Mem3le4C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Mem4sx32C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Mem@sext_extract_le4C45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast7sf_reflC56Stdlib6ZArith6BinInt1Z7sub_0_rC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit4Spec6StrFun?land_align_downC45stdpp9bitvector;definitions8bv_swrapK46Stdlib9micromega7EnvRing5PExpr06C56Stdlib6ZArith6BinInt1Z3oppC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib7SysStep=swrap32_smallC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib6MState<unsigned_litC35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast6sf_ad4C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame9stk_carveC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC56Stdlib6ZArith6BinInt1Z9add_assocC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4Step5zsizeC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Tac5dfactC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Cells8cell_updC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4Step4ztgtC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3TacAstore_lb_of_boundC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3TacAstore_ub_of_boundI47Corelib4Init5Logic2or00C46Stdlib9micromega;ZifyClasses8or_morphC46Stdlib9micromega;ZifyClasses6eq_iffC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib9LiaTuning9zify_doneC46Stdlib5Lists4List:length_appC47Corelib4Init3Nat3mulK46Stdlib9micromega:ZMicromega;ZArithProof03C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Arr;u64s_lengthC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4Step7zhandleC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Tac4zsepC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Tac:zsep_storeK99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Cells4cell02K99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Cells4cell05C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame6insideC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Tac4zinsC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Tac:zins_storeC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib9StoreFast=munch_write_nC47Corelib5Lists7ListDef6firstnC47Corelib4Init5Peano2ltC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem@argv_ptrs_lengthC46Stdlib5Lists4List>nth_error_app1C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P<Startup_glue9rd_u64s_gC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Mem8load_u64C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit6Common8PropExec6v_slliC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit6Common8PropExec8alu_slliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit6Common8PropExec5v_addC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0:C56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem9envp_addrC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Arr8u64s_appC46Stdlib5Lists4List9app_nil_rC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1U9Startup_B6auxv20C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem@envp_ptrs_lengthC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast:sf_transMRC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib7SysStep=stk_lo_nonnegC56Stdlib6ZArith6BinInt1Z4of_NC46Stdlib9micromega;ZifyClasses5mkrelC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1U9Startup_C>init_libc_postC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1U9Startup_C>init_libc_specC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib6MState6ret_pcC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P3Rnd8guard_ofC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P<Startup_glue9rtd_cellsK46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5FrameBbytes_at_transportC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Tac4zdisC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame7outsideC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame;munch_transC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame;wmono_transC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib6MState;ret_pc_evenK4ELinuxProcessSemantics5Riscv5Instr5instr02C47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame;stk_releaseC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Cells:cells_sizeC45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andK4ELinuxProcessSemantics5Riscv5Instr5instr04C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast@sf_store8_directK4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC56Stdlib6ZArith6BinInt1Z3ltbC46Stdlib4Bool4Bool>negb_false_iffC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Mem3zxbC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3MemAzext_extract_byteC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4Step@rw_cells_read_atC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Mem3le1C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4Step>store_bytes_1'K4ELinuxProcessSemantics5Riscv5Instr5instr07C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame?wr_at_transportC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1U6Layout:file_cellsC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P<Startup_glue<rw_cells_appC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem9auxv_addrC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P3Rnd8rr_guardC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1U4Exit;stdout_fileC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1U4Exit;stderr_fileC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit4Spec5Stdio9so_activeC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit4Spec5Stdio6so_bufC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit4Spec6Prelim7zlengthC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit4Spec5Stdio8so_firstC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit4Spec5Stdio9so_lbf_nlC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit4Spec5Stdio8to_bytesC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z6leb_leC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P<Startup_glue>impl_epost_evtC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib7SysStep=impl_from_evtC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5ITree4implK46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Mem5wr_atC46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega5Tauto8GFormula07K45stdpp9bitvector;definitions2bv01C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem:rw_bytes_bC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem?rw_cells_image0C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1P7InitMem?rw_cells_recastC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4Step8rw_cellsK46Stdlib9micromega=RingMicromega5Psatz04C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit6Common8PropExec7v_auipcC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit6Common8PropExec7b_auipcC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC47Corelib4Init9Datatypes3fstK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula06C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC47Corelib5Lists7ListDef5skipnK4ELinuxProcessSemantics5Riscv3Sem4core01C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4Exec3evtC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast?sf_load8_directC46Stdlib9micromega;ZifyClasses3injC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Cells;cb_split_okC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Cells8cb_splitC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4StepArw_cells_cb_splitC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4Step=wa_of_Z_to_bvC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Cells7cell_atC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4StepDrw_cells_store_ok_atC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast=sf_store_goalC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4StepDmem_inv_store_cbytesC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib4Step>rw_cells_writeC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib9StoreFastFbytes_at_write_other_nC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3Tac@rw_cells_frame_sC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib9StoreFast;stk_write_nC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib3TacDrw_cells_transport_sC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib8StepFast:sf_evt_memI99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Nodes4node00C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3GzU5Usegs5usegsC4ELinuxProcessSemantics5Riscv3Sem2w0I47Corelib4Init9Datatypes3nat00K47Corelib7Numbers7BinNums1N01I99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Cells4cell00K47Corelib4Init5Logic4True01I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K4ELinuxProcessSemantics5Riscv5Instr5aluop01C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Nat2Z6inj_leI4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv5Instr5msize04C46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC56Stdlib6ZArith4Znat5Nat2Z6inj_ltI47Corelib7Numbers7BinNums1N00c99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1U7Startup8sp_factsK99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib5Nodes4node06C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit3Lib6Decode;dec_set_tidC79OSSVerify4zlib?minigzip_fuzzer6images5Ubsan1M7init_pcc99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1U7Startup7img_topI46Stdlib5Lists4List6Exists00I47Corelib4Init5Logic5False00I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00K4ELinuxProcessSemantics5Riscv5Instr5aluop0:K4ELinuxProcessSemantics5Riscv5Instr5msize03I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K4ELinuxProcessSemantics5Riscv5Instr5aluop03C4ELinuxProcessSemantics5Riscv3Sem2w1K4ELinuxProcessSemantics5Riscv5Instr;branch_cond06K4ELinuxProcessSemantics5Riscv5Instr5msize01K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05C99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit4Spec5Stdio;stdout_initc99OSSVerify6Proofs4zlib?minigzip_fuzzer3libDubsan_halts_any_exit1U7Startup;crt_written".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Import ListNotations.
Open Scope bv_scope.
Import ITree.Exc.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac clear_big := repeat match goal with
  | H : rw_cells _ _ _ _ |- _ => clear H
  | H : ro_cells _ _ _ _ |- _ => clear H
  | H : bytes_at _ _ _ _ |- _ => clear H
  | H : u8arr _ _ _ _ |- _ => clear H
  | H : u32arr _ _ _ _ |- _ => clear H
  | H : u64arr _ _ _ _ |- _ => clear H
  | H : u8ro _ _ _ _ |- _ => clear H
  | H : stk _ _ _ _ |- _ => clear H
  | H : munch _ _ _ |- _ => clear H
  | H : wmono _ _ _ |- _ => clear H
  | H : mem_inv _ _ |- _ => clear H
  end.
Local Ltac tslia ::= first [ exact I | clear_big; first [ tlia | split; [ tlia | exact I ] ] ].

Notation usegs := Usegs.usegs.

Section AtMain.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid : word).

  Context {RN__ : RunRnd}.
  Notation usp0 := (bv_unsigned sp0).

  Definition crt_written : list (Z * Z) :=
    [((symaddr Symbols.Ubsan.s___do_init___initialized), (symaddr (Symbols.Ubsan.Sec.s_bss + 0x1)%Z)); ((symaddr Symbols.Ubsan.s____environ), (symaddr Symbols.Ubsan.s___thread_list_lock)); ((symaddr Symbols.Ubsan.s_main_tls), (symaddr Symbols.Ubsan.s_finished_atexit)); ((symaddr Symbols.Ubsan.s___stack_chk_guard), (symaddr Symbols.Ubsan.s___sysinfo)); ((symaddr Symbols.Ubsan.s___progname), (symaddr Symbols.Ubsan.s___malloc_lock))]%Z.

  (* sem727 (        Startup probe): the entry block the launch laid at [sp0], [Run.entry_stack_image] of the run
     (727298f3's build_stack_bytes: the auxv's launch fields, the entry, the block's top, the exec name, the gid). *)
  Definition img_at : list byte :=
    build_stack_bytes run_la Tgt_minigzip_fuzzer_ubsan.M.phdrs
      (Z_to_bv 64 (Z.of_N Tgt_minigzip_fuzzer_ubsan.M.init_pc)) sp0 (ed_top run_draw)
      argv envp run_execfn uid run_gid run_hw run_draw.

  Definition at_main : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
                      (t P0 : Z) (pg : word) (m' : word -> option byte),
    ms' = MS (mkR (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_libc_start_main_stage2 + 0x44)%Z)) (Z_to_bv 64 (usp0 + -48)) (Z_to_bv 64 (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x568)%Z)) (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_builtin_tls + 0xc8)%Z))
                 t0 t1 t2 (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (argc argv))
                 (Z_to_bv 64 (argc argv)) (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (envp_addr sp0 argv)) a3 a4 a5 a6 a7
                 (Z_to_bv 64 (symaddr Symbols.Ubsan.s_main)) (Z_to_bv 64 (envp_addr sp0 argv)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             bvmap_empty (Z_to_bv 64 (symaddr Symbols.Ubsan.s_main)) (Z_to_bv 32 0) None m' (seg_rom usegs)
    /\ mem_inv usegs m'
    /\ stk usegs m' (usp0 - 6144513) (usp0 + -48)

    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s_builtin_tls) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s_builtin_tls)); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s_builtin_tls)); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s_builtin_tls)); C8 z64; C4 (Z_to_bv 64 t)]

    /\ rw_cells usegs m' (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z) [C4 z64]

    /\ rw_cells usegs m' (symaddr (Symbols.Ubsan.s_builtin_tls + 0x28)%Z) [C4 (Z_to_bv 64 2); CB 76 (repeat (Z_to_bv 8 0) 76); C8 (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_builtin_tls + 0x78)%Z));
                                 CB 24 (repeat (Z_to_bv 8 0) 24); C8 (Z_to_bv 64 (symaddr (Symbols.Ubsan.s___libc + 0x38)%Z)); CB 24 (repeat (Z_to_bv 8 0) 24); C8 rr_guard;
                                 C8 (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_builtin_tls + 0xd8)%Z)); CB 16 (repeat (Z_to_bv 8 0) 16); C8 z64; CB 112 (repeat (Z_to_bv 8 0) 112)]

    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s___libc) [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 z64]

    /\ rw_cells usegs m' (symaddr (Symbols.Ubsan.s___libc + 0x8)%Z) [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp)); C8 z64; C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 z64;
                                 C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)]

    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s___thread_list_lock) [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 8); C8 z64]

    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s___sysinfo) [C8 z64]
    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s___progname) [C8 pg; C8 (Z_to_bv 64 P0)]
    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s___hwcap) [C8 run_hw]
    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s____environ) [C8 (Z_to_bv 64 (envp_addr sp0 argv))]
    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s___default_stacksize) [C4 (Z_to_bv 64 0x20000)]
    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s___stack_chk_guard) [C8 rr_guard]

    /\ rw_cells usegs m' (symaddr (Symbols.Ubsan.Sec.s_got + 0x8)%Z) [C8 z64]
    /\ rw_cells usegs m' (symaddr (Symbols.Ubsan.Sec.s_got + 0x10)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s_main)); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s__init)); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s__fini)); C8 z64]
    /\ rw_cells usegs m' (symaddr (Symbols.Ubsan.Sec.s_got + 0x30)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___cxa_finalize)); C8 z64]
    /\ rw_cells usegs m' (symaddr (Symbols.Ubsan.Sec.s_got + 0x40)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s_stderr))]
    /\ rw_cells usegs m' (symaddr (Symbols.Ubsan.Sec.s_got + 0x48)%Z) [C8 z64]
    /\ rw_cells usegs m' (symaddr (Symbols.Ubsan.Sec.s_got + 0x58)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s_z_errmsg))]
    /\ rw_cells usegs m' (symaddr (Symbols.Ubsan.Sec.s_got + 0x60)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s____environ)); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___progname_full)); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___progname))]
    /\ rw_cells usegs m' (symaddr (Symbols.Ubsan.Sec.s_got + 0x78)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___fini)); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___init))]
    /\ rw_cells usegs m' (symaddr (Symbols.Ubsan.Sec.s_got + 0x88)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___stack_chk_guard))]
    /\ rw_cells usegs m' (symaddr (Symbols.Ubsan.Sec.s_got + 0x90)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s_configuration_table)); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___fini))]

    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s___init) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___do_init))]
    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s___fini) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___do_fini))]
    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s_stderr) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___stderr_FILE))]

    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s___do_init___initialized) [C1 (Z_to_bv 8 1)]
    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s___do_fini___finalized) [C1 (Z_to_bv 8 0)]
    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s_exit_exit_lock) [C4 z64]

    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s___stdout_used) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___stdout_FILE))]
    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s___stderr_used) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___stderr_FILE))]
    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s___stdin_used) [C8 z64]
    /\ rw_cells usegs m' (symaddr Symbols.Ubsan.s_ofl_head) [C8 z64]
    /\ stdout_file m' stdout_init
    /\ stderr_file m'

    /\ bytes_at usegs m' usp0 img_at
    /\ wr_at usegs m' usp0 (Z.of_nat (length img_at))
    /\ nth_error (argv_ptrs (ed_top run_draw) argv envp run_execfn) 0 = Some (Z_to_bv 64 P0)

    /\ (forall a : word, ((symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= bv_unsigned a < (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z))%Z -> outside crt_written (bv_unsigned a) -> m' a = None)
    /\ (0 < t < 4194304)%Z.
End AtMain.

Ltac img_chunk NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  let nbs := eval vm_compute in (Z.of_nat (length bs)) in
  assert (H : rw_cells usegs m A cs);
  [ apply (rw_cells_recast usegs m A [CB (length bs) bs] cs);
    [ apply (rw_cells_image0 usegs m A bs);
      [ intros a Ha; apply NONE; change (Z.of_nat (length bs)) with nbs in Ha; lia | vm_compute; reflexivity | lia | change (Z.of_nat (length bs)) with nbs; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].

Ltac img_chunk' NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  let nbs := eval vm_compute in (Z.of_nat (length bs)) in
  assert (H : rw_cells usegs m A cs);
  [ apply (rw_cells_recast usegs m A [CB (length bs) bs] cs);
    [ apply (rw_cells_image0 usegs m A bs);
      [ intros a Ha; apply NONE; change (Z.of_nat (length bs)) with nbs in Ha; cbn [outside]; lia | vm_compute; reflexivity | lia | change (Z.of_nat (length bs)) with nbs; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].

Section Proof.
  (* sem727 (        Startup probe; the donor's pstartup_spec shape): the launch fixes argv / envp / the exec
     name / uid / gid / hwcap (the ProcInput), the mmap base and the draw; the entry's own conjuncts
     (valid_launch, entry_launch_ok_va Sv48) replace r30q2's VFIT. *)
  Variables (sp0 brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Notation argv := (in_argv inp).
  Notation envp := (in_envp inp).
  Notation execfn := (in_execfn inp).
  Notation uid := (in_uid inp).
  Notation gid := (in_gid inp).
  Notation hw := (in_hwcap inp).
  Notation la := (launch_auxv inp sp0 mbase).
  Hypothesis VSP : valid_sp sp0.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis VLAUNCH : valid_launch inp.
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp0 brk0 mbase draw) inp.
  Notation ph := Tgt_minigzip_fuzzer_ubsan.M.phdrs.
  Notation pentry := (Z_to_bv 64 (Z.of_N Tgt_minigzip_fuzzer_ubsan.M.init_pc)).
  Notation usp0 := (bv_unsigned sp0).
  Notation rrn := (run_rnd_of inp sp0 mbase draw).
  Notation img := (@img_at sp0 argv envp uid rrn).

  Lemma run_geom : geom_ok (la_rseq la) sp0 (ed_top draw) argv envp execfn.
  Proof. exact (geom_of_launch Sv48 inp sp0 brk0 mbase draw LOK). Qed.

  (* port727 (      ;        's geometry ruling (ii)): the launch fact the main-side statements take as a premise
     (rmain_stmt, main_to_P1_stmt, main_usage_stmt); U/Impl discharges it with this lemma.  The donor's own
     lemma and proof (Plain/Startup.v l.161-162). *)
  Lemma run_launch_ok : launch_ok la sp0 (ed_top draw) argv envp execfn.
  Proof. split; [exact run_geom | exact (top_of_launch inp sp0 brk0 mbase draw LOK)]. Qed.

  Lemma img_len : Z.of_nat (length img) = (bv_unsigned (ed_top draw) - usp0)%Z.
  Proof. exact (img_length la ph pentry sp0 (ed_top draw) argv envp execfn uid gid hw draw run_geom). Qed.

  Lemma sp_facts : (stack_max_size <= usp0)%Z /\ (usp0 + Z.of_nat (length img) <= 2^64)%Z /\
                    (usp0 mod 16 = 0)%Z /\ (0x7fff80000000 <= usp0 <= 0x800000000000)%Z.
  Proof.
    pose proof img_len as IL. pose proof (top_of_launch inp sp0 brk0 mbase draw LOK) as TW.
    destruct VSP as (L & H & M). unfold sp_window_lo, sp_window_hi, stack_max_size in *. lia.
  Qed.

  Lemma wlo_facts : (usp0 - stack_max_size <= stack_window_lo (in_kernel inp) mbase draw
                     <= usp0 + 2244095 - stack_max_size)%Z.
  Proof.
    split; [exact (stack_window_lo_ge_sp inp sp0 brk0 mbase draw LOK)|].
    exact (stack_window_lo_valid inp sp0 brk0 mbase draw VLAUNCH LOK).
  Qed.

  Theorem startup_spec :
    impl usegs (at_node usegs) (enode NSetTid dec_set_tid) (epost (fun _ => @at_main sp0 argv envp uid rrn))
         (init_ms usegs Tgt_minigzip_fuzzer_ubsan.M.init_pc Tgt_minigzip_fuzzer_ubsan.M.phdrs sp0 mbase draw inp).
  Proof.
    destruct sp_facts as (SPLO & IMGHI & SP16 & SPW). destruct wlo_facts as (WLO1 & WLO2).
    pose proof img_len as IL. pose proof (top_of_launch inp sp0 brk0 mbase draw LOK) as TW.
    pose proof run_geom as GEO.
    unfold init_ms, mkR_init.
    set (m := wrap_mem inp mbase ph pentry sp0 draw).
    change (Z.of_N Tgt_minigzip_fuzzer_ubsan.M.init_pc) with (symaddr Symbols.Ubsan.s__start)%Z.
    unfold stack_max_size in *.
    assert (NONE : forall a : word, (bv_unsigned a < (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z))%Z -> m a = None).
    { intros a Ha. apply init_none; lia. }
    pose proof (init_stk usegs inp mbase ph pentry sp0 draw (usp0 - 6144513) ltac:(lia) ltac:(lia)) as ST. fold m in ST.
    assert (IMGTOP : (usp0 + Z.of_nat (length (entry_stack_image inp mbase ph pentry sp0 draw)) <= UTOP)%Z).
    { change (length (entry_stack_image inp mbase ph pentry sp0 draw)) with (length img).
      unfold sp_window_hi, UTOP in *. lia. }
    pose proof (init_mem_inv' usegs inp mbase ph pentry sp0 draw (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) ltac:(lia) ltac:(lia) IMGTOP
                  ltac:(change (segs_top usegs) with (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z)%Z; lia)) as MI.
    fold m in MI.
    pose proof (init_stack_bytes usegs inp mbase ph pentry sp0 draw
                  ltac:(change (length (entry_stack_image inp mbase ph pentry sp0 draw)) with (length img); lia)) as IMG.
    fold m in IMG. change (entry_stack_image inp mbase ph pentry sp0 draw) with img in IMG.
    pose proof (init_stack_wr usegs inp mbase ph pentry sp0 draw
                  ltac:(change (length (entry_stack_image inp mbase ph pentry sp0 draw)) with (length img); lia)) as WR.
    fold m in WR. change (entry_stack_image inp mbase ph pentry sp0 draw) with img in WR.
    destruct (img_pieces usegs la ph pentry sp0 (ed_top draw) argv envp execfn uid gid hw draw m IMG GEO)
      as (ARGC & ARGV & ENV & AUXW & RNDB & _ & _ & _).
    rewrite (pauxv_auxv_words la pentry sp0 (ed_top draw) argv envp execfn uid gid hw) in ENV. clear AUXW.
    (* the store transport proves ENV disjoint from the start-up's stores only on the unfolded address *)
    unfold envp_addr in ENV.

    destruct VARGV as (VA1 & VA2 & VA3 & VA4 & VA5).
    assert (Harg0 : exists arg0, nth_error argv 0 = Some arg0).
    { destruct (in_argv inp) as [|a ?] eqn:EA0; [try rewrite EA0 in VA1; cbn in VA1; lia | exists a; reflexivity]. }
    destruct Harg0 as [arg0 Harg0].
    destruct (img_argv_string usegs la ph pentry sp0 (ed_top draw) argv envp execfn uid gid hw draw m IMG GEO 0 arg0 Harg0)
      as (P0 & HP0 & P0LO & P0HI & STR).
    pose proof (proj1 (Forall_forall _ _) VA4 arg0 (nth_error_In _ _ Harg0)) as NONUL0. cbn beta in NONUL0.
    assert (NONUL : Forall (fun b : byte => bv_unsigned b <> 0%Z) arg0).
    { apply Forall_forall. intros b Hb E0. apply NONUL0. replace (Z_to_bv 8 0) with b; [exact Hb|]. apply bv_eq. rewrite E0. reflexivity. }
    pose proof (envp_ptrs_nz (la_rseq la) sp0 (ed_top draw) argv envp execfn GEO) as EPS.

    (* the canary's 8 bytes: AT_RANDOM's first half, [rnd_lo] of the draw (so [rr_guard] of the run) *)
    assert (RND : bytes_at usegs m (rnd_addr (la_rseq la) sp0 argv envp) (le8 (rnd_lo (ed_random draw)))).
    { rewrite at_random_bytes_split, !Z_to_bv_bv_unsigned in RNDB. apply bytes_at_app in RNDB. exact (proj1 RNDB). }
    pose proof (head_len_ge (la_rseq la) argv envp) as HLG.
    pose proof (str_base_ge _ _ _ _ _ _ GEO) as SBG.
    assert (ASZ : (160 <= auxv_size (la_rseq la))%nat) by (unfold auxv_size, auxv_count; destruct (la_rseq la); lia).
    assert (RLO : (usp0 <= rnd_addr (la_rseq la) sp0 argv envp)%Z).
    { unfold rnd_addr, argc, envc in *. lia. }

    img_chunk NONE m (symaddr Symbols.Ubsan.s___progname)%Z [C8 z64; C8 z64] G2.
    img_chunk NONE m (symaddr Symbols.Ubsan.s___hwcap)%Z [C8 z64] HW.
    img_chunk NONE m (symaddr Symbols.Ubsan.s____environ)%Z [C8 z64] ENVC.
    img_chunk NONE m (symaddr Symbols.Ubsan.s___sysinfo)%Z [C8 z64] SI.
    img_chunk NONE m (symaddr Symbols.Ubsan.s___libc)%Z (libc_cells (Z_to_bv 8 0) z64 z64 z64 z64) LC.
    img_chunk NONE m (symaddr Symbols.Ubsan.s_builtin_tls)%Z (td_cells z64 z64 z64 z64 z64 z64 z64 z64 z64 z64 z64) TDC.
    img_chunk NONE m (symaddr Symbols.Ubsan.s___thread_list_lock)%Z [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64] MT.
    img_chunk NONE m (symaddr Symbols.Ubsan.s___default_stacksize)%Z [C4 (Z_to_bv 64 0x20000)] DS.
    img_chunk NONE m (symaddr Symbols.Ubsan.s___stack_chk_guard)%Z [CB 8 (repeat (Z_to_bv 8 0) 8)] GU.
    img_chunk NONE m (symaddr (Symbols.Ubsan.Sec.s_got + 0x60)%Z)%Z [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s____environ)); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___progname_full)); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___progname))] GOT3.
    img_chunk NONE m (symaddr (Symbols.Ubsan.Sec.s_got + 0x88)%Z)%Z [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___stack_chk_guard))] GG.
    img_chunk NONE m (symaddr (Symbols.Ubsan.Sec.s_got + 0x8)%Z)%Z [C8 z64] GD.
    img_chunk NONE m (symaddr (Symbols.Ubsan.Sec.s_got + 0x10)%Z)%Z [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s_main)); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s__init)); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s__fini)); C8 z64] GOT0.
    img_chunk NONE m (symaddr (Symbols.Ubsan.Sec.s_got + 0x78)%Z)%Z [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___fini)); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___init))] GIN.
    img_chunk NONE m (symaddr Symbols.Ubsan.s___init)%Z [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___do_init))] INA.
    img_chunk NONE m (symaddr Symbols.Ubsan.s___do_init___initialized)%Z [C1 (Z_to_bv 8 0)] INI.
    unfold libc_cells in LC. unfold td_cells in TDC.
    assert (HC : argc argv = Z.of_nat (length argv)) by reflexivity.
    assert (HE : envc envp = Z.of_nat (length envp)) by reflexivity.
    assert (P0GE : (usp0 + 184 <= P0)%Z).
    { unfold argc, envc in *. lia. }
    pose proof (munch_refl [(usp0 - 6144513, usp0); ((symaddr Symbols.Ubsan.s___do_init___initialized), (symaddr (Symbols.Ubsan.Sec.s_bss + 0x1)%Z)); ((symaddr Symbols.Ubsan.s____environ), (symaddr Symbols.Ubsan.s___thread_list_lock)); ((symaddr Symbols.Ubsan.s_main_tls), (symaddr Symbols.Ubsan.s_finished_atexit)); ((symaddr Symbols.Ubsan.s___stack_chk_guard), (symaddr Symbols.Ubsan.s___sysinfo));
                            ((symaddr Symbols.Ubsan.s___progname), (symaddr Symbols.Ubsan.s___malloc_lock))]%Z m) as MU.
    pose proof (wmono_refl usegs m) as WM.
    clearbody m.

    change (id (bytes_at usegs m usp0 img)) in IMG. change (id (wr_at usegs m usp0 (Z.of_nat (length img)))) in WR.
    iprefix.

    do 7 lstep.

    pose proof (bytes_at_read usegs m usp0 _ 0 4 ARGC ltac:(lia) ltac:(rewrite length_le8; lia)) as RD.
    change (firstn 4 (skipn (Z.to_nat 0) (le8 (Z_to_bv 64 (argc argv))))) with (le4 (Z_to_bv 64 (argc argv))) in RD.
    let a := cur_mem_addr in replace (wa (usp0 + 0)) with a in RD by (unfold wa; rewrite Z.add_0_r; try reflexivity; symmetry; apply Z_to_bv_bv_unsigned).
    lstep. clear RD.
    replace (Z_to_bv 64 (Z.land usp0 18446744073709551600)) with sp0.
    2:{ change 18446744073709551600%Z with (2^64 - 2^4)%Z. rewrite land_align_down by lia.
        change (2^4)%Z with 16%Z. rewrite SP16, Z.sub_0_r. symmetry. apply Z_to_bv_bv_unsigned. }
    replace (sx32 (Z_to_bv 64 (argc argv))) with (Z_to_bv 64 (argc argv)).
    2:{ unfold sx32. f_equal. unfold argc. rewrite unsigned_lit by lia. symmetry. apply swrap32_small. lia. }
    steps_to (symaddr Symbols.Ubsan.s___libc_start_main)%Z.

    carve_frame 32%nat ST.
    do 8 lstep.

    pose proof (rd_u64s_g usegs _ (usp0 + 8) _ 0 _ (Z_to_bv 64 (usp0 + 8)) ARGV ltac:(rewrite nth_error_app1 by (rewrite argv_ptrs_length; lia); exact HP0) ltac:(unfold wa; f_equal; lia)) as RD.
    lstep. clear RD ARGV.
    do 3 lstep.
    replace (Z_to_bv 64 (usp0 + 8 + Z.shiftl (argc argv) 3 + 8)) with (Z_to_bv 64 (envp_addr sp0 argv))
      by (unfold envp_addr; f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).

    clear ARGC RNDB.
    lstep. name_sp sp0 (-32)%Z.
    icallk (init_libc_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (usp0 - 6144513)%Z
              (envp_addr sp0 argv) (envp_ptrs (ed_top draw) argv envp execfn) (rnd_addr (la_rseq la) sp0 argv envp)
              (rnd_lo (ed_random draw)) uid hw P0 arg0 _ _ _ _ _ la pentry gid (Z_to_bv 64 (xfn_base (ed_top draw) argv envp execfn))).
    all: lazymatch goal with
         | |- forall _, _ => ipost usegs; unname_sp
         | |- Forall _ _ => first [exact EPS | exact NONUL]
         | |- _ => unname_sp; first [ hyp_by_addr | exact ENV | reflexivity | unfold envp_addr; lia ]
         end.
    rename PC into ST.
    unfold td_cells, rtd_cells, libc_cells, envp_addr in *.

    repeat match goal with
           | H : bytes_at _ _ _ (u64s _ ++ _) |- _ => clear H
           | H : bytes_at _ _ P0 _ |- _ => clear H
           | H : bytes_at _ _ (rnd_addr _ _ _ _) _ |- _ => clear H
           end.
    clear EPS NONUL NONUL0 VA2 VA3 VA4 P0HI RLO HLG SBG ASZ.

    steps_to (symaddr (Symbols.Ubsan.s___libc_start_main + 0x5c)%Z)%Z. release_frame FR ST (bv_unsigned sp0). astep.

    carve_frame 48%nat ST. steps_to (symaddr Symbols.Ubsan.s___libc_start_init)%Z.

    carve_frame 32%nat ST. steps_to (symaddr Symbols.Ubsan.s___do_init)%Z.

    carve_frame 16%nat ST. steps_to (symaddr (Symbols.Ubsan.s___do_init + 0x70)%Z)%Z. release_frame FR1 ST (usp0 + -80)%Z. astep.
    steps_to (symaddr (Symbols.Ubsan.s_libc_start_init + 0x48)%Z)%Z. release_frame FR0 ST (usp0 + -48)%Z. astep.

    steps_to (symaddr Symbols.Ubsan.s_main)%Z.
    replace (Z_to_bv 64 (usp0 + 8 + Z.shiftl (argc argv) 3 + 8)) with (Z_to_bv 64 (usp0 + 8 * (argc argv + 2)))
      by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).

    unfold id in IMG, WR.
    lazymatch type of MU with munch ?W m ?mf =>
      apply (bytes_at_transport usegs W m mf usp0 img) in IMG; [| exact MU | cbn [disjoint_from]; lia];
      apply (wr_at_transport usegs m mf) in WR; [| exact WM] end.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mf _) =>
      assert (NONE' : forall a : word, (bv_unsigned a < (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z))%Z ->
                outside [(usp0 - 6144513, usp0); ((symaddr Symbols.Ubsan.s___do_init___initialized), (symaddr (Symbols.Ubsan.Sec.s_bss + 0x1)%Z)); ((symaddr Symbols.Ubsan.s____environ), (symaddr Symbols.Ubsan.s___thread_list_lock)); ((symaddr Symbols.Ubsan.s_main_tls), (symaddr Symbols.Ubsan.s_finished_atexit)); ((symaddr Symbols.Ubsan.s___stack_chk_guard), (symaddr Symbols.Ubsan.s___sysinfo));
                         ((symaddr Symbols.Ubsan.s___progname), (symaddr Symbols.Ubsan.s___malloc_lock))]%Z (bv_unsigned a) -> mf a = None)
        by (intros a Ha Ho; rewrite (MU a Ho); apply NONE; exact Ha);
      img_chunk' NONE' mf (symaddr (Symbols.Ubsan.Sec.s_got + 0x30)%Z)%Z [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___cxa_finalize)); C8 z64] GCX;
      img_chunk' NONE' mf (symaddr (Symbols.Ubsan.Sec.s_got + 0x40)%Z)%Z [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s_stderr))] GSE;
      img_chunk' NONE' mf (symaddr (Symbols.Ubsan.Sec.s_got + 0x48)%Z)%Z [C8 z64] GFZ;
      img_chunk' NONE' mf (symaddr (Symbols.Ubsan.Sec.s_got + 0x58)%Z)%Z [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s_z_errmsg))] GDF;
      img_chunk' NONE' mf (symaddr (Symbols.Ubsan.Sec.s_got + 0x90)%Z)%Z [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s_configuration_table)); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___fini))] GFI;
      img_chunk' NONE' mf (symaddr Symbols.Ubsan.s___fini)%Z [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___do_fini))] FIA;
      img_chunk' NONE' mf (symaddr Symbols.Ubsan.s_stderr)%Z [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___stderr_FILE))] SEP;
      img_chunk' NONE' mf (symaddr Symbols.Ubsan.s___do_fini___finalized)%Z [C1 (Z_to_bv 8 0)] FIN;
      img_chunk' NONE' mf (symaddr Symbols.Ubsan.s_exit_exit_lock)%Z [C4 z64] EXL;
      img_chunk' NONE' mf (symaddr Symbols.Ubsan.s___stdout_used)%Z [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___stdout_FILE))] SOU;
      img_chunk' NONE' mf (symaddr Symbols.Ubsan.s___stderr_used)%Z [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___stderr_FILE))] SEU;
      img_chunk' NONE' mf (symaddr Symbols.Ubsan.s___stdin_used)%Z [C8 z64] SIN;
      img_chunk' NONE' mf (symaddr Symbols.Ubsan.s_ofl_head)%Z [C8 z64] OFL;
      img_chunk' NONE' mf (symaddr Symbols.Ubsan.s___stdout_FILE)%Z (file_cells (Z_to_bv 64 5) 0 0 0 (symaddr Symbols.Ubsan.s___stdout_write) (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30828)%Z) 1024 1 z64 10 (repeat (Z_to_bv 8 0) 80)) SOF;
      img_chunk' NONE' mf (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30828)%Z)%Z [CB 1024 (repeat (Z_to_bv 8 0) 1024)] SBUF;
      img_chunk' NONE' mf (symaddr Symbols.Ubsan.s___stderr_FILE)%Z (file_cells (Z_to_bv 64 5) 0 0 0 (symaddr Symbols.Ubsan.s___stdio_write) (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z) 0 2 z64 0xffffffff (repeat (Z_to_bv 8 0) 80)) SEF
    end.

    (let symaddr_p1 := constr:(symaddr Symbols.Ubsan.s_builtin_tls) in lazymatch goal with TD : rw_cells _ _ symaddr_p1 _ |- _ =>
      apply (proj1 (rw_cells_app _ _ _ [_;_;_;_;_] _)) in TD; destruct TD as [TDa TD];
      apply (proj1 (rw_cells_app _ _ _ [_] _)) in TD; destruct TD as [ERR TDb] end).
    match type of ERR with rw_cells _ _ ?A _ => replace A with (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z)%Z in ERR by reflexivity end.
    match type of TDb with rw_cells _ _ ?A _ => replace A with (symaddr (Symbols.Ubsan.s_builtin_tls + 0x28)%Z)%Z in TDb by reflexivity end.
    (let symaddr_p2 := constr:(symaddr Symbols.Ubsan.s___libc) in lazymatch goal with L : rw_cells _ _ symaddr_p2 _ |- _ =>
      rewrite envp_ptrs_length in L;
      replace (usp0 + 8 * (argc argv + 2) + 8 * (Z.of_nat (length envp) + 1))%Z with (auxv_addr sp0 argv envp) in L
        by (unfold auxv_addr; lia);
      apply (proj1 (rw_cells_app _ _ _ [_;_;_;_;_] _)) in L; destruct L as [LCa LCb] end).
    match type of LCb with rw_cells _ _ ?A _ => replace A with (symaddr (Symbols.Ubsan.s___libc + 0x8)%Z)%Z in LCb by reflexivity end.
    apply evt_done. unfold at_main, envp_addr. cbn [run_draw run_hw run_la run_execfn run_gid run_rnd_of].
    repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    repeat match goal with |- _ /\ _ => split end.
    all: lazymatch goal with
         | |- stdout_file _ _ =>
             exists (Z_to_bv 64 5), z64, (repeat (Z_to_bv 8 0) 80), (repeat (Z_to_bv 8 0) 1024);
             cbn [so_active so_first so_lbf_nl so_buf stdout_init zlength length to_bytes map firstn];
             split; [exact SOF|]; split; [reflexivity|]; split; [exact SBUF|]; split; [reflexivity|];
             split; [apply (proj1 (Z.leb_le _ _)); vm_compute; reflexivity|]; intros _; reflexivity
         | |- stderr_file _ => exists (Z_to_bv 64 5), z64, 0%Z, 0%Z, (repeat (Z_to_bv 8 0) 80); exact SEF
         | |- nth_error _ _ = _ => exact HP0
         | |- wr_at _ _ _ _ => exact WR
         | |- forall _, _ => intros a Ha Hout; rewrite (MU a); [apply NONE; lia|];
                              unfold crt_written in Hout; cbn [outside] in Hout |- *; lia
         | |- _ => first [hyp_by_addr | lia]
         end.
  Qed.
End Proof.
