(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link (                ) *)
(* reloc_lits: moved to the unpatched link (             ) *)
(* kreplay: replayed numerals moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* kreplay: replayed numerals moved to the unpatched link (0004-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (gu-mu) *)
(* kreplay (earlier pass, note): replayed numerals moved to the unpatched link *)
(* reloc_lits (earlier pass, note): moved to the unpatched link (gzio-ubsan5) *)
(* The 23 long stored replay strings of the proofs below sit in U/F_memcpy_data1.v to U/F_memcpy_data4.v, so that no file is over 1 MiB. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require F_memcpy_data1 F_memcpy_data2 F_memcpy_data3 F_memcpy_data4.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
(* u2_fix_libimage: t3k-ue-1's Lib.Image.usegs is GzU.Usegs.usegs here (k1r's Lib.Image has no usegs) *)
Ltac2 kr_t_F_memcpy () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4list00c5ARocqVerifyHarness?AgentSubmission1U8F_memcpy3INVK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC45stdpp9bitvector;definitions;bv_unsignedI47Corelib4Init5Logic2eq00c5ARocqVerifyHarness?AgentSubmission1U8F_memcpy;memcpy_postC5ARocqVerifyHarness?AgentSubmission3Lib5Frame3mkRK47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes6option02C5ARocqVerifyHarness?AgentSubmission6Common8PropExec7seg_romC56Stdlib6ZArith6BinInt1Z6to_natI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02C5ARocqVerifyHarness?AgentSubmission3Lib5Frame5munchC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC56Stdlib6ZArith6BinInt1Z2ltC45stdpp9bitvector;definitions9bv_signedC5ARocqVerifyHarness?AgentSubmission6Common8PropExec6v_andiC56Stdlib6ZArith6BinInt1Z4landC45stdpp9bitvector;definitions7Z_to_bvK47Corelib4Init5Logic2eq01C4ELinuxProcessSemantics5Riscv7Prelude4sextC5ARocqVerifyHarness?AgentSubmission6Common8PropExec8alu_andiC47Corelib4Init5Logic8eq_ind_rK4ELinuxProcessSemantics5Riscv5Instr5instr08K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01C5ARocqVerifyHarness?AgentSubmission3Lib6MState2MSK4ELinuxProcessSemantics5Riscv7Prelude4tree02C5ARocqVerifyHarness?AgentSubmission3Lib8StepFast8sf_congTK4ELinuxProcessSemantics5Riscv5Instr5instr05C45stdpp9bitvector;definitions6bv_addC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast<sf_branch_pcC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init9Datatypes4negbC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC5ARocqVerifyHarness?AgentSubmission3Lib7ZBridge6zr_litC5ARocqVerifyHarness?AgentSubmission3Lib7ZBridge6zr_iteC5ARocqVerifyHarness?AgentSubmission3Lib7ZBridgeBinr64_unsigned_litC46Stdlib4Bool4Bool=negb_true_iffC47Corelib4Init5Logic5proj1C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z9ltb_spec0I47Corelib4Init9Datatypes7reflect00C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC5ARocqVerifyHarness?AgentSubmission3Lib9LiaTuning9zify_doneC47Corelib4Init5Logic9False_indC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6nlt_geK47Corelib4Init9Datatypes3nat02C47Corelib4Init3Nat3addI47Corelib4Init5Peano2le00K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega7EnvRing5PExpr02I47Corelib4Init5Logic3and00C46Stdlib9micromega;ZifyClasses;rew_iff_revC5ARocqVerifyHarness?AgentSubmission4Spec6StrFun9window_exI47Corelib4Init5Logic2ex00C47Corelib5Lists7ListDef5skipnC56Stdlib5Arith8PeanoNat3Nat8succ_injC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses9and_morphC5ARocqVerifyHarness?AgentSubmission1P7Str_tac8ld_factsC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC4ELinuxProcessSemantics5Riscv7Prelude4zextC5ARocqVerifyHarness?AgentSubmission3Lib3Mem3zxbC5ARocqVerifyHarness?AgentSubmission3Lib3MemAzext_extract_byteC56Stdlib6ZArith6BinInt1Z7add_0_rC5ARocqVerifyHarness?AgentSubmission3Lib4StepDunsigned_Z_to_bv_addC5ARocqVerifyHarness?AgentSubmission6Common8PropExec9b_addsextC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast<sf_load_goalC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast7sf_reflC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast?sf_install_loadC5ARocqVerifyHarness?AgentSubmission1P7Str_tac8mc_read1C5ARocqVerifyHarness?AgentSubmission6Common8PropExec8alu_addiI47Corelib4Init5Logic2or00C5ARocqVerifyHarness?AgentSubmission1P7Str_tac8st_factsC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC5ARocqVerifyHarness?AgentSubmission3Lib3Mem3le1C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC5ARocqVerifyHarness?AgentSubmission3Lib4Step>store_bytes_1'C5ARocqVerifyHarness?AgentSubmission3Lib8StepFast=sf_store_goalK4ELinuxProcessSemantics5Riscv5Instr5instr07C5ARocqVerifyHarness?AgentSubmission3Lib8StepFast@sf_install_storeC5ARocqVerifyHarness?AgentSubmission4Spec6StrFun7le1_zxbC47Corelib4Init5Logic6eq_symC5ARocqVerifyHarness?AgentSubmission3Lib3Mem9upd_bytesC5ARocqVerifyHarness?AgentSubmission1P7Str_tac;mc_store_okC5ARocqVerifyHarness?AgentSubmission1P7Str_tac8mc_storeC56Stdlib6ZArith6BinInt1Z9add_assocC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC5ARocqVerifyHarness?AgentSubmission3Lib7ZBridge:zr_mod_anyC56Stdlib6ZArith6BinInt1Z6eqb_eqC45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andC5ARocqVerifyHarness?AgentSubmission3Lib6MState6ret_pcC5ARocqVerifyHarness?AgentSubmission3Lib4Step@Z_to_bv_lit_selfK4ELinuxProcessSemantics5Riscv5Instr5instr04K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC5ARocqVerifyHarness?AgentSubmission4Spec6StrFun:copied_allC47Corelib4Init5Logic6eq_indC5ARocqVerifyHarness?AgentSubmission3Lib3ArrArw_cells_of_u8arrK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell05K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C5ARocqVerifyHarness?AgentSubmission3Lib4Exec8evt_doneK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C5ARocqVerifyHarness?AgentSubmission3Lib8StepFast:sf_evt_memC5ARocqVerifyHarness?AgentSubmission4Spec6StrFun6land_1C46Stdlib4Bool4Bool>negb_false_iffK46Stdlib9micromega:ZMicromega;ZArithProof03C47Corelib5Lists7ListDef6firstnC5ARocqVerifyHarness?AgentSubmission4Spec6StrFun:land_bit_2C5ARocqVerifyHarness?AgentSubmission3Lib4Exec3evtC5ARocqVerifyHarness?AgentSubmission3Lib3Mem8bytes_atC5ARocqVerifyHarness?AgentSubmission3Lib3Mem7mem_invC5ARocqVerifyHarness?AgentSubmission3Lib5Frame5wmonoC5ARocqVerifyHarness?AgentSubmission3Lib3Arr5u8arrC5ARocqVerifyHarness?AgentSubmission4Spec6StrFun6copiedC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics5Riscv3Sem5alu64C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses5mkappC56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula06C46Stdlib9micromega;ZifyClasses6eq_iffC5ARocqVerifyHarness?AgentSubmission3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC45stdpp9bitvector;definitions:bv_extractC5ARocqVerifyHarness?AgentSubmission6Common8PropExec6v_addiK4ELinuxProcessSemantics5Riscv5Instr5instr06K4ELinuxProcessSemantics5Riscv3Sem4core01C35stdpp7tactics<f_equal_helpC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC5ARocqVerifyHarness?AgentSubmission3Lib4Step8rw_cellsC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast;sf_evt_stepK47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00C5ARocqVerifyHarness?AgentSubmission3GzU5Usegs5usegsK4ELinuxProcessSemantics5Riscv5Instr5aluop0:I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K47Corelib4Init9Datatypes4bool01I47Corelib4Init9Datatypes3nat00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op201C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Nat2Z6inj_leK46Stdlib9micromega:ZMicromega;ZArithProof01I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K47Corelib4Init5Logic4True01K47Corelib7Numbers7BinNums1N01K4ELinuxProcessSemantics5Riscv5Instr5msize01I4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv5Instr5aluop01K47Corelib7Numbers7BinNums8positive03K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02C4ELinuxProcessSemantics5Riscv3Sem2w0I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02I47Corelib4Init5Logic5False00C46Stdlib9micromega8ZifyInst7Inj_Z_ZK4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C4ELinuxProcessSemantics5Riscv3Sem2w1I5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell00c5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_a8cc5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_a60C5ARocqVerifyHarness?AgentSubmission4Spec6StrFun:land_bit_4c5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_a58K4ELinuxProcessSemantics5Riscv5Instr5instr03C5ARocqVerifyHarness?AgentSubmission3Lib8StepFast7sf_btgtc5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_734c5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_a0cC5ARocqVerifyHarness?AgentSubmission4Spec6StrFun:land_bit_8c5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_a04C5ARocqVerifyHarness?AgentSubmission1P7Str_tac8mc_read4C4ELinuxProcessSemantics5Riscv3Sem5low32C5ARocqVerifyHarness?AgentSubmission3Lib3Mem3le4C5ARocqVerifyHarness?AgentSubmission3Lib4Step>store_bytes_4'C5ARocqVerifyHarness?AgentSubmission4Spec6StrFun6le4_lwK4ELinuxProcessSemantics5Riscv5Instr5msize03C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC56Stdlib6ZArith6BinInt1Z6ltb_ltC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extC5ARocqVerifyHarness?AgentSubmission3Lib6MState<unsigned_litc5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_848C56Stdlib6ZArith6BinInt1Z6ltb_geK4ELinuxProcessSemantics5Riscv5Instr;branch_cond05C56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init5Peano2ltc5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_828C46Stdlib5Arith6Wf_nat9lt_wf_indK46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith4Znat5Nat2Z6inj_ltc5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_7f8C5ARocqVerifyHarness?AgentSubmission4Spec6StrFun:window_subC5ARocqVerifyHarness?AgentSubmission6Common8PropExec7v_srliwC5ARocqVerifyHarness?AgentSubmission6Common8PropExec7w_srliwK4ELinuxProcessSemantics5Riscv5Instr5instr0<C5ARocqVerifyHarness?AgentSubmission6Common8PropExec6v_slliC56Stdlib6ZArith6BinInt1Z6shiftlC5ARocqVerifyHarness?AgentSubmission6Common8PropExec8alu_slliK4ELinuxProcessSemantics5Riscv5Instr5instr09C5ARocqVerifyHarness?AgentSubmission6Common8PropExec4v_orC5ARocqVerifyHarness?AgentSubmission6Common8PropExec6alu_orK4ELinuxProcessSemantics5Riscv5Instr5instr0:C45stdpp9bitvector;definitions7bv_wrapC5ARocqVerifyHarness?AgentSubmission1P9Str_merge9merge_r16c5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_72cc5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_978C56Stdlib6ZArith6BinInt1Z6shiftrC45stdpp9bitvector;definitions8bv_swrapC4ELinuxProcessSemantics5Riscv3Sem5alu32C56Stdlib6ZArith6BinInt1Z3lorC5ARocqVerifyHarness?AgentSubmission3Lib6MStateAunsigned_lit_wrapK4ELinuxProcessSemantics5Riscv5Instr5aluop07K4ELinuxProcessSemantics5Riscv5Instr5aluop03K4ELinuxProcessSemantics5Riscv5Instr5aluop09C5ARocqVerifyHarness?AgentSubmission6Common8PropExec6v_srliC5ARocqVerifyHarness?AgentSubmission6Common8PropExec8alu_srliC5ARocqVerifyHarness?AgentSubmission1P9Str_merge4lwb0C5ARocqVerifyHarness?AgentSubmission1P9Str_merge4lwb1c5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_770C5ARocqVerifyHarness?AgentSubmission1P9Str_merge8merge_r8c5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_878C5ARocqVerifyHarness?AgentSubmission1P9Str_merge9merge_r24C5ARocqVerifyHarness?AgentSubmission1P9Str_merge4lwb2c5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_90cc5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_864c5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_8e8c5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_754c5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_740K4ELinuxProcessSemantics5Riscv5Instr;branch_cond06C5ARocqVerifyHarness?AgentSubmission3Lib7ZBridge;zr_land_litc5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_7ecc5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_71cc5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_714C5ARocqVerifyHarness?AgentSubmission4Spec6StrFun6land_3C5ARocqVerifyHarness?AgentSubmission3Lib5Frame:munch_reflC5ARocqVerifyHarness?AgentSubmission3Lib5Frame:wmono_reflC5ARocqVerifyHarness?AgentSubmission3Lib3ArrAu8arr_of_rw_cellsC5ARocqVerifyHarness?AgentSubmission4Spec6StrFunBrw_cells_CB_lengthC5ARocqVerifyHarness?AgentSubmission4Spec6StrFun8copied_0C5ARocqVerifyHarness?AgentSubmission3Lib5Frame7outsideC5ARocqVerifyHarness?AgentSubmission3Lib6MStateCZ_to_bv_bv_unsignedC56Stdlib6ZArith6BinInt1Z7sub_0_rc5ARocqVerifyHarness?AgentSubmission1U8F_memcpy6mc_6e4C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC5ARocqVerifyHarness?AgentSubmission3Lib4Step>rw_cells_boundC5ARocqVerifyHarness?AgentSubmission3Lib5Cells:cells_sizeC5ARocqVerifyHarness?AgentSubmission3Lib3Mem>bytes_at_boundc5ARocqVerifyHarness?AgentSubmission1U8F_memcpy;memcpy_body".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope bv_scope.

Definition memcpy_entry := (symaddr Symbols.Ubsan.s_memcpy)%Z.

Definition memcpy_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ rw_cells usegs m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at usegs m' (bv_unsigned a1) src.

Section Proofs.
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (src : list byte).
  Notation S := (bv_unsigned a1).
  Notation D := (bv_unsigned a0).
  Notation n := (bv_unsigned a2).
  Notation W := [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z.
  Hypothesis LEN : length src = Z.to_nat n.
  Hypothesis AB : (0 <= S /\ S + n <= 2^64 /\ 0 <= D /\ D + n <= 2^64 /\ 0 <= n < 2^64)%Z.
  Hypothesis SEP : (S + n <= D \/ D + n <= S)%Z.

  Notation POST := (memcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src m).

  Notation ST pc mm x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 :=
    (MS (mkR ra sp gp tp x5 x6 x7 s0 s1 a0 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom usegs)).

  Definition INV (m1 : word -> option byte) (bs : list byte) (P : Z) : Prop :=
    bytes_at usegs m1 S src /\ u8arr usegs m1 D bs /\ copied src bs (Z.to_nat P) /\
    mem_inv usegs m1 /\ munch W m m1 /\ wmono usegs m m1.

  Ltac open_inv H := destruct H as (SRC & DST & CP & MI & MU & WM).
  Ltac inv_tac :=
    lazymatch goal with
    | |- INV _ _ _ => split; [eassumption | split; [eassumption | split; [ | repeat split; eassumption ]]];
        lazymatch goal with CP : copied _ _ (Z.to_nat ?P) |- copied _ _ (Z.to_nat ?P') =>
          first [ exact CP | replace (Z.to_nat P') with (Z.to_nat P) by lia; exact CP ] end
    end.

  Ltac fin :=
    lazymatch goal with
    | DST : u8arr _ ?m1 _ ?bs, CP : copied _ ?bs (Z.to_nat ?P) |- _ =>
        let E := fresh "E" in
        pose proof (copied_all _ _ _ CP ltac:(lia)) as E; rewrite E in DST; clear E CP;
        apply rw_cells_of_u8arr in DST; rewrite LEN in DST
    end;
    finish2.

  Tactic Notation "use" uconstr(L) :=
    eapply L; first [ inv_tac | idtac ]; try (f_equal; lia); try lia;
    try (rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia);
    try (rewrite ?Z.add_0_r, ?Z.sub_0_r; symmetry; apply Z_to_bv_bv_unsigned).

  Lemma mc_a8c : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 4 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x3c0)%Z) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data1.kr_p01 ())). Qed.

  Lemma mc_a60 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + 4 + bv_unsigned r mod 4 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x394)%Z) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data1.kr_p02 ())). Qed.

  Lemma mc_a58 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x38c)%Z) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data1.kr_p03 ())). Qed.

  Lemma mc_a0c : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + 8 + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x340)%Z) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data1.kr_p04 ())). Qed.

  Lemma mc_734 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x68)%Z) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data1.kr_p05 ())). Qed.

  Lemma mc_a04 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 16 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x338)%Z) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data1.kr_p06 ())). Qed.

  Lemma mc_72c : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 16 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x60)%Z) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data1.kr_p07 ())). Qed.

  Lemma mc_978 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + 16 + bv_unsigned r mod 16 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x2ac)%Z) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data2.kr_p08 ())). Qed.

  Lemma mc_848 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x17c)%Z) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data2.kr_p09 ())). Qed.

  Lemma mc_828 : forall m1 bs (P r : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + r = n)%Z -> (0 <= r < 16)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 r -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x15c)%Z) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data2.kr_p10 ())). Qed.

  Lemma mc_7f8 : forall (K : nat) m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (0 <= P)%Z -> (16 <= n - P)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x12c)%Z) m1 x5 x6 x7 xa1 xa2 xa3 (Z_to_bv 64 15) x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data2.kr_p11 ())). Qed.

  Lemma mc_7ec : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P <= n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x120)%Z) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data2.kr_p12 ())). Qed.

  Notation LW w := (sext 64 (bv_extract 0 32 (le_bytes_to_word w))).

  Lemma mc_770 : forall (K : nat) m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (2 <= P)%Z -> (18 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat (P - 2)) src) ->
    xa1 = Z_to_bv 64 (S + P + 14) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0xa4)%Z) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 17) x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data3.kr_p13 ())). Qed.

  Lemma mc_754 : forall m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat P) src) ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x88)%Z) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data3.kr_p14 ())). Qed.

  Lemma mc_878 : forall (K : nat) m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (1 <= P)%Z -> (19 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat (P - 1)) src) ->
    xa1 = Z_to_bv 64 (S + P + 15) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x1ac)%Z) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 18) x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data3.kr_p15 ())). Qed.

  Lemma mc_864 : forall m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat P) src) ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x198)%Z) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data3.kr_p16 ())). Qed.

  Lemma mc_90c : forall (K : nat) m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (3 <= P)%Z -> (17 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat (P - 3)) src) ->
    xa1 = Z_to_bv 64 (S + P + 13) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x240)%Z) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 16) x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data4.kr_p17 ())). Qed.

  Lemma mc_8e8 : forall m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat P) src) ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x21c)%Z) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data4.kr_p18 ())). Qed.

  Lemma mc_740 : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x74)%Z) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data4.kr_p19 ())). Qed.

  Lemma mc_71c : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P <= n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x50)%Z) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data4.kr_p20 ())). Qed.

  Lemma mc_714 : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P <= n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x48)%Z) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data4.kr_p21 ())). Qed.

  Lemma mc_6e4 : forall (K : nat) m1 bs (P : Z) xa1 xa2 xa3 xa4 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (0 <= P < n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    xa4 = Z_to_bv 64 (S + P + 1) ->
    evt usegs POST (ST (symaddr (Symbols.Ubsan.s_memcpy + 0x18)%Z) m1 x5 x6 x7 xa1 xa2 xa3 xa4 (Z_to_bv 64 1) x16 x17 x28).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data4.kr_p22 ())). Qed.

  Lemma memcpy_body : forall junk,
    rw_cells usegs m D [CB (Z.to_nat n) junk] -> bytes_at usegs m S src -> mem_inv usegs m ->
    evt usegs POST (ST (symaddr Symbols.Ubsan.s_memcpy) m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3).
Proof using AB LEN SEP.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) ["Proofs"] (F_memcpy_data4.kr_p23 ())). Qed.
End Proofs.

Lemma memcpy_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (src junk : list byte),
  bytes_at usegs m (bv_unsigned a1) src ->
  length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells usegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1)%Z ->
  mem_inv usegs m ->
  evt usegs (memcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_memcpy)) fc None m (seg_rom usegs)).
Proof.
ltac2:(KReplay.run1 (kr_t_F_memcpy ()) [] "h01xh12Hah24__p1h34__x1h44__x2h54__x3h64__x4h74__x5h81mh91yh:1Bh;2B0h<2B2h=3DSTh>1Fh?3H12h@3LENhA4LEN0hB2MIhC1RhD3SEPhE3SRChF7__arithhG4__ffhH7__sat13hI7__sat14hJ8__varmaphK5__withL2a0hM2a1hN2a2hO2a3hP2a4hQ2a5hR2a6hS2a7hT4cstrhU2fchV2gphW4junkhX1nhY2rahZ2s0h[2s1h\3s10h]3s11h^2s2h_2s3h`2s4ha2s5hb2s6hc2s7hd2s8he2s9hf2sphg3srchh2t0hi2t1hj2t2hk2t3hl2t4hm2t5hn2t6ho2tphp3z12p&0p;1p;2p;4p;3p;5p;<p;6p;7p;Zp;Bp;8g0000j1?Tg000Uj1LTg0013j1OTg0077j1STg03J`k20;Tg001Vk103Tg0028j1XTg004Fj21Tg01T_j4kTg00Kej2FTg009:R0j1CTg0050j39j1ZTg01Kaj2RTg00:Zj1`Tg00;:j3ATg01o8k405Tg0164j2PTg01UTj2wTg03KLj5tTg03LHj1rTg00LER1j16Tg003Kj1TTg00P>j2nTg00d`j20Tg03MAj5iTg00<Nj2hTg00=Aj1gTg00=jj28Tg00adj2dTg003iR2j2;Tg00`IR3j2=Tg01^^j2ETg00@mj2ITg01hHj3cTg00h=j1bTg00h[j4aTg00Mel<^Tg00i>k606Tg00NJj4\Tg00Lek204Tg00MHk302Tg00O1k101Tg01_`j2~Tg00OVj2yTg00P[j3xTg00aEj15Tg00cTj2>Tg00bUj1vTg00c3j2uTg01e\j3WTg01e0j2JTg01fEj2VTg00R0j1sTg01fcj4MTg00RNj1qTg00Rlj1pTg01bYj6oTg00d=j2GTg00SWj2YTg01gdj7mTg007\j1lTg01gAj3BTg00T:j3jTg01`Bj4QTg00T]j2zTg00U?j2{Tg00Ukj3|Tg00VJj4}Tg03N<mZ00Tg01_;l<_Tg01calB[Tg01dGj3fTg01`mj7]Tg01aQj7eTg01c=k807Tf2R4f1R5';f0R6'=p=3g020kR7/=6p=2g021IR8/I6p=<P8g026ZR9P8P8P0f4R0P1f3R:g0279P4P5P6M<_p=UP9P9P9P8P8P8g02;ZP1P1P1P2g02<:P:P4P5g02>WR;P7P6MB[p>0:P9P8P8P8P1P1f5R<P0P:P4P5P6M<_p>09P8P8P8P8P8P8P2P6P5P4P2P:P0P<f6R2f7R=f8R>f9R?MB[p>08A9856p=@Af856p=:P8P5g02;3P6CQp=NP5g027fR@g028ERAPAg028eRBP6g029lRCF]p=KP4P@PAPAPBP5P6Fep=4P4P@PAPAPBP8P5g02:LP6CQPCF]p=7P:P@PAPAPBP4P5P6L07p=D1056,04p=Hg02B1RC#?RD#?RE#?RF#?#?RG#?RH#LRI#ORJ%SDRK#L00;J%LG#O%LF#ORF$03\J%XFRGg021gRLP4fIRM,1IRNP5Ck1FF4%CN599PLP0fLRN,1IROg02GmRPfJRQ,1I#C/R4%`PRR3AH05fKRS,1IRTfMRU,1IRV53OA3VTO'P1wL2fXRTfWfVfUfTROfSRWfRRXfQRYfPRZfOR[fNPUPNPSPQPMfHfGfFfEfDfCfBfARMf@f?f>f=f<f;RQf:RSP?P>P=P2P:PLP=11I[RN%CV/R<=APRRRP4Dt%2NRP%rR#6%TDRR%THRH'nRV53N'0PLP>PNP=P<Di1FF=#6=3NV,0P1hI[%gI,8N,0P11IXRX#2RP11IZRZ#CRN/d;R[#6RL,;XRU/=VR\'01E7Z/;7=3XV,0PR]PPP\PPP6X08R\1E76X08R^PZO1R_/;7R`O1Ra,;XRb/=Vp-0Rc/IPA9cPPe9cPPP8P8P3P\P31=56#bX98X08PUPbP\P\P\P8P8g02F21;56Ca#<X88XX8PXPX%<XPLPaP\P\%66Ra#<X09P[P`PNP_P\P^PZPZ%<ZDU1I87H0:J09N:08PVPV%<V1@VVeM<^J06P4C\P]1FFSRS11IYRY#CR]599%6SR_1E7Y'@RNP9P8%Z9P1%Z8%65/@aA995620456402X99X09PSP_%<_P]P^PYO1P\P^PYPY%<YDUM<^P=C\PN1FFQRQ$01%6Q#211IWRW,~7187W1E7WRQ/@W'01=W7A98Q7'0'P11IO,E7P81yRH187R%2H187V[[%2RROg02CmRQAxRH5UW1%2V\Q^1Og02=kRO%5;RQ#5#5#5#5RH#5#5RW#5RN#5,>8R^%vC,u8R\1>8N5W8RN1>8W9W8\1>8Q1>8;R;':':':RQ':g02=?R\'J1>8H/:;,:NRN,:^/J\1JN\1JQ\%`O5AO5AO5AO3A%XOP8P81V80P4%s8ROCMP5P81V8<P:POCMCM%q8%p8ROPOP@PAPAPBPOP@PAPAPBP=Eo1G8KRK1G8DRD'N,KO54O1Y87R@97OD1NK@,KO54OFm%lARAPO1G8ERE/NK,KOPAPO%SC,G8R\97O@RQAB8K@9B8\1Y8R=j8IRR57O54OPAPOA7O@DP8PDg029EPRCQ,KO54ORKPAPO1G8CRC97O@R@AB8CE=7OR54OPAAB8CD=7ORAB8\D=7OR=4OK94OQ54O94O@CDCDCDCDCD1zOBP6P4g023GROg026:RB'I1{64=9OBdA|875C}bGbJbKX38X48X58X68X78X2c1@05,0<1=57A9807'0'P1@0<%20RB1;27=30V'0180V,0BA30=V,0B%2<A3<2V%2=A3=2V%22182V'03H3H[[[[[^38^48^58^68^78^2cP611ITRT,87P:1FFM#6fZ,1IPTfY,1IP0P2P=P>P?O;bFbHbIbpb?bTbAb;%2YA3YZVA3XZV%2Z18ZV'05HP3HebCb<b:P5P<P4P0P6NZ00WBWDW=W@WEXWGWgW8WUW>XnJXmJXlJXkJX]JX\JXeJXdJXcJXbJXaJX`JX_JX^JXSJXRJXQJXPJXOJXNJXMJXLJX[JXZJXjJXiJXhJXoJXVJXfJWYo"). Qed.
