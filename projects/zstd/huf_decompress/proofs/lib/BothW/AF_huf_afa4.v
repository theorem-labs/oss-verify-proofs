(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: no longer imports AF_huf_afa2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.

From OSSVerify.Proofs.zstd.huf_decompress.lib.Spec Require Import FseNCount FuzzProducer HufPure_FseDecomp HufPure_HufX1 HufPure_HufX2.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zstd.huf_decompress.lib.Lib Require Import Tac Arr Bytes ZBridge Walk RunConst Image Cells.
From OSSVerify.Proofs.zstd.huf_decompress.lib.Common Require Import DrvAgree FseRdKit HufWalkKit HufWalkKit2 HufWalkKit3.
From OSSVerify.Proofs.zstd.huf_decompress.lib.Common Require Import KXExec KXSound KXFull KXBridge KXMem KXTac KXGo KXPost KXFoot KXGoF KXChk KXGoM KXCell.
From OSSVerify.Proofs.zstd.huf_decompress.lib.AS Require PropExec.
From OSSVerify.Proofs.zstd.huf_decompress.lib.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zstd.huf_decompress.lib.LibA Require Import ExecF Shadow StepF.
From OSSVerify.Proofs.zstd.huf_decompress.lib.BothW Require Import BImg RtCells AProto ABase AMalloc_iface AProg_kit AHarness_iface Stdio_kit.
From OSSVerify.Proofs.zstd.huf_decompress.lib.Plain Require Import RF_huf_fa_iface.
From OSSVerify.Proofs.zstd.huf_decompress.lib.BothW Require Import AF_huf_fa_iface AF_huf_afa AF_huf_afa3.
From OSSVerify.Proofs.zstd.huf_decompress.lib.Common Require Import RunDraw.
From OSSVerify.Proofs.zstd.huf_decompress.lib Require KReplay.
Ltac2 kr_t_AF_huf_afa4 () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z3lorC56Stdlib6ZArith6BinInt1Z7testbitC47Corelib4Init9Datatypes3orbI47Corelib4Init5Logic2or00C46Stdlib4Bool4Bool<orb_true_iffK47Corelib4Init5Logic2eq01K47Corelib4Init5Logic2or02C56Stdlib6ZArith6BinInt1Z8lor_specC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z3oddC56Stdlib6ZArith6BinInt1Z8bit0_oddC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z6moduloC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z6divideK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z:mod_divideC47Corelib4Init5Logic5proj1K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3addK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega:ZMicromega=ZTautoCheckerK46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02C56Stdlib6ZArith6BinInt1Z9pow_add_rC56Stdlib6ZArith6BinInt1Z;pow_nonzeroI46Stdlib;setoid_ring<Ring_polynom5PExpr00I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4list02K46Stdlib;setoid_ring<Ring_polynom5PExpr04K46Stdlib;setoid_ring<Ring_polynom5PExpr07I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1C56Stdlib6ZArith6BinInt1Z9mul_reg_rC56Stdlib6ZArith6BinInt1Z4evenC56Stdlib6ZArith6BinInt1Z4succK47Corelib4Init5Logic2or01C56Stdlib6ZArith6BinInt1Z8even_mulC56Stdlib6ZArith6BinInt1Z:pow_succ_rC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z8negb_oddC47Corelib4Init5Logic9False_indK47Corelib4Init5Logic2ex01C56Stdlib6ZArith4Zdiv1Z>mod_mod_divideC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2I47Corelib4Init5Logic2eq00K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08C46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listC46Stdlib;setoid_ring<Ring_polynom:norm_substK47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op201C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203C56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7quotremC46Stdlib;setoid_ring8Ring_tac@ring_subst_niterK47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init5Logic5False00I47Corelib4Init5Logic2ex00K47Corelib4Init5Logic4True01I46Stdlib;setoid_ring<Ring_polynom3Mon00I47Corelib4Init5Logic4True00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions6bv_addC45stdpp9bitvector;definitions6bv_andC45stdpp9bitvector;definitions7bv_wrapC56Stdlib6ZArith6BinInt1Z4landC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC56Stdlib6ZArith6BinInt1Z2ltK46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z9mod_smallC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z9land_onesC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareC56Stdlib6ZArith6BinInt1Z8odd_succc59OSSVerify5KrLib5BothW;AF_huf_afa4?fa_sentinel_oddC1?~~~~~~~~~~~~~~~C45stdpp9bitvector;definitions@Z_to_bv_unsignedC45stdpp9bitvector;definitions?bv_add_unsignedC45stdpp9bitvector;definitions?bv_and_unsignedC45stdpp9bitvector;definitions9bv_shiftlC45stdpp9bitvector;definitionsBbv_shiftl_unsignedC4ELinuxProcessSemantics5Riscv3Sem5alu64K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes:comparison00K4ELinuxProcessSemantics5Riscv5Instr5aluop03K4ELinuxProcessSemantics5Riscv5Instr5aluop01C45stdpp9bitvector;definitions5bv_orc59OSSVerify5KrLib5BothW;AF_huf_afa4=fa_sentinel_aC1?~~~~~~~~~~~~~~~C45stdpp9bitvector;definitions>bv_or_unsignedK4ELinuxProcessSemantics5Riscv5Instr5aluop09I47Corelib4Init9Datatypes6option00C59OSSVerify5KrLib4LibA5ExecF3rngC1?~~~~~~~~~~~~~~~C56Stdlib6ZArith6BinInt1Z4log2C59OSSVerify5KrLib3Lib5Frame3mkRC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib8PropExec7seg_romC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib6MState2MSC1?~~~~~~~~~~~~~~~K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=access_report00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C59OSSVerify5KrLib3Lib6MState;lit_add_litC1?~~~~~~~~~~~~~~~C4ELinuxProcessSemantics5Riscv7Prelude4zextC59OSSVerify5KrLib3Lib8PropExec8alu_srliC1?~~~~~~~~~~~~~~~C56Stdlib6ZArith6BinInt1Z6shiftrK4ELinuxProcessSemantics5Riscv5Instr5instr01C45stdpp9bitvector;definitions9bv_signedC59OSSVerify5KrLib3Lib8PropExec5v_luiC1?~~~~~~~~~~~~~~~C45stdpp9bitvector;definitions9bv_concatC4ELinuxProcessSemantics5Riscv7Prelude4sextC59OSSVerify5KrLib3Lib8PropExec5b_luiC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib8PropExec4v_orC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib8PropExec6alu_orC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common8FseRdKit3sm1C1?~~~~~~~~~~~~~~~C56Stdlib6ZArith6BinInt1Z6to_natC59OSSVerify5KrLib6Common8FseRdKit;brute_rangeC1?~~~~~~~~~~~~~~~C56Stdlib6ZArith6BinInt1Z6eqb_eqK4ELinuxProcessSemantics5Riscv5Instr5instr0;C59OSSVerify5KrLib3Lib8PropExec7v_addiwC1?~~~~~~~~~~~~~~~C45stdpp9bitvector;definitions8bv_swrapC4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics5Riscv3Sem5alu32C59OSSVerify5KrLib3Lib8PropExec7w_addiwC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common8FseRdKit3sm2C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common8FseRdKit3sm3C1?~~~~~~~~~~~~~~~K4ELinuxProcessSemantics5Riscv5Instr5instr08C59OSSVerify5KrLib3Lib8PropExec6v_xoriC1?~~~~~~~~~~~~~~~K47Corelib7Numbers7BinNums1Z03C59OSSVerify5KrLib3Lib8PropExec8alu_xoriC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common:HufWalkKit3nsmC1?~~~~~~~~~~~~~~~C56Stdlib6ZArith6BinInt1Z4lxorC59OSSVerify5KrLib3Lib8PropExec7alu_andC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib8PropExec5v_subC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib8PropExec7alu_subC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common:HufWalkKit4pc_aC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib8PropExec5v_addC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib8PropExec7alu_addC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common:HufWalkKit4pc_bC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common:HufWalkKit4pc_cC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib8PropExec6v_addiC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib4StepDunsigned_Z_to_bv_addC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib8PropExec8alu_addiC1?~~~~~~~~~~~~~~~K4ELinuxProcessSemantics5Riscv5Instr5instr0BC59OSSVerify5KrLib3Lib8PropExec5v_mulC1?~~~~~~~~~~~~~~~C4ELinuxProcessSemantics5Riscv3Sem7mul_divC59OSSVerify5KrLib3Lib8PropExec5m_mulC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common:HufWalkKit4pc_dC1?~~~~~~~~~~~~~~~K4ELinuxProcessSemantics5Riscv5Instr5instr0<C59OSSVerify5KrLib3Lib8PropExec7v_srliwC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib8PropExec7w_srliwC1?~~~~~~~~~~~~~~~K4ELinuxProcessSemantics5Riscv5Instr5instr03C59OSSVerify5KrLib3Lib8PropExec9b_addsextC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib7ZBridge;zr_land_litC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib7ZBridgeAunsigned_lit_landC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib7ZBridge6zr_litC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib7ZBridge9zr_shiftrC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib7ZBridgeBinr64_unsigned_litC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib8PropExec6v_srliC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib8PropExec5v_andC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib4LibA5ExecF4evtFC1?~~~~~~~~~~~~~~~C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01K4ELinuxProcessSemantics5Riscv5Instr5instr09K4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics5Riscv3Sem4execC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemanticsCinterp_eff_accessesC59OSSVerify5KrLib4LibA5StepF<lift_resultFC1?~~~~~~~~~~~~~~~K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=access_report01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallK47Corelib4Init9Datatypes4prod01C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC59OSSVerify5KrLib4LibA5StepF9stepF_genC1?~~~~~~~~~~~~~~~C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=step_accessesC59OSSVerify5KrLib4LibA5ExecF6acc_inC1?~~~~~~~~~~~~~~~K47Corelib5Lists7ListDef6Forall01K4ELinuxProcessSemantics5Riscv5Instr5instr0:C59OSSVerify5KrLib6Common8FseRdKit8all_fromC1?~~~~~~~~~~~~~~~C47Corelib4Init5Logic6eq_symC59OSSVerify5KrLib4LibA5ExecF=evtF_step_accC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib5BothW4BImg5bsegsC1?~~~~~~~~~~~~~~~K4ELinuxProcessSemantics5Riscv5Instr5aluop07I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=memory_accessK4ELinuxProcessSemantics5Riscv5Instr5aluop06K4ELinuxProcessSemantics5Riscv5Instr5aluop0:K4ELinuxProcessSemantics5Riscv5Instr5aluop02C4ELinuxProcessSemantics5Riscv3Sem2w0C59OSSVerify5KrLib3Lib6MState6w0_litC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib4LibA5ExecF9footprintC1?~~~~~~~~~~~~~~~K4ELinuxProcessSemantics5Riscv5Instr5mulop01C59OSSVerify5KrLib6Common5KXTac4zregC1?~~~~~~~~~~~~~~~C47Corelib5Lists7ListDef3mapI47Corelib5Lists7ListDef6Forall00C59OSSVerify5KrLib6Common4KXGo>Forall_map_iffC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXTac4ztabC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXTac4zshzC1?~~~~~~~~~~~~~~~K59OSSVerify5KrLib3Lib5Cells4cell01C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib5Cells:cells_sizeC1?~~~~~~~~~~~~~~~K47Corelib4Init9Datatypes3nat02C59OSSVerify5KrLib3Lib3Mem7mem_invC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib5Frame5munchC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib5Frame5wmonoC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib5BothW?AF_huf_fa_iface=fast_args_okAC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib5BothW:AF_huf_afa7afa_sp0C1?~~~~~~~~~~~~~~~C47Corelib4Init9Datatypes3appC46Stdlib5Lists4List:Forall_appC59OSSVerify5KrLib6Common5KXTac2kEC1?~~~~~~~~~~~~~~~C69OSSVerify5KrLib6Common7KXSound3KXS9kentry_okC1?~~~~~~~~~~~~~~~K59OSSVerify5KrLib6Common8KXBridge4zexp02C1?~~~~~~~~~~~~~~~K59OSSVerify5KrLib6Common8KXBridge4zexp01C1?~~~~~~~~~~~~~~~K59OSSVerify5KrLib6Common8KXBridge4zexp03C1?~~~~~~~~~~~~~~~K59OSSVerify5KrLib6Common5KXTac2zk06C1?~~~~~~~~~~~~~~~K59OSSVerify5KrLib6Common5KXTac2zk01C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common4KXGo;atom_rangesC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXTac6zk_entC1?~~~~~~~~~~~~~~~K69OSSVerify5KrLib6Common6KXExec3KX24expr02C1?~~~~~~~~~~~~~~~C47Corelib4Init9Datatypes6lengthK69OSSVerify5KrLib6Common6KXExec3KX25saddr01C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXTac3zsaC1?~~~~~~~~~~~~~~~C56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC59OSSVerify5KrLib6Common8KXBridge4zdenC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib6MStateCZ_to_bv_bv_unsignedC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common4KXGo;zk_range_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common4KXGo>atom_ranges_okC1?~~~~~~~~~~~~~~~K47Corelib4Init5Logic3and01C69OSSVerify5KrLib6Common7KXSound3KXS7know_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXTac6shz_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common4KXGo6shz_ofC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXTac6tab_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common4KXGo7tabs_ofC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXTac9region_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXTac6zr_regC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXGoF6win_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXGoF5zw_okC1?~~~~~~~~~~~~~~~K47Corelib5Lists7ListDef6Forall02C59OSSVerify5KrLib6Common5KXGoM6unp_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXGoM8unp_raccC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXGoF8shz_raccC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common4KXGoCForall2_map_Z_to_bvC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common8KXBridge9zatoms_ltC1?~~~~~~~~~~~~~~~C46Stdlib5Lists4List7forallbK46Stdlib5Lists4List7Forall201C59OSSVerify5KrLib6Common8KXBridge:kx_regs_okC1?~~~~~~~~~~~~~~~K69OSSVerify5KrLib6Common6KXExec3KX24expr01C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common8KXBridge2zxC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common8KXBridge5lnormC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common8KXBridge4mkRlC1?~~~~~~~~~~~~~~~C69OSSVerify5KrLib6Common7KXSound3KXS7regs_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common8KXBridge7kx_valsC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common8KXBridge6kx_envC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXTac7kE_atomC1?~~~~~~~~~~~~~~~C47Corelib4Init5Peano2ltC69OSSVerify5KrLib6Common6KXExec3KX22evC1?~~~~~~~~~~~~~~~K69OSSVerify5KrLib6Common6KXExec3KX26kentry01C1?~~~~~~~~~~~~~~~K69OSSVerify5KrLib6Common6KXExec3KX26kentry06C1?~~~~~~~~~~~~~~~K69OSSVerify5KrLib6Common6KXExec3KX29sym_state01C1?~~~~~~~~~~~~~~~K69OSSVerify5KrLib6Common6KXExec3KX27scripts01C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXChk8kxl_execC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common8KXBridge<reads_scopedC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXGoM6rv_chkC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXGoM9rv_chk_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXChk5rv_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXChk>kxl_know_finalC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib5BothW?AF_huf_fa_iface?fast_args_postAC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common8KXBridge:rfull_mkRlC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXGoM8sc_auto3C1?~~~~~~~~~~~~~~~C46Stdlib5Lists4List6filterC69OSSVerify5KrLib6Common7KXSound3KXS9scs_denotC1?~~~~~~~~~~~~~~~C69OSSVerify5KrLib6Common7KXSound3KXS8sc_denotC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXGoM<kx_scs_bulk3C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXGoM9acc_auto3C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXFoot4accPC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXGoM@kx_accs_ok_part3C1?~~~~~~~~~~~~~~~C69OSSVerify5KrLib6Common6KXExec3KX25s_logC1?~~~~~~~~~~~~~~~C69OSSVerify5KrLib6Common7KXSound3KXS8log_flatC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost<kx_regs_keepC1?~~~~~~~~~~~~~~~C69OSSVerify5KrLib6Common7KXSound3KXS9mem_denotC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib5Cells5csizeC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXCell;kx_rwc_consC1?~~~~~~~~~~~~~~~C47Corelib4Init5Logic5proj2C59OSSVerify5KrLib3Lib6MState6ret_pcC1?~~~~~~~~~~~~~~~K4ELinuxProcessSemantics5Riscv5Instr5instr04C45stdpp9bitvector;definitions6bv_notC59OSSVerify5KrLib3Lib6MState;ret_pc_foldC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib4Step@Z_to_bv_lit_selfC1?~~~~~~~~~~~~~~~C56Stdlib6ZArith6BinInt1Z7add_0_rK59OSSVerify5KrLib3Lib5Cells4cell05C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib5Frame?stk_of_rw_cellsC1?~~~~~~~~~~~~~~~K46Stdlib9micromega6VarMap1t03C59OSSVerify5KrLib3Lib5Frame9stk_mergeC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib5BothW:AF_huf_afa:afa_rwc_cbC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib4LibA5ExecF9evtF_doneC1?~~~~~~~~~~~~~~~C56Stdlib5Arith8PeanoNat3Nat3ltbK69OSSVerify5KrLib6Common6KXExec3KX24expr03C1?~~~~~~~~~~~~~~~C47Corelib5Lists7ListDef3nthC59OSSVerify5KrLib6Common8KXBridge7kx_regsC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost8kE_atomsC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost?kx_regs_keep_okC1?~~~~~~~~~~~~~~~C69OSSVerify5KrLib6Common6KXExec3KX26s_regsC1?~~~~~~~~~~~~~~~C69OSSVerify5KrLib6Common6KXExec3KX24s_pcC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXChk<kx_run_evtFLC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXGoM<kx_pendingFmC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib4Step8rw_cellsC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib5Frame3stkC1?~~~~~~~~~~~~~~~C46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses7rew_iffC59OSSVerify5KrLib6Common5KXGoM:zk_word_okC1?~~~~~~~~~~~~~~~K46Stdlib5Lists4List7Forall202C59OSSVerify5KrLib6Common6KXPost7kx_pickC1?~~~~~~~~~~~~~~~I59OSSVerify5KrLib3Lib5Cells4cell00C1?~~~~~~~~~~~~~~~I47Corelib4Init9Datatypes3nat00I59OSSVerify5KrLib6Common5KXTac2zk00C1?~~~~~~~~~~~~~~~I69OSSVerify5KrLib6Common6KXExec3KX25saddr00C1?~~~~~~~~~~~~~~~K47Corelib4Init9Datatypes3nat01I59OSSVerify5KrLib6Common8KXBridge4zexp00C1?~~~~~~~~~~~~~~~I69OSSVerify5KrLib6Common6KXExec3KX24expr00C1?~~~~~~~~~~~~~~~I69OSSVerify5KrLib6Common6KXExec3KX26kentry00C1?~~~~~~~~~~~~~~~I46Stdlib5Lists4List6Exists00I69OSSVerify5KrLib6Common6KXExec3KX23env00C1?~~~~~~~~~~~~~~~I69OSSVerify5KrLib6Common6KXExec3KX29sym_state00C1?~~~~~~~~~~~~~~~I69OSSVerify5KrLib6Common6KXExec3KX28sidecond00C1?~~~~~~~~~~~~~~~I69OSSVerify5KrLib6Common6KXExec3KX27scripts00C1?~~~~~~~~~~~~~~~I69OSSVerify5KrLib6Common6KXExec3KX26sentry00C1?~~~~~~~~~~~~~~~C4ELinuxProcessSemantics5Riscv3Sem2w1C59OSSVerify5KrLib3Lib6MState6w1_litC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib5BothW?AF_huf_fa_ifaceDAHUF_FAST_ARGS_STACKC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib5BothW;AF_huf_afa38afa_was0C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib5Plain?RF_huf_fa_iface6jt_lenC1?~~~~~~~~~~~~~~~C56Stdlib6ZArith6BinInt1Z3divC59OSSVerify5KrLib3Lib3Mem8bytes_atC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common7RunDraw:atop_rangeC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib8RunConst4ATOPC1?~~~~~~~~~~~~~~~C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz02C59OSSVerify5KrLib4LibA6Shadow:unpoisonedC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib4Spec9AsanEmbed4shadC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib4LibA6Shadow5nshadC1?~~~~~~~~~~~~~~~C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega=RingMicromega5Psatz07C59OSSVerify5KrLib4LibA6Shadow8shad_divC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib5Frame=disjoint_fromC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib4LibA6Shadow@unpoisoned_munchC1?~~~~~~~~~~~~~~~C47Corelib4Init5Logic7and_indC59OSSVerify5KrLib5BothW:AF_huf_afa7afa_boxC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib4Spec9FseNCount4ZnthC1?~~~~~~~~~~~~~~~K59OSSVerify5KrLib6Common8KXBridge4zexp04C1?~~~~~~~~~~~~~~~C46Stdlib5Lists4List:length_mapC59OSSVerify5KrLib6Common4KXGo>zr_ok_bytes_atC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXGoM5zu_okC1?~~~~~~~~~~~~~~~C56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C59OSSVerify5KrLib6Common5KXGoM6zur_okC1?~~~~~~~~~~~~~~~K69OSSVerify5KrLib6Common6KXExec3KX24expr05C1?~~~~~~~~~~~~~~~K69OSSVerify5KrLib6Common6KXExec3KX28sidecond06C1?~~~~~~~~~~~~~~~K69OSSVerify5KrLib6Common6KXExec3KX28sidecond01C1?~~~~~~~~~~~~~~~C69OSSVerify5KrLib6Common6KXExec3KX26erangeC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost<kx_erange_evC1?~~~~~~~~~~~~~~~C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbK4ELinuxProcessSemantics5Riscv5Instr5instr05C56Stdlib6ZArith6BinInt1Z7eqb_neqC59OSSVerify5KrLib3Lib9LiaTuning9zify_doneC1?~~~~~~~~~~~~~~~C56Stdlib6ZArith6BinInt1Z;log2_nonnegC56Stdlib6ZArith6BinInt1Z<log2_le_monoc59OSSVerify5KrLib5BothW;AF_huf_afa48afa_popcC1?~~~~~~~~~~~~~~~K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega5Tauto8GFormula06C69OSSVerify5KrLib6Common6KXExec3KX26edenotC1?~~~~~~~~~~~~~~~K46Stdlib9micromega:ZMicromega;ZArithProof01c59OSSVerify5KrLib5BothW;AF_huf_afa46AFA_J0C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib4Spec9AsanEmbed6ASHOFFC1?~~~~~~~~~~~~~~~K4ELinuxProcessSemantics5Riscv5Instr5aluop05K4ELinuxProcessSemantics5Riscv5Instr;branch_cond03K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01c59OSSVerify5KrLib5BothW;AF_huf_afa48AFA_F18'C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib5BothW9Stdio_kit@rclean_transportC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib5BothW9Stdio_kit6rcleanC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib5BothW:AF_huf_afa8afa_kshzC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXTac9kshz_factC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXGoM5apartC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib5Cells8cells_atC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib3Mem5wr_atC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib5Frame:munch_reflC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib5Frame:wmono_reflC1?~~~~~~~~~~~~~~~K59OSSVerify5KrLib6Common5KXTac2zk0:C1?~~~~~~~~~~~~~~~K59OSSVerify5KrLib6Common5KXTac2zk04C1?~~~~~~~~~~~~~~~K59OSSVerify5KrLib6Common5KXTac2zk03C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common4KXGo8zk_wr_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXGoM9apart_subC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common4KXGo:zk_disj_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXTac3zleC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common4KXGo7zshz_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXGoF7zshr_okC1?~~~~~~~~~~~~~~~K69OSSVerify5KrLib6Common6KXExec3KX26sentry01C1?~~~~~~~~~~~~~~~K69OSSVerify5KrLib6Common6KXExec3KX26kentry07C1?~~~~~~~~~~~~~~~K69OSSVerify5KrLib6Common6KXExec3KX26kentry08C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost;kx_log_in_bC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost<kx_log_in_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost7win_ivlC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXMem:log_insideC1?~~~~~~~~~~~~~~~C69OSSVerify5KrLib6Common6KXExec3KX26a_baseC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost2ezC1?~~~~~~~~~~~~~~~C69OSSVerify5KrLib6Common6KXExec3KX25a_offC1?~~~~~~~~~~~~~~~C69OSSVerify5KrLib6Common7KXSound3KXS5elenZC1?~~~~~~~~~~~~~~~K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega5Tauto8GFormula02C69OSSVerify5KrLib6Common7KXSound3KXS9elenZ_litC1?~~~~~~~~~~~~~~~C69OSSVerify5KrLib6Common7KXSound3KXS6estartC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost<estart_ez_kEC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib5Frame6insideC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost?log_inside_monoC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXMem<kx_munch_logC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXMem:kx_stk_logC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXMem<kx_wr_at_logC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXMem<kx_wmono_logC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost;kx_log_wr_bC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost<kx_log_wr_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common5KXMem>kx_mem_inv_logC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost<log_apart_ezC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost?log_apart_ez_okC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost9estart_ezC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXCell>kx_cell_store8C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib6Common6KXPost5ez_okC1?~~~~~~~~~~~~~~~C47Corelib4Init3Nat3addC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC59OSSVerify5KrLib6Common5KXMem?kx_bytes_at_logC1?~~~~~~~~~~~~~~~C69OSSVerify5KrLib6Common7KXSound3KXS<ealign_soundC1?~~~~~~~~~~~~~~~C69OSSVerify5KrLib6Common6KXExec3KX26ealignC1?~~~~~~~~~~~~~~~c59OSSVerify5KrLib5BothW;AF_huf_afa4?afa_even_of_divC1?~~~~~~~~~~~~~~~C56Stdlib6ZArith6BinInt1Z4of_NC45stdpp9bitvector;definitions=bv_wrap_smallI47Corelib4Init5Peano2le00C46Stdlib9micromega;ZifyClasses;rew_iff_revc59OSSVerify5KrLib5BothW;AF_huf_afa4@afa_sentinel_addC1?~~~~~~~~~~~~~~~C47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes3fstC59OSSVerify5KrLib6Common5KXMem?kx_rw_cells_logC1?~~~~~~~~~~~~~~~C46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses8or_morphC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Nat2Z6inj_lec59OSSVerify5KrLib5BothW;AF_huf_afa46AFA_J1C1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib4LibA6Shadow4KLOWC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib4LibA6Shadow5KHIGHC1?~~~~~~~~~~~~~~~c59OSSVerify5KrLib5BothW;AF_huf_afa47afa_wasC1?~~~~~~~~~~~~~~~C59OSSVerify5KrLib3Lib5Frame3ivlC1?~~~~~~~~~~~~~~~C46Stdlib9micromega8ZifyInst7Inj_Z_Zc59OSSVerify5KrLib5BothW;AF_huf_afa46AFA_J2C1?~~~~~~~~~~~~~~~".
Import ListNotations. Import KXS.
Open Scope Z_scope.
Set Warnings "-notation-for-abbreviation".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Notation zlen l := (Z.of_nat (length l)).


Lemma fa_sentinel_a : forall x c, 0 <= x -> 0 <= c <= 8 -> (Z.lor x 1 ≪ c mod 18446744073709551616) mod 512 <> 0.
Proof.
ltac2:(KReplay.run1 (kr_t_AF_huf_afa4 ()) [] "p'0h04__x1h11zh27__arithh35heq_yh44__ffh58__varmaph65__with71Hh84__p1h92EVh:1Eh;1bi001bh<2b1h=2b2h>1yh?2Hch@2HqhA3Hq'hB2HxhC1OhD1PhE1chF1ehG7fv_listhH8hyp_listhI3lmphJ1qhK1xi011xp&0p;1p;2p;3p;6p;4p;5p;7p;8p;:p;<g0000j13Tg000Uj1=Tg0013j2?Tg001OR0j2TTg001jj28Tg002Gj2HTg002hj2BTg003Ej2aTg003_j2iTg004?j2XTg004Yj3UTg0053k309Tg005Uj67Tg0063j1STg006Pk103Tg0072j6>Tg007Nj24Tg007kR1j20Tg008Hj2;Tg008hj1RTg009Aj2]Tg009aj1QTg00:Aj1GTg00:aj1hTg00;?j1gTg00;]j1fTg00<Hj2ATg00<kj2eTg00=Mj3dTg00=lj4cTg00>^k308Tg00?Bk407Tg00?]j1DTg00@BR2j26Tg00@_R3j2JTg00A<k206Tg00AZk205Tg00B=j3bTg00B`j3_Tg00CCk202Tg00Cok600Tg00DSj1~Tg00E5j5}Tg00EXj4|Tg00F=j1yTg00Fgj2PTg00GGj3MTg00Ggj2OTg00HQj3FTg00I;j1vTg00Icj4uTg00JIj7tTg00K8j5sTg00K[j15Tg00L9j1`Tg00LWj3rTg00M1j2YTg00MSj3qTg00N7j1NTg00NUj1wTg00O7j2pTg00OVj4oTg00P0j4zTg00PVj2nTg00Q6j3{Tg00Q_j3LTg00R9j4VTg00Rdj7mTg00SHk601Tg00Slj7lTg00TPj8kTg00U4m:04Tg00Uel<jTg00VRR4f0R5'?p=Cg00W0R6g00WPR77L5p=1%35#3p=\%35#3#3#3p=[%35#3#3#3#3#3#3#3p=@g00X0R8?L54p=<1X85p=9f1R9=L85p=2P8P9g00XNP5CVp=EP9g00Y5R:g00YTR;P;g00Z4R<P5g00ZTFmp=:P9P:P;P;P<P5J01p=WP8P9g00[4P5CVp=If2R=P:P;P;P<P9P5Flp=^f3R>P:P;P;P<P=P9P5Gkp=KP8P4P9P3P1P2g00[[R?g00\8R@g00\URAP5N:04p=xP8P4P=P3P1P2P?P@PAg00]6RAP9P5M<jp=Z%C9R?g00]eR2#3R1#3R3#3RB#=RC,?9,T?P6%=2RD,8>RE/H4RF%15RGX;6RHP61H>41HD4RI'BPHP01B95#1%1=%19R0'aRJ[1a0G1B=9#1[R01B>=#1\J1i95P5n2001000000120000000X=6X<6RJP0^=6^<6R0P5f4RG/H4RKPI%1K%1I1X67RI3UO3b7PFB09>D4E7%SERF&03EE>%1F18GDP8P8%=1RF/4G,05RE%\B#[RB#3#\#[#@#@#@#@#@#@#=RK,;5%=BRB';#<#RX18P81;EBRL%<5#RX18%<LRLf5RM,4F,09RN/;B#<f6RO,4F,0=RP,]B[1]BNRQ1;PB#<[18ODRP#9129Pg00^JRP#QRR%GPRP%h8RS%g8RT%f8RU1A8B1A84RV'E,:U'W1eU<RWP5P=PIAd849R4Ccb4b5b6%<Bg00_6RX[P5b2b3:08NBP5H07PQg00_SP8f7RQ,4F,0>105BRN'2X18PXP5f9RY,4F,0M/2NP8f:RZ%D3#=R3/6ZR['JR\,4F125BX18f;R]/8DR^#912O^R^eR_P^PRPP20689R`PT1A83Ra20582RbAb8abRa5_8'E,:UPWP5P=PI2025=#1dP4CcR4b4b5b6X081635Rc,J5,23^08P5f<RdO1b2b3123\P8P314F5R\/2BX18%9B163]Re,J]P5E>b714FZ14F['0RfPFPZP[P_P^p-0R[PRPPP`PTPU1IVb,:URgPUP:P;P;P<P>J00R<5^U%~;R;PgCKPWP4b4b5b6X08W8Rg%C5/T9P?[^08^8[R?P51?dCPdPZO3b2b3P_P^PRPPP`PTPU1A8CR^,Ib,:U9^U<R<P;1IVa,:UCKPWP4b4b5b6X08X8[1?5C,T9R_1639#C[^08^8[P5%CdPdPZO3b2b3D}E>12fBPQ14FeRe,0=Rf14F]R:PFP]18dDRh#912QhRheRiPhPRPPPSPT1A8F/EV,:U,WUPWP4b4b5b6%<FPX[P5b2b3PiPhPgP?P5f=Rh/?CPhP]O3b2b3C|P810=B163dRi,4FRS,0>Rj14FdRk'0Rl,25X18P810:eRe10>5/2lX18%y8Rl/PlRl#Q%Gl%Q89M8S9M8k9M8>%G8PAP5P91O82RA1O81R1%D2R2,O8R>5F85F8RkAF8A>=F81R1g00_mR>PI1xD9g00`I,P8%v8'P#GP8P@AZD5kAZD51CubI#1dFtbGbH10=e10f:'2ePBP5E>10Q:P9E7Ds12QfP8Pj%55#1X>818hDRj#9f8Rf/2jRjePjPRPPP`PTAb8^bR^1A8D5_8/Ea,:UPWP4b4b5b6X0816C5/JD/2c^08P5f>RcO1b2b316Cd#`/2iP816ChRi#`Rd10M\#5#1X18P814Fi,0FR\10M5#5#1X18P6%5G%5\'BPHPJP0P5%5MRa16Cc,4FRb,0F#5Rj%1a%1jP6%5FRa%5b'BPHPJP0P5Paf?R0,6C,4F#5RJ%1a%1J;rIO3b7Pj1YFbE73UO3b710G\#51YG\E714Fd18cDRc#912YcRcePcPRPPP`PTPUP<P;1IV^,:UCKPWP4b4b5b6X08X8[16C9#C\_^08^8[P5%C0P0PhO3b2b39qFiE7163hP5E>b7PfP5E7%5f#1P6%5YPHP5%SY#NRH%wYE7%1HP6%SZ%N5#1X;6P5P7P]E>%N7R]#1P6P]P6P[P5PXg00a1n0110000020000XF6P>P7P5E>PX1pX5b7b9b9b9bAbDW@XJ8P9P5O2n2001000000121101000b:W:%RLe1;EK/;BPEPKPBP812KNX18%32#D#D#D#=,4FRF10FB#9CoCzE71n5G18MDRM#9125MRMePMPgP?P51?OCPOPGO3b2b39{5GE7b>bCW?WBXE8XK8o"). Qed.


Lemma fa_sentinel_odd : forall y c, 0 <= y -> Z.odd y = true -> 0 <= c <= 8 -> (y ≪ c mod 18446744073709551616) mod 512 <> 0.
Proof.
ltac2:(KReplay.run1 (kr_t_AF_huf_afa4 ()) [] "p'0h04__x1h11zh27__arithh34__ffh48__varmaph55__with64__p1h71Hh82EVh91Eh:1bi001bh;2b1h<2b2h=1yh>2Hch?2Hqh@3Hq'hA2HyhB1OhC1PhD1chE1ehF7fv_listhG8hyp_listhH3lmphI1qi011xp&0p;1p;2p;3p;4p;6p;5p;7p;8p;:p;<g0063j1RTg0000j12Tg000Uj1<Tg0013j2>Tg001OR0j2LTg007Nj23Tg007kR1j20Tg008Hj2:Tg008hj1QTg009Aj2]Tg009aj1OTg00:Aj1CTg00:aj1xTg00;?j1qTg00;]j1oTg00<Hj2=Tg00<kj2hTg004?j2PTg00=Mj3eTg00=lj4WTg00>^j3dTg00?Bj4cTg00?]j1ATg00@BR2j26Tg00@_R3j2FTg00A<j2bTg00AZj2aTg00B=j3TTg00B`j3STg00CCj2`Tg0072j6?Tg00Cok604Tg00DSk103Tg00E5k502Tg00EXk401Tg00F=k100Tg00Fgj2JTg00GGj3HTg00Ggj2ITg00HQj3ETg00I;j1yTg00Icj4wTg00JIj7tTg005Uj68Tg00K8j5pTg00K[j15Tg00L9j1ZTg002hj2BTg003Ej2XTg003_j2nTg00LWj3mTg00M1j2YTg004Yj3lTg00MSj3kTg00N7j1KTg00NUj1jTg00O7j2rTg00OVj4sTg00P0j4iTg00PVj2uTg00Q6j3vTg00Q_j3MTg00R9j4^Tg00Rdj7gTg00SHj6fTg00Slj7{Tg00TPj8|Tg00U4l:}Tg00Uel<~Tg00VRR4f0R5'>p=9g00W0R6g00WPR77M5p=1%25#2p=V%25#2#2#2p=U%25#2#2#2#2#2#2#2p=@g00X0R8?M54p=;P8f1R9g00XNP5C^p=DP9g00Y5R:g00YTR;P;g00Z4R<P5g00ZTFgp=7P9P:P;P;P<P5Efp=[AM895p=4P8P9g00[4P5C^p=Gf2R=P:P;P;P<P9P5F{p=_f3R>P:P;P;P<P=P9P5G|p=NP8P4P9P3P1P2g00[[R?g00\8R@g00\URAP5M:}p=zP8P4P=P3P1P2P?P@PAg00]6RAP9P5M<~p=\%99R?%R=#1%9=g00]eR2#2R1#2R3#2RB#<RC,>='LP8f4RD%<1RE/3>'0RF%VB#URB#2#V#U#@#@#@#@#@#@#<RG,:5%<BRB':#;#QX18P81:FBRH%;5#QX18%;HRHf5RI13ED'0RJ/:B#;f6RK13EI'0RL,]B[1]BJRM1:LB#;[g00^JRL#ORN%CLRL%x8RO%q8RP%o8RQ1=8B1=84RR'D,7Q'[1hQ<RSP5P=1P67RTAe849R4CWb3b4b5%;Bg00_6RU[P5b29dJBP5CcPMg00_SP8f7RM13EK'0105BRK'4X18PUP5f9RJf8RV,3E'0/4KP8%A3#<R3/6JRW,FJRX,3E145BX18PNPL1b89RYPP1=83RZ1a82R[AT8Z[RZ5S8'D,7QPSP5P=PT1`5=#1dP4CWR4b3b4b5X081635R\,F5,43^08P5f:R]O1b2143XP8P313E5RX/4BX181P8B163]R^,F]P5E?b713EJ13EW'0R_PEPJPWp-0RWPNPLPYPPPQ1GR[,7QRJPQP:P;P;P<P>J04R<5_Q&03;R;PJCNPSP4b3b4b5X08W6RJ%95/L9P?[^08^6WR?P51>]CP]PMO3b2PNPLPYPPPQ1=8CR:,G[,7Q9_Q<R<P;1GRZ,7QCNPSP4b3b4b5X08X6W1>5C,L9R`1639#9[^08^6WP5%9]P]PMO3b2I02E?14_Bf;R_13E^R^,0=RM13E]RaPEP]PNPLPOPP1=8E/DR,7Q,[QPSP4b3b4b5%;EPU[P5b2PJP?P51>_CP_PVO3b2H01P810=B163_RV,3ERO,0>Rb13E_Rc'0Rd,45X18P810a^R^10>5/4dX18&008Rd/JdRd#O%Cd%O89H8O9H8c9H8>%C8PAP5P91I82RA1I81R1%A2Rc,I8RO5E85E8RdAE8AO=E81R1g00_mROPT%<2R2/z9g00`I,J8%y8'J#CP8P@A\25dA\251CwbH#1dFtbFbG10=^10Ma'4ePBP5E?10_aP9E8Dp14_MP8Pb%55#1X=8PNPLPYPPAT8:[R:1=825S8/DZ,7QPSP4b3b4b5X0816C5/F2/4\^08P5f<R\O1b216C_#Z/4VP816C\RV#ZR210IX#5#1X18P813EV,0ERX10I5#5#1X18P6%5D%5X'B%15RZX:6R[P01B95#1%1=%19R0'XRb[1X0Z1B=9#1[R01B>=#1\b1n95P5n2001000000120000000X<6X;6RbP0^<6^;6R0P5%5IRIf=R=,6C,3ERZ,0E#5RM%1I%1MP6%5ERI%5Z'BP[PbP0P5PIf>R0,6C,3E#5Rb%1I%1b;mTO3b7PM1YEZE83lO3b710DX#51YDXE813E2PNPLPYPPPQP<P;1GR:,7QCNPSP4b3b4b5X08X6W16C9#9\`^08^6WP5%9=P=P]O3b29kEVE8163\P5E?b7P\P5E8%5\#1P6%5=P[P5%R=#KR[%j=E8%1[P6%R0%K5#1X:6P5P7P_E?%K7R_#1P6P_P6PWP5PUg00a1n0110000020000XE6POP7P5E?PU1rU5b7b8b8b8b@bCW?XI8P9P5O2n2001000000121101000b9W9%QHe1:FG/:BPFPGPBP814GKX18%2c#A#A#A#<,3ERE10EB,P8CsCiE81uD>PJP?P51>DCPDP9O3b29vD>E8W>WBWAXD8X=8o"). Qed.


Lemma afa_sentinel_add : forall (y c : word), Z.even (bv_unsigned y) = true -> bv_unsigned c <= 8 ->
  bv_unsigned (alu64 ALU_SLL (alu64 ALU_ADD y (Z_to_bv 64 1)) c) mod 512 <> 0.
Proof.
ltac2:(KReplay.run1 (kr_t_AF_huf_afa4 ()) [] "p'0h04__x1h14__p1h21zh37__arithh44__ffh58__varmaph65__with71Hh81Eh92Hah:2Hyh;6__sat1h<2Hch=2RCh>2RYh?2YLh@6__sat0hA1bi001bhB1chC1ei011ehD1si021shE1yi031np&0p;1p;2p;3p;6p;4p;5p;7p;8p100aMp4p7210g005UR0p4p710p8g0000j10Tg00b9j1YTg00bWj1cTg00c:j21Tg00K[j1GTg000Uj17Tg0013j2KTg00cdj2RTg00dJj3QTg00?]j13Tg00dok303Tg00PVj2=Tg00eTj25Tg00f:j2?Tg00@_j2:Tg00fXj2WTg00gKj1qTg00h4j22Tg001Oj2<Tg007Nj2XTg008Hj2ETg004?j2NTg009aj1fTg00:Aj1eTg00A<j2dTg00;?j1bTg00;]j1aTg00<Hj2PTg00AZj2`Tg00Coj6^Tg00DSj1]Tg00hPj3\Tg00<kk202Tg00CCk201Tg00=Mk300Tg00=lj4~Tg00i3j3[Tg00iVj1|Tg00:aj1{Tg00j4j3zTg00jWj2wTg008hj1JTg00k7R1j2uTg0072j6HTg00O7j2tTg00kWj2sTg00l?j3rTg00lcj2pTg00R9j4ITg00SHj6oTg00B`j3nTg00L9j1UTg0063j1TTg00mDj1mTP0j6VTg00mfj5lTg00nlj2STg00o[j3kTg010Ij3vTg0117j3jTg011_j3iTg012Pj3ZTg00Q_j3OTg00Rdj7hTg00Slj7}Tg00TPj8gTf0R0#0#0p=Lg00W0R2g00WPR37O0p=B%30#3#3#3p=_g00X0R4f1R5/E0g00VRR63O#Jp=91K60p=4AO450p=>P4P5g00[4P0CIp=FP5g00Y5R7g00YTR8P8g00Z4R9P0g00ZTFhp=6f2R:P7P8P8P9P5P0F}p=D1P40p=CP4P5g0138P0CIp=Mf3R;P7P8P8P9P:P5P0Ggp=8P4f4R<P;P:P5P0EVp=;%00#0#0#0p=y%00#0#0#0#0#0#0#0p=A%30#3p=x%30#3#3#3#3#3#3#3p=@g00]eR=#0R>#LR?#0#LR@#YRA#cRB11A5RC#G#B%7?R?,KC%7=RC,RARD9QA;RE,1ARF%3=RG#_RH#7RI,RARJ:03A:RK,1ARL'=,5A%0@#LRM#7RN,90X2411A:RO11AJRP'?AQA<D,1A/=0,5A/9NX2411A;RQ11ADRR':,5A1?QPRS,=0,5A/9NX2415ACRT11A<RU/:0,5A/=S,5A/9NX2415AIRS1:UT,5A1?Q0'=,5A/9NX241WA:%4O%qARQ,2O'<1WA<%4U12UQ'<%7>R>%0GRG#7RQ'XRO,EURVf5RW,1ARX/>0X24RYPUPY1N4UPVp-0RVg00^JRY#fRZ%eYRY1d45R[%b4R\%a4R]1P46R^1`4=R='F,6]R_P]P7P8P8P9P;E^R`5D]Ra%]8RbP]%C?,F=,6]RcPb%C>Rd%YG5\4,M=,6]9D]_C8C8202]9RGP0P:1N232010:#BdB00465C~Reb4b5b6X04W1%40/<5Rf1K5?Rg%4:Rh12:O'<[[^04^1VP0%7@R@,X>Ri,2XPXP:P;O4b39[UOD;%|Q,?UPZPY%{4P\%CQ,F^,6]PGPeb4b5b6%4QP0b39zUQD;1?UI,>UP4PXf7RQ,1ARO/:CRj%0M#L#y#A#A#A#A#A#A#7RM'ERk/=0/EM/9NX24f6Rl,1ARm%xH#@#@#@#@#@#@#@#7RH'w1>mHRn%Jn'uP11>OHR1%J1f8R1,1ARn/2HP01>nHRoP4f9,1A%G0#BX24PQPHP0EH%GHRQ#BP2PQP2PVP0g00_6RQg00a1Rpn0110000020000XC2g00_mP3P0EHPQf;,1A/2H/t0b7b:W8P0O1%Jo1s>@126>Ro%4@126i[R3[%4>RqAr>@5VpW9%4i\p^9qP5g013_1p6>'NPoeO1P3PZPYP[P\P]P]P7P8P8P9P4P=g00XNR9%CHR8CI,6]EoPbP]A\4dA,M=,6]9D]`Pb1M=8,6]R8C8C8PGPeb4b5b6X04X1V1>0HPQ[125i,<:12:H[[^04^1VP0f=,1ARQ#4PQP<P1O4b3b;b@b;W8P0O1n200110200021110111103bD12mHPj1=0O/EM/9NX24PjPmPZPYP[P\P]PaPb%CC9n4=R=,F^,6]R^C8PGPeb4b5b6X04X1V1:5C#4\f^04^1VP012niRmPnP;O3b3PZPYP[P\P4P=P9P=CI,6]PGPeb4b5b6X041:0CR9/>9^04P0PnO1b3%UO/>jP4%UnR9%T0#BX24P2%Gn%B0XA2Pl%T9%mnEV1:nCP0EHb7PZPYP[P\P]PaPbP]PcPbAD]_cC8C8PGPeb4b5b6X04X1V1K:?,<h\g\f^04^1VP012OiPOP<PWO4b3DlPkPZPYP[P\P]P8PbP]PaPb%CM,M=,6]9D]^C8C8PGPeb4b5b6X04X1V120H%45/<:1::CRH#412HM'<[[^04^1VP0PmPnP5P;O4b39[jMD;b?1?XIP0EHb71:XT,5A1?US'=,5A/9Neb>b=PP1SAID;PR1SACD;PFAkA;DD;PLAvA:JD;AjAEK,1AAiAEKD;g014Eg0151?Z;D;Z:,1A/9NeW<W:XBBWEo"). Qed.

Lemma afa_even_of_div : forall x k, 1 <= k -> (2 ^ k | x) -> Z.even x = true.
Proof.
ltac2:(KReplay.run1 (kr_t_AF_huf_afa4 ()) [] "p'0h01Hh14__x1h27__arithh34__ffh48__varmaph55__with62b1h72b2h81kh91xi001xh:1zh;2Hkh<2Hqh=1bh>1qp;1p;2p;3p;4p;6p;8p;7g000Uj1>Tg0013j2?Tg0000j1ITg007Nj22Tg009Aj2WTg007kj23Tg00Q_j36Tg00K[j11Tg009aj1DTg00:Aj1CTg00A<j2ATg00;?j1@Tg00;]j1VTg00AZj2UTg00<Hj2<Tg00B=j3NTg00B`j3MTg00R9j49Tg00<kj2LTg004?j2KTg00CCj2HTg00=Mj3GTg00=lj4FTg00@Bj24Tg00@_j2ETg00L9j1=Tg002hj25Tg003Ej2:Tg003_j2JTg00LWj3BTg00M1j2;Tg005Uj67Tg004Yj3OTg00DSj1PTg00TPj8QTg00MSj3RTg0072j6STg00Rdj7TTg00W0R0f0R1g00WPR236p=0f1R3g00Y5R4g00YTR5P5g00Z4R6P1g00ZTFTp=8g00X0R7g00]eR8#>R9/?1R:%I8#>R;/23f2R<'Wg00_SP7f4R=f3R>,2;,31567X:7%1=#0P1f6R=f5,2;,31567P712;=,33%11#0X97g00^JR?#DR@%C?R?1A73RA%@7RB%V7RCP71U78R81<79RD5N7RE=M7Dg00XNP8C9'81LC6RFP1P<1K02R21H1<#0dg00VRRG=G73CFRHb3b4b5X171419/E9=671^17P1f7RIO1b214=9#==67=P714I9R=#=RJ12;1,3>#1#0X87P712;=,3;RK13>1#1#0X:7P0%1<%1K'5%01RLX=0RMg001O1531#0%0<%03RN':RO[1:NL15<3#0[RN15><#0\O1J31P1n2001000000120000000X70X60ROPN^70^60RNP1%1>R>f8RL/49,2;RP,3;#1RQ%0>%0QP0%1;R0%1P'5PMPOPNP1P0f9/49,2;#1RN%00%0N;B2O3b0PQ1;;PE73OO3b013<K#11;<KE712;JP@P?PAPBPCP4P5P5P6P7PDg00[4RDP8C9,8C%P5P71<7GPDPEC9,8CGQPFPHb3b4b5X171439,?G\:^17P1PLPIO2b29R;=E7PIP1ESb0PIP1E7W<X>7P3P1O2n2001000000121100000W0W;X87W9o"). Qed.


Ltac afa_sent Acell c SENT :=
  lazymatch goal with H : rw_cells bsegs _ Acell [C8 (edenot ?E (EAlu ALU_SLL (EAlu ALU_ADD ?Y (ELit 1)) (EVar ?j)))],
                      HKn : know_ok bsegs ?E ?mb ?kn, KA : forall j0, (j0 < length ?zv)%nat -> ev ?E j0 = _ |- _ =>
    let al := eval vm_compute in (ealign kn Y) in
    assert (SENT : bv_unsigned (edenot E (EAlu ALU_SLL (EAlu ALU_ADD Y (ELit 1)) (EVar j))) mod 512 <> 0);
    [ change (edenot E (EAlu ALU_SLL (EAlu ALU_ADD Y (ELit 1)) (EVar j)))
        with (alu64 ALU_SLL (alu64 ALU_ADD (edenot E Y) (Z_to_bv 64 1)) (ev E j));
      apply afa_sentinel_add;
      [ let AL := fresh "AL" in let DV := fresh "DV" in
        destruct (ealign_sound bsegs E mb kn Y HKn) as (AL & DV);
        replace (ealign kn Y) with al in DV by (vm_compute; reflexivity);
        apply (afa_even_of_div _ al); [lia| exact DV]
      | rewrite KA by (cbv; lia); cbv [nth]; rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; cbn; lia); lia ]
    | ]
  end.


Lemma afa_sentinel_w : forall (x c : word), bv_unsigned c <= 8 ->
  (bv_unsigned (alu64 ALU_SLL (alu64 ALU_OR x (Z_to_bv 64 1)) c)) mod 512 <> 0.
Proof.
ltac2:(KReplay.run1 (kr_t_AF_huf_afa4 ()) [] "h01zh14__p1h24__x1h37__arithh44__ffh58__varmaph65__with71Hh82Hch92RCh:2RXh;1ch<1xp;1p;2p;3p;6p;4p;7p;8g0000j10Tg00b9j1HTg00bWj1UTg00c:j21Tg000Uj12Tg0013j2ATg00cdj2KTg015]j3ITg00?]j1<Tg00doj3TTg00PVj27Tg00eTj23Tg00f:j26Tg001jj2=Tg00fXj2MTg00gKj1^Tg00h4j2:Tg001Oj2>Tg007Nj2LTg008Hj2FTg00Q_j3@Tg004?j2JTg009aj1ZTg00:Aj1YTg00A<j2XTg00;?j1WTg00;]j1VTg00<Hj2?Tg00AZj2STg00Coj6RTg00DSj1QTg00hPj3PTg00R9j4GTg00<kj2oTg00CCj2nTg00=Mj3mTg00=lj4lTg00i3j3kTg00iVj1hTg00:aj1gTg00j4j3fTg016Aj4`Tg0072j6_Tg00nlj2NTg017Ej3bTg010Ij3cTg0117j3dTg011_j3eTg012Pj3OTg008hj1]Tg00Rdj7\Tg00Slj7[Tg00TPj8iTg005Uj6jTf0R0#0#0p=Cg00X0R1f1R2/F0g00VRR33@#]p=41A30p=9P1P2g00[4P0CGp=EP2g00Y5R4g00YTR5P5g00Z4R6P0g00ZTF\p=Bf2R7P4P5P5P6P2P0F[p=Df3R8P4P5P5P6P7P2P0Gip=;P1f4R9P8P7P2P0Ejp=5%00#0#0#0p=a%00#0#0#0#0#0#0#0p=8g00]eR:#0R;#CR<#0#CR=#HR>#UR?11>0%2<R<'A%2:R@,K>RA9I>7RB,1>RC%<:RD#<#<#<#<#2RE,K>RF9T>2RG,1>RH'7,3>%0=#CRI#2RJ,40X0111>2RK11>FRL'6AI>8A,1>/70,3>/4JX0111>7RM11>ARN'=16MLRO,70,3>/4JX0113>@RP11>8RQ/=0/7O,3>/4JX0113>ERO1=QP16M0'7,3>/4JX011M>2%9K%^>RM,:K'>1M>8%9Q1:QM'>%2;R;%0DRD#2RM'LRK,FQRR11>9RS=@10X01RTPQPT1J1QPRp-0RRg00^JRT#ZRU%YTRT1X12RV%W1RW%V1RX1?13RY1S1:R:'E,BXRZPXP4P5P5P6P8ER5DXR4%Q5R5PX1?1<,E:,BXR[P5P1P:g01381?1;%HD5P1CG,BX9DXZC;C;1oX6R6P0P7g00W0RDg00WPR:'J1n07=@D:dAm132ClR3b4b5b6X21W1%90/>2R:1A2<RD%97R\1:7K'>[[^21^1RP0%2=,L;R;,:SPSP7P8O4b39kQKD5%hM,6QPUPT%g1PW1?1M,EY,BXP6P3b4b5b6%9MP0b39fQMD516QE9@1QP1PSf6,1>RM/=@/70%0I#C#a#8#8#8#8#8#8#2'F/4JX01f5,1>RIPSPUPTPVPWPXP4P5PZC;P6P3b4b5b6X21X1R%92\:^21^1RP01:M;PMP7O3b3PUPTPVPWPXP4P5PXP[P5ADXZ[C;C;P6P3b4b5b6X21X1R1A7<,>\\D\:^21^1RP01:I;PIP8P9O4b3C`16SEP0E_b71=SP16QO'7,3>/4Jeb:b9PL1N>ED5PN1N>@D5PCAb>7AD5PHAc>2FD5Ad>BG,1>Ae>BGD5g014Eg0182?O7A;O2,1>/4JeW8X;?W<o"). Qed.

Ltac brute_regZ0 n r lo cnt g :=
  let w := getreg n in
  lazymatch w with
  | Z_to_bv 64 ?e =>
      let F := eval pattern r in e in
      lazymatch F with
      | ?f r =>
          let H := fresh "BR" in
          assert (H : forall r0, lo <= r0 < lo + cnt -> (f r0 =? g r0) = true)
            by (apply (brute_range (fun r0 => f r0 =? g r0) lo cnt); vm_compute; reflexivity);
          replace e with (g r) by (symmetry; apply Z.eqb_eq; apply H; lia);
          clear H
      end
  | _ => fail "brute_regZ0: register" n "holds" w
  end.

Ltac ztoF pc := repeat (lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail | _ => zstep end).


Ltac afa_popc_tac P r :=
  let p := eval vm_compute in (P + 12) in ztoF p; brute_regZ0 11%Z r 1 255 sm1;
  let p := eval vm_compute in (P + 24) in ztoF p; brute_regZ0 11%Z r 1 255 sm2;
  let p := eval vm_compute in (P + 32) in ztoF p; brute_regZ0 11%Z r 1 255 sm3;
  let p := eval vm_compute in (P + 36) in ztoF p; brute_regZ0 11%Z r 1 255 nsm;
  let p := eval vm_compute in (P + 56) in ztoF p; brute_regZ0 11%Z r 1 255 (fun r0 => pc_a (nsm r0));
  let p := eval vm_compute in (P + 76) in ztoF p; brute_regZ0 11%Z r 1 255 (fun r0 => pc_b (pc_a (nsm r0)));
  let p := eval vm_compute in (P + 84) in ztoF p; brute_regZ0 11%Z r 1 255 (fun r0 => pc_c (pc_b (pc_a (nsm r0))));
  let p := eval vm_compute in (P + 104) in ztoF p; brute_regZ0 11%Z r 1 255 (fun r0 => pc_d (pc_c (pc_b (pc_a (nsm r0)))));
  let p := eval vm_compute in (P + 108) in ztoF p; brute_regZ0 11%Z r 1 255 (fun r0 => 31 - Z.log2 r0);
  let p := eval vm_compute in (P + 112) in ztoF p; brute_regZ0 11%Z r 1 255 (fun r0 => Z.log2 r0);
  let p := eval vm_compute in (P + 120) in ztoF p; brute_regZ0 14%Z r 1 255 (fun r0 => 8 - Z.log2 r0);
  zstep.



Lemma a4_firstn1_skipn : forall (l : list Z) n, (n < length l)%nat -> firstn 1 (skipn n l) = [nth n l 0].
Proof.
  induction l as [|x l IH]; intros n Hn; [cbn in Hn; lia|].
  destruct n as [|n]; [reflexivity|]. cbn [skipn nth]. apply IH. cbn in Hn. lia.
Qed.

Lemma a4_rd1 : forall segs (m : word -> option byte) S (bs : list Z) E j w k,
  bytes_at segs m S (map (Z_to_bv 8) bs) -> Forall (fun c => 0 <= c < 256) bs ->
  ev E j = rdval segs m w 1 false -> w = Z_to_bv 64 (S + k) -> 0 <= k < zlen bs ->
  bv_unsigned (ev E j) = Znth k bs.
Proof.
  intros segs m S bs E j w k HB BY H Hw Hk. subst w. rewrite H. unfold rdval.
  replace (Z_to_bv 64 (S + k)) with (wa (S + Z.of_nat (Z.to_nat k))) by (unfold wa; f_equal; lia).
  rewrite (bytes_at_rdn segs m S _ (Z.to_nat k) 1 HB) by (rewrite length_map; lia).
  rewrite skipn_map, firstn_map, a4_firstn1_skipn by lia.
  assert (R : 0 <= nth (Z.to_nat k) bs 0 < 256).
  { rewrite Forall_forall in BY. apply BY. apply nth_In. lia. }
  unfold Znth. cbn [map extz bytes_le_to_Z]. change (0 ≪ 8) with 0. rewrite Z.lor_0_r.
  rewrite (Z_to_bv_small 8) by (unfold bv_modulus; cbn -[Z.pow]; lia).
  rewrite Z_to_bv_small by (unfold bv_modulus; cbn -[Z.pow]; lia). reflexivity.
Qed.

Lemma a4_byte_rng : forall (bs : list Z) k, Forall (fun c => 0 <= c < 256) bs -> 0 <= k < zlen bs -> 0 <= Znth k bs < 256.
Proof.
  intros bs k BY Hk. unfold Znth. rewrite Forall_forall in BY. apply BY. apply nth_In. lia.
Qed.

Lemma a4_adenot_var : forall E i off z, ev E i = Z_to_bv 64 z -> 0 <= z < 2^64 ->
  adenot E {| a_base := EVar i; a_off := off |} = Z_to_bv 64 (z + off).
Proof.
  intros E i off z H Hz. unfold adenot, PropExec.v_addi. cbn [a_base a_off edenot]. rewrite H, Z_to_bv_small by (unfold bv_modulus; cbn; lia).
  reflexivity.
Qed.

Lemma a4_adenot_ez : forall zv xs a z, 0 <= ez zv (kE zv xs) (a_base a) + a_off a < 2^64 ->
  ez zv (kE zv xs) (a_base a) + a_off a = z -> adenot (kE zv xs) a = wa z.
Proof.
  intros zv xs a z R Hz. apply bv_eq. rewrite adenot_ez by exact R. unfold wa.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. exact Hz.
Qed.

Lemma a4_shd_rd : forall segs zv xs (m : word -> option byte) a lo hi x,
  unpoisoned m lo hi -> lo <= x -> x + 1 <= hi ->
  0 <= ez zv (kE zv xs) (a_base a) + a_off a < 2^64 -> ez zv (kE zv xs) (a_base a) + a_off a = shad x ->
  exists bs, rdn segs m (adenot (kE zv xs) a) 1 = Some bs.
Proof.
  intros segs zv xs m a lo hi x U L H R Hz.
  destruct (unp_gran m lo hi x 1 U L ltac:(lia) ltac:(lia)) as (b & Hb & _).
  apply (kx_rd_known_ex segs zv xs m a b (shad x) (shad x + 1)); [| exact R | lia].
  intros s Hs. replace s with (shad x) by lia. exact Hb.
Qed.

Definition a4_ar (P : Prop) : Prop := P.
Definition a4_hide (P : Prop) : Prop := P.
Ltac a4_clr := lazymatch goal with H : a4_ar _ |- _ => clear - H end.
Ltac a4_lia := a4_clr; unfold a4_ar in *; try unfold ASHOFF in *; repeat (match goal with H : _ /\ _ |- _ => destruct H end); Z.div_mod_to_equations; lia.
Ltac a4_zs zv := let na := eval vm_compute in (length zv) in
  cbv [ez a_base a_off]; change (length zv) with na; cbv [nth Nat.ltb Nat.leb].
Ltac a4_fin :=
  try change (2 ^ (3 mod 64)) with 8; try unfold shad, ASHOFF; kx_abstract;
  a4_clr; rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8; a4_lia.

Ltac a4_acc :=
  lazymatch goal with
  | |- accP ?RNG ?E (?a, ?n) =>
      let b := eval unfold E in E in
      lazymatch b with kx_env (map (Z_to_bv 64) ?zv) ?xs =>
        change E with (kE zv xs);
        match goal with H : rng RNG ?A ?N |- _ =>
          apply (kx_acc_rng zv xs RNG A N a n H ltac:(repeat constructor)); a4_zs zv; a4_fin end
      end
  end.

Ltac a4_rdb HS :=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (adenot ?E {| a_base := EVar ?i; a_off := ?off |}) ?k = Some bs =>
      let b := eval unfold E in E in
      lazymatch b with kx_env (map (Z_to_bv 64) ?zv) ?xs =>
        change E with (kE zv xs);
        apply (kx_rd_ez segs zv xs m {| a_base := EVar i; a_off := off |} k _ _ ltac:(repeat constructor) HS);
        a4_zs zv; rewrite ?length_map; repeat split; a4_fin
      end
  end.

Ltac a4_rds US :=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (adenot ?E ?a) 1 = Some bs =>
      lazymatch a with {| a_base := EAlu ALU_SRL ?X (ELit 3); a_off := _ |} =>
        let b := eval unfold E in E in
        lazymatch b with kx_env (map (Z_to_bv 64) ?zv) ?xs =>
          change E with (kE zv xs);
          apply (a4_shd_rd segs zv xs m a _ _ (ez zv (kE zv xs) X) US); a4_zs zv; a4_fin
        end
      end
  end.

Ltac a4_chk US :=
  lazymatch goal with
  | |- branch_taken BC_LT (edenot ?E (EAlu ALU_SUB (EMd M_MUL (EAlu ALU_SLTU (ELit 0) (EVar ?j))
          (EAlu ALU_ADD (EAlu ALU_ADD (EAlu ALU_AND ?B (ELit 7)) (ELit ?k)) (ELit 1))) (ELit 1)))
        (edenot ?E (EVar ?j)) = true =>
      let b := eval unfold E in E in
      lazymatch b with kx_env (map (Z_to_bv 64) ?zv) ?xs =>
        let H := fresh "RV" in kx_read_eq j H;
        lazymatch type of H with _ = rdval ?segs ?m (adenot _ ?a) 1 true =>
          change E with (kE zv xs) in H |- *;
          change (EAlu ALU_SUB (EMd M_MUL (EAlu ALU_SLTU (ELit 0) (EVar j))
                   (EAlu ALU_ADD (EAlu ALU_ADD (EAlu ALU_AND B (ELit 7)) (ELit k)) (ELit 1))) (ELit 1))
            with (chk_ob (EVar j) B k);
          apply (chk_ob_unp segs m (kE zv xs) (EVar j) B k _ _ (ez zv (kE zv xs) B) US
                   (ez_ok zv (kE zv xs) (kE_atoms zv xs) B));
          [ a4_zs zv; a4_fin | a4_zs zv; a4_fin | a4_zs zv; a4_fin | a4_lia
          | cbn [edenot]; rewrite H; f_equal; apply a4_adenot_ez; a4_zs zv; a4_fin ]
        end
      end
  end.

Ltac a4_lbr K S bs HS BY :=
  lazymatch goal with
  | |- branch_taken BC_EQ (edenot ?E (EVar ?j)) (edenot ?E (ELit 0)) = _ =>
      let H := fresh "HR" in kx_read_eq j H;
      lazymatch type of H with
      | ev E j = rdval ?segs ?m (adenot E {| a_base := EVar ?i1; a_off := ?off |}) 1 false =>
        lazymatch goal with KXA : forall j, (j < length ?zv)%nat -> ev E j = _ |- _ =>
          let Z1 := fresh "ZR" in
          assert (Z1 : bv_unsigned (ev E j) = Znth K bs);
          [ apply (a4_rd1 segs m S bs E j _ _ HS BY H);
            [ rewrite (a4_adenot_var E i1 off _ (KXA i1 ltac:(apply Nat.ltb_lt; reflexivity))) by (cbv [nth]; a4_lia);
              cbv [nth]; f_equal; a4_lia
            | a4_lia ]
          | clear H;
            unfold branch_taken; cbn [edenot]; rewrite bv_eqb_Z, Z1; change (bv_unsigned (Z_to_bv 64 0)) with 0;
            first [ apply Z.eqb_neq; assumption | apply Z.eqb_eq; assumption | apply Z.eqb_neq; lia | apply Z.eqb_eq; lia ] ]
        end
      end
  end.

Ltac a4_z :=
  let E := lazymatch goal with
           | |- context [flat ?E _ _] => E | |- context [estart ?E _] => E | |- context [elenZ ?E _] => E end in
  let b := eval unfold E in E in
  lazymatch b with kx_env (map (Z_to_bv 64) ?zv) ?xs =>
    let na := eval vm_compute in (length zv) in
    change E with (kE zv xs); unfold flat;
    repeat match goal with |- _ /\ _ => split end;
    repeat match goal with
    | |- context [estart (kE zv xs) ?a] =>
        rewrite (estart_ez_kE zv xs a); [ | cbv [ez a_base a_off]; change (length zv) with na; cbv [nth Nat.ltb Nat.leb]; a4_fin ]
    end;
    rewrite ?elenZ_lit by lia;
    cbv [ez a_base a_off]; change (length zv) with na; cbv [nth Nat.ltb Nat.leb]; a4_fin
  end.

Ltac a4_one HS US :=
  lazymatch goal with
  | |- evtF _ _ _ _ => fail
  | |- region_ok _ _ _ _ => fail
  | |- accP _ _ _ => a4_acc
  | |- exists bs, rdn _ _ (adenot _ {| a_base := EVar _; a_off := _ |}) _ = Some bs => a4_rdb HS
  | |- exists bs, rdn _ _ _ 1 = Some bs => a4_rds US
  | |- branch_taken BC_LT _ _ = true => a4_chk US
  | |- flat _ _ _ => a4_z
  | |- flat _ _ _ /\ _ => a4_z
  | |- branch_taken _ _ _ = _ => w4br
  | |- _ => first [ a4_lia | rewrite ?Z.shiftr_div_pow2 by lia; change (2^3) with 8; cbn [cells_size csize]; lia ]
  end.

Section CANSEC1. Context {rc : runConstT}.

Section AFA4.
  Variables (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : amem).
  Variables (A DST dcap S DT mtl tt tl mtl' : Z) (src : list Z) (ja : list byte) (lo : Z) (rstk : region).
  Notation SP := (bv_unsigned sp).
  Notation n := (zlen src).
  Hypothesis HA : rw_cells bsegs m0 A [CB 152 ja].
  Hypothesis A8 : A mod 8 = 0.
  Hypothesis DESC : bytes_at bsegs m0 DT [Z_to_bv 8 mtl; Z_to_bv 8 tt; Z_to_bv 8 tl; Z_to_bv 8 mtl'].
  Hypothesis RM1 : 0 <= mtl < 256.
  Hypothesis RTT : 0 <= tt < 256.
  Hypothesis RTL : 0 <= tl < 256.
  Hypothesis RM2 : 0 <= mtl' < 128.
  Hypothesis SRC : bytes_at bsegs m0 S (map (Z_to_bv 8) src).
  Hypothesis BYS : Forall (fun c => 0 <= c < 256) src.
  Hypothesis NSM : n < 2^26.
  Hypothesis S0 : 0 < S.
  Hypothesis D0 : 0 <= DST.
  Hypothesis DC : 0 <= dcap < 2^32.
  Hypothesis DE : DST + dcap + 8 <= 2^64.
  Hypothesis DT0 : 0 < DT.
  Hypothesis DTL : DT + 4 <= lo.
  Hypothesis SL : 0 < n -> S + n <= lo.
  Hypothesis STK : stk bsegs m0 lo SP.
  Hypothesis LOS : lo <= SP - AHUF_FAST_ARGS_STACK.
  Hypothesis ASP : SP <= A.
  Hypothesis A47 : A + 152 <= 2^47.
  Hypothesis MI : mem_inv bsegs m0.
  Hypothesis UDT : unpoisoned m0 DT (DT + 4).
  Hypothesis USR : 0 < n -> unpoisoned m0 S (S + n).
  Hypothesis RCL : rclean m0 rstk.
  Hypothesis RLO : r_lo rstk <= A.
  Hypothesis RHI : A + 152 <= r_hi rstk.
  Hypothesis WFR : rng RNG (SP - AHUF_FAST_ARGS_STACK) AHUF_FAST_ARGS_STACK.
  Hypothesis WA : rng RNG A 152.
  Hypothesis WRS : rrng RNG rstk.
  Hypothesis WDT : rng RNG DT 4.
  Hypothesis WDTS : rng RNG (shad DT) 1.
  Hypothesis WSR : 0 < n -> rng RNG S n /\ rng RNG (shad S) (nshad (n + S mod 8)).
  Hypothesis WIM : rng_aimg RNG.
  
  Hypothesis ART : artcells m0.
  Hypothesis LOA : ATOP + 4096 <= lo.
  Hypothesis DT8 : DT mod 8 = 0.

  Notation POST := (fast_args_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc A DST dcap S DT src tl lo m0).
  Notation FRS := [C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
  Notation MW := [(SP - AHUF_FAST_ARGS_STACK, SP); (A, A + 152)].


  
  Ltac afa_facts :=
    pose proof (afa_sp0 sp lo A LOA LOS ASP A47) as SPB;
    pose proof (bv_unsigned_in_range 64 sp) as RSP; unfold bv_modulus in RSP; cbn in RSP;
    pose proof (afa_kshz m0 rstk A 152 RCL RLO RHI A8 eq_refl ltac:(lia)) as KSH;
    pose proof ART as (RG0 & RGOT & RGRIC & RMEM & RSHB & _);
    assert (RGOT' : rw_cells bsegs m0 0xaf758 [C8 (Z_to_bv 64 0x1494e8); C8 (Z_to_bv 64 0xb51b8); C8 (Z_to_bv 64 0xb79b8);
                                              C8 (Z_to_bv 64 0xb86a8); C8 (Z_to_bv 64 0xb86b0); C8 (Z_to_bv 64 0xb86a0)]) by exact RGOT;
    assert (RSHB' : rw_cells bsegs m0 0xb79b8 [C8 (Z_to_bv 64 0x7fff8000)]) by exact RSHB;
    clear RG0 RGOT RGRIC RMEM RSHB;
    assert (FAP : KXGoM.apart (SP - 48) 48 0x7fff8000 17592186044416) by (unfold KXGoM.apart; lia);
    assert (AAP : KXGoM.apart A 152 0x7fff8000 17592186044416) by (unfold KXGoM.apart; lia);
    unfold AHUF_FAST_ARGS_STACK in *.

  Ltac a4_crng K S bs HS BY :=
    lazymatch goal with |- 0 <= ?e <= 8 =>
      lazymatch e with context [edenot ?E ?X] =>
        match X with context [EVar ?j] =>
          let H := fresh "HR" in kx_read_eq j H;
          lazymatch type of H with
          | ev E j = rdval ?segs ?m (adenot E ?ad) 1 false =>
            lazymatch goal with KXA : forall j, (j < length ?zv)%nat -> ev E j = _ |- _ =>
              let eb := eval unfold E in E in
              lazymatch eb with kx_env (map (Z_to_bv 64) zv) ?xs =>
              let Z1 := fresh "ZR" in
              assert (Z1 : bv_unsigned (ev E j) = Znth K bs);
              [ apply (a4_rd1 segs m S bs E j _ _ HS BY H);
                [ change E with (kE zv xs); etransitivity;
                  [ apply (a4_adenot_ez zv xs ad (S + K)); a4_zs zv; a4_lia | reflexivity ]
                | a4_lia ]
              | clear H ];
              let RB := fresh "RB" in
              pose proof (a4_byte_rng bs K BY ltac:(a4_lia)) as RB;
              let R1 := fresh "R1" in
              assert (R1 : 1 <= Znth K bs < 1 + 255)
                by first [ lazymatch goal with NZ : Znth K bs <> 0 |- _ => clear - RB NZ; lia end | lia ];
              cbn [edenot];
              replace (ev E j) with (Z_to_bv 64 (Znth K bs)) by (rewrite <- Z1; apply Z_to_bv_bv_unsigned);
              lazymatch goal with |- 0 <= ?e2 <= 8 =>
                let F := eval pattern (Znth K bs) in e2 in
                lazymatch F with ?f _ =>
                  let BR := fresh "BR" in
                  assert (BR : forall r0, 1 <= r0 < 1 + 255 -> ((0 <=? f r0) && (f r0 <=? 8))%bool = true)
                    by (apply (brute_range (fun r0 => ((0 <=? f r0) && (f r0 <=? 8))%bool) 1 255); vm_compute; reflexivity);
                  specialize (BR (Znth K bs) R1); apply andb_prop in BR; destruct BR as [BR1 BR2];
                  apply Z.leb_le in BR1; apply Z.leb_le in BR2; split; [exact BR1 | exact BR2]
                end
              end
              end
            end
          end
        end
      end
    end.

  Ltac a4_c14 HC K S bs HS BY :=
    lazymatch goal with
    | |- evtF _ _ _ (MS (mkR _ _ _ _ _ _ _ _ _ _ _ _ _ (Z_to_bv 64 ?c) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _) =>
        assert (HC : 0 <= c <= 8) by first [ a4_lia | a4_crng K S bs HS BY | lia ]
    end.

  Ltac a4_log_z zv :=
    let na := eval vm_compute in (length zv) in
    cbn [log_apart_ez log_inside_ez inside cells_size csize]; cbv [ez a_base a_off]; change (length zv) with na;
    cbv [nth Nat.ltb Nat.leb]; rewrite ?length_map;
    first [ solve [a4_lia] | repeat (first [exact I | split]); try first [a4_lia | lia] ].

  Ltac a4_frame H :=
    lazymatch goal with
    | KXLF : log_flat ?E ?log, HK : know_ok ?segs ?E ?m ?kn |- context [MS _ _ _ _ _ (mem_denot ?E ?m ?log) _] =>
      let b := eval unfold E in E in
      lazymatch b with kx_env (map (Z_to_bv 64) ?zv) ?xs =>
        lazymatch type of H with
        | bytes_at _ m ?A ?bs =>
            apply (kx_bytes_at_log segs E m log A bs) in H; [ | exact KXLF | change E with (kE zv xs); apply log_apart_ez_ok; a4_log_z zv ]
        | rw_cells _ m ?A ?cs =>
            apply (kx_rw_cells_log segs E m log A cs) in H; [ | exact KXLF | change E with (kE zv xs); apply log_apart_ez_ok; a4_log_z zv ]
        | munch ?W ?m0 m =>
            apply (kx_munch_log E W m0 m log) in H; [ | exact KXLF | change E with (kE zv xs); apply log_inside_ez_ok; a4_log_z zv ]
        end
      end
    end.

  Ltac a4_estart_z zv :=
    let na := eval vm_compute in (length zv) in
    lazymatch goal with |- estart ?E ?a = ?A =>
      rewrite (estart_ez zv E (kE_atoms zv _) a);
      [ cbv [ez a_base a_off]; change (length zv) with na; cbv [nth Nat.ltb Nat.leb]; first [a4_lia | lia]
      | cbv [ez a_base a_off]; change (length zv) with na; cbv [nth Nat.ltb Nat.leb]; first [a4_lia | lia] ]
    end.

  Ltac a4_cell_gen H W :=
    lazymatch goal with
    | HLF : log_flat ?E ?log |- context [MS _ _ _ _ _ (mem_denot ?E ?m ?log) _] =>
      let b := eval unfold E in E in
      lazymatch b with kx_env (map (Z_to_bv 64) ?zv) ?xs =>
        let na := eval vm_compute in (length zv) in
        lazymatch type of H with
        | rw_cells ?segs m ?A [?c0] =>
            let rec go pre l :=
              lazymatch l with
              | SE ?a W ?v :: ?rest =>
                  first [ let Hn := fresh "HC" in
                          assert (Hn : rw_cells segs (mem_denot E m (pre ++ SE a W v :: rest)) A
                                         [ltac:(lazymatch W with 8%nat => exact (C8 (edenot E v)) | _ => exact (C4 (edenot E v)) end)])
                            by (first [ eapply (kx_cell_store8 segs E m pre a v rest A)
                                      | eapply (kx_cell_store4 segs E m pre a v rest A) ];
                                [ change (pre ++ SE a W v :: rest) with log; exact HLF
                                | exact H
                                | change E with (kE zv xs); a4_estart_z zv
                                | change E with (kE zv xs); apply log_apart_ez_ok; a4_log_z zv ]);
                          change (pre ++ SE a W v :: rest) with log in Hn;
                          rewrite (ez_ok zv E (kE_atoms zv xs) v) in Hn;
                          cbv [ez] in Hn; change (length zv) with na in Hn; cbv [nth Nat.ltb Nat.leb] in Hn;
                          rewrite ?Z_to_bv_bv_unsigned in Hn;
                          clear H; rename Hn into H
                        | let pre' := eval cbn [app] in (pre ++ [SE a W v]) in go pre' rest ]
              | ?e :: ?rest => let pre' := eval cbn [app] in (pre ++ [e]) in go pre' rest
              | [] => fail "a4_cell_gen: no store found for" A
              end in
            let l := eval hnf in log in
            go constr:(@nil sentry) l
        end
      end
    end.

  Ltac a4_cells_post :=
    repeat match goal with
    | HLF : log_flat ?E ?log, H : rw_cells ?segs ?m ?A [?c] |- context [MS _ _ _ _ _ (mem_denot ?E ?m ?log) _] =>
        let l := eval hnf in log in
        lazymatch A with
        | _ + ?off => tryif kx_log_has_off l off then first [ a4_cell_gen H 8%nat | a4_cell_gen H 4%nat | a4_frame H ]
                      else a4_frame H
        | _ => first [ a4_cell_gen H 8%nat | a4_cell_gen H 4%nat | a4_frame H ]
        end
    end.

  Ltac a4_merge :=
    repeat (lazymatch goal with |- rw_cells ?segs ?m ?A (?c :: ?c' :: ?cs) =>
              apply (proj2 (kx_rwc_cons segs m A c (c' :: cs))); split; [eassumption|]; cbn [csize];
              lazymatch goal with
              | |- rw_cells _ _ (?a + ?b + Z.of_nat ?k) _ =>
                  tryif is_Zlit b then
                    (let v := eval vm_compute in (b + Z.of_nat k) in
                     replace (a + b + Z.of_nat k) with (a + v) by first [ rewrite <- Z.add_assoc; reflexivity | lia ])
                  else (let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v)
              | |- rw_cells _ _ (?a + Z.of_nat ?k) _ =>
                  let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v
              end end);
    eassumption.

  Ltac a4_sent Acell SENT :=
    lazymatch goal with H : rw_cells bsegs _ Acell [C8 (edenot ?E (EAlu ALU_SLL (EAlu ALU_ADD ?Y (ELit 1)) (EVar ?j)))],
                        HKn : know_ok bsegs ?E ?mb ?kn, KA : forall j0, (j0 < length ?zv)%nat -> ev ?E j0 = _ |- _ =>
      let al := eval vm_compute in (ealign kn Y) in
      assert (SENT : bv_unsigned (edenot E (EAlu ALU_SLL (EAlu ALU_ADD Y (ELit 1)) (EVar j))) mod 512 <> 0);
      [ change (edenot E (EAlu ALU_SLL (EAlu ALU_ADD Y (ELit 1)) (EVar j)))
          with (alu64 ALU_SLL (alu64 ALU_ADD (edenot E Y) (Z_to_bv 64 1)) (ev E j));
        apply afa_sentinel_add;
        [ let AL := fresh "AL" in let DV := fresh "DV" in
          destruct (ealign_sound bsegs E mb kn Y HKn) as (AL & DV);
          replace (ealign kn Y) with al in DV by (vm_compute; reflexivity);
          apply (afa_even_of_div _ al); [first [a4_lia | lia] | exact DV]
        | rewrite KA by (cbv; first [a4_lia | lia]); cbv [nth];
          rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; cbn; first [a4_lia | lia]); first [a4_lia | lia] ]
      | ]
    end.

  

  Lemma afa_was : rng RNG (2147450880 + Z.shiftr A 3) 19.
Proof using RCL WRS RLO RHI A8.
ltac2:(KReplay.run1 (kr_t_AF_huf_afa4 ()) ["CANSEC1"; "AFA4"] "p;9g04@Jl90Tp,2m0p,3RNGp,4rstkp,1Ap,3RCLp,3WRSp,3RLOp,3RHIp,2A8M90o"). Qed.

  Definition AFA_E20'' : Prop :=
    forall mm (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 : word) (I0 I1 I2 I3 : Z) (t0 t1 t3 t4 x9 a6 a7 : word),
    I0 = S + 6 -> I1 = I0 + jt_len src 0 -> I2 = I1 + jt_len src 2 -> I3 = I2 + jt_len src 4 ->
    8 <= jt_len src 0 -> 8 <= jt_len src 2 -> 8 <= jt_len src 4 -> I3 + 8 <= S + n -> 1 <= dcap ->
    rw_cells bsegs mm (SP + -40) [C8 s3] -> rw_cells bsegs mm (SP + -32) [C8 s2] -> rw_cells bsegs mm (SP + -24) [C8 s1] ->
    rw_cells bsegs mm (SP + -16) [C8 s0] -> rw_cells bsegs mm (SP + -8) [C8 ra] ->
    rw_cells bsegs mm A [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7; C8 w8; C8 w9; C8 w10; C8 w11; C8 w12; C8 w13;
                         C8 w14; C8 (Z_to_bv 64 I0); C8 (Z_to_bv 64 I1); C8 (Z_to_bv 64 I2); C8 (Z_to_bv 64 I3)] ->
    bytes_at bsegs mm S (map (Z_to_bv 8) src) ->
    stk bsegs mm lo (SP + -40) -> mem_inv bsegs mm -> munch [(SP - 48, SP); (A, A + 152)] m0 mm -> wmono bsegs m0 mm ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (SP + -48)) gp tp t0 t1 (Z_to_bv 64 2147450880) (Z_to_bv 64 I1) x9
                               (Z_to_bv 64 A) (Z_to_bv 64 DST) (Z_to_bv 64 dcap) (Z_to_bv 64 S) (Z_to_bv 64 n) (Z_to_bv 64 DT)
                               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 (Z_to_bv 64 I3) (Z_to_bv 64 I2))
                           F (Z_to_bv 64 0x940fc) fc None mm (seg_rom bsegs)).

  Ltac afa_jtl := unfold jt_len; change (0 + 1) with 1; change (2 + 1) with 3; change (4 + 1) with 5; lia.

  

  
  Definition AFA_F18' : Prop :=
    forall mm (w8 w9 w10 w11 w12 w13 w14 : word) (I0 I1 I2 I3 SG : Z),
    I0 = S + 6 -> I1 = I0 + jt_len src 0 -> I2 = I1 + jt_len src 2 -> I3 = I2 + jt_len src 4 ->
    8 <= jt_len src 0 -> 8 <= jt_len src 2 -> 8 <= jt_len src 4 -> I3 + 8 <= S + n ->
    SG = (dcap + 3) / 4 -> 0 < dcap -> 3 * SG < dcap ->
    rw_cells bsegs mm (SP + -40) [C8 s3] -> rw_cells bsegs mm (SP + -32) [C8 s2] -> rw_cells bsegs mm (SP + -24) [C8 s1] ->
    rw_cells bsegs mm (SP + -16) [C8 s0] -> rw_cells bsegs mm (SP + -8) [C8 ra] ->
    rw_cells bsegs mm A [C8 (Z_to_bv 64 (I1 - 8)); C8 (Z_to_bv 64 (I2 - 8)); C8 (Z_to_bv 64 (I3 - 8)); C8 (Z_to_bv 64 (S + n - 8));
                         C8 (Z_to_bv 64 DST); C8 (Z_to_bv 64 (DST + SG)); C8 (Z_to_bv 64 (DST + 2 * SG)); C8 (Z_to_bv 64 (DST + 3 * SG));
                         C8 w8; C8 w9; C8 w10; C8 w11; C8 w12; C8 w13; C8 w14;
                         C8 (Z_to_bv 64 I0); C8 (Z_to_bv 64 I1); C8 (Z_to_bv 64 I2); C8 (Z_to_bv 64 I3)] ->
    bytes_at bsegs mm S (map (Z_to_bv 8) src) ->
    stk bsegs mm lo (SP + -40) -> mem_inv bsegs mm -> munch [(SP - 48, SP); (A, A + 152)] m0 mm -> wmono bsegs m0 mm ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (SP + -48)) gp tp (Z_to_bv 64 (I1 - 8)) (Z_to_bv 64 (DT + 4)) (Z_to_bv 64 2147450880)
                               (Z_to_bv 64 I1) (Z_to_bv 64 18446744073709551592) (Z_to_bv 64 A) (Z_to_bv 64 7) (Z_to_bv 64 (I1 - 1))
                               (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) (Z_to_bv 64 (I2 - 8)) (Z_to_bv 64 (S + n - 8)) (Z_to_bv 64 (I3 - 8))
                               (Z_to_bv 64 18446744073709551600) (Z_to_bv 64 (DST + 2 * SG)) s4 s5 s6 s7 s8 s9 s10 s11
                               (Z_to_bv 64 (DST + dcap)) (Z_to_bv 64 (S + n)) (Z_to_bv 64 I3) (Z_to_bv 64 I2))
                           F (Z_to_bv 64 (AHUF_FAST_ARGS_INIT + 924)) fc None mm (seg_rom bsegs)).


  Notation CELLS I0 I1 I2 I3 SG b0 b1 b2 b3 w12 w13 w14 :=
    [C8 (Z_to_bv 64 (I1 - 8)); C8 (Z_to_bv 64 (I2 - 8)); C8 (Z_to_bv 64 (I3 - 8)); C8 (Z_to_bv 64 (S + n - 8));
     C8 (Z_to_bv 64 DST); C8 (Z_to_bv 64 (DST + SG)); C8 (Z_to_bv 64 (DST + 2 * SG)); C8 (Z_to_bv 64 (DST + 3 * SG));
     C8 b0; C8 b1; C8 b2; C8 b3; C8 w12; C8 w13; C8 w14;
     C8 (Z_to_bv 64 I0); C8 (Z_to_bv 64 I1); C8 (Z_to_bv 64 I2); C8 (Z_to_bv 64 I3)] (only parsing).

  Notation FACTS mm I0 I1 I2 I3 SG :=
    (I0 = S + 6 -> I1 = I0 + jt_len src 0 -> I2 = I1 + jt_len src 2 -> I3 = I2 + jt_len src 4 ->
     8 <= jt_len src 0 -> 8 <= jt_len src 2 -> 8 <= jt_len src 4 -> I3 + 8 <= S + n ->
     SG = (dcap + 3) / 4 -> 0 < dcap -> 3 * SG < dcap -> tl = 11 ->
     rw_cells bsegs mm (SP + -40) [C8 s3] -> rw_cells bsegs mm (SP + -32) [C8 s2] -> rw_cells bsegs mm (SP + -24) [C8 s1] ->
     rw_cells bsegs mm (SP + -16) [C8 s0] -> rw_cells bsegs mm (SP + -8) [C8 ra] -> bytes_at bsegs mm S (map (Z_to_bv 8) src) ->
     stk bsegs mm lo (SP + -40) -> mem_inv bsegs mm -> munch [(SP - 48, SP); (A, A + 152)] m0 mm -> wmono bsegs m0 mm -> True)
    (only parsing).

  
  Definition AFA_J0 : Prop :=
    forall mm (w8 w9 w10 w11 w12 w13 w14 : word) (I0 I1 I2 I3 SG c : Z) (x8 x11 : word),
    I0 = S + 6 -> I1 = I0 + jt_len src 0 -> I2 = I1 + jt_len src 2 -> I3 = I2 + jt_len src 4 ->
    8 <= jt_len src 0 -> 8 <= jt_len src 2 -> 8 <= jt_len src 4 -> I3 + 8 <= S + n ->
    SG = (dcap + 3) / 4 -> 0 < dcap -> 3 * SG < dcap -> tl = 11 -> 0 <= c <= 8 ->
    rw_cells bsegs mm (SP + -40) [C8 s3] -> rw_cells bsegs mm (SP + -32) [C8 s2] -> rw_cells bsegs mm (SP + -24) [C8 s1] ->
    rw_cells bsegs mm (SP + -16) [C8 s0] -> rw_cells bsegs mm (SP + -8) [C8 ra] ->
    rw_cells bsegs mm A [C8 (Z_to_bv 64 (I1 - 8)); C8 (Z_to_bv 64 (I2 - 8)); C8 (Z_to_bv 64 (I3 - 8)); C8 (Z_to_bv 64 (S + n - 8));
                         C8 (Z_to_bv 64 DST); C8 (Z_to_bv 64 (DST + SG)); C8 (Z_to_bv 64 (DST + 2 * SG)); C8 (Z_to_bv 64 (DST + 3 * SG));
                         C8 w8; C8 w9; C8 w10; C8 w11; C8 w12; C8 w13; C8 w14;
                         C8 (Z_to_bv 64 I0); C8 (Z_to_bv 64 I1); C8 (Z_to_bv 64 I2); C8 (Z_to_bv 64 I3)] ->
    bytes_at bsegs mm S (map (Z_to_bv 8) src) ->
    stk bsegs mm lo (SP + -40) -> mem_inv bsegs mm -> munch [(SP - 48, SP); (A, A + 152)] m0 mm -> wmono bsegs m0 mm ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (SP + -48)) gp tp (Z_to_bv 64 (I1 - 8)) (Z_to_bv 64 (DT + 4)) (Z_to_bv 64 2147450880)
                               x8 (Z_to_bv 64 18446744073709551592) (Z_to_bv 64 A) x11 (Z_to_bv 64 (I1 - 1))
                               (Z_to_bv 64 S) (Z_to_bv 64 c) (Z_to_bv 64 (I2 - 8)) (Z_to_bv 64 (S + n - 8)) (Z_to_bv 64 (I3 - 8))
                               (Z_to_bv 64 18446744073709551600) (Z_to_bv 64 (DST + 2 * SG)) s4 s5 s6 s7 s8 s9 s10 s11
                               (Z_to_bv 64 (DST + dcap)) (Z_to_bv 64 (S + n)) (Z_to_bv 64 I3) (Z_to_bv 64 I2))
                           F (Z_to_bv 64 (AHUF_FAST_ARGS_INIT + 1116)) fc None mm (seg_rom bsegs)).

  
  Definition AFA_J1 : Prop :=
    forall mm (b0 w9 w10 w11 w12 w13 w14 : word) (I0 I1 I2 I3 SG c : Z) (x5 x8 x9 x11 x18 : word),
    I0 = S + 6 -> I1 = I0 + jt_len src 0 -> I2 = I1 + jt_len src 2 -> I3 = I2 + jt_len src 4 ->
    8 <= jt_len src 0 -> 8 <= jt_len src 2 -> 8 <= jt_len src 4 -> I3 + 8 <= S + n ->
    SG = (dcap + 3) / 4 -> 0 < dcap -> 3 * SG < dcap -> tl = 11 -> 0 <= c <= 8 ->
    bv_unsigned b0 mod 512 <> 0 ->
    rw_cells bsegs mm (SP + -40) [C8 s3] -> rw_cells bsegs mm (SP + -32) [C8 s2] -> rw_cells bsegs mm (SP + -24) [C8 s1] ->
    rw_cells bsegs mm (SP + -16) [C8 s0] -> rw_cells bsegs mm (SP + -8) [C8 ra] ->
    rw_cells bsegs mm A [C8 (Z_to_bv 64 (I1 - 8)); C8 (Z_to_bv 64 (I2 - 8)); C8 (Z_to_bv 64 (I3 - 8)); C8 (Z_to_bv 64 (S + n - 8));
                         C8 (Z_to_bv 64 DST); C8 (Z_to_bv 64 (DST + SG)); C8 (Z_to_bv 64 (DST + 2 * SG)); C8 (Z_to_bv 64 (DST + 3 * SG));
                         C8 b0; C8 w9; C8 w10; C8 w11; C8 w12; C8 w13; C8 w14;
                         C8 (Z_to_bv 64 I0); C8 (Z_to_bv 64 I1); C8 (Z_to_bv 64 I2); C8 (Z_to_bv 64 I3)] ->
    bytes_at bsegs mm S (map (Z_to_bv 8) src) ->
    stk bsegs mm lo (SP + -40) -> mem_inv bsegs mm -> munch [(SP - 48, SP); (A, A + 152)] m0 mm -> wmono bsegs m0 mm ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (SP + -48)) gp tp x5 (Z_to_bv 64 (DT + 4)) (Z_to_bv 64 2147450880)
                               x8 x9 (Z_to_bv 64 A) x11 (Z_to_bv 64 (I2 - 1))
                               (Z_to_bv 64 S) (Z_to_bv 64 c) (Z_to_bv 64 (I2 - 8)) (Z_to_bv 64 (S + n - 8)) (Z_to_bv 64 (I3 - 8))
                               x18 (Z_to_bv 64 (DST + 2 * SG)) s4 s5 s6 s7 s8 s9 s10 s11
                               (Z_to_bv 64 (DST + dcap)) (Z_to_bv 64 (S + n)) (Z_to_bv 64 I3) (Z_to_bv 64 I2))
                           F (Z_to_bv 64 (AHUF_FAST_ARGS_INIT + 1444)) fc None mm (seg_rom bsegs)).

  
  Definition AFA_J2 : Prop :=
    forall mm (b0 b1 w10 w11 w12 w13 w14 : word) (I0 I1 I2 I3 SG c : Z) (x5 x8 x9 x11 x15 x18 x31 : word),
    I0 = S + 6 -> I1 = I0 + jt_len src 0 -> I2 = I1 + jt_len src 2 -> I3 = I2 + jt_len src 4 ->
    8 <= jt_len src 0 -> 8 <= jt_len src 2 -> 8 <= jt_len src 4 -> I3 + 8 <= S + n ->
    SG = (dcap + 3) / 4 -> 0 < dcap -> 3 * SG < dcap -> tl = 11 -> 0 <= c <= 8 ->
    bv_unsigned b0 mod 512 <> 0 -> bv_unsigned b1 mod 512 <> 0 ->
    rw_cells bsegs mm (SP + -40) [C8 s3] -> rw_cells bsegs mm (SP + -32) [C8 s2] -> rw_cells bsegs mm (SP + -24) [C8 s1] ->
    rw_cells bsegs mm (SP + -16) [C8 s0] -> rw_cells bsegs mm (SP + -8) [C8 ra] ->
    rw_cells bsegs mm A [C8 (Z_to_bv 64 (I1 - 8)); C8 (Z_to_bv 64 (I2 - 8)); C8 (Z_to_bv 64 (I3 - 8)); C8 (Z_to_bv 64 (S + n - 8));
                         C8 (Z_to_bv 64 DST); C8 (Z_to_bv 64 (DST + SG)); C8 (Z_to_bv 64 (DST + 2 * SG)); C8 (Z_to_bv 64 (DST + 3 * SG));
                         C8 b0; C8 b1; C8 w10; C8 w11; C8 w12; C8 w13; C8 w14;
                         C8 (Z_to_bv 64 I0); C8 (Z_to_bv 64 I1); C8 (Z_to_bv 64 I2); C8 (Z_to_bv 64 I3)] ->
    bytes_at bsegs mm S (map (Z_to_bv 8) src) ->
    stk bsegs mm lo (SP + -40) -> mem_inv bsegs mm -> munch [(SP - 48, SP); (A, A + 152)] m0 mm -> wmono bsegs m0 mm ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (SP + -48)) gp tp x5 (Z_to_bv 64 (DT + 4)) (Z_to_bv 64 2147450880)
                               x8 x9 (Z_to_bv 64 A) x11 (Z_to_bv 64 (I3 - 1))
                               (Z_to_bv 64 S) (Z_to_bv 64 c) x15 (Z_to_bv 64 (S + n - 8)) (Z_to_bv 64 (I3 - 8))
                               x18 (Z_to_bv 64 (DST + 2 * SG)) s4 s5 s6 s7 s8 s9 s10 s11
                               (Z_to_bv 64 (DST + dcap)) (Z_to_bv 64 (S + n)) (Z_to_bv 64 I3) x31)
                           F (Z_to_bv 64 (AHUF_FAST_ARGS_INIT + 1772)) fc None mm (seg_rom bsegs)).

  
  Definition AFA_J3 : Prop :=
    forall mm (b0 b1 b2 w11 w12 w13 w14 : word) (I0 I1 I2 I3 SG c : Z) (x5 x6 x8 x9 x11 x12 x16 x18 x19 x29 x30 x31 : word),
    I0 = S + 6 -> I1 = I0 + jt_len src 0 -> I2 = I1 + jt_len src 2 -> I3 = I2 + jt_len src 4 ->
    8 <= jt_len src 0 -> 8 <= jt_len src 2 -> 8 <= jt_len src 4 -> I3 + 8 <= S + n ->
    SG = (dcap + 3) / 4 -> 0 < dcap -> 3 * SG < dcap -> tl = 11 -> 0 <= c <= 8 ->
    bv_unsigned b0 mod 512 <> 0 -> bv_unsigned b1 mod 512 <> 0 -> bv_unsigned b2 mod 512 <> 0 ->
    rw_cells bsegs mm (SP + -40) [C8 s3] -> rw_cells bsegs mm (SP + -32) [C8 s2] -> rw_cells bsegs mm (SP + -24) [C8 s1] ->
    rw_cells bsegs mm (SP + -16) [C8 s0] -> rw_cells bsegs mm (SP + -8) [C8 ra] ->
    rw_cells bsegs mm A (CELLS I0 I1 I2 I3 SG b0 b1 b2 w11 w12 w13 w14) ->
    bytes_at bsegs mm S (map (Z_to_bv 8) src) ->
    stk bsegs mm lo (SP + -40) -> mem_inv bsegs mm -> munch [(SP - 48, SP); (A, A + 152)] m0 mm -> wmono bsegs m0 mm ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (SP + -48)) gp tp x5 x6 (Z_to_bv 64 2147450880)
                               x8 x9 (Z_to_bv 64 A) x11 x12 (Z_to_bv 64 S) (Z_to_bv 64 c)
                               (Z_to_bv 64 DT) x16 (Z_to_bv 64 (S + n - 8))
                               x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (DST + dcap)) x29
                               x30 x31)
                           F (Z_to_bv 64 0x9465c) fc None mm (seg_rom bsegs)).

  Lemma afa_f18_z : AFA_J0 -> tl = 11 ->
    forall mm (w8 w9 w10 w11 w12 w13 w14 : word) (I0 I1 I2 I3 SG : Z),
    I0 = S + 6 -> I1 = I0 + jt_len src 0 -> I2 = I1 + jt_len src 2 -> I3 = I2 + jt_len src 4 ->
    8 <= jt_len src 0 -> 8 <= jt_len src 2 -> 8 <= jt_len src 4 -> I3 + 8 <= S + n ->
    SG = (dcap + 3) / 4 -> 0 < dcap -> 3 * SG < dcap ->
    Znth (I1 - 1 - S) src = 0 ->
    rw_cells bsegs mm (SP + -40) [C8 s3] -> rw_cells bsegs mm (SP + -32) [C8 s2] -> rw_cells bsegs mm (SP + -24) [C8 s1] ->
    rw_cells bsegs mm (SP + -16) [C8 s0] -> rw_cells bsegs mm (SP + -8) [C8 ra] ->
    rw_cells bsegs mm A [C8 (Z_to_bv 64 (I1 - 8)); C8 (Z_to_bv 64 (I2 - 8)); C8 (Z_to_bv 64 (I3 - 8)); C8 (Z_to_bv 64 (S + n - 8));
                         C8 (Z_to_bv 64 DST); C8 (Z_to_bv 64 (DST + SG)); C8 (Z_to_bv 64 (DST + 2 * SG)); C8 (Z_to_bv 64 (DST + 3 * SG));
                         C8 w8; C8 w9; C8 w10; C8 w11; C8 w12; C8 w13; C8 w14;
                         C8 (Z_to_bv 64 I0); C8 (Z_to_bv 64 I1); C8 (Z_to_bv 64 I2); C8 (Z_to_bv 64 I3)] ->
    bytes_at bsegs mm S (map (Z_to_bv 8) src) ->
    stk bsegs mm lo (SP + -40) -> mem_inv bsegs mm -> munch [(SP - 48, SP); (A, A + 152)] m0 mm -> wmono bsegs m0 mm ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (SP + -48)) gp tp (Z_to_bv 64 (I1 - 8)) (Z_to_bv 64 (DT + 4)) (Z_to_bv 64 2147450880)
                               (Z_to_bv 64 I1) (Z_to_bv 64 18446744073709551592) (Z_to_bv 64 A) (Z_to_bv 64 7) (Z_to_bv 64 (I1 - 1))
                               (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) (Z_to_bv 64 (I2 - 8)) (Z_to_bv 64 (S + n - 8)) (Z_to_bv 64 (I3 - 8))
                               (Z_to_bv 64 18446744073709551600) (Z_to_bv 64 (DST + 2 * SG)) s4 s5 s6 s7 s8 s9 s10 s11
                               (Z_to_bv 64 (DST + dcap)) (Z_to_bv 64 (S + n)) (Z_to_bv 64 I3) (Z_to_bv 64 I2))
                           F (Z_to_bv 64 (AHUF_FAST_ARGS_INIT + 924)) fc None mm (seg_rom bsegs)).
Proof using All.
  intros K TL mm w8 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG EI0 EI1 EI2 EI3 L0 L2 L4 I3n ESG DC0 SG3 LB0
    C40 C32 C24 C16 C08 HAm SRCm STKm MIm MUm WMm.
  pose proof (SL ltac:(lia)) as SLn.
  pose proof ATOP_range as ATR. unfold ATOP_MIN, ATOP_MAX in ATR.
  pose proof (afa_sp0 sp lo A LOA LOS ASP A47) as SPB.
  pose proof (bv_unsigned_in_range 64 sp) as RSP; unfold bv_modulus in RSP; cbn in RSP.
  unfold AHUF_FAST_ARGS_STACK in *.
  pose proof ART as (RG0 & RGOT & RGRIC & RMEM & RSHB & _).
  pose proof (magree_of_munch bsegs _ m0 mm MUm WMm) as MG.
  unfold rt_got in RGOT. unfold rt_shbase in RSHB.
  pose proof (rw_cells_magree bsegs _ m0 mm _ _ MG RGOT ltac:(intros a Ha; cbn [cells_size csize Nat.add Z.of_nat] in Ha; cbn [outside]; repeat split; lia)) as RGOTm.
  pose proof (rw_cells_magree bsegs _ m0 mm _ _ MG RSHB ltac:(intros a Ha; cbn [cells_size csize Nat.add Z.of_nat] in Ha; cbn [outside]; repeat split; lia)) as RSHBm.
  change (rt_got mm) in RGOTm. change (rt_shbase mm) in RSHBm.
  clear RGOT RSHB RG0 RGRIC RMEM.
  pose proof (USR ltac:(lia)) as USRn. pose proof (WSR ltac:(lia)) as (WSRa & WSRb).
  pose proof (afa_kshz m0 rstk A 152 RCL RLO RHI A8 eq_refl ltac:(lia)) as KSH.
  lazymatch type of KSH with kshz_fact _ ?o ?a ?k => assert (KSHm : kshz_fact mm o a k) end.
  { intros x Hx. rewrite (MUm (Z_to_bv 64 (2147450880 + Z.shiftr x 3))); [apply KSH; exact Hx|].
    rewrite Z_to_bv_small by (unfold bv_modulus; cbn -[Z.pow]; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia).
    cbn [outside]; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; repeat split; lia. }
  lazymatch type of USRn with ?P _ _ _ => assert (USRm : P mm S (S + n)) end.
  { pose proof USRn as (U0 & U1 & U2). split; [exact U0|]. split; [exact U1|].
    intros G G1 G2 G3. destruct (U2 G G1 G2 G3) as (b & Hb & Hgr). exists b. split; [|exact Hgr].
    rewrite (MUm (wa (ASHOFF + G))); [exact Hb|].
    unfold wa, ASHOFF. rewrite Z_to_bv_small by (unfold bv_modulus; cbn -[Z.pow]; lia). cbn [outside]; repeat split; lia. }
  pose proof afa_was as WAS.
  lazymatch type of WAS with rng _ (?o + Z.shiftr _ 3) _ =>
    assert (WAS2 : rng RNG (o + Z.shiftr A 3) (Z.shiftr (152 + A mod 8 + 7) 3)) by (rewrite A8; exact WAS) end.
  assert (WSRc : rng RNG (shad S) (Z.shiftr (n + S mod 8 + 7) 3)) by exact WSRb.

  assert (KB : 0 <= I1 - 1 - S < n) by lia.
  pose proof (a4_byte_rng src (I1 - 1 - S) BYS KB) as LBR.
  assert (AR : a4_ar (0 < S /\ S + n <= lo /\ lo <= SP - 48 /\ SP <= A /\ A + 152 <= 2^47 /\ n < 2^26 /\
               I0 = S + 6 /\ I1 = I0 + jt_len src 0 /\ I2 = I1 + jt_len src 2 /\ I3 = I2 + jt_len src 4 /\
               8 <= jt_len src 0 /\ 8 <= jt_len src 2 /\ 8 <= jt_len src 4 /\ I3 + 8 <= S + n /\ ASHOFF + 2^44 <= A)) by (unfold a4_ar, ASHOFF; repeat split; lia).
  let PxS := constr:([AHUF_FAST_ARGS_INIT + 1116] : list Z) in let PxF := constr:(600%nat : nat) in let PxD := eval vm_compute in (true :: repeat false 4095) in let PxK := constr:([KZRange dcap 1 (2^32 - 1); KZRange n 10 (2^26 - 1); KZRange S 1 (2^47); KZRange DST 0 (2^64 - 9); KZRange (DST + dcap) 2 (2^64 - 8); KZRange DT 1 (2^47); KZAlign DT 8; KZRange SP 0x7fff7f801030 (2^47-152); KZRange I0 1 (2^47); KZRange I1 1 (2^47); KZRange I2 1 (2^47); KZRange I3 1 (2^47); KZRange SG 0 (2^30); KZAlign A 8; KZRange A 1 (2^47); KZWr A 152; KZDisj A 152 S n; KZShZ 2147450880 A 152; KZWord 0xb2128 8 0xba2f8; KZWord 0xba2f8 8 0x7fff8000] : list kz) in let PxR := constr:([(S, n)] : list (Z * Z)) in let PxW := constr:([(SP - 48, 48); (A, 152); (S, n); (0xb2128, 8); (0xba2f8, 8)] : list (Z * Z)) in let PxU := constr:([(S, n)] : list (Z * Z)) in kx_prepFm PxS PxF PxK PxR PxW PxU; kx_goFL PxD.
  all: try a4_lbr (I1 - 1 - S) S src SRCm BYS.
  all: try (lazymatch goal with |- accP _ _ _ => a4_acc end).
  all: try (lazymatch goal with |- exists bs, rdn _ _ (adenot _ {| a_base := EVar _; a_off := _ |}) _ = Some bs => a4_rdb SRCm end).
  all: try (lazymatch goal with |- exists bs, rdn _ _ _ 1 = Some bs => a4_rds USRm end).
  all: try (lazymatch goal with |- branch_taken BC_LT _ _ = true => a4_chk USRm end).
  all: try (lazymatch goal with |- flat _ _ _ => a4_z | |- flat _ _ _ /\ _ => a4_z end).
  all: try a4_one SRCm USRm.
  lazymatch goal with |- context [mem_denot ?E ?m []] => change (mem_denot E m []) with m end.
  kx_post_regs_keep.
  a4_c14 HC (I1 - 1 - S) S src SRCm BYS.
  try clearbody KXE; try clearbody KXxs.
  eapply (K mm w8 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG).
  all: first [ exact TL | exact HC | assumption | lia ].
Qed.

  Lemma afa_f18_nz : AFA_J0 -> tl = 11 ->
    forall mm (w8 w9 w10 w11 w12 w13 w14 : word) (I0 I1 I2 I3 SG : Z),
    I0 = S + 6 -> I1 = I0 + jt_len src 0 -> I2 = I1 + jt_len src 2 -> I3 = I2 + jt_len src 4 ->
    8 <= jt_len src 0 -> 8 <= jt_len src 2 -> 8 <= jt_len src 4 -> I3 + 8 <= S + n ->
    SG = (dcap + 3) / 4 -> 0 < dcap -> 3 * SG < dcap ->
    Znth (I1 - 1 - S) src <> 0 ->
    rw_cells bsegs mm (SP + -40) [C8 s3] -> rw_cells bsegs mm (SP + -32) [C8 s2] -> rw_cells bsegs mm (SP + -24) [C8 s1] ->
    rw_cells bsegs mm (SP + -16) [C8 s0] -> rw_cells bsegs mm (SP + -8) [C8 ra] ->
    rw_cells bsegs mm A [C8 (Z_to_bv 64 (I1 - 8)); C8 (Z_to_bv 64 (I2 - 8)); C8 (Z_to_bv 64 (I3 - 8)); C8 (Z_to_bv 64 (S + n - 8));
                         C8 (Z_to_bv 64 DST); C8 (Z_to_bv 64 (DST + SG)); C8 (Z_to_bv 64 (DST + 2 * SG)); C8 (Z_to_bv 64 (DST + 3 * SG));
                         C8 w8; C8 w9; C8 w10; C8 w11; C8 w12; C8 w13; C8 w14;
                         C8 (Z_to_bv 64 I0); C8 (Z_to_bv 64 I1); C8 (Z_to_bv 64 I2); C8 (Z_to_bv 64 I3)] ->
    bytes_at bsegs mm S (map (Z_to_bv 8) src) ->
    stk bsegs mm lo (SP + -40) -> mem_inv bsegs mm -> munch [(SP - 48, SP); (A, A + 152)] m0 mm -> wmono bsegs m0 mm ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (SP + -48)) gp tp (Z_to_bv 64 (I1 - 8)) (Z_to_bv 64 (DT + 4)) (Z_to_bv 64 2147450880)
                               (Z_to_bv 64 I1) (Z_to_bv 64 18446744073709551592) (Z_to_bv 64 A) (Z_to_bv 64 7) (Z_to_bv 64 (I1 - 1))
                               (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) (Z_to_bv 64 (I2 - 8)) (Z_to_bv 64 (S + n - 8)) (Z_to_bv 64 (I3 - 8))
                               (Z_to_bv 64 18446744073709551600) (Z_to_bv 64 (DST + 2 * SG)) s4 s5 s6 s7 s8 s9 s10 s11
                               (Z_to_bv 64 (DST + dcap)) (Z_to_bv 64 (S + n)) (Z_to_bv 64 I3) (Z_to_bv 64 I2))
                           F (Z_to_bv 64 (AHUF_FAST_ARGS_INIT + 924)) fc None mm (seg_rom bsegs)).
Proof using All.
  intros K TL mm w8 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG EI0 EI1 EI2 EI3 L0 L2 L4 I3n ESG DC0 SG3 LB0
    C40 C32 C24 C16 C08 HAm SRCm STKm MIm MUm WMm.
  pose proof (SL ltac:(lia)) as SLn.
  pose proof ATOP_range as ATR. unfold ATOP_MIN, ATOP_MAX in ATR.
  pose proof (afa_sp0 sp lo A LOA LOS ASP A47) as SPB.
  pose proof (bv_unsigned_in_range 64 sp) as RSP; unfold bv_modulus in RSP; cbn in RSP.
  unfold AHUF_FAST_ARGS_STACK in *.
  pose proof ART as (RG0 & RGOT & RGRIC & RMEM & RSHB & _).
  pose proof (magree_of_munch bsegs _ m0 mm MUm WMm) as MG.
  unfold rt_got in RGOT. unfold rt_shbase in RSHB.
  pose proof (rw_cells_magree bsegs _ m0 mm _ _ MG RGOT ltac:(intros a Ha; cbn [cells_size csize Nat.add Z.of_nat] in Ha; cbn [outside]; repeat split; lia)) as RGOTm.
  pose proof (rw_cells_magree bsegs _ m0 mm _ _ MG RSHB ltac:(intros a Ha; cbn [cells_size csize Nat.add Z.of_nat] in Ha; cbn [outside]; repeat split; lia)) as RSHBm.
  change (rt_got mm) in RGOTm. change (rt_shbase mm) in RSHBm.
  clear RGOT RSHB RG0 RGRIC RMEM.
  pose proof (USR ltac:(lia)) as USRn. pose proof (WSR ltac:(lia)) as (WSRa & WSRb).
  pose proof (afa_kshz m0 rstk A 152 RCL RLO RHI A8 eq_refl ltac:(lia)) as KSH.
  lazymatch type of KSH with kshz_fact _ ?o ?a ?k => assert (KSHm : kshz_fact mm o a k) end.
  { intros x Hx. rewrite (MUm (Z_to_bv 64 (2147450880 + Z.shiftr x 3))); [apply KSH; exact Hx|].
    rewrite Z_to_bv_small by (unfold bv_modulus; cbn -[Z.pow]; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia).
    cbn [outside]; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; repeat split; lia. }
  lazymatch type of USRn with ?P _ _ _ => assert (USRm : P mm S (S + n)) end.
  { pose proof USRn as (U0 & U1 & U2). split; [exact U0|]. split; [exact U1|].
    intros G G1 G2 G3. destruct (U2 G G1 G2 G3) as (b & Hb & Hgr). exists b. split; [|exact Hgr].
    rewrite (MUm (wa (ASHOFF + G))); [exact Hb|].
    unfold wa, ASHOFF. rewrite Z_to_bv_small by (unfold bv_modulus; cbn -[Z.pow]; lia). cbn [outside]; repeat split; lia. }
  pose proof afa_was as WAS.
  lazymatch type of WAS with rng _ (?o + Z.shiftr _ 3) _ =>
    assert (WAS2 : rng RNG (o + Z.shiftr A 3) (Z.shiftr (152 + A mod 8 + 7) 3)) by (rewrite A8; exact WAS) end.
  assert (WSRc : rng RNG (shad S) (Z.shiftr (n + S mod 8 + 7) 3)) by exact WSRb.

  assert (KB : 0 <= I1 - 1 - S < n) by lia.
  pose proof (a4_byte_rng src (I1 - 1 - S) BYS KB) as LBR.
  assert (AR : a4_ar (0 < S /\ S + n <= lo /\ lo <= SP - 48 /\ SP <= A /\ A + 152 <= 2^47 /\ n < 2^26 /\
               I0 = S + 6 /\ I1 = I0 + jt_len src 0 /\ I2 = I1 + jt_len src 2 /\ I3 = I2 + jt_len src 4 /\
               8 <= jt_len src 0 /\ 8 <= jt_len src 2 /\ 8 <= jt_len src 4 /\ I3 + 8 <= S + n /\ ASHOFF + 2^44 <= A)) by (unfold a4_ar, ASHOFF; repeat split; lia).
  let PxS := constr:([AHUF_FAST_ARGS_INIT + 1116] : list Z) in let PxF := constr:(600%nat : nat) in let PxD := eval vm_compute in (repeat false 4096) in let PxK := constr:([KZRange dcap 1 (2^32 - 1); KZRange n 10 (2^26 - 1); KZRange S 1 (2^47); KZRange DST 0 (2^64 - 9); KZRange (DST + dcap) 2 (2^64 - 8); KZRange DT 1 (2^47); KZAlign DT 8; KZRange SP 0x7fff7f801030 (2^47-152); KZRange I0 1 (2^47); KZRange I1 1 (2^47); KZRange I2 1 (2^47); KZRange I3 1 (2^47); KZRange SG 0 (2^30); KZAlign A 8; KZRange A 1 (2^47); KZWr A 152; KZDisj A 152 S n; KZShZ 2147450880 A 152; KZWord 0xb2128 8 0xba2f8; KZWord 0xba2f8 8 0x7fff8000] : list kz) in let PxR := constr:([(S, n)] : list (Z * Z)) in let PxW := constr:([(SP - 48, 48); (A, 152); (S, n); (0xb2128, 8); (0xba2f8, 8)] : list (Z * Z)) in let PxU := constr:([(S, n)] : list (Z * Z)) in kx_prepFm PxS PxF PxK PxR PxW PxU; kx_goFL PxD.
  all: try a4_lbr (I1 - 1 - S) S src SRCm BYS.
  all: try (lazymatch goal with |- accP _ _ _ => a4_acc end).
  all: try (lazymatch goal with |- exists bs, rdn _ _ (adenot _ {| a_base := EVar _; a_off := _ |}) _ = Some bs => a4_rdb SRCm end).
  all: try (lazymatch goal with |- exists bs, rdn _ _ _ 1 = Some bs => a4_rds USRm end).
  all: try (lazymatch goal with |- branch_taken BC_LT _ _ = true => a4_chk USRm end).
  all: try (lazymatch goal with |- flat _ _ _ => a4_z | |- flat _ _ _ /\ _ => a4_z end).
  all: try a4_one SRCm USRm.
  lazymatch goal with |- context [mem_denot ?E ?m []] => change (mem_denot E m []) with m end.
  kx_post_regs_keep.
  a4_c14 HC (I1 - 1 - S) S src SRCm BYS.
  try clearbody KXE; try clearbody KXxs.
  eapply (K mm w8 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG).
  all: first [ exact TL | exact HC | assumption | lia ].
Qed.

  
  Lemma afa_f18 : AFA_J0 -> tl = 11 -> AFA_F18'.
Proof using All.
  intros K TL mm w8 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG EI0 EI1 EI2 EI3 L0 L2 L4 I3n ESG DC0 SG3.
  destruct (Z.eq_dec (Znth (I1 - 1 - S) src) 0) as [LB0|LB0].
  - exact (afa_f18_z K TL mm w8 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG EI0 EI1 EI2 EI3 L0 L2 L4 I3n ESG DC0 SG3 LB0).
  - exact (afa_f18_nz K TL mm w8 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG EI0 EI1 EI2 EI3 L0 L2 L4 I3n ESG DC0 SG3 LB0).
Qed.

  Lemma afa_b0_z : AFA_J1 ->
    forall mm (w8 w9 w10 w11 w12 w13 w14 : word) (I0 I1 I2 I3 SG c : Z) (x8 x11 : word),
    I0 = S + 6 -> I1 = I0 + jt_len src 0 -> I2 = I1 + jt_len src 2 -> I3 = I2 + jt_len src 4 ->
    8 <= jt_len src 0 -> 8 <= jt_len src 2 -> 8 <= jt_len src 4 -> I3 + 8 <= S + n ->
    SG = (dcap + 3) / 4 -> 0 < dcap -> 3 * SG < dcap -> tl = 11 -> 0 <= c <= 8 ->
    Znth (I2 - 1 - S) src = 0 ->
    rw_cells bsegs mm (SP + -40) [C8 s3] -> rw_cells bsegs mm (SP + -32) [C8 s2] -> rw_cells bsegs mm (SP + -24) [C8 s1] ->
    rw_cells bsegs mm (SP + -16) [C8 s0] -> rw_cells bsegs mm (SP + -8) [C8 ra] ->
    rw_cells bsegs mm A [C8 (Z_to_bv 64 (I1 - 8)); C8 (Z_to_bv 64 (I2 - 8)); C8 (Z_to_bv 64 (I3 - 8)); C8 (Z_to_bv 64 (S + n - 8));
                         C8 (Z_to_bv 64 DST); C8 (Z_to_bv 64 (DST + SG)); C8 (Z_to_bv 64 (DST + 2 * SG)); C8 (Z_to_bv 64 (DST + 3 * SG));
                         C8 w8; C8 w9; C8 w10; C8 w11; C8 w12; C8 w13; C8 w14;
                         C8 (Z_to_bv 64 I0); C8 (Z_to_bv 64 I1); C8 (Z_to_bv 64 I2); C8 (Z_to_bv 64 I3)] ->
    bytes_at bsegs mm S (map (Z_to_bv 8) src) ->
    stk bsegs mm lo (SP + -40) -> mem_inv bsegs mm -> munch [(SP - 48, SP); (A, A + 152)] m0 mm -> wmono bsegs m0 mm ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (SP + -48)) gp tp (Z_to_bv 64 (I1 - 8)) (Z_to_bv 64 (DT + 4)) (Z_to_bv 64 2147450880)
                               x8 (Z_to_bv 64 18446744073709551592) (Z_to_bv 64 A) x11 (Z_to_bv 64 (I1 - 1))
                               (Z_to_bv 64 S) (Z_to_bv 64 c) (Z_to_bv 64 (I2 - 8)) (Z_to_bv 64 (S + n - 8)) (Z_to_bv 64 (I3 - 8))
                               (Z_to_bv 64 18446744073709551600) (Z_to_bv 64 (DST + 2 * SG)) s4 s5 s6 s7 s8 s9 s10 s11
                               (Z_to_bv 64 (DST + dcap)) (Z_to_bv 64 (S + n)) (Z_to_bv 64 I3) (Z_to_bv 64 I2))
                           F (Z_to_bv 64 (AHUF_FAST_ARGS_INIT + 1116)) fc None mm (seg_rom bsegs)).
Proof using All.
  intros K mm w8 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG c x8 x11 EI0 EI1 EI2 EI3 L0 L2 L4 I3n ESG DC0 SG3 TL Hc LB
    C40 C32 C24 C16 C08 HAm SRCm STKm MIm MUm WMm.
  pose proof HAm as HAs. kx_cells_split HAs.
  repeat match goal with
  | H : rw_cells bsegs mm (A + _) [_] |- _ => change (a4_hide (rw_cells bsegs mm _ _)) in H
  | H : rw_cells bsegs mm A [_] |- _ => change (a4_hide (rw_cells bsegs mm _ _)) in H
  end.
  pose proof (SL ltac:(lia)) as SLn.
  pose proof ATOP_range as ATR. unfold ATOP_MIN, ATOP_MAX in ATR.
  pose proof (afa_sp0 sp lo A LOA LOS ASP A47) as SPB.
  pose proof (bv_unsigned_in_range 64 sp) as RSP; unfold bv_modulus in RSP; cbn in RSP.
  unfold AHUF_FAST_ARGS_STACK in *.
  pose proof ART as (RG0 & RGOT & RGRIC & RMEM & RSHB & _).
  pose proof (magree_of_munch bsegs _ m0 mm MUm WMm) as MG.
  unfold rt_got in RGOT. unfold rt_shbase in RSHB.
  pose proof (rw_cells_magree bsegs _ m0 mm _ _ MG RGOT ltac:(intros a Ha; cbn [cells_size csize Nat.add Z.of_nat] in Ha; cbn [outside]; repeat split; lia)) as RGOTm.
  pose proof (rw_cells_magree bsegs _ m0 mm _ _ MG RSHB ltac:(intros a Ha; cbn [cells_size csize Nat.add Z.of_nat] in Ha; cbn [outside]; repeat split; lia)) as RSHBm.
  change (rt_got mm) in RGOTm. change (rt_shbase mm) in RSHBm.
  clear RGOT RSHB RG0 RGRIC RMEM.
  pose proof (USR ltac:(lia)) as USRn. pose proof (WSR ltac:(lia)) as (WSRa & WSRb).
  pose proof (afa_kshz m0 rstk A 152 RCL RLO RHI A8 eq_refl ltac:(lia)) as KSH.
  lazymatch type of KSH with kshz_fact _ ?o ?a ?k => assert (KSHm : kshz_fact mm o a k) end.
  { intros x Hx. rewrite (MUm (Z_to_bv 64 (2147450880 + Z.shiftr x 3))); [apply KSH; exact Hx|].
    rewrite Z_to_bv_small by (unfold bv_modulus; cbn -[Z.pow]; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia).
    cbn [outside]; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; repeat split; lia. }
  lazymatch type of USRn with ?P _ _ _ => assert (USRm : P mm S (S + n)) end.
  { pose proof USRn as (U0 & U1 & U2). split; [exact U0|]. split; [exact U1|].
    intros G G1 G2 G3. destruct (U2 G G1 G2 G3) as (b & Hb & Hgr). exists b. split; [|exact Hgr].
    rewrite (MUm (wa (ASHOFF + G))); [exact Hb|].
    unfold wa, ASHOFF. rewrite Z_to_bv_small by (unfold bv_modulus; cbn -[Z.pow]; lia). cbn [outside]; repeat split; lia. }
  pose proof afa_was as WAS.
  lazymatch type of WAS with rng _ (?o + Z.shiftr _ 3) _ =>
    assert (WAS2 : rng RNG (o + Z.shiftr A 3) (Z.shiftr (152 + A mod 8 + 7) 3)) by (rewrite A8; exact WAS) end.
  assert (WSRc : rng RNG (shad S) (Z.shiftr (n + S mod 8 + 7) 3)) by exact WSRb.

  assert (KB : 0 <= I2 - 1 - S < n) by lia.
  pose proof (a4_byte_rng src (I2 - 1 - S) BYS KB) as LBR.
  assert (AR : a4_ar (0 < S /\ S + n <= lo /\ lo <= SP - 48 /\ SP <= A /\ A + 152 <= 2^47 /\ n < 2^26 /\
               I0 = S + 6 /\ I1 = I0 + jt_len src 0 /\ I2 = I1 + jt_len src 2 /\ I3 = I2 + jt_len src 4 /\
               8 <= jt_len src 0 /\ 8 <= jt_len src 2 /\ 8 <= jt_len src 4 /\ I3 + 8 <= S + n /\ ASHOFF + 2^44 <= A /\ 0 <= c <= 8)) by (unfold a4_ar, ASHOFF; repeat split; lia).
  let PxS := constr:([AHUF_FAST_ARGS_INIT + 1444] : list Z) in let PxF := constr:(600%nat : nat) in let PxD := eval vm_compute in (false :: true :: repeat false 4094) in let PxK := constr:([KZRange dcap 1 (2^32 - 1); KZRange n 10 (2^26 - 1); KZRange S 1 (2^47); KZRange DST 0 (2^64 - 9); KZRange (DST + dcap) 2 (2^64 - 8); KZRange DT 1 (2^47); KZAlign DT 8; KZRange SP 0x7fff7f801030 (2^47-152); KZRange I0 1 (2^47); KZRange I1 1 (2^47); KZRange I2 1 (2^47); KZRange I3 1 (2^47); KZRange SG 0 (2^30); KZRange c 0 8; KZAlign A 8; KZRange A 1 (2^47); KZWr A 152; KZDisj A 152 S n; KZShZ 2147450880 A 152; KZWord 0xb2128 8 0xba2f8; KZWord 0xba2f8 8 0x7fff8000] : list kz) in let PxR := constr:([(S, n)] : list (Z * Z)) in let PxW := constr:([(SP - 48, 48); (A, 152); (S, n); (0xb2128, 8); (0xba2f8, 8)] : list (Z * Z)) in let PxU := constr:([(S, n)] : list (Z * Z)) in kx_prepFm PxS PxF PxK PxR PxW PxU; kx_goFL PxD.
  all: try a4_lbr (I2 - 1 - S) S src SRCm BYS.
  all: try (lazymatch goal with |- accP _ _ _ => a4_acc end).
  all: try (lazymatch goal with |- exists bs, rdn _ _ (adenot _ {| a_base := EVar _; a_off := _ |}) _ = Some bs => a4_rdb SRCm end).
  all: try (lazymatch goal with |- exists bs, rdn _ _ _ 1 = Some bs => a4_rds USRm end).
  all: try (lazymatch goal with |- branch_taken BC_LT _ _ = true => a4_chk USRm end).
  all: try (lazymatch goal with |- flat _ _ _ => a4_z | |- flat _ _ _ /\ _ => a4_z end).
  all: try a4_one SRCm USRm.
  all: try (lazymatch goal with |- evtF _ _ _ _ => fail | |- ?g => idtac "LEFT" g end).
  unfold a4_hide in *. clear HAm.
  a4_cells_post.
  pose proof SRCm as SRC0.
  a4_frame SRCm.
  a4_frame MUm.
  all: try (lazymatch goal with |- evtF _ _ _ _ => fail | |- _ => (rewrite ?length_map; cbn [cells_size csize]; first [a4_lia | lia]) end).
  kx_post_mem_free.
  kx_post_regs_keep.
  a4_c14 HC (I2 - 1 - S) S src SRC0 BYS. clear SRC0.
  a4_sent (A + 64) SENT.
  try clearbody KXE; try clearbody KXxs.
  eapply (K _ _ w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG).
  all: first [ exact TL | exact HC | exact SENT | assumption | (lazymatch goal with |- rw_cells _ _ _ (_ :: _ :: _) => a4_merge end) | a4_lia | lia ].
Qed.

  Lemma afa_b0_nz : AFA_J1 ->
    forall mm (w8 w9 w10 w11 w12 w13 w14 : word) (I0 I1 I2 I3 SG c : Z) (x8 x11 : word),
    I0 = S + 6 -> I1 = I0 + jt_len src 0 -> I2 = I1 + jt_len src 2 -> I3 = I2 + jt_len src 4 ->
    8 <= jt_len src 0 -> 8 <= jt_len src 2 -> 8 <= jt_len src 4 -> I3 + 8 <= S + n ->
    SG = (dcap + 3) / 4 -> 0 < dcap -> 3 * SG < dcap -> tl = 11 -> 0 <= c <= 8 ->
    Znth (I2 - 1 - S) src <> 0 ->
    rw_cells bsegs mm (SP + -40) [C8 s3] -> rw_cells bsegs mm (SP + -32) [C8 s2] -> rw_cells bsegs mm (SP + -24) [C8 s1] ->
    rw_cells bsegs mm (SP + -16) [C8 s0] -> rw_cells bsegs mm (SP + -8) [C8 ra] ->
    rw_cells bsegs mm A [C8 (Z_to_bv 64 (I1 - 8)); C8 (Z_to_bv 64 (I2 - 8)); C8 (Z_to_bv 64 (I3 - 8)); C8 (Z_to_bv 64 (S + n - 8));
                         C8 (Z_to_bv 64 DST); C8 (Z_to_bv 64 (DST + SG)); C8 (Z_to_bv 64 (DST + 2 * SG)); C8 (Z_to_bv 64 (DST + 3 * SG));
                         C8 w8; C8 w9; C8 w10; C8 w11; C8 w12; C8 w13; C8 w14;
                         C8 (Z_to_bv 64 I0); C8 (Z_to_bv 64 I1); C8 (Z_to_bv 64 I2); C8 (Z_to_bv 64 I3)] ->
    bytes_at bsegs mm S (map (Z_to_bv 8) src) ->
    stk bsegs mm lo (SP + -40) -> mem_inv bsegs mm -> munch [(SP - 48, SP); (A, A + 152)] m0 mm -> wmono bsegs m0 mm ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (SP + -48)) gp tp (Z_to_bv 64 (I1 - 8)) (Z_to_bv 64 (DT + 4)) (Z_to_bv 64 2147450880)
                               x8 (Z_to_bv 64 18446744073709551592) (Z_to_bv 64 A) x11 (Z_to_bv 64 (I1 - 1))
                               (Z_to_bv 64 S) (Z_to_bv 64 c) (Z_to_bv 64 (I2 - 8)) (Z_to_bv 64 (S + n - 8)) (Z_to_bv 64 (I3 - 8))
                               (Z_to_bv 64 18446744073709551600) (Z_to_bv 64 (DST + 2 * SG)) s4 s5 s6 s7 s8 s9 s10 s11
                               (Z_to_bv 64 (DST + dcap)) (Z_to_bv 64 (S + n)) (Z_to_bv 64 I3) (Z_to_bv 64 I2))
                           F (Z_to_bv 64 (AHUF_FAST_ARGS_INIT + 1116)) fc None mm (seg_rom bsegs)).
Proof using All.
  intros K mm w8 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG c x8 x11 EI0 EI1 EI2 EI3 L0 L2 L4 I3n ESG DC0 SG3 TL Hc LB
    C40 C32 C24 C16 C08 HAm SRCm STKm MIm MUm WMm.
  pose proof HAm as HAs. kx_cells_split HAs.
  repeat match goal with
  | H : rw_cells bsegs mm (A + _) [_] |- _ => change (a4_hide (rw_cells bsegs mm _ _)) in H
  | H : rw_cells bsegs mm A [_] |- _ => change (a4_hide (rw_cells bsegs mm _ _)) in H
  end.
  pose proof (SL ltac:(lia)) as SLn.
  pose proof ATOP_range as ATR. unfold ATOP_MIN, ATOP_MAX in ATR.
  pose proof (afa_sp0 sp lo A LOA LOS ASP A47) as SPB.
  pose proof (bv_unsigned_in_range 64 sp) as RSP; unfold bv_modulus in RSP; cbn in RSP.
  unfold AHUF_FAST_ARGS_STACK in *.
  pose proof ART as (RG0 & RGOT & RGRIC & RMEM & RSHB & _).
  pose proof (magree_of_munch bsegs _ m0 mm MUm WMm) as MG.
  unfold rt_got in RGOT. unfold rt_shbase in RSHB.
  pose proof (rw_cells_magree bsegs _ m0 mm _ _ MG RGOT ltac:(intros a Ha; cbn [cells_size csize Nat.add Z.of_nat] in Ha; cbn [outside]; repeat split; lia)) as RGOTm.
  pose proof (rw_cells_magree bsegs _ m0 mm _ _ MG RSHB ltac:(intros a Ha; cbn [cells_size csize Nat.add Z.of_nat] in Ha; cbn [outside]; repeat split; lia)) as RSHBm.
  change (rt_got mm) in RGOTm. change (rt_shbase mm) in RSHBm.
  clear RGOT RSHB RG0 RGRIC RMEM.
  pose proof (USR ltac:(lia)) as USRn. pose proof (WSR ltac:(lia)) as (WSRa & WSRb).
  pose proof (afa_kshz m0 rstk A 152 RCL RLO RHI A8 eq_refl ltac:(lia)) as KSH.
  lazymatch type of KSH with kshz_fact _ ?o ?a ?k => assert (KSHm : kshz_fact mm o a k) end.
  { intros x Hx. rewrite (MUm (Z_to_bv 64 (2147450880 + Z.shiftr x 3))); [apply KSH; exact Hx|].
    rewrite Z_to_bv_small by (unfold bv_modulus; cbn -[Z.pow]; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia).
    cbn [outside]; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; repeat split; lia. }
  lazymatch type of USRn with ?P _ _ _ => assert (USRm : P mm S (S + n)) end.
  { pose proof USRn as (U0 & U1 & U2). split; [exact U0|]. split; [exact U1|].
    intros G G1 G2 G3. destruct (U2 G G1 G2 G3) as (b & Hb & Hgr). exists b. split; [|exact Hgr].
    rewrite (MUm (wa (ASHOFF + G))); [exact Hb|].
    unfold wa, ASHOFF. rewrite Z_to_bv_small by (unfold bv_modulus; cbn -[Z.pow]; lia). cbn [outside]; repeat split; lia. }
  pose proof afa_was as WAS.
  lazymatch type of WAS with rng _ (?o + Z.shiftr _ 3) _ =>
    assert (WAS2 : rng RNG (o + Z.shiftr A 3) (Z.shiftr (152 + A mod 8 + 7) 3)) by (rewrite A8; exact WAS) end.
  assert (WSRc : rng RNG (shad S) (Z.shiftr (n + S mod 8 + 7) 3)) by exact WSRb.

  assert (KB : 0 <= I2 - 1 - S < n) by lia.
  pose proof (a4_byte_rng src (I2 - 1 - S) BYS KB) as LBR.
  assert (AR : a4_ar (0 < S /\ S + n <= lo /\ lo <= SP - 48 /\ SP <= A /\ A + 152 <= 2^47 /\ n < 2^26 /\
               I0 = S + 6 /\ I1 = I0 + jt_len src 0 /\ I2 = I1 + jt_len src 2 /\ I3 = I2 + jt_len src 4 /\
               8 <= jt_len src 0 /\ 8 <= jt_len src 2 /\ 8 <= jt_len src 4 /\ I3 + 8 <= S + n /\ ASHOFF + 2^44 <= A /\ 0 <= c <= 8)) by (unfold a4_ar, ASHOFF; repeat split; lia).
  let PxS := constr:([AHUF_FAST_ARGS_INIT + 1444] : list Z) in let PxF := constr:(600%nat : nat) in let PxD := eval vm_compute in (repeat false 4096) in let PxK := constr:([KZRange dcap 1 (2^32 - 1); KZRange n 10 (2^26 - 1); KZRange S 1 (2^47); KZRange DST 0 (2^64 - 9); KZRange (DST + dcap) 2 (2^64 - 8); KZRange DT 1 (2^47); KZAlign DT 8; KZRange SP 0x7fff7f801030 (2^47-152); KZRange I0 1 (2^47); KZRange I1 1 (2^47); KZRange I2 1 (2^47); KZRange I3 1 (2^47); KZRange SG 0 (2^30); KZRange c 0 8; KZAlign A 8; KZRange A 1 (2^47); KZWr A 152; KZDisj A 152 S n; KZShZ 2147450880 A 152; KZWord 0xb2128 8 0xba2f8; KZWord 0xba2f8 8 0x7fff8000] : list kz) in let PxR := constr:([(S, n)] : list (Z * Z)) in let PxW := constr:([(SP - 48, 48); (A, 152); (S, n); (0xb2128, 8); (0xba2f8, 8)] : list (Z * Z)) in let PxU := constr:([(S, n)] : list (Z * Z)) in kx_prepFm PxS PxF PxK PxR PxW PxU; kx_goFL PxD.
  all: try a4_lbr (I2 - 1 - S) S src SRCm BYS.
  all: try (lazymatch goal with |- accP _ _ _ => a4_acc end).
  all: try (lazymatch goal with |- exists bs, rdn _ _ (adenot _ {| a_base := EVar _; a_off := _ |}) _ = Some bs => a4_rdb SRCm end).
  all: try (lazymatch goal with |- exists bs, rdn _ _ _ 1 = Some bs => a4_rds USRm end).
  all: try (lazymatch goal with |- branch_taken BC_LT _ _ = true => a4_chk USRm end).
  all: try (lazymatch goal with |- flat _ _ _ => a4_z | |- flat _ _ _ /\ _ => a4_z end).
  all: try a4_one SRCm USRm.
  all: try (lazymatch goal with |- evtF _ _ _ _ => fail | |- ?g => idtac "LEFT" g end).
  unfold a4_hide in *. clear HAm.
  a4_cells_post.
  pose proof SRCm as SRC0.
  a4_frame SRCm.
  a4_frame MUm.
  all: try (lazymatch goal with |- evtF _ _ _ _ => fail | |- _ => (rewrite ?length_map; cbn [cells_size csize]; first [a4_lia | lia]) end).
  kx_post_mem_free.
  kx_post_regs_keep.
  a4_c14 HC (I2 - 1 - S) S src SRC0 BYS. clear SRC0.
  a4_sent (A + 64) SENT.
  try clearbody KXE; try clearbody KXxs.
  eapply (K _ _ w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG).
  all: first [ exact TL | exact HC | exact SENT | assumption | (lazymatch goal with |- rw_cells _ _ _ (_ :: _ :: _) => a4_merge end) | a4_lia | lia ].
Qed.

  
  Lemma afa_b0 : AFA_J1 -> AFA_J0.
Proof using All.
  intros K mm w8 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG c x8 x11 EI0 EI1 EI2 EI3 L0 L2 L4 I3n ESG DC0 SG3 TL Hc.
  destruct (Z.eq_dec (Znth (I2 - 1 - S) src) 0) as [LB|LB].
  - exact (afa_b0_z K mm w8 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG c x8 x11 EI0 EI1 EI2 EI3 L0 L2 L4 I3n ESG DC0 SG3 TL Hc LB).
  - exact (afa_b0_nz K mm w8 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG c x8 x11 EI0 EI1 EI2 EI3 L0 L2 L4 I3n ESG DC0 SG3 TL Hc LB).
Qed.

  Lemma afa_b1_z : AFA_J2 ->
    forall mm (b0 w9 w10 w11 w12 w13 w14 : word) (I0 I1 I2 I3 SG c : Z) (x5 x8 x9 x11 x18 : word),
    I0 = S + 6 -> I1 = I0 + jt_len src 0 -> I2 = I1 + jt_len src 2 -> I3 = I2 + jt_len src 4 ->
    8 <= jt_len src 0 -> 8 <= jt_len src 2 -> 8 <= jt_len src 4 -> I3 + 8 <= S + n ->
    SG = (dcap + 3) / 4 -> 0 < dcap -> 3 * SG < dcap -> tl = 11 -> 0 <= c <= 8 ->
    bv_unsigned b0 mod 512 <> 0 ->
    Znth (I3 - 1 - S) src = 0 ->
    rw_cells bsegs mm (SP + -40) [C8 s3] -> rw_cells bsegs mm (SP + -32) [C8 s2] -> rw_cells bsegs mm (SP + -24) [C8 s1] ->
    rw_cells bsegs mm (SP + -16) [C8 s0] -> rw_cells bsegs mm (SP + -8) [C8 ra] ->
    rw_cells bsegs mm A [C8 (Z_to_bv 64 (I1 - 8)); C8 (Z_to_bv 64 (I2 - 8)); C8 (Z_to_bv 64 (I3 - 8)); C8 (Z_to_bv 64 (S + n - 8));
                         C8 (Z_to_bv 64 DST); C8 (Z_to_bv 64 (DST + SG)); C8 (Z_to_bv 64 (DST + 2 * SG)); C8 (Z_to_bv 64 (DST + 3 * SG));
                         C8 b0; C8 w9; C8 w10; C8 w11; C8 w12; C8 w13; C8 w14;
                         C8 (Z_to_bv 64 I0); C8 (Z_to_bv 64 I1); C8 (Z_to_bv 64 I2); C8 (Z_to_bv 64 I3)] ->
    bytes_at bsegs mm S (map (Z_to_bv 8) src) ->
    stk bsegs mm lo (SP + -40) -> mem_inv bsegs mm -> munch [(SP - 48, SP); (A, A + 152)] m0 mm -> wmono bsegs m0 mm ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (SP + -48)) gp tp x5 (Z_to_bv 64 (DT + 4)) (Z_to_bv 64 2147450880)
                               x8 x9 (Z_to_bv 64 A) x11 (Z_to_bv 64 (I2 - 1))
                               (Z_to_bv 64 S) (Z_to_bv 64 c) (Z_to_bv 64 (I2 - 8)) (Z_to_bv 64 (S + n - 8)) (Z_to_bv 64 (I3 - 8))
                               x18 (Z_to_bv 64 (DST + 2 * SG)) s4 s5 s6 s7 s8 s9 s10 s11
                               (Z_to_bv 64 (DST + dcap)) (Z_to_bv 64 (S + n)) (Z_to_bv 64 I3) (Z_to_bv 64 I2))
                           F (Z_to_bv 64 (AHUF_FAST_ARGS_INIT + 1444)) fc None mm (seg_rom bsegs)).
Proof using All.
  intros K mm b0 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG c x5 x8 x9 x11 x18 EI0 EI1 EI2 EI3 L0 L2 L4 I3n ESG DC0 SG3 TL Hc HB0 LB
    C40 C32 C24 C16 C08 HAm SRCm STKm MIm MUm WMm.
  pose proof HAm as HAs. kx_cells_split HAs.
  repeat match goal with
  | H : rw_cells bsegs mm (A + _) [_] |- _ => change (a4_hide (rw_cells bsegs mm _ _)) in H
  | H : rw_cells bsegs mm A [_] |- _ => change (a4_hide (rw_cells bsegs mm _ _)) in H
  end.
  pose proof (SL ltac:(lia)) as SLn.
  pose proof ATOP_range as ATR. unfold ATOP_MIN, ATOP_MAX in ATR.
  pose proof (afa_sp0 sp lo A LOA LOS ASP A47) as SPB.
  pose proof (bv_unsigned_in_range 64 sp) as RSP; unfold bv_modulus in RSP; cbn in RSP.
  unfold AHUF_FAST_ARGS_STACK in *.
  pose proof ART as (RG0 & RGOT & RGRIC & RMEM & RSHB & _).
  pose proof (magree_of_munch bsegs _ m0 mm MUm WMm) as MG.
  unfold rt_got in RGOT. unfold rt_shbase in RSHB.
  pose proof (rw_cells_magree bsegs _ m0 mm _ _ MG RGOT ltac:(intros a Ha; cbn [cells_size csize Nat.add Z.of_nat] in Ha; cbn [outside]; repeat split; lia)) as RGOTm.
  pose proof (rw_cells_magree bsegs _ m0 mm _ _ MG RSHB ltac:(intros a Ha; cbn [cells_size csize Nat.add Z.of_nat] in Ha; cbn [outside]; repeat split; lia)) as RSHBm.
  change (rt_got mm) in RGOTm. change (rt_shbase mm) in RSHBm.
  clear RGOT RSHB RG0 RGRIC RMEM.
  pose proof (USR ltac:(lia)) as USRn. pose proof (WSR ltac:(lia)) as (WSRa & WSRb).
  pose proof (afa_kshz m0 rstk A 152 RCL RLO RHI A8 eq_refl ltac:(lia)) as KSH.
  lazymatch type of KSH with kshz_fact _ ?o ?a ?k => assert (KSHm : kshz_fact mm o a k) end.
  { intros x Hx. rewrite (MUm (Z_to_bv 64 (2147450880 + Z.shiftr x 3))); [apply KSH; exact Hx|].
    rewrite Z_to_bv_small by (unfold bv_modulus; cbn -[Z.pow]; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia).
    cbn [outside]; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; repeat split; lia. }
  lazymatch type of USRn with ?P _ _ _ => assert (USRm : P mm S (S + n)) end.
  { pose proof USRn as (U0 & U1 & U2). split; [exact U0|]. split; [exact U1|].
    intros G G1 G2 G3. destruct (U2 G G1 G2 G3) as (b & Hb & Hgr). exists b. split; [|exact Hgr].
    rewrite (MUm (wa (ASHOFF + G))); [exact Hb|].
    unfold wa, ASHOFF. rewrite Z_to_bv_small by (unfold bv_modulus; cbn -[Z.pow]; lia). cbn [outside]; repeat split; lia. }
  pose proof afa_was as WAS.
  lazymatch type of WAS with rng _ (?o + Z.shiftr _ 3) _ =>
    assert (WAS2 : rng RNG (o + Z.shiftr A 3) (Z.shiftr (152 + A mod 8 + 7) 3)) by (rewrite A8; exact WAS) end.
  assert (WSRc : rng RNG (shad S) (Z.shiftr (n + S mod 8 + 7) 3)) by exact WSRb.

  assert (KB : 0 <= I3 - 1 - S < n) by lia.
  pose proof (a4_byte_rng src (I3 - 1 - S) BYS KB) as LBR.
  assert (AR : a4_ar (0 < S /\ S + n <= lo /\ lo <= SP - 48 /\ SP <= A /\ A + 152 <= 2^47 /\ n < 2^26 /\
               I0 = S + 6 /\ I1 = I0 + jt_len src 0 /\ I2 = I1 + jt_len src 2 /\ I3 = I2 + jt_len src 4 /\
               8 <= jt_len src 0 /\ 8 <= jt_len src 2 /\ 8 <= jt_len src 4 /\ I3 + 8 <= S + n /\ ASHOFF + 2^44 <= A /\ 0 <= c <= 8)) by (unfold a4_ar, ASHOFF; repeat split; lia).
  let PxS := constr:([AHUF_FAST_ARGS_INIT + 1772] : list Z) in let PxF := constr:(600%nat : nat) in let PxD := eval vm_compute in (false :: true :: repeat false 4094) in let PxK := constr:([KZRange dcap 1 (2^32 - 1); KZRange n 10 (2^26 - 1); KZRange S 1 (2^47); KZRange DST 0 (2^64 - 9); KZRange (DST + dcap) 2 (2^64 - 8); KZRange DT 1 (2^47); KZAlign DT 8; KZRange SP 0x7fff7f801030 (2^47-152); KZRange I0 1 (2^47); KZRange I1 1 (2^47); KZRange I2 1 (2^47); KZRange I3 1 (2^47); KZRange SG 0 (2^30); KZRange c 0 8; KZAlign A 8; KZRange A 1 (2^47); KZWr A 152; KZDisj A 152 S n; KZShZ 2147450880 A 152; KZWord 0xb2128 8 0xba2f8; KZWord 0xba2f8 8 0x7fff8000] : list kz) in let PxR := constr:([(S, n)] : list (Z * Z)) in let PxW := constr:([(SP - 48, 48); (A, 152); (S, n); (0xb2128, 8); (0xba2f8, 8)] : list (Z * Z)) in let PxU := constr:([(S, n)] : list (Z * Z)) in kx_prepFm PxS PxF PxK PxR PxW PxU; kx_goFL PxD.
  all: try a4_lbr (I3 - 1 - S) S src SRCm BYS.
  all: try (lazymatch goal with |- accP _ _ _ => a4_acc end).
  all: try (lazymatch goal with |- exists bs, rdn _ _ (adenot _ {| a_base := EVar _; a_off := _ |}) _ = Some bs => a4_rdb SRCm end).
  all: try (lazymatch goal with |- exists bs, rdn _ _ _ 1 = Some bs => a4_rds USRm end).
  all: try (lazymatch goal with |- branch_taken BC_LT _ _ = true => a4_chk USRm end).
  all: try (lazymatch goal with |- flat _ _ _ => a4_z | |- flat _ _ _ /\ _ => a4_z end).
  all: try a4_one SRCm USRm.
  all: try (lazymatch goal with |- evtF _ _ _ _ => fail | |- ?g => idtac "LEFT" g end).
  unfold a4_hide in *. clear HAm.
  a4_cells_post.
  pose proof SRCm as SRC0.
  a4_frame SRCm.
  a4_frame MUm.
  all: try (lazymatch goal with |- evtF _ _ _ _ => fail | |- _ => (rewrite ?length_map; cbn [cells_size csize]; first [a4_lia | lia]) end).
  kx_post_mem_free.
  kx_post_regs_keep.
  a4_c14 HC (I3 - 1 - S) S src SRC0 BYS. clear SRC0.
  a4_sent (A + 72) SENT.
  try clearbody KXE; try clearbody KXxs.
  eapply (K _ b0 _ w10 w11 w12 w13 w14 I0 I1 I2 I3 SG).
  all: first [ exact TL | exact HC | exact SENT | assumption | (lazymatch goal with |- rw_cells _ _ _ (_ :: _ :: _) => a4_merge end) | a4_lia | lia ].
Qed.

  Lemma afa_b1_nz : AFA_J2 ->
    forall mm (b0 w9 w10 w11 w12 w13 w14 : word) (I0 I1 I2 I3 SG c : Z) (x5 x8 x9 x11 x18 : word),
    I0 = S + 6 -> I1 = I0 + jt_len src 0 -> I2 = I1 + jt_len src 2 -> I3 = I2 + jt_len src 4 ->
    8 <= jt_len src 0 -> 8 <= jt_len src 2 -> 8 <= jt_len src 4 -> I3 + 8 <= S + n ->
    SG = (dcap + 3) / 4 -> 0 < dcap -> 3 * SG < dcap -> tl = 11 -> 0 <= c <= 8 ->
    bv_unsigned b0 mod 512 <> 0 ->
    Znth (I3 - 1 - S) src <> 0 ->
    rw_cells bsegs mm (SP + -40) [C8 s3] -> rw_cells bsegs mm (SP + -32) [C8 s2] -> rw_cells bsegs mm (SP + -24) [C8 s1] ->
    rw_cells bsegs mm (SP + -16) [C8 s0] -> rw_cells bsegs mm (SP + -8) [C8 ra] ->
    rw_cells bsegs mm A [C8 (Z_to_bv 64 (I1 - 8)); C8 (Z_to_bv 64 (I2 - 8)); C8 (Z_to_bv 64 (I3 - 8)); C8 (Z_to_bv 64 (S + n - 8));
                         C8 (Z_to_bv 64 DST); C8 (Z_to_bv 64 (DST + SG)); C8 (Z_to_bv 64 (DST + 2 * SG)); C8 (Z_to_bv 64 (DST + 3 * SG));
                         C8 b0; C8 w9; C8 w10; C8 w11; C8 w12; C8 w13; C8 w14;
                         C8 (Z_to_bv 64 I0); C8 (Z_to_bv 64 I1); C8 (Z_to_bv 64 I2); C8 (Z_to_bv 64 I3)] ->
    bytes_at bsegs mm S (map (Z_to_bv 8) src) ->
    stk bsegs mm lo (SP + -40) -> mem_inv bsegs mm -> munch [(SP - 48, SP); (A, A + 152)] m0 mm -> wmono bsegs m0 mm ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (SP + -48)) gp tp x5 (Z_to_bv 64 (DT + 4)) (Z_to_bv 64 2147450880)
                               x8 x9 (Z_to_bv 64 A) x11 (Z_to_bv 64 (I2 - 1))
                               (Z_to_bv 64 S) (Z_to_bv 64 c) (Z_to_bv 64 (I2 - 8)) (Z_to_bv 64 (S + n - 8)) (Z_to_bv 64 (I3 - 8))
                               x18 (Z_to_bv 64 (DST + 2 * SG)) s4 s5 s6 s7 s8 s9 s10 s11
                               (Z_to_bv 64 (DST + dcap)) (Z_to_bv 64 (S + n)) (Z_to_bv 64 I3) (Z_to_bv 64 I2))
                           F (Z_to_bv 64 (AHUF_FAST_ARGS_INIT + 1444)) fc None mm (seg_rom bsegs)).
Proof using All.
  intros K mm b0 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG c x5 x8 x9 x11 x18 EI0 EI1 EI2 EI3 L0 L2 L4 I3n ESG DC0 SG3 TL Hc HB0 LB
    C40 C32 C24 C16 C08 HAm SRCm STKm MIm MUm WMm.
  pose proof HAm as HAs. kx_cells_split HAs.
  repeat match goal with
  | H : rw_cells bsegs mm (A + _) [_] |- _ => change (a4_hide (rw_cells bsegs mm _ _)) in H
  | H : rw_cells bsegs mm A [_] |- _ => change (a4_hide (rw_cells bsegs mm _ _)) in H
  end.
  pose proof (SL ltac:(lia)) as SLn.
  pose proof ATOP_range as ATR. unfold ATOP_MIN, ATOP_MAX in ATR.
  pose proof (afa_sp0 sp lo A LOA LOS ASP A47) as SPB.
  pose proof (bv_unsigned_in_range 64 sp) as RSP; unfold bv_modulus in RSP; cbn in RSP.
  unfold AHUF_FAST_ARGS_STACK in *.
  pose proof ART as (RG0 & RGOT & RGRIC & RMEM & RSHB & _).
  pose proof (magree_of_munch bsegs _ m0 mm MUm WMm) as MG.
  unfold rt_got in RGOT. unfold rt_shbase in RSHB.
  pose proof (rw_cells_magree bsegs _ m0 mm _ _ MG RGOT ltac:(intros a Ha; cbn [cells_size csize Nat.add Z.of_nat] in Ha; cbn [outside]; repeat split; lia)) as RGOTm.
  pose proof (rw_cells_magree bsegs _ m0 mm _ _ MG RSHB ltac:(intros a Ha; cbn [cells_size csize Nat.add Z.of_nat] in Ha; cbn [outside]; repeat split; lia)) as RSHBm.
  change (rt_got mm) in RGOTm. change (rt_shbase mm) in RSHBm.
  clear RGOT RSHB RG0 RGRIC RMEM.
  pose proof (USR ltac:(lia)) as USRn. pose proof (WSR ltac:(lia)) as (WSRa & WSRb).
  pose proof (afa_kshz m0 rstk A 152 RCL RLO RHI A8 eq_refl ltac:(lia)) as KSH.
  lazymatch type of KSH with kshz_fact _ ?o ?a ?k => assert (KSHm : kshz_fact mm o a k) end.
  { intros x Hx. rewrite (MUm (Z_to_bv 64 (2147450880 + Z.shiftr x 3))); [apply KSH; exact Hx|].
    rewrite Z_to_bv_small by (unfold bv_modulus; cbn -[Z.pow]; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia).
    cbn [outside]; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; repeat split; lia. }
  lazymatch type of USRn with ?P _ _ _ => assert (USRm : P mm S (S + n)) end.
  { pose proof USRn as (U0 & U1 & U2). split; [exact U0|]. split; [exact U1|].
    intros G G1 G2 G3. destruct (U2 G G1 G2 G3) as (b & Hb & Hgr). exists b. split; [|exact Hgr].
    rewrite (MUm (wa (ASHOFF + G))); [exact Hb|].
    unfold wa, ASHOFF. rewrite Z_to_bv_small by (unfold bv_modulus; cbn -[Z.pow]; lia). cbn [outside]; repeat split; lia. }
  pose proof afa_was as WAS.
  lazymatch type of WAS with rng _ (?o + Z.shiftr _ 3) _ =>
    assert (WAS2 : rng RNG (o + Z.shiftr A 3) (Z.shiftr (152 + A mod 8 + 7) 3)) by (rewrite A8; exact WAS) end.
  assert (WSRc : rng RNG (shad S) (Z.shiftr (n + S mod 8 + 7) 3)) by exact WSRb.

  assert (KB : 0 <= I3 - 1 - S < n) by lia.
  pose proof (a4_byte_rng src (I3 - 1 - S) BYS KB) as LBR.
  assert (AR : a4_ar (0 < S /\ S + n <= lo /\ lo <= SP - 48 /\ SP <= A /\ A + 152 <= 2^47 /\ n < 2^26 /\
               I0 = S + 6 /\ I1 = I0 + jt_len src 0 /\ I2 = I1 + jt_len src 2 /\ I3 = I2 + jt_len src 4 /\
               8 <= jt_len src 0 /\ 8 <= jt_len src 2 /\ 8 <= jt_len src 4 /\ I3 + 8 <= S + n /\ ASHOFF + 2^44 <= A /\ 0 <= c <= 8)) by (unfold a4_ar, ASHOFF; repeat split; lia).
  let PxS := constr:([AHUF_FAST_ARGS_INIT + 1772] : list Z) in let PxF := constr:(600%nat : nat) in let PxD := eval vm_compute in (repeat false 4096) in let PxK := constr:([KZRange dcap 1 (2^32 - 1); KZRange n 10 (2^26 - 1); KZRange S 1 (2^47); KZRange DST 0 (2^64 - 9); KZRange (DST + dcap) 2 (2^64 - 8); KZRange DT 1 (2^47); KZAlign DT 8; KZRange SP 0x7fff7f801030 (2^47-152); KZRange I0 1 (2^47); KZRange I1 1 (2^47); KZRange I2 1 (2^47); KZRange I3 1 (2^47); KZRange SG 0 (2^30); KZRange c 0 8; KZAlign A 8; KZRange A 1 (2^47); KZWr A 152; KZDisj A 152 S n; KZShZ 2147450880 A 152; KZWord 0xb2128 8 0xba2f8; KZWord 0xba2f8 8 0x7fff8000] : list kz) in let PxR := constr:([(S, n)] : list (Z * Z)) in let PxW := constr:([(SP - 48, 48); (A, 152); (S, n); (0xb2128, 8); (0xba2f8, 8)] : list (Z * Z)) in let PxU := constr:([(S, n)] : list (Z * Z)) in kx_prepFm PxS PxF PxK PxR PxW PxU; kx_goFL PxD.
  all: try a4_lbr (I3 - 1 - S) S src SRCm BYS.
  all: try (lazymatch goal with |- accP _ _ _ => a4_acc end).
  all: try (lazymatch goal with |- exists bs, rdn _ _ (adenot _ {| a_base := EVar _; a_off := _ |}) _ = Some bs => a4_rdb SRCm end).
  all: try (lazymatch goal with |- exists bs, rdn _ _ _ 1 = Some bs => a4_rds USRm end).
  all: try (lazymatch goal with |- branch_taken BC_LT _ _ = true => a4_chk USRm end).
  all: try (lazymatch goal with |- flat _ _ _ => a4_z | |- flat _ _ _ /\ _ => a4_z end).
  all: try a4_one SRCm USRm.
  all: try (lazymatch goal with |- evtF _ _ _ _ => fail | |- ?g => idtac "LEFT" g end).
  unfold a4_hide in *. clear HAm.
  a4_cells_post.
  pose proof SRCm as SRC0.
  a4_frame SRCm.
  a4_frame MUm.
  all: try (lazymatch goal with |- evtF _ _ _ _ => fail | |- _ => (rewrite ?length_map; cbn [cells_size csize]; first [a4_lia | lia]) end).
  kx_post_mem_free.
  kx_post_regs_keep.
  a4_c14 HC (I3 - 1 - S) S src SRC0 BYS. clear SRC0.
  a4_sent (A + 72) SENT.
  try clearbody KXE; try clearbody KXxs.
  eapply (K _ b0 _ w10 w11 w12 w13 w14 I0 I1 I2 I3 SG).
  all: first [ exact TL | exact HC | exact SENT | assumption | (lazymatch goal with |- rw_cells _ _ _ (_ :: _ :: _) => a4_merge end) | a4_lia | lia ].
Qed.

  
  Lemma afa_b1 : AFA_J2 -> AFA_J1.
Proof using All.
  intros K mm b0 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG c x5 x8 x9 x11 x18 EI0 EI1 EI2 EI3 L0 L2 L4 I3n ESG DC0 SG3 TL Hc HB0.
  destruct (Z.eq_dec (Znth (I3 - 1 - S) src) 0) as [LB|LB].
  - exact (afa_b1_z K mm b0 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG c x5 x8 x9 x11 x18 EI0 EI1 EI2 EI3 L0 L2 L4 I3n ESG DC0 SG3 TL Hc HB0 LB).
  - exact (afa_b1_nz K mm b0 w9 w10 w11 w12 w13 w14 I0 I1 I2 I3 SG c x5 x8 x9 x11 x18 EI0 EI1 EI2 EI3 L0 L2 L4 I3n ESG DC0 SG3 TL Hc HB0 LB).
Qed.
End AFA4.
End CANSEC1.
