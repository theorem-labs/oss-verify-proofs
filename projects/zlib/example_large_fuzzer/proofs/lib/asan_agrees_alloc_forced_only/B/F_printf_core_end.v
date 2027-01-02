(* reloc-zl14c add2cc53e2c54206c4aff08dac9d8942 *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import SFModel Arr SysStep ImageA FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad PrintfModel StrFun.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Printf_mlib Printf_zfacts.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import FX_lib F_memset F_memcpy F_memchr I_strnlen F_fwritex F_pop_arg F_printf_iface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import IcptSpec.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import R_m2s I_consts F_achk.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_printf_core_end () := "C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Monad1MC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B>F_printf_iface?sink_frame_stmtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BDF_printf_core_common4POSTK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums8positive01C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BDF_printf_core_common7ctx_allC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BDF_printf_core_common4finvK47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BDF_printf_core_common8lo_cellsK47Corelib4Init9Datatypes3nat02K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B>F_printf_iface4frm0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BDF_printf_core_common3FokC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BDF_printf_core_common1WC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BDF_printf_core_common8hi_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6FX_lib2zbC45stdpp9bitvector;definitions7Z_to_bvK47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9F_pop_arg7va_areaC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BDF_printf_core_common9zb_lengthC47Corelib4Init9Datatypes6lengthI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr;u64s_lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr4u64sC47Corelib4Init3Nat3mulC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01K4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSK47Corelib4Init5Logic2eq01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C4ELinuxProcessSemantics5Riscv7Prelude4sextC45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_cong1C45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridgeBinr64_unsigned_litC47Corelib4Init5Logic6eq_indC46Stdlib4Bool4Bool=negb_true_iffC47Corelib4Init5Logic5proj1C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BDF_printf_core_common6S_EXITC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec6evt_eqC46Stdlib4Bool4Bool>negb_false_iffC56Stdlib6ZArith6BinInt1Z6eqb_eqC47Corelib4Init5Logic9False_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BDF_printf_core_common5S_ENDC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9FX_Layout7got_sspC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9FX_Layout9ssp_guardI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02I47Corelib7Numbers7BinNums1Z00K47Corelib4Init9Datatypes4bool01I47Corelib4Init9Datatypes3nat00C56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulK46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00K47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec;PrintfModel7INT_MAXK4ELinuxProcessSemantics5Riscv5Instr;branch_cond02I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C4ELinuxProcessSemantics5Riscv3Sem2w0I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init5Logic5False00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".

Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Context {St : Type}.
  Variables (Fp B BS : Z) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Hypothesis HOUT : out_stmt Fp B BS SINK TOPOK OUT.
  Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
  Hypothesis LO : (lo <= q - PC_DEPTH)%Z.
  Hypothesis GLO : (GLOBALS_TOP <= lo)%Z.
  Hypothesis QHI : (q < 2^63)%Z.
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.

  Hypothesis HA : (A + zlength fmt <= 774144)%Z.

  Hypothesis SEP_F : ((797224 <= Fp /\ Fp + 232 <= 805376) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6399904 <= B /\ B + BS <= lo /\ B + BS <= 6410240) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.

  Hypothesis RIP : rip_stmt.
  Hypothesis HA0 : aext m0 lo q A fmt B BS.

  Local Notation ctx_all := (F_printf_core_common.ctx_all ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (F_printf_core_common.W Fp B BS q lo AP).
  Local Notation Fok := (F_printf_core_common.Fok F).
  Local Notation Fok_refl := (F_printf_core_common.Fok_refl F).
  Local Notation Fok_trans := (F_printf_core_common.Fok_trans F).
  Local Notation POST := (F_printf_core_common.POST (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation hi_cells := (F_printf_core_common.hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e canary).
  Local Notation lo_cells := (F_printf_core_common.lo_cells AP nla nlt).
  Local Notation finv := (F_printf_core_common.finv Fp B BS ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation fmt_rng := (F_printf_core_common.fmt_rng fmt HF).
  Local Notation implM_eq_ms := (F_printf_core_common.implM_eq_ms (St:=St)).
  Local Notation sink_store := (F_printf_core_common.sink_store (St:=St) Fp B BS SINK SFR).
  Local Notation sink_call := (F_printf_core_common.sink_call (St:=St) Fp B BS SINK SFR).
  Local Notation arg_ok_W := (F_printf_core_common.arg_ok_W Fp B BS q m0 lo A fmt AP VA slots LO SEP_F SEP_B HAP HA0).
  Local Notation args_ok_W := (F_printf_core_common.args_ok_W Fp B BS q m0 lo A fmt AP VA slots LO SEP_F SEP_B HAP HA0).
  Local Notation lo_cells14 := (F_printf_core_common.lo_cells14 AP nla nlt).
  Local Notation lo_split := (F_printf_core_common.lo_split q AP nla nlt).
  Local Notation lo_join := (F_printf_core_common.lo_join q AP nla nlt).
  Local Notation pop_arg_callq := (F_printf_core_common.pop_arg_callq q gp tp lo fmt AP VA slots LO GLO QHI HAP HVA).
  Local Notation strnlen_callq := (F_printf_core_common.strnlen_callq Fp B BS q gp tp m0 lo A fmt AP VA LO GLO QHI SEP_F SEP_B HAP RIP HA0).
  Local Notation out_postq := (F_printf_core_common.out_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation out_callq := (F_printf_core_common.out_callq (St:=St) Fp B BS SINK TOPOK OUT TOK HOUT q gp tp m0 lo canary A fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP BS0 HA0).
  Local Notation memset_callq := (F_printf_core_common.memset_callq Fp B BS q gp tp m0 lo A fmt AP VA LO GLO QHI SEP_F SEP_B HAP RIP HA0).
  Local Notation memset_postq := (F_printf_core_common.memset_postq q gp tp lo).
  Local Notation chkr_W := (F_printf_core_common.chkr_W Fp B BS q m0 lo A fmt AP VA LO SEP_F SEP_B HAP HA0).
  Local Notation ictx_W := (F_printf_core_common.ictx_W Fp B BS q m0 lo A fmt AP VA LO SEP_F SEP_B HAP HA0).
  Local Notation hsh := (F_printf_core_common.hsh B BS q m0 lo A fmt HA0).
  Local Notation chkr_stack0 := (F_printf_core_common.chkr_stack0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_fmt0 := (F_printf_core_common.chkr_fmt0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_pfx0 := (F_printf_core_common.chkr_pfx0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_xdig0 := (F_printf_core_common.chkr_xdig0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_nulls0 := (F_printf_core_common.chkr_nulls0 B BS q m0 lo A fmt HA0).
  Local Notation arg_ok_chk := (F_printf_core_common.arg_ok_chk Fp B BS).
  Local Notation chkr_buf0 := (F_printf_core_common.chkr_buf0 B BS q m0 lo A fmt HA0).
  Local Notation fp_postq := (F_printf_core_common.fp_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation fp_callq := (F_printf_core_common.fp_callq (St:=St) Fp B BS SINK TOPOK OUTFP TOK q gp tp lo canary AP VA LO GLO QHI TQ SEP_F SEP_B HAP).
  Local Notation S_EXIT := (F_printf_core_common.S_EXIT (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_SCAN := (F_printf_core_common.S_SCAN Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FLAGS := (F_printf_core_common.S_FLAGS Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WLOOP := (F_printf_core_common.S_WLOOP Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WIDTH := (F_printf_core_common.S_WIDTH Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PLOOP := (F_printf_core_common.S_PLOOP Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PREC := (F_printf_core_common.S_PREC Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATE := (F_printf_core_common.S_STATE Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIR := (F_printf_core_common.S_DIR Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_END := (F_printf_core_common.S_END (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_HEAD := (F_printf_core_common.S_HEAD (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONV := (F_printf_core_common.S_CONV (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation body_loc := (F_printf_core_common.body_loc Fp B BS q lo).
  Local Notation S_TAIL := (F_printf_core_common.S_TAIL (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation tregs := (F_printf_core_common.tregs Fp q gp tp A).
  Local Notation tinv := (F_printf_core_common.tinv (St:=St) Fp B BS SINK TOPOK OUTFP ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T6 := (F_printf_core_common.S_T6 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T5 := (F_printf_core_common.S_T5 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T4 := (F_printf_core_common.S_T4 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T3 := (F_printf_core_common.S_T3 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T2 := (F_printf_core_common.S_T2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T1 := (F_printf_core_common.S_T1 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC2 := (F_printf_core_common.S_INTC2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC := (F_printf_core_common.S_INTC (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation dloop_post := (F_printf_core_common.dloop_post q gp tp).
  Local Notation S_DLOOP := (F_printf_core_common.S_DLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU2 := (F_printf_core_common.S_FMTU2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU := (F_printf_core_common.S_FMTU (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_D := (F_printf_core_common.S_CV_D (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_U := (F_printf_core_common.S_CV_U (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation xloop_post := (F_printf_core_common.xloop_post q gp tp).
  Local Notation S_XLOOP := (F_printf_core_common.S_XLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_X := (F_printf_core_common.S_CV_X (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_S := (F_printf_core_common.S_CV_S (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation nullstr_arg_ok := (F_printf_core_common.nullstr_arg_ok Fp B BS q lo AP VA LO GLO SEP_F SEP_B HAP).
  Local Notation S_CV_S2 := (F_printf_core_common.S_CV_S2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FP := (F_printf_core_common.S_CV_FP (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation POST1 := (F_printf_core_common.POST1 ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary).
  Local Notation S_EXIT1 := (F_printf_core_common.S_EXIT1 Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1 := (F_printf_core_common.S_P1 Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PRO := (F_printf_core_common.S_PRO Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  Notation sfx := (sfx fmt).
  Notation qq := (q + -544)%Z.
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Notation FPv := (Z_to_bv 64 Fp).
  Ltac hush := idtac.
  Ltac seps := idtac.
  Ltac seps_all := idtac.
  Ltac zs := hush; zstep; try (fix_litstore; mem_after_store_opt).
  Ltac zst := hush; seps; zstep; try (fix_litstore; mem_after_store_opt); hush.
  Ltac dest_finv H := let MI := fresh "MI" in let MU := fresh "MU" in let WM := fresh "WM" in let FRhi := fresh "FRhi" in
    let ST := fresh "ST" in let BY := fresh "BY" in let VAA := fresh "VAA" in let SSP1 := fresh "SSP1" in let SSP2 := fresh "SSP2" in
    destruct H as (MI & MU & WM & FRhi & ST & BY & VAA & SSP1 & SSP2); unfold W in MU; unfold hi_cells in FRhi;
    unfold got_ssp, ssp_guard in SSP1, SSP2; unfold va_area in VAA;
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO;
    try (let LT := fresh "LZB" in pose proof (zb_length fmt) as LT;
         lazymatch goal with _ : length (zb fmt) = length fmt, _ : length (zb fmt) = length fmt |- _ => clear LT | _ => idtac end);
    try (let LT := fresh "LU" in pose proof (u64s_length slots) as LT;
         lazymatch goal with _ : length (u64s slots) = _, _ : length (u64s slots) = _ |- _ => clear LT | _ => idtac end);
    unfold zlength in *; hush.
  Ltac hyp :=
    lazymatch goal with
    | |- rw_cells _ ?m ?A ?cs =>
        match goal with H : rw_cells _ ?m' ?A' ?cs' |- _ => constr_eq m' m; constr_eq A' A; unify cs' cs; exact H end
    | |- ?G => match goal with H : ?T |- _ => constr_eq T G; exact H end
    end.
  Ltac mk_finv := unfold finv, W, hi_cells, got_ssp, ssp_guard, va_area;
    split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | hyp_cells] |]; split; [hyp|]; split; [hyp|]; split; hyp.
  Ltac at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
  Ltac zsto p := repeat (tryif at_pc p then fail else
                   lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => zs end).
  Ltac fix_u8 i := cbv beta; rewrite (u8_lit (znth fmt i)) by (apply fmt_rng; unfold zlength in *; lia).
  Ltac rd_fmt idx :=
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) =>
      match goal with BYH : bytes_at _ m A (zb fmt) |- _ =>
        let RD := fresh "RD" in let RG := fresh "RG" in
        pose proof (zbytes_read m A fmt idx _ BYH ltac:(unfold zlength in *; lia) eq_refl) as RD;
        pose proof (fmt_rng idx ltac:(unfold zlength in *; lia)) as RG;

        repeat match type of RD with context [(?a + (?b + ?c))%Z] =>
          replace (a + (b + c))%Z with (a + b + c)%Z in RD by lia end
      end end.
  Ltac the_mi k := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) => match goal with M : mem_inv _ m |- _ => k M end end.
  Ltac mseq := cbv delta [mkR]; repeat first [ reflexivity | zl | progress f_equal ].
  Tactic Notation "jump" tactic3(tac) := eapply evt_eq; [ | tac ]; [ mseq | .. ].
  Tactic Notation "jumpM" tactic3(tac) :=
    (lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end);
    eapply implM_eq_ms; [ | tac ]; [ mseq | .. ].
  Ltac stmt H := let NX := fresh "NX" in pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.

  Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store m st a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; tslia | rewrite Hn; tslia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Local Ltac transport_call_extra segs W m m' MU WM ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    end.
  Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
  Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
  Local Ltac mem_after_store ::= mem_after_store_fast.
  Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
  Local Ltac lia ::= lia3.
  Ltac chk0_tac :=
    first [ apply chkr_stack0; try unfold zrepeat; unfold zlength in *; rewrite ?repeat_length, ?Z2Nat.id by lia; lia
          | apply chkr_fmt0; unfold zlength in *; lia
          | apply chkr_pfx0; unfold PFX_A, zlength in *; lia
          | apply chkr_xdig0; unfold XDIG_A, zlength in *; lia
          | match goal with H : chkr m0 ?b ?n |- chkr m0 _ _ => apply (chkr_sub m0 b n _ _ H); unfold zlength in *; lia end ].
  Ltac out_call :=
    ileave; eapply implM_bind;
    [ eapply out_callq;
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | unfold ssp_cells, got_ssp, ssp_guard; split;
        [ match goal with H : ro_cells _ _ 783168 _ |- _ => exact H end
        | match goal with H : ro_cells _ _ 6399896 _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | |
      | match goal with H : munch _ m0 _ |- _ => exact H end
      | match goal with H : wmono _ m0 _ |- _ => exact H end
      | chk0_tac ]
    | cbv beta ].
  Ltac out_ret m :=
    let st' := fresh "st" in intros [] st'; post_call bsegs m;
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    ienter;
    try (lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Ltac fix_rsegs := idtac.
  Ltac mseq ::= cbv delta [mkR tregs]; repeat first [ reflexivity | zl | progress f_equal ].
  Ltac dest_tinv H body prefix :=
    let FI := fresh "FI" in
    destruct H as (FI & LOW & DIG & PAD & HS & APC & Hk & AOK & FPC & BODY & BRNG & BLOC & BHI & Hn & HPFX & PRNG & PF0 & PF1 & Hpl & PL2 & Hi4 & Hfl & HnI & Hnp & Hplp & BCHK);
    pose proof FI as FI'; dest_finv FI; unfold lo_cells, ssp_guard in LOW; unfold body_loc in BLOC; unfold INT_MAX in *;
    pose proof (zb_length body) as LB; pose proof (zb_length prefix) as LP;
    let BB := fresh "BB" in pose proof (bytes_at_bound _ _ _ _ BODY) as BB; rewrite LB in BB.
  Ltac mk_tinv :=
    lazymatch goal with |- tinv ?m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      unfold tinv, body_loc;
      split; [mk_finv|];
      split; [unfold lo_cells, ssp_guard; first [hyp | hyp_cells] |];
      split; [match goal with H : rw_cells _ m (q + -392)%Z _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m (q + -368)%Z _ |- _ => exact H end |];
      split; [match goal with H : SINK m _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m AP _ |- _ => exact H end |];
      split; [lia|];
      split; [assumption|];
      split; [assumption|];
      split; [match goal with H : bytes_at _ m _ (zb _) |- _ => exact H end |];
      repeat (split; [first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl] |]); first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl]
    end.

  Hypothesis HS_EXIT : S_EXIT.

  Lemma L_END : S_END.
Proof using GLO HAP HS_EXIT LO SEP_F VAHI.
ltac2:(KReplay.run1 (kr_t_F_printf_core_end ()) ["PrintfCore"] "p'0h01Kh11Hh22Hah34__x1h44__x2h54__x3h64__x4h71yh81zh91mh:1xh;3LU0h<4LZB0h=7__arithh>4__ffh?4__p1h@4__p2hA4__p3hB8__sat129hC8__sat130hD8__sat131hE8__sat132hF8__varmaphG5__withH4__x5hI4__x6hJ4__x7hK4cstrhL5cstr0hM5cstr1hN5cstr2hO1nhP3APChQ2BYhR3DIGhS2FIhT3FI'hU3FOKhV3FRMhW4FRhihX2FthY2HShZ2Hrh[3LOWh\2LUh]3LZBh^2MIh_2MUh`2NXha3PADhb4SSP1hc4SSP2hd2SThe3VAAhf2WMhg2_Hhh3ahihi3alohj3apvhk1bi001bhl4digshm2fchn4j128ho4l10nhp3padhq3pfxhr2plhs3plpht1rhu3s2shv2sthw2x1hx3x10hy3x11hz3x12h{3x13h|3x14h}3x15h~3x16i013x17i023x18i033x21i043x22i053x23i063x24i073x25i083x26i093x27i0:3x28i0;3x29i0<3x30i0=3x31i0>2x5i0?2x6i0@2x7i0A2zap%0p%1p&0p&1p;1p;2p;Lp;Jp;<p;3p;6p;>p;Op;4p;7p;9p;Qp;Bp;8p,2StR0p4p300R1p10000p4p710p8P1p1001Lp4p710p8P1g003<R1p4p710p8g004gj14Tg005Lj1bTg005jj1sTg006Mj16Tg0072k20pTg007^j1xTg008@k108Tg008`mL0]Tg00:NmJ04Tg00<9j1qTg00<Wj2ITg00=4m<15Tg00>cj10Tg00?Bk20<Tg00@bk10;Tg00ABj3MTg00Abj1vTg00CBk10_Tg00Dgk20\Tg00FQj28Tg00FmR2j29Tg00GHk203Tg00Hgk60STg00JOj3jTg00Knm>0OTg00M]k10NTg00O8j25TP1lL=Tg00O^j1<Tg00P<lOCTg00QYk10ATg00R;k10uTg00Sbj3fTg00UEk10gTg00W5j2iTg00WUj3;k102Tg00Wok10fTg00YRk10eTg00Znk20dTg00[Ej2hTg00\8j3gTg00\[k40bTg00]Gk10aTg00^4j21Tg00^Vj43Tg00_Ck307Tg00`0j1ZTg00`Nj7cTg00akj2NTg00bEk20^Tg00cGk10[Tg00dGk20ZTg00dgk40YTg00eGk10XTg00f8k20WTg00g@k30VTg00gkk305Tg00hPm90UTg00j9k40TTg00k^k206Tg00lHj2^Tg00lek609Tg00mCR1j1[Tg00mcR3j2tTg00n@k20RTg00nck30QTg00o@j4mTg00ogj1nTg010Lj2~Tg0114j2pTg011Pj2}Tg011mj3|Tg012Qj2{Tg013:j2rTg013fk10MTg014Dj2`Tg014bk10LTg015@k10KTg015kk200Tg016Nk30JTg0171j4aTg017\j3uTg018?k317Tg018bk20ITg019Ek30GTg019hk214Tg01:Jk213Tg01;6k312Tg01;Uk410Tg01<Gk20ETg01<ak20DTg01=>k20}Tg01>`k20|Tg01@Nk60>Tg01@jk10yTg01AKk40BTg01Afj1oTg01B?k20xTg01B`mQ0wTg01DMk60vTg01Elk10tTg01FNk20rTg01Fnk20oTg01GMmB0nTg01I5mQ0qTg01Jak40mTg01LBk30sTg01Mak40?Tg01O>j4dTg01P_k40@Tg01R?k30lTg01S[mB0jTg01TAm<0zTg01Tfk30{Tg01UOk40iTg01Umj7wTg01VQk70~Tg01W5k70hTg01WYj8zTg01X=k611Tf0R4#4#4p=7%64#4p=E%44#4#4#4p=Kg01XaR5f2R6f1R7P4H0mp=@%04#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p>0k%04#0#0#0#0#0#0#0p>0c%04#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p=Ug01ZAR8/84p=>B0s574p=\P5P6P7P4H0?p=_P5f3R9g01Z_R:P6CdP5P7g01\BR;P4Cd'9p=?P5f6R<f5R=f4R>H0@Af967/94'9p=D1974,96p=L%44#6p=S%64#6p=W%64#6#6#6p=]%44Tf1#<p=Jf7R?P<P=P>P9P6P7P4Fc60l5p=AP5P9P6P7H0?/94p=lP5P6P7P4H0@p>0:P5P7P;P4Cdp=kAf=>9P5P6P:P7Cd/94'9p>0CP5P7P:P4Cdp>0=P<P=P>P9P6C3P7P4C3p=2P>P91167P4C3p=:P<P=P>P9P6P7P4C3C3p>0`g01]gR:g01^GS007;4p=Gg01^gR@/N4p=Qg01_ES019;:4p=FA;@74p=Tg01_eRAPAPAP@P@P@g01`DP1P1P1P3g01`dP=P>P9P6P7P4NB0jp>0PPAP@P4P1P7P6P9P>P=P<P?f8S02N<0zp>011{@4p=OB0{@74p=BP@P6P7P4H0ip=X20I@4p=RP@P7g01aGR1P4Cap=Y200@4p=VP6g01anR3g01bMRBPBg01bmRCP@P7P1P4Cag01cMR1Fwp=HP6P3PBPBPCP7P4K0~p=eP6P3PBPBPCP7P4K0hp>0HP7P3PBPBPCP4P1Fwp>16P>P3PBPBPCP9P3PBPBPCP6P1FwP7P4Gzp=PP<P3PBPBPCP=P>P9P3PBPBPCP6P7P4GzGzp>0FP7P3PBPBPCP4J11p=yg01cmS03#4S04#4S05#4S06#7R3#4S07#bR1#sRDQ04#6S08#bS0900pD%b3S0:#sS0;Q06#b#sS0<#x\DQ0<$08S0=Q0=Q0=p,2raR3p,1qREp,2gpRFp,2tpRGp,3s0eRHp,3s1eRIp,3s2eRJp,3s3eRKp,3s4eRLp,3s5eRMp,3s6eRNp,3s7eROp,3s8eRPp,3s9eRQp,4s10eRRp,4s11eRSp,1FRTp,3fc0S0>p,2m0RUp,2loRVp,6canaryRWp,1ARXp,3fmtRYp,2APRZp,2VAR[p,5slotsR\p,3nlaS0?p,3nltS0@NL0]PBp,2FpR]p,1BR^p,2BSR_P3PEPHPIPJPKPLPMPNPOPPPQPRPSPUPVPWPXPYPZP[P\f?NJ04f@Q06#E#K#q,IER`PZQ0?Q0@f=f<f;S0Af:S0Bf9S0CQ02P?P<P=N<153@fAQ03#6S0D#4S0E#7S0F#E#7S0G#q,IEg01dRRag01f2S0H#0S0I#0S0J#0S0K#0S0L#0S0M#0S0N#0S0O#0S0P$0kRb00<=&0;aRc3M3@fBRdQ08#6Re#6S0Q#K#q,IE&0cb#U#U#U#U#U#U#U00<==Mac3@p,4SINKRbfCPdO2fD%v<=Mac7@ZfF$0_fHRd-0\TfERf#>g01fQ,8f'9Q02P]P^P_P3PEPHPIPJPKPLPMPNPOPPPQPRPSPUPVPWPXPYPZP[P\PdNJ04P2fIRf-035P]P^P_PEPVPZJ0SRg?jUf1\UfQ0D#6S0R#4S0S#4#7#q,IERhP3PHPIPJPKPLPMPNPOPPPQPRPSPWN>0ORi5@fA_fV`PfPX&0NYRjPfP[P\Pf151;#v=MacR;Pf%vW=MacRcC?FD3L3LP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPdPfML=fdRf151`RaPFPGfcRkfbS0TfaRlQ05#6#S#<,51RmQ0R#6#WS0U#6#]#]#]#]#]#]#<,51Rnf`Rof_S0Vf^S0Wf]Rpf\Rqf[S0XfZS0YfYRrfXRs151d151]RdfWS0ZfVS0[fURtfTRufSRvfRS0\fQRwfPRxfOS0]fNS0^fMRyMOCfLRz%4e#E#7#ES0_#4#7#WS0`#4#ER TP g004gg004gg004gg004gg006Mg004gg006Mg004gg004gg006Mg006Mg006Mg004gg004gg006Mg004gg006Mg006Mg004gg01cmO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg004gg004gg006Mg006Mg004gg006Mg004gg004gg004gg006Mg006Mg006Mg004gg004gg006Mg004gg006Mg006Mg004gg01cmO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2JS0a,51RefKR{&0ADR|fJ&0u5R}GAQ0C2035{AjgUz1\UzA@zhiA_zV`PzPXPjPzP[P\PzP;PzPcC?FD3L3LP2AjgUy1\UyA@yhiPyPVP`PyPXPjPyP[P\PyP;PyPcC?FDCl3LP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPzPyML=fhRyPaPFPGfgR{ffS0bfeR~PmPnPfPkQ0TPlPoQ0VQ0WPpPq151zPdQ0XQ0YPrPsQ0ZQ0[PtPuPvQ0\PwMOCPxPeQ0]P|Q0^P}GAP4Q0]9jgU1\UxA@xhiPxPVP`PxPXPjPxP[P\PxP;PxPcC?FDCl3LP21\UwA@whiA_wV`PwPXPjPwP[P\PwP;PwPcC?FD3LP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPxPwML=flRwPaPFPGfkS0]fjRgfiRzPmPnPyP{Q0bP~PfPkQ0TPlPo151xPdQ0VQ0WPpPqQ0XQ0YPrPsQ0ZQ0[PtMOCPuPePvP|Q0\P}GAP41\UvA@uhiA_uV`PuPXPjPuP[P\PuP;PuPcC?FD3LP2A@thiPtPVP`PtPXPjPtP[P\PtP;PtPcC?FDClP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPuPtML=fpRtPaPFPGfoS0\fnRvfmRxPmPnPwQ0]PgPzPyP{Q0bP~Pf151uPdPkQ0TPlPoQ0VQ0WPpPqQ0XQ0YPrMOCPsPeQ0ZP|Q0[P}GAP4Q0Z?@hiPsPVP`PsPXPjPsP[P\PsP;PsPcC?FDClP2A_rV`PrPXPjPrP[P\PrP;PrPcC?FDP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPsPrML=ftRrPaPFPGfsRifrRhfqS0ZPmPnPtQ0\PvPxPwQ0]PgPzPy151sPdP{Q0bP~PfPkQ0TPlPoQ0VQ0WPpMOCPqPeQ0XP|Q0YP}GAP4Q0X?_V`PqPXPjPqP[P\PqP;PqPcC?FDP2B0:pXjPpP[P\PpP;1kpcJ0CP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPqPpML=fxS0XPaPFPGfwS0YfvR`fuRsPmPnPrPiPhQ0ZPtQ0\PvPxPw151qPdQ0]PgPzPyP{Q0bP~PfPkQ0TPlMOCPoPeQ0VP|Q0WP}GAP4Q0V@0:XjPoP[P\PoP;1kocJ0CP2Afl[\PlP;PlPcC?P0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPoPlML=f|S0[PaPFPGf{S0^fzS0cfyS0dPmPnQ0XQ0YP`PsPrPiPhQ0ZPt151oPdQ0\PvPxPwQ0]PgPzPyP{Q0bP~MOCPfPePkP|Q0TP}GAP4Afk[\PfP;PfPcC?P220=~;1k~cP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPfP~ML=p+01AS0ePaPFPGp+01@S0ff~S0gf}S0hPmPnQ0[Q0^Q0cQ0dQ0XQ0YP`PsPr151fPdPiPhQ0ZPtQ0\PvPxPwQ0]PgPzMOCPyPeP{P|Q0bP}GAP420={;1kyc&0gYQ0</ijS0b1i@YS0i5;AS0j&0f\Q0<&0e\'iRjQ0P1iD\S0<+0dS0k5;AS0lP5P0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPzPgML=S0mp+01FS0nPaPFPGp+01ES0op+01DS0pp+01CS0qPmPnp+01BS0rQ0eQ0fQ0gQ0hQ0[Q0^Q0cQ0d151zS0sPdQ0XQ0YP`PsPrPiPhQ0ZPtQ0\PvMOCS0tPxPePwP|Q0]P}Q0:Q08#4S0u#4Rc#4S0v#4#7R;#6#S#7R~#4#S#W#7#S#E#7#W#<RuQ0:/hu3gRug01h9Q09%<cQ09%<~'h3gQ09Q09%<;'h7g8Q0E#6#bR;Q0u#W#7R TP g004gg004gg004gg006Mg006Mg004gg006Mg004gg01cmO1O1O1O1O1O1O1O1M2JR~1h;~3gS09H0bS0:Q05#<S05PDPDPDPDPDPD&0aDR~11DvP~Q0[,1DS0wP~F2Q0q,1DS0xPDP~PDP`P~D:S0y11DFS0zPDPDP~Q0s,1DP~Q0e,1DS0sPDP~PDPhP~D:S0{F2F2Q0n,1DS0|PDPDPDP~PDQ0cP~D:S0}11DnS0~PDP~PDPrP~D:S10Q0o,1DS11PDPDP~PDQ0XP~D:S12Q0g,1DS13PDP~11DtP~K0`S14F2P|PDPDPDPDP~PDQ0^P~D:S1511DmS16PDP~PDPsP~D:S17C311DGS18PDPDP~PDPdP~D:S19Q0f,1DS1:PDP~PDQ0ZP~D:S1;C311DaS1<PDPDPDP~PDQ0dP~D:S1=Q0r,1DS1>PDP~PDPiP~D:S1?Q0p,1DS1@PDPDP~PDQ0YP~D:S1AQ0h,1DS1BPDP~PDQ0\P~D:S1CC3F2F2F2PxP:PD1518S1D:071d#ZRcQ0_#W#7#S#ER TP g004gg004gg004gg006Mg004gg006Mg004gg006Mg006Mg006Mg006Mg006Mg004gg004gg006Mg004gg006Mg006Mg004gg01cmO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg004gg004gg006Mg004gg004gg004gg004gg006Mg006Mg006Mg006Mg006Mg004gg004gg006Mg004gg006Mg006Mg004gg01cmO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2JS0_,51S1EQ0`#6#7R TP g004gg004gg006Mg004gg006Mg004gg006Mg004gg004gg006Mg006Mg006Mg004gg004gg006Mg004gg006Mg006Mg004gg01cmO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg004gg004gg004gg004gg006Mg006Mg004gg004gg004gg006Mg006Mg006Mg004gg004gg006Mg004gg006Mg006Mg004gg01cmO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2JS0`,51S1Fn0100000020000S1GPwP|Q0]P}FcQ0;#xS1HQ0;/1uS0;'NQ1H20^5eQ0;3;dQ00,N:&0[u#Gdg01hkS0000Z@S0;#xS1HQ0;Q00P@Q0:Q05H0Y'1S0;'NQ1H&0XuQ0;3;dg01iWS0;PDPDPDPDPDQ1CQ1BP~C3Q1@Q1AQ0zPDPDP~151g,1DP~Q1>Q1?F2F2p+01GS1C,1DS1HPDPDQ15Q0~Q17Q0|PDQ1=Q1:Q1;C3F2P|PDPDPDPDP~Q0wP~C3S0wQ16Q0yC3Q18PDQ19Q0sQ0{C3Q1<PDPDQ0}Q0xQ10Q11Q14F2F2F2PvP4PxP|PwP}Fc+0WX7DP:PDg01j^:071d#ZQ09:0V;1:051eQ05,51:051en0100000020000Q1GPcQ0aQ0_Q0`Q05P;Q09Q0_#QQ0`#QN90UH0TPcP:1N:4A;:c4R;P:P0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPxPvML=PDPDPDPDPDQ0{Q0sP~C3Q1HQ0}Q0zPDPDP~151x,1DP~Q11Q0yF2F2p+01JS0y,1DS0{PDPDPDP~Q13P~C3S13Q0~Q12p+01IS0`,1DS0_PDQ0wQ0xQ10C3F2P|PDPDPDPDP~Q1:P~C3S1:Q16Q1=C3Q18PDQ19Q1@Q17C3Q1<PDPDPDP~Q1BP~C3S1BQ0|Q1Ap+01HS17,1DS10PDQ15Q1>Q1?C3F2F2F2Q0ZP:PDP7Q1EQ1Fn0100000020000PtP|Q0\P}GA^0;P7%Fc1N@8Q1D-061S1D9;@8S1?dS09Q1?P@Q1D2061dS05/^4#ZS0a#FX8@P7P8P4J09Q05/^8#ZS1G#FP@Q051^48#ZS14#FX8@P4P]Q0l%[jS1;Q06#<R;Q0<#[S06'tRu'TS0:&02AS00&02@S1I%[7%[4'TA;A7420R7440QX7AX:AS1JPjQ1;Q1;#QQ0kPuQ0PP;%Q;Q0<Q06Q06#QJ0PN901S0kP=CmQ0:Q0jQ0b#[RuQ0i#[RA'TS1KQ00Q1IQ1JQ0bPu%QuQ0iPA%QAN901S1JP?CmQ1K%njS1IQ1;#>S00Q0i#nS0i%>AS1LQ0<#nS0<Q06#>S1MQ0b#nS0b%>uS1NQ04#<RuQ0U#<RA'~S0U1p8uS1O%>A1}uAS1P,p8[[S1Q%>uS1Rg01kCRjA|uA7UW2S1SQ1RQ1P#>\j]2S1PQ07#<RA,~uS07Q1O%>A1}uAS1T,p8[[S1OQ1RA|uA7VjW2S1UQ1RQ1T#>\j]2S1Rg01k_RjQ0M#OQ0L#OS0LQ0J#OQ0I#OQ0H,{@RA'B'BS0H'B'Bg01lKS0I'rQ0P#OQ0O#OQ0N#OQ0K#OS0K/BA'B'B'BQ0I'r&0;jS0N5Mj3M&08jS0O&0M@S0P1`@<1`@?7X>7X6Q0P1`@=7X97X7&0L@S0J&0K@RAPA200@8S0MQ0S#RS1V'Y&0ABRBPAPAP@Q1Vg01m7S1V%V;S1WQ0u#R60J@S0uCaPBPAPAQ0R#RS0RQ0u5u@%Vu>17@1S0u'YPBPAPAQ0D#RS0DQ0E#RS0E'YPBPAQ0F#S#7#K#E#S#7R TP g004gg004gg004gg006Mg004gg004gg006Mg004gg004gg006Mg004gg006Mg004gg006Mg004gg004gg004gg004gg006Mg01cmO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg004gg004gg004gg006Mg004gg006Mg004gg004gg004gg006Mg004gg006Mg004gg006Mg004gg004gg004gg004gg006Mg01cmO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2JS0F#VS1XQ03-0I@Ru5HAQ0S#6#7R TP g004gg004gg004gg006Mg004gg006Mg006Mg01cmO1O1O1O1O1O1O1M2JS0S#V9u@uS03Q0G#7#K#KR TP g004gg004gg004gg004gg004gg004gg004gg004gg004gg006Mg004gg006Mg004gg004gg006Mg004gg004gg004gg006Mg01cmO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2JS0G#V5HA5eAQ0EQ1W5u@S1W=HAuQ03Q0R5HA5eA60HAPBPAQ0Q#6#W#E#K#K#KR TP g004gg004gg004gg004gg004gg004gg004gg004gg004gg004gg004gg004gg006Mg004gg006Mg006Mg006Mg006Mg006Mg006Mg006Mg004gg01cmO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg004gg004gg004gg004gg004gg004gg004gg004gg004gg004gg004gg004gg006Mg004gg006Mg006Mg006Mg004gg004gg004gg004gg006Mg01cmO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2JS0Q#VS03Q04#RS045HAPBPAPAQ04Q0DQ0v#E#KR TP g004gg004gg004gg004gg004gg004gg006Mg004gg004gg004gg006Mg004gg01cmO1O1O1O1O1O1O1O1O1O1O1O1M2JS0v#VS0R60G@'YPBQ0M=HAuP@Pug01m^Q0uCa-16A5eADPK0FDPDPDPDP214ACS0uP4P6Q01,N:21346#FdB12@87H10S01b>bFbGX3@X4@X5@X6@XH@XI@XJ@%><1t;<,T?1t;?,I<Q1T'818=<Q0F/8>S0FQ0S,I>R:Q0G'8'91I?;/8>Q02,8:'9+0EQ0Q/8<Q02Q0v+0D,8?%>?Q1T,p?'9[[[[[[[^3@^4@^5@^6@^H@^I@^J@P4Q1;Q06P[PZPEPVP]Q02Q0Bp,4VAHIp,3HAPS0Bp,5SEP_FS06p,3GLOS1;p,2LOS1TO>b=bBbCbDbEbNbMbLbKb<b;-0}]-0|]S0DJ0>1^]8R:#ZS1Y#FRC%G:S1Z\CQ1ZPC[&0y:P4H0BQ1ZP21^74S1Z#G1T67S1[#o[S1\1T74S1]#o1^67S1^#GRC[1T96S1_#o\C20x74P7n2001000000120000000X7@X:@Q1\^7@^:@P4P]P8P7O3S1\A;@]8S1`#op,7HS_EXITP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTQ0>PUPVPWPXPYPZP[P\Q0?Q0@NQ0wP5P0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPiPrML=PDPDPDPDPDQ12Q1HP~C3p+01MS1a,1DS1bPDP~Q0sP~C3S0sQ0zPDPDP~151iS1c,1DP~p+01KS1d,1DS1eQ0wF2F2p+01PS1f,1DPDPDPDP~Q11P~C3S11Q0~Q13p+01OS1g,1DS1hPDPDP~Q0xP~C3S0xQ0_Q0}C3F2P|PDPDPDPDP~Q0|P~Q16Q1:F2Q18PDQ19Q0{Q15C3Q1<PDPDPDP~Q1@P~C3S1@p+01LS1i,1DS1jQ1Bp+01NR5,1DS1kPDPDP~Q1>P~Q10Q1=F2S1=F2F2F2Q0YQ1EP`P|PsP}FcRCQ1fPaPFPGQ1gP5Q1aPmPnQ1iQ1dQ0yQ0`Q17Q1CQ0nQ0oQ0pQ1cPdQ0qQ0rQ0eQ0fQ0gQ0hQ0[Q0^Q0cQ0dQ0XMOCQ0YQ1EP`P|PsP}FcRaQ0;/NCQ0;?;CaeP4Q1fQ1gP5Q1aPmPnQ1iQ1dQ0yQ0`Q17Q1CQ0nQ0oQ0pPdQ0qQ0rQ0eQ0fQ0gQ0hQ0[Q0^Q0cQ0dQ0XQ0YP`PsPrPiPhQ0ZPtQ0\PvPxPwQ0]PgPzPyP{PqPfPkQ0TPlPoQ0VQ0WPpOeJ0vb`b0b1b0b0b0b1W0%GcQ09Q1?P@Q1DQ0a#GX8@P7P8P4J09Q1G#GP@Q05Q14#GX8@P4P]Q0DJ0>Q1Y#GRc%F:Rp\cPc\p&0t:P4H0BPpP2Q1Z#FQ1[[R2Q1]Q1^#FRp[Q1_\p20r74P7n2001000000120000000X9@XO@P2^9@^O@Q1\Q1`P0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPhPiML=PDPDPDPDPDQ1AQ0|P~C3Q1jQ1:Q0zPDPDP~151h,1DP~Q0{Q15F2F2Q1hPDPDQ1@Q0~Q1BQ1kQ1=F2P|PDPDPDQ11Q16Q13C3Q18PDQ19Q0_Q0}C3Q1<PDPDQ0xQ1eQ0wQ1bPDQ0sQ1HQ12C3F2F2F2P`Q1FPsP|PrP}GAQ0lQ0:Q0kQ0CCmQ0:Q0jQ1KQ1JQ0ACmQ1KQ1IQ00Q0iQ1LQ0<Q1MQ0bQ1NQ0UQ1QQ1SQ1PQ07Q1OQ1UQ1Rp-0RrQ0LQ0KQ0H'B'BQ0I'rQ0N5MjQ0OQ0P1`@>7X61`@9Q0P7X>7X7Q0JPAPAP@Q08#RRjQ1VQ0MCaPBPAPAQ04Q0E'YPBPAQ1X=HAj1yA<5eAQ1W=HAj1yA?5eA60HAPBPAQ03=HAuPBPAPAQ04Q0R60G@,YuPBQ02,yADPK0FDPDPQ0uQ01b>bFbGX3@X4@X5@X6@X?rX@rWAA;@68186>Q0F/9<1I=;/8>/9?+0EQ0Q/89Q0v-0D=,8>Q0A[[[[[^3@^4@^5@^6@^?r^@r^ArP4g01nEQ0S,I]Rr/8[Q0G,8rPZP]PEPVQ0AQ0BQ06Q1;Q1TO<b=bBbCbDbEbNbMbLbKb<b;+0ob0b1b0b0b0b1W0n0110001020101P4O1b0bkNB0nQ0mQ0tPxPePwP|Q0]P}GAeb\b]WcWbP7P4O2n2001000010121000000W1WeP7P4O2n2001000010121000000W1WQP7P4O2n2001000010121000000W1WdP7P4O2n2001000010121000000W1WWP7P4O2n2001000010121000000W1WfP7P4O2n2001000010121000000W1W_P7P4O2n2001000010121000000W1W^P7P4O2n2001000010121000000bTWZWUWVWPWYWaWRW[WSbgXjDWpWlWnXhDXiDXoDXsDXrDZ0ADXuDXqDXt@Xv0W9WmWXZ0=DZ0<DZ0;DZ0:DZ09DZ08DZ07DZ06DZ05DZ04DZ03DZ02DZ01DX~DX}DX|DX{DXzDXyDXxDZ0@DZ0?DZ0>DWwP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTQ0>PUPVPWPXPYPZP[P\Q0?Q0@NQ0qeo"). Qed.
End PrintfCore.
