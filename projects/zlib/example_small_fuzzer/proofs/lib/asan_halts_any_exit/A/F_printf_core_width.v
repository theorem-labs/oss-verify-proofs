(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/A/F_printf_core_width.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 2 of its 298 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)




From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import SFModel Arr SysStep ImageA FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Monad PrintfModel StrFun.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Printf_mlib Printf_zfacts.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import FX_lib F_memset F_memcpy F_memchr I_strnlen F_fwritex F_pop_arg F_printf_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import R_m2s I_consts IcptSpec F_achk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_printf_core_width () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common7S_WLOOPI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common7ctx_allI47Corelib4Init9Datatypes4unit00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common4finvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6ImageA5asegsC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common8lo_cellsC45stdpp9bitvector;definitions7Z_to_bvK47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Prelim7zlengthI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec;PrintfModel6getintC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common3sfxK47Corelib4Init9Datatypes6option01K47Corelib4Init9Datatypes4prod01C47Corelib4Init5Logic3notK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec;PrintfModel8is_digitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Prelim4znthK47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec;PrintfModel7INT_MAXC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec3evtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3mkRK47Corelib7Numbers7BinNums1Z02K47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common1WC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common8hi_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6FX_lib2zbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A9F_pop_arg7va_areaC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A9FX_Layout7got_sspK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A9FX_Layout9ssp_guardC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common9zb_lengthI47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Arr;u64s_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Arr4u64sC47Corelib4Init3Nat3mulK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common7fmt_rngC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3mulC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindK46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_addiC45stdpp9bitvector;definitions9bv_signedK45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1C45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics5Riscv3Sem5alu64K4ELinuxProcessSemantics5Riscv5Instr5aluop01C4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec8alu_addiC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast;sf_evt_stepK4ELinuxProcessSemantics5Riscv5Instr5instr08K4ELinuxProcessSemantics5Riscv7Prelude4tree02K4ELinuxProcessSemantics5Riscv7Prelude4tree01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI4ELinuxProcessSemantics5Riscv5Instr5instr00C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_cong1C45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast<sf_branch_pcC56Stdlib6ZArith6BinInt1Z3ltbC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridgeAunsigned_lit_landC56Stdlib6ZArith6BinInt1Z6ltb_ltC47Corelib4Init5Logic9False_indC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P=Printf_zfacts:digit_testK46Stdlib9micromega5Tauto8GFormula03I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common8sfx_consC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P=Printf_zfactsDgetint_cons_nondigitC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec6evt_eqC47Corelib4Init5Logic6eq_symC56Stdlib6ZArith6BinInt1Z6ltb_geC47Corelib4Init5Logic5proj1C56Stdlib6ZArith6BinInt1Z7add_0_rK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common7S_WIDTH".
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

  Hypothesis HA : (A + zlength fmt <= 761856)%Z.

  Hypothesis SEP_F : ((783984 <= Fp /\ Fp + 232 <= 792896) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6386464 <= B /\ B + BS <= lo /\ B + BS <= 6393856) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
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
  Ltac mseq := cbv delta [mkR]; repeat first [ reflexivity | lazymatch goal with |- @eq Z _ _ => zl | |- @eq nat _ _ => zl end | progress f_equal ].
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
        [ match goal with H : ro_cells _ _ 769920 _ |- _ => exact H end
        | match goal with H : ro_cells _ _ 6386456 _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | |
      | match goal with H : munch _ m0 _ |- _ => exact H end
      | match goal with H : wmono _ m0 _ |- _ => exact H end
      | chk0_tac ]
    | cbv beta ].
  Ltac out_ret m :=
    let st' := fresh "st" in intros [] st'; post_call asegs m;
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    ienter;
    try (lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Ltac fix_rsegs := idtac.
  Ltac mseq ::= cbv delta [mkR tregs]; repeat first [ reflexivity | lazymatch goal with |- @eq Z _ _ => zl | |- @eq nat _ _ => zl end | progress f_equal ].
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

  Lemma L_WLOOP : S_WLOOP.
  Proof using HF.
    intros x1 x5 x6 x7 x10 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc m Q pos acc w s2 pfx s2s za pl plp alo ahi j128 _
           FI LOW Hpos Hacc DG G NE HK.
    remember (Z.to_nat (zlength fmt - pos)) as kk eqn:Hkk.
    revert pos acc x5 x6 x12 x14 x15 x16 x17 Hpos Hacc DG G HK Hkk.
    induction kk as [|kk IH]; intros; [unfold zlength in *; exfalso; lia|].
    pose proof FI as FI'. dest_finv FI. unfold lo_cells, ssp_guard in LOW.
    pose proof (proj1 (digit_range _) DG) as DGR.
    rewrite (sfx_cons fmt pos) in G by (unfold zlength in *; lia). rewrite (getint_cons_digit _ _ _ DG) in G.
    destruct (214748364 <? acc) eqn:OV1; [discriminate|]. destruct (INT_MAX - 10 * acc <? znth fmt pos - 48) eqn:OV2; [discriminate|]. cbn [orb] in G.
    apply Z.ltb_ge in OV1. apply Z.ltb_ge in OV2. unfold INT_MAX in OV2.

    assert (Hnx : (pos + 1 < zlength fmt)%Z).
    { destruct (Z.lt_ge_cases (pos + 1) (zlength fmt)) as [|Hge]; [assumption|]. exfalso.
      rewrite sfx_nil in G by lia. cbn in G. injection G as _ <-. apply NE. reflexivity. }
    zs. zs. br K.
    zs. zs. try rewrite (swrap32_small (acc * 10)) by lia.
    zs. rewrite Z.add_0_r, (swrap32_small (znth fmt pos + -48)) by lia.
    rd_fmt (pos + 1)%Z. zs. fix_u8 (pos + 1)%Z.
    zs. try rewrite (lxor_imax (acc * 10)) by lia.
    zs. try rewrite (swrap32_small (acc * 10 + (znth fmt pos + -48))) by lia.
    zs. try rewrite (proj2 (Z.ltb_ge (2147483647 - acc * 10) (znth fmt pos + -48))) by lia. cbn [Z.b2z].
    zs. try change (bv_swrap 32 (0 - 0)) with 0%Z.
    zs. zs. zs. try rewrite Z.lor_0_l. zs. zs. brf K2.
    -
      assert (ND : is_digit (znth fmt (pos + 1)) = false).
      { destruct (is_digit (znth fmt (pos + 1))) eqn:E; [|reflexivity]. exfalso. apply (proj2 (digit_test _ RG)) in E. lia. }
      rewrite (sfx_cons fmt (pos + 1)) in G by (unfold zlength in *; lia). rewrite (getint_cons_nondigit _ _ _ ND) in G.
      injection G as Ew Es2.
      zs. br K3.
      jump (apply (HK (pos + 1)%Z); [zl | | exact ND | unfold INT_MAX; zl]).
      rewrite (sfx_cons fmt (pos + 1)) by zl. symmetry. exact Es2.
    -
      assert (D2 : is_digit (znth fmt (pos + 1)) = true) by (apply (proj1 (digit_test _ RG)); lia).
      jump (apply (IH (pos + 1)%Z (10 * acc + (znth fmt pos - 48))%Z); [zl | zl | exact D2 | exact G | | zl]).
      intros k2 t0' t1' a1' a3' a4' a5' a6' a7' Hk2 Hs2 Hnd Hw. apply HK; try assumption. zl.
  Qed.

  Lemma L_WIDTH : S_WLOOP -> S_WIDTH.
  Proof using HF.
    ltac2:(KReplay.run1 (kr_t_F_printf_core_width ()) [] "p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000p,2Fpp,1Bp,2BSp,2rap,1qp,2gpp,2tpp,3s0ep,3s1ep,3s2ep,3s3ep,3s4ep,3s5ep,3s6ep,3s7ep,3s8ep,3s9ep,4s10ep,4s11ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nlap,3nltOOS10g001TS11g0027S12g002US13Q13Q13Q13Q13Q13g003:S14O1O1S15O1S16O1O1S17O1S18O1S19O1S1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g003_Q12g004KS1;Q13Q14O1O1S1<O1S1=Q1:O2Q11Q12Q17O1S1>O1S1?Q1:g0050S1@Q11Q12Q16O1O1S1AO1pB1000g005RS1Bp-0pB1000g006YS1CQ1Cg0077S1DQ1CO1Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1DQ1AO1g007Wp,2rap,1qp,2gpp,2tpp,3s0ep,3s1ep,3s2ep,3s3ep,3s4ep,3s5ep,3s6ep,3s7ep,3s8ep,3s9ep,4s10ep,4s11ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nlap,3nltOLg009;S1Eg009[S1Fp,2Fpp,1Bp,2BSp,2rap,1qp,3s0ep,3s1ep,3s2ep,3s3ep,3s4ep,3s5ep,3s6ep,3s7ep,3s8ep,3s9ep,4s10ep,4s11ep,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsf=OJg00;<S1Gg00<SS1Hf>g00=iS1Ip,1qg00>FS1JQ13Q13Q13Q13Q13Q1;Q16O1O1O1O1O1O1O1O2S1Kg00>dp,2APp,3nlap,3nltf9f8f7f6f5g00@IS1LQ19g00@oS1MO2S1Nf4f3f2O<O4g00AMS1Og00AhS1PQ1Mf=O2g00BDS1Qf=g00B`Q1Cp,3fmtO2S1RO2O2g00D9S1SQ1@g00DSS1TQ1CQ1DQ1CO1O2S1UO1S1Vg00E3S1Wg00FPS1Xp,3fmtf>O2Q1MO2g00H0S1YQ1Ug00HRS1ZQ1CQ1DQ1CO1f=f<O4O2O3g00I2Q1SQ1DQ1CO1f=g00IKS1[Q1CO1O3O1Q1CQ1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1OQ1PfIf8O2Q1Qf8Q1RO2S1\O2Q1SQ1DQ1CO1fHQ1Xp,3fmtf9O2S1]O3Q1Sg00IkS1^g00JKS1_g00KjS1`p,3fmtf:O2O1g00M@S1aO3S1bQ1OQ1PQ1MfKO2Q1PfKg00M`S1cO2O2g00O>S1dQ1HfNg00PPS1eg00QcS1ffiQ1LQ19Q1KO2S1gp,2gpp,2tpf;f:ffQ1LQ19g00S6S1hQ1;Q13Q1;Q15O1S1iO1S1jO1O1O2S1kQ1LQ19Q1hQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q14O1O1S1lO1O1O1S1mO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1nO1S1oO2S1pfef9Q1LQ19Q1Ip,1Af<O2O2S1qf8f7f6f5f4f_f^f]f\Q1LQ19fLO2fZfYfXfWfVfUfTfSfROOfQQ1LQ19Q1hQ13Q13Q1;Q13Q1;Q1;Q1;Q1;Q13Q13Q13Q13Q1;Q13Q13Q13Q1;Q1<O1S1rO1S1sO1O1O1O1O1S1tO1O1S1uO1O1O1O1O1O1O1O1O1S1vO2S1wfPg00STS1xQ1:O1S1yfOg00T6S1zQ1HO1O7O3pB1000pB1000pB1000pB1000i202a7pB1120i212a6pB1121i222a5pB1122i232a4pB1123i242a3pB1124i252a1pB1125i262t1pB1126i272t0pB1127i282k2pB1128f5Q1Fp,2Fpp,1Bp,2BSp,2rap,1qp,3s0ep,3s1ep,3s2ep,3s3ep,3s4ep,3s5ep,3s6ep,3s7ep,3s8ep,3s9ep,4s10ep,4s11ep,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsfCOJQ1Og00USS1{Q1HfDO2Q1Og00VhS1|g00X=p,2Fpp,1Bp,2BSp,1qp,2lop,2APO6S1}p,2m0fDO3Q1Og00Y[S1~Q1Hp,2m0fDO3Q1OQ1GQ1HfDQ1Ip,1qQ1JQ13Q13Q13Q13Q1lO1O1O1S20O1S21O1O2S22g00[0p,2rap,3s0ep,3s1ep,3s2ep,3s3ep,3s4ep,3s5ep,3s6ep,3s7ep,3s8ep,3s9ep,4s10ep,4s11ep,6canaryO>S23O4Q1Og00\US24Q1HfDp,2loQ1KO4Q1Og00]hS25Q1HfDp,1Ag00_>S26p,3fmtO1O4Q1Og00`OS27fDp,2VAp,5slotsO3Q1Og00ahS28Q1HfDg00c?S29g00dXS2:g00e8S2;g00fNS2<Q1LQ19g00gdS2=O2O1Q1[Q2;O1O3S2>O4Q28Q1HfDQ2=Q2:Q2;Q2<p,6canaryO1Q1[Q2;O1O3S2?O4O2O2O2O2O2O2O2Q1dQ1HfDQ1eQ1ff_Q1gp,2gpp,2tpf^f]f\Q1kQ1pf[Q1LQ19Q1`p,3fmtfCO2O2Q1LQ19Q1Ip,1AfCO2O2fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHOOfGQ1LQ19Q1hQ13Q13Q1;Q1;Q13Q13Q13Q13Q1uO1S2@O1S2AO1S2BO1O1O1O1O1O1O2S2CfFQ1yfEQ1zQ1HO1O7O3f6Q1{Q1HfFO2Q1OQ1|Q1}p,2m0fGO3Q1OQ1~Q1Hp,2m0fGO3Q1OQ1GQ1HfGQ22Q23O4Q1OQ24Q1HfGp,2loQ1KO4Q1OQ25Q1HfGp,1AQ26p,3fmtO1O4Q1OQ27fGp,2VAp,5slotsO3Q1OQ28Q1HfGQ29Q2>O4Q28Q1HfGQ2=Q2?O4O2O2O2O2O2O2O2Q1OQ1|Q1}p,2m0fHO3Q1OQ1~Q1Hp,2m0fHO3Q1OQ1GQ1HfHQ22Q23O4Q1OQ24Q1HfHp,2loQ1KO4Q1OQ25Q1HfHp,1AQ26p,3fmtO1O4Q1OQ27fHp,2VAp,5slotsO3Q1OQ28Q1HfHQ29Q2>O4Q28Q1HfHQ2=Q2?O4O2O2O2O2O2O2Q1dQ1HfHQ1eQ1ffcQ1gp,2gpp,2tpfbfaf`Q1kQ1pf_Q1LQ19Q1`p,3fmtfGO2O2Q1LQ19Q1Ip,1AfGO2O2f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLOOfKQ2CfJQ1yfIQ1zQ1HO1O7O3f0Q1|Q1}p,2m0fJO3Q1OQ1~Q1Hp,2m0fKO3Q1OQ1GQ1HfKQ22Q23O4Q1OQ24Q1HfKp,2loQ1KO4Q1OQ25Q1HfKp,1AQ26p,3fmtO1O4Q1OQ27fKp,2VAp,5slotsO3Q1OQ28Q1HfKQ29Q2>O4Q28Q1HfKQ2=Q2?O4O2O2O2O2O2O2Q1OQ1~Q1Hp,2m0fLO3Q1OQ1GQ1HfLQ22Q23O4Q1OQ24Q1HfLp,2loQ1KO4Q1OQ25Q1HfLp,1AQ26p,3fmtO1O4Q1OQ27fLp,2VAp,5slotsO3Q1OQ28Q1HfLQ29Q2>O4Q28Q1HfLQ2=Q2?O4O2O2O2O2O2Q1dQ1HfLQ1eQ1ffgQ1gp,2gpp,2tpfffefdQ1kQ1pfcQ1LQ19Q1`p,3fmtfKO2O2Q1LQ19Q1Ip,1AfKO2O2fbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPOOfOQ2CfNQ1yfMQ1zQ1HO1O7O3f0Q1~Q1Hp,2m0fNO3Q1OQ1GQ1HfOQ22Q23O4Q1OQ24Q1HfOp,2loQ1KO4Q1OQ25Q1HfOp,1AQ26p,3fmtO1O4Q1OQ27fOp,2VAp,5slotsO3Q1OQ28Q1HfOQ29Q2>O4Q28Q1HfOQ2=Q2?O4O2O2O2O2O2Q1OQ1GQ1HfPQ22Q23O4Q1OQ24Q1HfPp,2loQ1KO4Q1OQ25Q1HfPp,1AQ26p,3fmtO1O4Q1OQ27fPp,2VAp,5slotsO3Q1OQ28Q1HfPQ29Q2>O4Q28Q1HfPQ2=Q2?O4O2O2O2O2Q1dQ1HfPQ1eQ1ffkQ1gp,2gpp,2tpfjfifhQ1kQ1pfgQ1LQ19Q1`p,3fmtfOO2O2Q1LQ19Q1Ip,1AfOO2O2fffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTOOfSQ2CfRQ1yfQQ1zQ1HO1O7O3f0Q1GQ1HfRQ22Q23O4Q1OQ24Q1HfSp,2loQ1KO4Q1OQ25Q1HfSp,1AQ26p,3fmtO1O4Q1OQ27fSp,2VAp,5slotsO3Q1OQ28Q1HfSQ29Q2>O4Q28Q1HfSQ2=Q2?O4O2O2O2O2Q1OQ24Q1HfTp,2loQ1KO4Q1OQ25Q1HfTp,1AQ26p,3fmtO1O4Q1OQ27fTp,2VAp,5slotsO3Q1OQ28Q1HfTQ29Q2>O4Q28Q1HfTQ2=Q2?O4O2O2O2Q1dQ1HfTQ1eQ1ffoQ1gp,2gpp,2tpfnfmflQ1kQ1pfkQ1LQ19Q1`p,3fmtfSO2O2Q1LQ19Q1Ip,1AfSO2O2fjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXOOfWQ2CfVQ1yfUQ1zQ1HO1O7O3f0Q24Q1HfVp,2loQ1KO4Q1OQ25Q1HfWp,1AQ26p,3fmtO1O4Q1OQ27fWp,2VAp,5slotsO3Q1OQ28Q1HfWQ29Q2>O4Q28Q1HfWQ2=Q2?O4O2O2O2Q1OQ25Q1HfXp,1AQ26p,3fmtO1O4Q1OQ27fXp,2VAp,5slotsO3Q1OQ28Q1HfXQ29Q2>O4Q28Q1HfXQ2=Q2?O4O2O2Q1dQ1HfXQ1eQ1ffsQ1gp,2gpp,2tpfrfqfpQ1kQ1pfoQ1LQ19Q1`p,3fmtfWO2O2Q1LQ19Q1Ip,1AfWO2O2fnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\OOf[Q2CfZQ1yfYQ1zQ1HO1O7O3f0Q25Q1HfZp,1AQ26p,3fmtO1O4Q1OQ27f[p,2VAp,5slotsO3Q1OQ28Q1Hf[Q29Q2>O4Q28Q1Hf[Q2=Q2?O4O2O2Q1OQ27f\p,2VAp,5slotsO3Q1OQ28Q1Hf\Q29Q2>O4Q28Q1Hf\Q2=Q2?O4O2Q1dQ1Hf\Q1eQ1ffwQ1gp,2gpp,2tpfvfuftQ1kQ1pfsQ1LQ19Q1`p,3fmtf[O2O2Q1LQ19Q1Ip,1Af[O2O2frfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`OOf_Q2Cf^Q1yf]Q1zQ1HO1O7O3f0Q27f^p,2VAp,5slotsO3Q1OQ28Q1Hf_Q29Q2>O4Q28Q1Hf_Q2=Q2?O4O2Q1OQ28Q1Hf`Q29Q2>O4Q28Q1Hf`Q2=Q2?O4Q1dQ1Hf`Q1eQ1ff{Q1gp,2gpp,2tpfzfyfxQ1kQ1pfwQ1LQ19Q1`p,3fmtf_O2O2Q1LQ19Q1Ip,1Af_O2O2fvfuftfsfrfqfpfofnfmflfkfjfifhfgfffefdOOfcQ2CfbQ1yfaQ1zQ1HO1O7O3f0Q28Q1HfbQ29Q2>O4Q28Q1HfcQ2=Q2?O4g00i?p,3fmtO1Q1Sg00jeS2Dg00kDS2EQ1AQ26p,3fmtO1O2S2FQ2EQ1Cp,3fmtO2S2GO3S2Hg00kdp,5slotsO1Q1SQ2DQ2EQ1Ag00m=p,5slotsO1O2S2Ig00nOg00nfS2JQ2JQ2JQ2JQ2JQ2JQ2JQ2Jg00oEO1O1O1O1O1O1O1O1S2KQ2EQ1:p,5slotsO2S2LO2S2MO3S2Ng00odp,3fmtp,2HFfdg011HS2OQ2NQ1SQ1Cg011oS2PQ2IO1S2Qg012OS2RQ1hQ16O1S2SQ2PQ2LO1S2TO2S2UO3S2Vg012lS2WQ2DQ1CQ1SQ2DO1Q2PQ1SQ1CO1Q2DQ2Dg013QQ1SQ1CQ2Pf1O1Q2Pf0O1O3Q1SQ2Df1f0O3g013nf1f0O2O3i291ypB0129i2:1xpB012:S2XQ2IQ2Qg014QS2YQ1CQ2QO2Q2MQ2Ug014kQ2DQ2DQ2DQ1CQ1CQ1Cg015QQ2PQ2PQ2PQ2Rg0161Q2KQ2SQ2YQ1CQ2SO2Q2LQ2TQ2YQ1CQ2TO2OBO<S2Zf0O4Q2VQ2OQ2HQ1SQ1CQ2PQ2FO1S2[Q2PQ2GO1S2\O3S2]Q2WQ2DQ1CQ1SQ2DO1Q2PQ1SQ1CO1Q2XQ2FQ2[Q2YQ1CQ2[O2Q2GQ2\Q2YQ1CQ2\O2O<S2^f2O4Q2]g016TS2_Q2GO1S2`Q1PQ1MQ2\O2S2aQ2_Q2IO1S2bQ1PQ1MQ2QO2S2cQ2_Q2LO1S2dQ1PQ1MQ2TO2S2eQ2_Q2FO1S2fQ1PQ1MQ2[O2S2gg0179S2hQ1hQ13Q14O1O1S2iQ1hQ1mO1S2jO2S2kQ1QQ1MQ2iO2S2lQ1PQ1MQ2jO2Q1QQ1Mg017aS2mQ2iQ2jO2S2nO2pB1000pB1000S2oQ1PQ1MQ2iO2S2pg018>S2qg018ZS2rQ2iQ2jf1O3pB0000i2;2HapB012;S2sQ2pQ2qQ1PQ1MQ2nO2pB1000pB112;S2tQ2hQ2iQ1hQ18O1S2uO2S2vQ2lQ1PQ1MQ2uO2Q1QQ1MQ2mQ2iQ2uO2S2wO2pB1000pB1000S2xQ2pQ2qQ2rQ2iQ2uf1O3pB0000pB012;S2yQ2pQ2qQ1PQ1MQ2wO2pB1000pB112;S2zQ1CQ1CQ1[g019>S2{O1Q1DQ2{O1g019jS2|Q1Cg01:HS2}Q1Cf2O2S2~f1g01:fS30Q1CO1O4S31g01;DS32Q1CO1g01;bS33g01<FS34Q1CO1g01=1S35Q1EQ1Eg01=PS36g01>0S37Q34Q1CO1Q35Q1EQ1EQ36g01>TS38Q34Q1CO1Q35Q1EQ1EQ36g01?8S39Q1Cg01?cS3:Q1CQ1MO2S3;g01@FS3<g01@mS3=Q1CQ14O2S3>O4g01APS3?O7Q38Q34Q1CO1Q35Q1EQ1EQ36Q39Q1CQ3>g01B0S3@Q3=Q1CQ13Q14O1O2S3AO4Q3?O7S3BO7S3CQ1xQ1EO1Q3CO8g01BWQ34Q1CO1Q36O2S3Dg01C9f0f2Q2YQ1^g01CkS3EO2Q1SQ1^g01DKf0f2O2Q3EO3dg01E7Q1CQ1Mf1O3O4S3Fi2<4__ffpB212<i2=8__varmappB212=i2>5__witpB212>i2?4__x1pB012?i2@4__x2pB012@S3GQ1CQ1CQ1OQ1PQ1Mf0O2Q1Qf0f1O2S3HO2Q1OQ1PQ1Mf1O2Q1Qf1f2O2S3IO2pB1000pB112?pB112@S3Jf0Q2\fofaO3i2A7__arithpB212Ai2B8__sat129pB212Bi2C8__sat130pB212Ci2D8__sat131pB212Di2E8__sat132pB212Ei2F5cstr2pB212Fi2G5cstr1pB212Gi2H5cstr0pB212Hi2I4cstrpB212Ii2J4LZB0pB212Ji2K3LU0pB212KQ1OQ1PQ1MfdO2S3KQ1QfdQ2\O2O2eQ1OQ3KQ1QfdQ1RO2O2eO4Q1OQ1PQ1MQ1`p,3fmtfdO2S3LO2Q1QQ3LQ1hQ13Q13Q18O1O1O1O2O2g01EVS3MQ1:g01F4S3NQ1LQ19Q1`p,3fmtfeO2S3OO2S3Pg01GPS3QQ12Q13Q13Q1;Q14O1O1S3RO1S3SO1S3Tg01H8S3UQ3TQ1hQ13Q13Q13Q13Q1;Q13Q1mO1O1O1O1O1O1S3VO1S3Wg01H[S3XQ3TQ3WO2O3S3YO2S3ZO2Q1:Q1SQ1:f0Q1LQ19Q1IQ1`p,3fmtffO2S3[Q1JQ13Q13Q3SO1O1S3\O1S3]O2O2S3^O3i2L1bpB012LS3_Q3MQ1:Q1LQ19Q1IQ3OQ3ZO2O2Q3_Q2YQ1:Q1LQ19Q1IQ3OQ3]O2O2S3`O2Q1SQ1:Q3`Q3`O3eQ1LQ19Q1Ig01INS3aQ19Q3PO2Q3ZO2O2g01J8S3bQ3OQ3ZO2O6g01K[S3cg01LCS3dQ3Pg01LoS3eQ3TQ19Q3YO3S3fO3S3gg01MZS3hQ3PQ3TQ3YO3O6Q1SQ1:Q3gQ3`Q1:eO3g01O8S3iQ1HfgQ1fp+01CQ1gp,2gpp,2tpp+01Bp+01Ap+01@Q1kQ1pf~Q1LQ19Q3[O2S3jQ1LQ19Q1Ip,1AffO2O2S3kf}f|f{fzfyfxfwfvfuftfsfrfqfpfofnfmflfkOOfjQ2CfiQ1yfhQ1zQ1HO1Q3UQ1>Q1hQ1;Q1;Q13Q13Q1;Q13Q13Q1;Q1;Q13Q1;Q13Q13Q13Q13Q1;Q1;Q13Q1;Q13Q3VO1O1O1O1O1S3lO1O1O1O1O1O1O1O1S3mO1O1O1O1O1O1O1O1S3nQ3XQ1>Q3nO2O3S3og01PVS3pQ3dQ3UQ1=Q1hQ1rO1S3qQ3XQ1=Q1hQ3mO1O2O3Q3UQ1=Q3qQ3XQ1=Q1hQ3lO1O2O3Q3YO4S3rQ1hQ15O1S3sQ1eg01QBS3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:g01QoQ1:O1S3uQ1YQ1:fkO2Q3uO4Q1YQ1:f{O2S3vQ3uO4Q1YQ1:p+01@O2S3wQ3tQ1:Q3uQ1YQ1:fsO2Q3uO4S3xO4Q1YQ1:p,2gpO2S3yQ3tQ1:Q3tQ1:Q3uQ1YQ1:fwO2Q3uO4S3zQ1YQ1:Q3^O2Q3tQ1:Q3uQ1YQ1:foO2Q3uO4S3{O4O4Q1YQ1:p+01CO2S3|Q3tQ1:Q3tQ1:Q3tQ1:Q3uQ1YQ1:fyO2Q3uO4S3}Q1YQ1:Q1pO2S3~Q3tQ1:Q3uQ1YQ1:fqO2Q3uO4S40O4Q1YQ1:p+01BO2S41Q3tQ1:Q3tQ1:Q3uQ1YQ1:fuO2Q3uO4S42Q1YQ1:f}O2S43Q3tQ1:Q3uQ1YQ1:fmO2Q3uO4S44O4S45O4O4Q1yQ3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3uQ1YQ1:fzO2Q3uO4S46Q1YQ1:Q1kO2S47Q3tQ1:Q3uQ1YQ1:frO2Q3uO4S48O4Q1YQ1:p,2tpO2S49Q3tQ1:Q3tQ1:Q3uQ1YQ1:fvO2Q3uO4S4:Q1YQ1:Q3kO2Q3tQ1:Q3uQ1YQ1:fnO2Q3uO4S4;O4O4Q1YQ1:Q1gO2S4<Q3tQ1:Q3tQ1:Q3tQ1:Q3uQ1YQ1:fxO2Q3uO4S4=Q1YQ1:f~O2S4>Q3tQ1:Q3uQ1YQ1:fpO2Q3uO4S4?O4Q1YQ1:p+01AO2S4@Q3tQ1:Q3tQ1:Q3uQ1YQ1:ftO2Q3uO4S4AQ1YQ1:f|O2S4BQ3tQ1:Q3uQ1YQ1:flO2Q3uO4S4CO4O4O4O4fjQ1LQ19Q1hQ13Q13Q13Q13Q1;Q2BO1S4DO1S4EO1O1O1O1O2S4FfiQ1yfhQ1zQ1HO1O7Q2YQ1@Q1?O1S4GQ1YQ1?Q3oO2S4HO2Q1SQ4Gg01R\S4IQ1HQ2CO2Q4HO3dQ2YQ1^Q1aO2S4JQ1SQ1^g01S^S4KQ3oO1Q1aO3dQ2YQ1@Q1Tg01T^S4LQ1CO2S4MO1S4NQ1YQ4MQ1ZQ4LQ1CQ3rQ3sO4O2S4OO2Q1SQ4Ng01UJS4PQ3oO1Q4OO3dg01V;S4QQ1:Q1:g01WVS4RQ1BQ1eQ3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q4CQ4BQ3uO4Q4@Q4AO4S4SQ3yQ3tQ1:Q4=Q1YQ1:f0O2S4TQ4?O4S4UO4Q1YQ1:p+01DO2S4VQ3tQ1:Q3tQ1:Q46Q3~Q48O4Q3|Q3tQ1:Q4:Q4>Q4;O4O4S4WO4Q1yQ3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3uQ3vQ3uO4S4XQ47Q3xO4Q49Q3tQ1:Q3zQ1YQ1:Q1LQ19Q1Ip,1AfgO2O2O2Q3{O4O4S4YQ4<Q3tQ1:Q3tQ1:Q3}Q3wQ40O4S4ZQ41Q45O4O4S4[O4fkQ4FfjQ1yfiQ1zQ1HO1O7O2i2M1tpB012MQ3cQ3dQ3jQ3fO3Q3^f0O5Q3MQ1:Q3Ng01X^S4\Q3QQ3TQ3UQ3TQ1MQ3XQ3TQ1MO2O3S4]O2S4^O2Q1:Q1SQ1:f0Q1NO3pB012LS4_Q3MQ1:Q1LQ19Q1IQ1MQ4^O2O2Q4_Q2YQ1:Q1NO2Q1SQ1:Q1NQ1NO3eQ1LQ19Q1IQ3aQ19Q1NO2S4`Q4^O2O2Q3bQ1MQ4^O2O6Q3cQ3dQ4\Q3eQ3TQ19Q4]O3S4aO3S4bQ3hQ4\Q3TQ4]O3O6Q1SQ1:Q4bQ1NQ1:eO3Q3iQ1HfhQ3tQ1:Q3tQ1:Q3tQ1:Q4SQ3yQ3tQ1:Q4=Q1YQ1:Q1LQ19Q1IQ1`p,3fmtfgO2Q3]O2O2O2Q4?O4O4Q4VQ4WO4S4cQ1yQ4[O4fkQ4FfjQ1yfiQ1zQ1HO1Q3UQ1>Q1hQ1;Q1;Q1tO1O1O1S4dQ3XQ1>Q4dO2O3S4eQ3pQ3dQ3UQ1=Q1hQ1sO1S4fQ3XQ1=Q4fO2O3Q3UQ1=Q1MQ3XQ1=Q1MO2O3Q4]O4S4gQ3sQ1eQ3tQ1:Q4cQ1yQ3tQ1:Q4YQ4<Q3tQ1:Q4ZQ41Q3tQ1:Q3tQ1:Q3uQ1YQ1:Q1NO2Q3uO4S4hQ43Q44O4O4O4O4fkQ1LQ19Q1hQ13Q13Q1;Q4EO1O1O1O1O2S4ifjQ1yfiQ1zQ1HO1O7Q2YQ4GQ1YQ1?Q4eO2S4jO2Q1SQ4GQ4IQ1HQ4FO2Q4jO3dQ4JQ1SQ1^Q4KQ4eO1Q1aO3dQ2YQ4NQ1YQ4MQ1ZQ4LQ1CQ4gQ3sO4O2S4kO2Q1SQ4NQ4PQ4eO1Q4kO3dQ4QQ1:Q1:Q4RQ1BQ1eQ3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q44Q43Q3uO4Q41Q42O4Q3yQ3tQ1:Q3}Q1YQ1:Q1LQ19Q1IQ1`p,3fmtfhO2Q3]O2O2S4lO2Q40O4O4S4mQ1YQ1:p+01EO2S4nQ3tQ1:Q3tQ1:Q4XQ3~Q3xO4S4oQ4VQ3tQ1:Q3zQ3wQ3{O4O4O4S4pQ1yQ3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3uQ4BQ3uO4S4qQ47Q4AO4Q49Q3tQ1:Q4=Q1YQ1:Q1LQ19Q1Ip,1AfhO2O2O2Q4?O4O4S4rQ4<Q3tQ1:Q3tQ1:Q46Q4@Q48O4S4sQ3|Q3tQ1:Q3tQ1:Q3uQ4TQ3uO4Q4>Q4;O4O4O4O4flQ4ifkQ1yfjQ1zQ1HO1O7O2pB012MQ4bQ1Nf0O5Q3MQ1:Q3NQ4\Q3QQ3TQ3UQ3TQ1hQ1iO1S4tQ3XQ3TQ4tO2O3S4uO2S4vO2Q1:Q1SQ1:f0Q1LQ19Q4tO2S4wO3pB012LS4xQ3MQ1:Q1LQ19Q1IQ1MQ4vO2O2Q4xQ2YQ1:Q4wO2Q1SQ1:Q4wQ4wO3eQ1LQ19Q1IQ4`Q4vO2O2Q3bQ1MQ4vO2O6Q3cQ3dQ4\Q3eQ3TQ19Q4uO3O3S4yQ3hQ4\Q3TQ4uO3O6Q1SQ1:Q4yQ4wQ1:eO3Q3iQ1HfiQ3tQ1:Q4pQ1yQ3tQ1:Q4rQ4<Q3tQ1:Q4sQ3|Q3tQ1:Q4hQ4>Q4;O4O4O4S4zO4flQ4ifkQ1yfjQ1zQ1HO1Q3UQ1>Q1hQ1;Q1;Q13Q13Q1;Q13Q13Q1;Q13Q1;Q1;Q13Q13Q13Q13Q13Q13Q13Q13Q1jO1O1O1O1S4{O1O1O1O1O1O1O1O1S4|O1O1O1O1O1O1O1O1S4}Q3XQ1>Q4}O2O3S4~Q3pQ3dQ3UQ1=Q1hQ1;Q3RO1S50O1S51Q3XQ1=Q1hQ4|O1O2O3Q3UQ1=Q1MQ3XQ1=Q1hQ4{O1O2O3Q4uO4S52Q3sQ1eQ3tQ1:Q3tQ1:Q4mQ4nQ3tQ1:Q4oQ4VQ3tQ1:Q3zQ1YQ1:Q4wO2S53Q3{O4O4O4Q1yQ4zO4S54flQ1LQ19Q1hQ13Q13Q13Q1;Q4DO1S55O1O1O1O1S56O2S57fkQ1yfjQ1zQ1HO1O7Q2YQ4GQ1YQ1?Q4~O2S58O2Q1SQ4GQ4IQ1HQ4iO2Q58O3dQ4JQ1SQ1^Q4KQ4~O1Q1aO3dQ2YQ4NQ1YQ4MQ1ZQ4LQ1CQ52Q3sO4O2S59O2Q1SQ4NQ4PQ4~O1Q59O3dQ4QQ1:Q1:Q4RQ1BQ1eQ3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q4;Q4>Q3uO4Q3|Q4:O4Q3yQ3tQ1:Q46Q1YQ1:Q1LQ19Q1IQ1`p,3fmtfiO2Q3]O2O2S5:O2Q48O4O4S5;Q1YQ1:p+01FO2S5<Q3tQ1:Q3tQ1:Q4qQ3~Q4AO4S5=Q4nQ4UO4O4Q1yQ3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3uQ43Q3uO4S5>Q47Q42O4Q49Q3tQ1:Q3}Q1YQ1:Q1LQ19Q1Ip,1AfiO2O2O2Q40O4O4Q4<Q3tQ1:Q3tQ1:Q4XQ41Q3xO4Q4VQ3tQ1:Q4hQ3wQ3{O4O4O4S5?O4fmQ57flQ1yfkQ1zQ1HO1O7O2pB012MQ4yQ4wf0O5Q3iQ1HfiQ54flQ57fkQ1yfjQ1zQ1HO1Q3UQ1>Q1hQ1;Q1;Q13Q13Q13Q1;Q1;Q13Q13Q1;Q1;Q1;Q13Q1;Q1;Q1;Q13Q1;Q1;Q13Q1;Q1;Q13Q1;Q3SO1O1O1O1S5@O1O1O1O1O1S5AO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S5BQ3XQ1>Q5BO2O3S5Cg01YCg01YoQ3UQ1=Q51Q3XQ1=Q1hQ5AO1O2O3Q3UQ1=Q3qQ3XQ1=Q1hQ5@O1O2O3Q3UQ12Q50O1S5DQ1hQ13Q13Q1;Q1;Q50O1O1O1O1O1S5EQ3XQ5DQ5EO2O3S5FO4S5GQ3sQ1eQ54flQ1^Q1:g01ZaS5HQ19Q4wQ4lO3S5IQ1wQ1LQ19Q1hQ13Q13Q1;Q55O1O1O1O1S5JO2S5Kn0100000020000S5LfkQ1yfjQ1zQ1HO1O7Q2YQ4GQ1YQ1?Q5CO2S5MO2Q1SQ4GQ4IQ1HQ57O2Q5MO3dQ4JQ1SQ1^Q4KQ5CO1Q1aO3dQ2YQ4NQ1YQ4MQ1ZQ4LQ1CQ5GQ3sO4O2S5NO2Q1SQ4NQ4PQ5CO1Q5NO3dg01[NS5OQ1:Q4RQ1BQ1eQ3tQ1:Q3tQ1:Q5;Q5<Q3tQ1:Q5=Q4nQ3tQ1:Q4=Q53Q4?O4O4O4Q1yQ5?O4fmf0flQ1yfkQ1zQ1HO1O7O2pB0129Q1^Q1:Q5Ig01\iS5PQ19Q57Q3eQ5DQ19Q5FO3O3Q5PQ19Q57Q1LQ19Q3sO2O3n0100000020101Q5Lg01]NQ5IQ56Q1vQ5JQ3sQ5DQ5FQ2YQ1CQ1vO2Q2YQ1CQ5JO2O9O4Q5IQ1^Q2YQ1^f0O2S5QQ1SQ1^Q5HQ19Q4wQ5:O3f0O3Q1^Q1SQ1^Q5HQ19Q4wQ1LQ19Q1IQ1`p,3fmtfkO2Q3]O2O2O3f0O3Q1dQ1HfmQ1eQ3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q40Q41Q3uO4Q5<Q3}O4Q3yQ3tQ1:Q5>Q1YQ1:Q1LQ19Q1IQ1`p,3fmtflO2Q3]O2O2S5RO2Q42O4O4Q1YQ1:p+01IO2S5SQ3tQ1:Q3tQ1:Q3tQ1:Q3uQ3wQ3uO4S5TQ3~Q3zO4Q1YQ1:p+01HO2S5UQ3tQ1:Q4XQ53Q3xO4O4O4Q1yQ3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3uQ4@Q3uO4S5VQ47Q4=O4Q49Q3tQ1:Q4qQ1YQ1:Q1LQ19Q1Ip,1AflO2O2O2Q4AO4O4Q4<Q3tQ1:Q3tQ1:Q3tQ1:Q3uQ4>Q3uO4S5WQ4nQ4:O4Q1YQ1:p+01GO2S5XQ3tQ1:Q4hQ3|Q48O4O4O4O4fpQ1^Q1:f1Q1wQ5Kn0100000020000foQ1yfnQ1zQ1HO1O7O3i2N1KpB112Nf1Q1SQ1^Q5HQ19Q4wQ1LQ19Q1IQ1`p,3fmtfjO2Q3]O2O2O3S5YQ3EO3Q2YQ1CQ4tO2Q1SQ1CQ4tQ3aQ19Q4wO2S5ZO3S5[dS5\Q5[Q3MQ1CQ5ZQ1CQ1SQ1^g01^mS5]f0Q3aQ19Q1LQ19Q1IQ1`p,3fmtfmO2Q3]O2S5^O2O2S5_O2S5`Q3EO3i2O1zpB012Of1Q4tf0O6Q1SQ1^Q5]Q4tQ3aQ19Q5RO2O2S5aQ3EO3g01_JS5bQ1CQ5_Q1CQ1SQ1^Q5]Q4tf0O2S5cQ3EO3pB012Of0g01_fS5dQ5^Q1hQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1nO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S5eO2S5fg01`DQ5^O1S5gO6Q1SQ1^Q5]Q4tQ5fO2S5hQ3EO3Q1CQ1CQ1OQ1SQ1^Q5]f1f0O2S5iQ3EO3Q1Qf2f1O2pB1000S5jQ1Qf1f0O2Q1SQ1^Q5]f2f1O2S5kQ3EO3S5lpB1000Q5lQ1Qf3f2O2pB1000g01agf1f0O2f1n2001000000120000000i2P1mpB012Pi2Q1npB012QQ1CQ1CQ5jpB112PpB112Qf0Q4tQ5dQ1IQ1`p,3fmtfoO2Q3]O2Q5eO2S5mf1O3S5nQ1QQ4tQ5mO2Q1_Q1`p,3fmtfpO2S5oO1S5pQ1^Q5QQ1SQ1^Q1_Q1`p,3fmtfqO2S5qO1S5rf0O3Q1^Q1SQ1^Q1_Q1`p,3fmtfsO2S5sO1S5tf0O3Q1SQ1^f1Q1aO3i2R1EpB112Rf1Q1SQ1^Q1_Q1`p,3fmtfrO2S5uO1S5vQ3EO3g01bGQ1SQ1^Q3EQ1aO3g01bfQ1PQ5dQ1IQ5sQ3]O2S5wQ5eO2Q4tO2S5xQ1SQ1^Q1_Q1`p,3fmtftO2S5yO1Q3EO3pB1000Q1SQ1^Q5tQ3EO3Q1PQ5dQ1IQ5yQ3]O2Q5eO2Q4tO2pB1000g01cAS5zQ5sf>O2f0O4Q5xQ2OQ2NQ2VQ2Zf@O4Q2VQ2OQ2HQ2]Q2^fBO4Q2]Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2kQ2oQ2sQ2tQ2vQ2xQ2yQ2zp-0Q1CQ1[Q2{O1Q1DQ2{O1Q2|Q1CQ30Q1CO1f1Q2|Q1CQ30Q1CO1f1Q2|Q1CQ2}Q1Cf1O2S5{f1Q30Q1CO1O4O4O4Q32Q1CO1Q33Q34Q1CO1Q35Q1EQ1EQ36Q38Q34Q1CO1Q35Q1EQ1EQ36Q39Q1CQ3=Q1CQ1rO2S5|Q3<Q3:Q1CQ4tO2S5}O4Q3?O7Q1xQ1EO1Q33Q34Q1CO1Q35Q1EQ1EQ36Q38Q34Q1CO1Q35Q1EQ1EQ36Q39Q1CQ5}Q3@Q5|O4Q3?O7Q1xQ1EO1g01daS5~Q34Q1CO1Q35Q1EQ1EQ36f3O6O8O8Q3DQ3FpB212<pB212=pB212>pB012?i2S4__p1pB012Sp-0Q1CQ1Pf0Q4tO2S60Q1QQ4tf1O2f3pB1000pB1000pB112?pB112Sf0g01eEQ5dQ1IQ1`p,3fmtp+01@O2Q3]O2Q5eO2f;f?O4pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212RO2pB012RQ1SQ1^Q5vQ1aO3Q4JpB012Rn0112L00020100f0O1pB212RpB212LQ1SQ1^Q5pQ1aO3Q5bQ1DQ1CO1Q1Xp,3fmtfqO2Q1DQ1CO1Q1SQ1VQ1Wf0Q1MO2Q1YQ1UQ1ZQ1CQ1DQ1CO1fqfpO4O2S61O3i2T1lpB012TfbQ2:Q1CQ5qQ1Xp,3fmtQ1IfqQ1hQ14O1O2O2O3S62g01ebS63p,3fmtfqQ2OQ2NQ2VQ2Zf=O4Q2VQ2OQ2HQ2]Q2^f?O4Q2]Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2kQ2oQ2sQ2tQ2vQ2xQ2yQ2zQ3GQ3Jf0Q2\f|fnO3pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KQ1OQ1PQ1MfqO2S64Q1QfqQ2\O2O2eQ1OQ64Q1QfqQ1RO2O2eO3O6Q1SQ1VQ1WQ62Q1MO2Q1YQ1UQ1ZQ1CQ1DQ1CO1fpfoO4O2O3Q5bQ1VQ1WQ2:Q1CQ5uQ1Xp,3fmtQ1IfrQ1hQ14O1O2O2S65O3S66Q1MO2Q1VQ1SQ1Vf0Q1YQ1UQ1ZQ1CQ1DQ1CO1frfqO4O2S67O3i2U1opB012Uf0Q1YQ1UQ1ZQ1CQ1DQ1CO1Q1MQ66O4O2S68g01gGQ5uQ65Q1Mf1O4O6Q1SQ1VQ68Q61O3g01i1S69Q1VQ1DQ1CO1Q1VQ1@Q1UQ1DQ1CO1f0Q1TQ1CQ1DQ1CO1Q1DQ1CO1f0f0i2V1pn200112V00012012O12TQ2:Q1CQ5yQ1Xp,3fmtQ1IftQ1hQ14O1O2O2O3S6:n10112U00021012V00i2W1epB012WQ1YQ1UQ1ZQ1CQ1DQ1CO1Q1MQ2:Q1CQ5sQ1Xp,3fmtQ1IfsQ1hQ14O1O2O2O3S6;O4O2Q67f0O6Q1SQ1DQ1CO1Q6;fqO3Q69Q1VQ1CQ1VQ1@Q1UQ1Cf0Q1TQ1CQ1DQ1CO1Q1Cf0f1n200112V00012012O12TQ1Mn10112U00021012V00pB012WQ1YQ1UQ1ZQ1CQ1DQ1CO1Q1MQ6:O4O2Q1YQ1UQ1ZQ1CQ1DQ1CO1fsfrO4O2f1O6Q1SQ1CQ1MfsO3Q1SQ1CQ1MftO3Q1SQ1DQ1CO1Q2:Q1CQ1`p,3fmtfvO2Q1Xp,3fmtQ1IfvQ1hQ14O1O2O2O3ftO3Q5bQ1CQ1MQ1CQ1CQ1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1OQ1Pp+01Bf8O2Q1Qf8Q2\O2S6<O2Q1SQ1DQ1CO1p+01AQ1]O3Q1bQ1OQ1PQ1Mf<O2Q1Pf<Q1cO2O2Q1dQ1Hp+01GQ1eQ1fp+01bQ1gp,2gpp,2tpf;f:p+01_Q1kQ1pp+01^f9Q1qf8f7f6f5f4p+01Xp+01Wp+01Vp+01UQ1LQ19f=O2p+01Sp+01Rp+01Qp+01Pp+01Op+01Np+01Mp+01Lp+01KOOp+01JQ1wp+01IQ1yp+01HQ1zQ1HO1O7O3pB1000pB1000pB1000pB1000pB1120pB1121pB1122pB1123pB1124pB1125pB1126pB1127pB1128Q1dQ1HfzQ1eQ3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q5WQ1YQ1:p+01OO2S6=Q3uO4Q1YQ1:p+01SO2S6>Q3tQ1:Q3uQ5XQ3uO4S6?O4Q3yQ3tQ1:Q3tQ1:Q3uQ1YQ1:p+01KO2S6@Q3uO4S6AQ1YQ1:Q1LQ19Q1IQ1`p,3fmtfyO2Q3]O2O2O2Q3tQ1:Q3uQ3|Q3uO4S6BO4O4Q1YQ1:p+01VO2Q3tQ1:Q3tQ1:Q3tQ1:Q3uQ1YQ1:p+01MO2S6CQ3uO4S6DQ3~Q3tQ1:Q3uQ4nQ3uO4S6EO4Q1YQ1:p+01UO2S6FQ3tQ1:Q3tQ1:Q3uQ5SQ3uO4S6GQ53Q5VO4O4O4Q1yQ3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3uQ1YQ1:p+01NO2S6HQ3uO4Q47Q3tQ1:Q3uQ5<Q3uO4S6IO4Q49Q3tQ1:Q3tQ1:Q3uQ1YQ1:p+01JO2S6JQ3uO4S6KQ1YQ1:Q1LQ19Q1Ip,1AfyO2O2O2Q3tQ1:Q3uQ41Q3uO4S6LO4O4Q4<Q3tQ1:Q3tQ1:Q3tQ1:Q3uQ1YQ1:p+01LO2S6MQ3uO4S6NQ1YQ1:p+01RO2S6OQ3tQ1:Q3uQ4VQ3uO4S6PO4Q1YQ1:p+01TO2S6QQ3tQ1:Q4hQ1YQ1:p+01PO2S6RQ5TO4O4O4O4f}Q1wf|Q1yf{Q1zQ1HO1O7O3i2X2HKpB112Xi2Y1wpB012YQ1CQ1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1OQ1Pp+01Af8O2Q6<O2Q1SQ1DQ1CO1p+01@Q1]O3Q1bQ1OQ1PQ1MQ1MO2S6SQ1PQ1MQ1cO2O2S6TQ1dQ1Hp+01FQ1eQ1fp+01aQ1gp,2gpp,2tpf;f:p+01^Q1kQ1pp+01]f9Q1qf8f7f6f5f4p+01Wp+01Vp+01Up+01TQ1Np+01Rp+01Qp+01Pp+01Op+01Np+01Mp+01Lp+01Kp+01JOOp+01IQ1wp+01HQ1yp+01GQ1zQ1HO1O7O3pB1000pB1000pB1000pB1000pB1120pB1121pB1122pB1123pB1124pB1125pB1126pB1127pB1128g01iNS6UQ1HfyQ1eQ3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q5>Q6HQ3uO4Q6OQ6IO4Q3yQ3tQ1:Q6KQ1YQ1:Q1LQ19Q1IQ1`p,3fmtfxO2S6VQ3]O2O2S6WO2Q6LO4O4Q6FQ3tQ1:Q3tQ1:Q6NQ3~Q6PO4Q6QQ3tQ1:Q3tQ1:Q3uQ5UQ3uO4S6XQ53Q5TO4O4O4Q1yQ3tQ1:Q3tQ1:Q3tQ1:Q6DQ47Q6EO4Q49Q3tQ1:Q6GQ1YQ1:Q1LQ19Q1Ip,1AfxO2O2S6YO2Q5VO4O4Q4<Q3tQ1:Q3tQ1:Q6AQ1YQ1:p+01QO2Q6BO4Q6>Q3tQ1:Q4hQ6=Q5WO4O4O4O4f|Q1wf{Q1yfzQ1zQ1HO1O7S6ZQ1eQ1fp+01UQ1gp,2gpp,2tpp+01Tp+01Sp+01RQ1kQ1pp+01QQ6WQ6YQ4wp+01Op+01Np+01Mp+01Lp+01Kp+01Jp+01Ip+01HQ1Np+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}OOf|Q1wf{Q1yfzQ1zQ1HO1O7S6[Q2YQ1BQ6ZO2Q1SQ1BQ6ZQ6[O3ef0fxp+01Tp+01SQ6WQ4wp+01Op+01Np+01Mp+01LQ2OQ2NQ2VQ2ZfDO4S6\Q2VQ2OQ2HQ2]Q2^fFO4S6]Q2]Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2kQ2oQ2sQ2tQ2vQ2xQ2yQ2zp-0Q1CQ1CQ1[Q2{O1Q1DQ2{O1Q31Q32Q1CO1Q33Q34Q1CO1Q35Q1EQ1EQ36Q37Q34Q1CO1Q35Q1EQ1EQ36Q5~Q34Q1CO1Q35Q1EQ1EQ36f4O6Q3BO7Q1xQ1EO1Q37Q34Q1CO1Q35Q1EQ1EQ36Q38Q34Q1CO1Q35Q1EQ1EQ36Q39Q1CQ3>Q3<Q3>O4Q3?O7Q3BO7O8Q3DQ3FpB212<pB212=pB212>pB012?pB012@pB012Sp-0Q1CQ1CQ1Of2Q3HO2Q1OQ1Pf1f1O2Q3IO2pB1000pB112?pB112@pB112Sf0Q1PQ1Mp+01DO2Q2\p+01DfuO4pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KQ1OQ1PfxfxO2Q1QfxQ2\O2S6^O2S6_eQ6_eQ3MQ1DQ1CO1Q2:Q1CQ6VQ1Xp,3fmtQ1IfxQ1hQ14O1O2O2O3S6`Q1DQ1CO1Q1SQ1DQ1CO1fwf0O3pB012Tg01jcQ1DQ1CO1Q6`fvf1O4Q1Xp,3fmtfxO2Q63p,3fmtfxQ6\Q2VQ6]Q2]Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2kQ2oQ2sQ2tQ2vQ2xQ2yQ2zQ3GQ3Jf0Q2\p+01DfuO3pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KQ1OQ1PQ1MfxO2S6aQ6^O2eQ1OQ6aQ1QfxQ1RO2O2eO3O6f7Q6\Q2VQ6]Q2]Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2kQ2oQ2sQ2tQ2vQ2xQ2yQ2zQ1[Q2{O1Q1DQ2{O1Q30Q1CO1Q32Q1CO1Q37Q34Q1CO1Q35Q1EQ1EQ36Q38Q34Q1CO1Q35Q1EQ1EQ36Q39Q1CQ3;Q3<Q3;O4Q3?O7S6bQ38Q34Q1CO1Q35Q1EQ1EQ36Q39Q1CQ3;Q3<Q3:Q1CQ1oO2O4Q3?O7O7Q3DQ3FpB212<pB212=pB212>Q1OQ6SQ1PQ1MQ1oO2O2f0pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KQ6TeO=O6pB012Xfvf1ffO7i2Z3Es2pB012Zi2[2EwpB012[f0O1i2\1HpB212\f0O1pB212\i2]1GpB212]pB212]i2^2NDpB212^pB212NpB212\pB212NpB212NpB212\pB012NQ1SQ1^Q5YQ1aO3Q5\Q5[Q3MQ1CQ5ZQ1CQ1SQ1^Q5`Q1aO3pB012Of1Q4tf0O6Q1SQ1^Q5aQ1aO3Q5bQ1CQ5_Q1CQ1SQ1^Q5cQ1aO3pB012Of0Q5fQ5gO6Q1SQ1^Q5hQ1aO3Q1CQ1CQ1OQ1SQ1^Q5iQ1aO3Q1Pf1f2O2S6cpB1000S6dQ1Pf0f1O2Q1SQ1^Q5kQ1aO3S6epB1000Q6eQ1Pf2f3O2pB1000g01k?f1f0O2f1n2001000000120000000pB0129pB012:Q1CQ1CQ6dpB1129pB112:Q5nQ1PQ5mQ4tO2g01k_Q1PQ5dQ1IQ5oQ3]O2Q5eO2Q4tO2Q1SQ1^Q5rQ3EO3pB1000Q1SQ1^Q5pQ3EO3S6fQ1PQ5dQ1IQ5qQ3]O2Q5eO2Q4tO2pB1000Q5zQ5of;O2Q2OQ2NQ2VQ2Zf<O4Q2VQ2OQ2HQ2]Q2^f>O4Q2]Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2kQ2oQ2sQ2tQ2vQ2xQ2yQ2zQ1CQ1[Q2{O1Q1DQ2{O1Q5{Q32Q1CO1Q33Q34Q1CO1Q35Q1EQ1EQ36Q38Q34Q1CO1Q35Q1EQ1EQ36Q39Q1CQ3>Q3<Q5}O4Q3?O7S6gQ1xQ1EO1Q6gO8Q3DQ3FpB212<pB212=pB212>pB012?Q1CQ60Q1Pf1Q4tO2pB1000pB112?f0Q5dQ1IQ1`p,3fmtf{O2Q3]O2Q5eO2f;O2pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KO4Q6fQ3MQ1:Q3NQ1LQ19Q1Ip,1AfqO2S6hO2S6iQ4^O2Q1:Q1SQ1:f0Q1LQ19Q1Ip,1AfrO2O2S6jO3pB012LS6kQ3MQ1:Q1LQ19Q1IQ6hQ4^O2O2Q6kQ3MQ1CQ6hQ1CQ1SQ1:Q1LQ19f0O2Q6jO3pB012OQ2YQ1:Q6iO2Q1SQ1:Q6iQ6iO3eQ1IQ6hQ1MO2g01l:Q6hO1O6Q1LQ19Q1IQ3aQ19Q6iO2Q4^O2O2Q3bQ6hQ4^O2O6Q3cQ3dQ6iQ4aO3S6lQ3hQ6iQ3TQ4]O3O6Q1SQ1:Q6lQ6iQ1:eO3Q3iQ1HfsQ3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3zQ5UQ3uO4Q6MQ5TO4Q3yQ3tQ1:Q6PQ1YQ1:Q1LQ19Q1IQ5uQ3]O2O2O2Q4XO4O4S6mQ6=Q3tQ1:Q3tQ1:Q6IQ3~Q5>O4S6nQ6HQ3tQ1:Q6LQ53Q3}O4O4O4Q1yQ3tQ1:Q3tQ1:Q3tQ1:Q6?Q47Q5WO4Q49Q3tQ1:Q6BQ1YQ1:Q6jO2S6oQ46O4O4Q4<Q3tQ1:Q3tQ1:Q6EQ6@Q4qO4Q6CQ3tQ1:Q4hQ5SQ4=O4O4O4S6pO4fvQ5KfuQ1yftQ1zQ1HO1Q3UQ1>Q1hQ1;Q1;Q13Q13Q1;Q13Q13Q1;Q13Q1;Q1;Q13Q13Q3\O1O1O1O1O1O1S6qO1O1O1O1O1O1O1O1S6rQ3XQ1>Q6rO2O3S6sQ3pQ3dQ3UQ1=Q51Q3XQ1=Q1hQ6qO1O2O3Q3UQ1=Q1hQ3SO1S6tQ3XQ1=Q6tO2O3Q4]O4S6uQ3sQ1eQ3tQ1:Q3tQ1:Q6mQ6=Q3tQ1:Q6nQ6HQ3tQ1:Q6LQ6oQ3}O4O4O4Q1yQ6pO4S6vfvQ1LQ19Q1hQ13Q13Q13Q13Q13Q1;Q2AO1O1O1O1O1O1O1S6wO2S6xfuQ1yftQ1zQ1HO1O7Q2YQ4GQ1YQ1?Q6sO2S6yO2Q1SQ4GQ4IQ1HQ5KO2Q6yO3dQ4JQ1SQ1^Q4KQ6sO1Q1aO3dQ2YQ4NQ1YQ4MQ1ZQ4LQ1CQ6uQ3sO4O2S6zO2Q1SQ4NQ4PQ6sO1Q6zO3dQ4QQ1:Q1:Q4RQ1BQ1eQ3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q3tQ1:Q4=Q5SQ3uO4Q6CQ5VO4Q3yQ3tQ1:Q6EQ1YQ1:Q1LQ19Q5wO2S6{O2Q4qO4O4S6|Q6RQ3tQ1:Q3tQ1:Q6?Q3~Q5WO4S6}Q6=Q3tQ1:Q6BQ4TQ46O4O4O4Q1yQ3tQ1:Q3tQ1:Q3tQ1:Q6XQ47Q5TO4Q49Q3tQ1:Q6PQ1YQ1:Q1LQ19Q1Ip,1AfsO2O2S6~O2S70Q4XO4O4Q4<Q3tQ1:Q3tQ1:Q6IQ6MQ5>O4Q6HQ3tQ1:Q4hQ6JQ3}O4O4O4S71O4fwQ6xfvQ1yfuQ1zQ1HO1O7O2pB012MQ3cQ3dQ6jQ4aO3Q6jf0O5Q3iQ1HfsQ6vfvQ6xfuQ1yftQ1zQ1HO1Q3UQ1>Q1hQ1;Q1;Q1;Q1;Q13Q1;Q1;Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q21O1O1O1O1O1O1O1O1O1O1O1O1S72O1O1O1O1O1O1O1O1S73Q3XQ1>Q73O2O3S74g01l[Q3UQ1=Q1MQ3XQ1=Q1hQ72O1O2O3Q3UQ12Q1;Q13Q1<O1O1O1S75Q1hQ20O1S76Q3XQ75Q76O2O3S77O2S78Q3sQ1eQ6vfvQ1LQ19Q1hQ13Q13Q13Q1;Q1;Q13Q1;Q2@O1O1O1O1O1O1O1O1S79O2S7:fuQ1yftQ1zQ1HO1O7Q2YQ4GQ1YQ1?Q74O2S7;O2Q1SQ4GQ4IQ1HQ6xO2Q7;O3dQ4JQ1SQ1^Q4KQ74O1Q1aO3dQ2YQ4NQ1YQ4MQ1ZQ4LQ1CQ78Q3sO4O2S7<O2Q1SQ4NQ4PQ74O1Q7<O3dQ5OQ1:Q4RQ1BQ1eQ3tQ1:Q3tQ1:Q6|Q6RQ3tQ1:Q6}Q6=Q3tQ1:Q6BQ70Q46O4O4O4Q1yQ71O4S7=fwf0fvQ1yfuQ1zQ1HO1O7O2pB0129Q5PQ19Q6xQ3eQ75Q19Q77O3O3Q7:g01mGQ6wQ79Q75Q77Q2YQ1CQ79O2O5O4p+01PQ10Q6UQ1HftQ1eQ7=fwQ7:fvQ1yfuQ1zQ1HO1O7S7>Q1eQ1fp+01PQ1gp,2gpp,2tpp+01Op+01Np+01MQ1kQ1pp+01LQ6{Q6~Q6~p+01Jp+01Ip+01Hp+01Gp+01Fp+01Ep+01Dp+01CQ1Np+01Ap+01@f~f}f|f{fzfyfxOOfwQ7:fvQ1yfuQ1zQ1HO1O7S7?Q2YQ1BQ7>O2Q1SQ1BQ7>Q7?O3ef0p+01Pp+01Op+01Np+01Mp+01LQ6~p+01Jp+01Ip+01Hp+01Gp+01Fp+01Ep+01Dp+01Cp+01Ap+01@f~f}f|f{fzfyfxfwfvfuftfsQ1MfrfqfpfofnfmflfkfjfifaffQ2OQ2NQ2VQ2Zf?O4S7@Q2VQ2OQ2HQ2]Q2^fAO4S7AQ2]Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2kQ2oQ2sQ2tQ2vQ2xQ2yQ2zQ3GQ3Jf0Q2\f~fpO3pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KQ1OQ1PQ1MfsO2S7BQ1QfsQ2\O2O2eQ1OQ7BQ1QfsQ1RO2O2eQ7@Q2VQ7AQ2]Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2kQ2oQ2sQ2tQ2vQ2xQ2yQ2zQ1[Q2{O1Q1DQ2{O1Q30Q1CO1Q32Q1CO1Q6bQ3DQ3FpB212<pB212=pB212>Q6Sf0pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212Kf2fdfcQ1CQ1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1OQ1Qf|f8O2Q1\O2Q1SQ1DQ1CO1f{Q1]O3Q1bQ1OQ1PQ1Mf~O2Q1Pf~Q1cO2O2fof<f;f:f9f8f7f6f5f4Q2OQ2NQ2VQ2ZfLO4Q2VQ2OQ2HQ2]Q2^fNO4Q2]Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2kQ2oQ2sQ2tQ2vQ2xQ2yQ2zQ1CQ1CQ1CQ1[Q2{O1Q1DQ2{O1Q2|Q1CQ2~f1Q2}Q1Cf3O2O4Q32Q1CO1Q33Q34Q1CO1Q35Q1EQ1EQ36Q37Q34Q1CO1Q35Q1EQ1EQ36Q3BQ38Q34Q1CO1Q35Q1EQ1EQ36Q39Q1CQ3AQ3@Q3=Q1CQ1;Q14O1O2O4Q3?O7S7CO7Q1xQ1EO1Q37Q34Q1CO1Q35Q1EQ1EQ36Q38Q34Q1CO1Q35Q1EQ1EQ36Q39Q1CQ3>Q3<Q3AO4Q3?O7Q7CO7O8Q3DQ3FpB212<pB212=pB212>pB012?pB012@i2_4__x3pB012_Q1CQ1CQ1CQ1OQ3HQ3IO2Q1OQ6cQ1Qf2f3O2O2pB1000pB112?pB112@pB112_f0Q2\fGp+01Lf>O4pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KQ1OQ1Pp+01Af<O2Q1Qf<Q2\O2O2S7DeQ7Def2f1f0O=i2`2HwpB012`i2a3HndpB012ai2b3Hs2pB012bi2c3Hk2pB012ci2d3a7'pB012di2e3a6'pB012ei2f3a5'pB012fi2g3a4'pB012gi2h3a3'pB012hi2i3a1'pB012ii2j3t1'pB012ji2k3t0'pB012kpB0128O_O6i2l3NXLpB212lOBOBi2m3sfEpB212mi2n2DGpB212npB212NpB212\pB212NpB212NpB212\pB012Nn0112L01020101f0O1pB212NpB212LOBOBpB212mOBpB212mOBpB212mi2o3RG1pB212oQ1dQ1HfeQ1eQ1fp+01AQ1gp,2gpp,2tpp+01@f~f}Q1kQ1pf|Q1LQ19Q3LO2Q1LQ19Q1Ip,1AfdO2O2f{fzfyfxfwfvfuftfsfrfqfpfofnfmflfkfjfiOOfhQ2CfgQ1yffQ1zQ1HO1O7O3ei2p2LUpB212pi2q3LZBpB212qi2r4SSP2pB012ri2s4SSP1pB012sf1f0O2n2001000010121000000pB012\i2t3VAApB012tf1f0O2n2001000010121000000pB012\i2u2BYpB012uf1f0O2n2001000010121000000pB012\i2v2STpB012vf1f0O2n2011000010121000000pB012\i2w4FRhipB012wf1f0O2n2011000010121000000pB012\i2x2WMpB012xf1f0O2n2011000010121000000pB012\i2y2MUpB012yf1f0O2n2011000010121000000pB012\i2z2MIpB012zf1f0O2n2011000010121000000i2{3FI'pB212{pB012Xi2|2NEpB012|pB012]i2}3Hk1pB012}i2~3LOWpB012~i302FIpB0130i312_HpB2131i324j128pB0132i333ahipB0133i343alopB0134i353plppB0135i362plpB0136i372zapB0137i383s2spB0138i393pfxpB0139i3:2s2pB013:pB012Yi3;2k1pB013;i3<1QpB013<pB012Pi3=2fcpB013=i3>2FtpB013>i3?3x31pB013?i3@3x30pB013@i3A3x29pB013Ai3B3x28pB013Bi3C3x27pB013Ci3D3x26pB013Di3E3x25pB013Ei3F3x24pB013Fi3G3x23pB013Gi3H3x22pB013Hi3I3x21pB013Ii3J3x20pB013Ji3K3x19pB013Ki3L3x18pB013Li3M3x17pB013Mi3N3x16pB013Ni3O3x15pB013Oi3P3x14pB013Pi3Q3x13pB013Qi3R3x10pB013Ri3S2x7pB013Si3T2x6pB013Ti3U2x5pB013Ui3V2x1pB013Vg01nap,2Fpp,1Bp,2BSp,2rap,1qp,2gpp,2tpp,3s0ep,3s1ep,3s2ep,3s3ep,3s4ep,3s5ep,3s6ep,3s7ep,3s8ep,3s9ep,4s10ep,4s11ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nlap,3nltOOei3W3HWLpB013Wo").
Qed.
End PrintfCore.
