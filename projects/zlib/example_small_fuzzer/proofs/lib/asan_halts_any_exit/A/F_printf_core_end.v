(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/A/F_printf_core_end.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 6 of its 249 lines of code are new or changed and 12 lines of the source are left out. *)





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
Ltac2 kr_t_F_printf_core_end () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad1MC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A>F_printf_iface?sink_frame_stmtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common4POSTK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums8positive01C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common7ctx_allC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common4finvK47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common8lo_cellsK47Corelib4Init9Datatypes3nat02K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell05K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A>F_printf_iface4frm0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common3FokC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common1WC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common8hi_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6FX_lib2zbC45stdpp9bitvector;definitions7Z_to_bvK47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3mkRK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A9F_pop_arg7va_areaC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common9zb_lengthC47Corelib4Init9Datatypes6lengthI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Arr;u64s_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Arr4u64sC47Corelib4Init3Nat3mulC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01K4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState2MSK47Corelib4Init5Logic2eq01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C4ELinuxProcessSemantics5Riscv7Prelude4sextC45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_cong1C45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC47Corelib4Init5Logic6eq_indC46Stdlib4Bool4Bool=negb_true_iffC47Corelib4Init5Logic5proj1C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common6S_EXITC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec6evt_eqC46Stdlib4Bool4Bool>negb_false_iffC56Stdlib6ZArith6BinInt1Z6eqb_eqC47Corelib4Init5Logic9False_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ADF_printf_core_common5S_ENDC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec3evtC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6ImageA5asegsK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A9FX_Layout7got_sspC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A9FX_Layout9ssp_guardI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02I47Corelib7Numbers7BinNums1Z00K47Corelib4Init9Datatypes4bool01I47Corelib4Init9Datatypes3nat00C56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulK46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00K47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec;PrintfModel7INT_MAXK4ELinuxProcessSemantics5Riscv5Instr;branch_cond02I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C4ELinuxProcessSemantics5Riscv3Sem2w0I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init5Logic5False00".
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
ltac2:(KReplay.run1 (kr_t_F_printf_core_end ()) ["PrintfCore"] "p'0h01Kh11Hh22Hah34__x1h44__x2h54__x3h64__x4h71yh81zh91mh:1xh;3LU0h<4LZB0h=7__arithh>4__ffh?4__p1h@4__p2hA4__p3hB8__sat129hC8__sat130hD8__sat131hE8__sat132hF8__varmaphG5__withH4__x5hI4__x6hJ4__x7hK4cstrhL5cstr0hM5cstr1hN5cstr2hO1nhP3APChQ2BYhR3DIGhS2FIhT3FI'hU3FOKhV3FRMhW4FRhihX2FthY2HShZ2Hrh[3LOWh\2LUh]3LZBh^2MIh_2MUh`2NXha3PADhb4SSP1hc4SSP2hd2SThe3VAAhf2WMhg2_Hhh3ahihi3alohj3apvhk1bi001bhl4digshm2fchn4j128ho4l10nhp3padhq3pfxhr2plhs3plpht1rhu3s2shv2sthw2x1hx3x10hy3x11hz3x12h{3x13h|3x14h}3x15h~3x16i013x17i023x18i033x21i043x22i053x23i063x24i073x25i083x26i093x27i0:3x28i0;3x29i0<3x30i0=3x31i0>2x5i0?2x6i0@2x7i0A2zap%0p%1p&0p&1p;1p;2p;Lp;Jp;<p;3p;6p;>p;Op;4p;7p;9p;Qp;Bp;8p,2StR0p4p300R1p10000p4p710p8P1p1001Bp4p710p8P1g002hR1p4p710p8g004Ij14Tg004nj1cTg005Lj1tTg005oj16Tg006Tk20uTg007@j1yTg007bk109Tg008BmL0`Tg009fmJ07Tg00;Gj1fTg00;ej2FTg00<Bm<17Tg00=gj10Tg00>Fk20=Tg00?\k10<Tg00@<j3OTg00@\j1vTg00B2k10_Tg00CMk20\Tg00Dmj27Tg00EIR2j28Tg00Edk204Tg00G9k60TTg00HWj3jTg00Ilm>0PTg00KQk10OTg00Lbj25TP1lL>Tg00MHj1;Tg00MflODTg00O9k10BTg00O[k10tTg00Q8j3mTg00RQk10iTg00T7j2iTg00TWj39k103Tg00U1k10hTg00VJk10gTg00W\k20fTg00X3j2hTg00Xfj3gTg00YIk40eTg00Z5k10dTg00Zbj21Tg00[Dj43Tg00\1k308Tg00\^j1XTg00]<j7bTg00^Oj2JTg00^ik20^Tg00_kk10]Tg00`kk20[Tg00aKk40ZTg00akk10YTg00b\k20XTg00cdk30WTg00dOk306Tg00e4m90VTg00fSk40UTg00gnk205Tg00hXj2YTg00i5k60:Tg00iSR1j1ZTg00j3R3j2uTg00jPk20STg00k3k30RTg00kPj4nTg00l7j1oTg00l\k200Tg00mDj2qTg00m`j2~Tg00n=j3}Tg00naj2|Tg00oJj2sTg0106k10NTg010Tj2`Tg0112k10MTg011Pk10LTg012;k202Tg012^k30KTg013Aj4aTg013lj3{Tg014Ok319Tg0152k20JTg015Uk30HTg0168k216Tg016Zk215Tg017Fk314Tg017ek413Tg018Wk20ETg0191k20;Tg019Nk211Tg01:fk20}Tg01<Jk60DTg01<fk10|Tg01=Gk40CTg01=bj1kTg01>;k20{Tg01>\mQ0zTg01@?k60yTg01ATk10xTg01B6k20sTg01BVk20rTg01C5mB0qTg01DSmQ0vTg01F5k40wTg01GLk30pTg01Hak40@Tg01J4j4dTg01KKk40ATg01Lak30oTg01N3mB0nTg01NYm<0mTg01O>k30~Tg01Ogk410Tg01PEj7xTg01Pik70lTg01QMk712Tg01R1j8wTg01RUk60jTf0R4#4#4p=@%64#4p=N%44#4#4#4p=^g01S9R5f2R6f1R7P4H0wp=?%64#4#4#4p=l%04#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p>0k%04#0#0#0#0#0#0#0p>0c%04#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p=Sg01TOR8/74p=<B0p574p=]P5P6P7P4H0@p=_P5f3R9g01TmR:P6CdP5P7g01VFR;P4Cd'8p==P5f6R<f5R=f4R>H0AAm967/84'8p=C1874,86p=I%44#6p=P%64#6p=[%64#6#6#6p=\%44#4#4Tf1#;p=Mf7R?P<P=P>P9P6P7P4Fb60o5p=AP5P9P6P7H0@/84p=pP5P6P7P4H0Ap>0?P5P7P;P4Cdp=rAm=>9P5P6P:P7Cd/84'8p>0FP5P7P:P4Cdp>0>P<P=P>P9P6C3P7P4C3p=2P>P91167P4C3p=:P<P=P>P9P6P7P4C3C3p>0b%44Tf1#;p>0ag01WaR:g01XAS00794p=Gg01XaR@/J4p=Rg01Y?S0199:4p=HA9@74p=Qg01Y_RAPAPAP@P@P@g01Z>P1P1P1P3g01Z^P=P>P9P6P7P4NB0np>0QPAP@P4P1P7P6P9P>P=P<P?f8S02N<0mp>011|@4p=KB0~@74p=BP@P6P7P4H10p=U20J@4p=VP@P7g01[AR1P4Cap=W202@4p=TP6g01[hR3g01\GRBPBg01\gRCP@P7P1P4Cag01]GR1Fxp=EP6P3PBPBPCP7P4K0lp=eP6P3PBPBPCP7P4K12p>0IP7P3PBPBPCP4P1Fxp>18P>P3PBPBPCP9P3PBPBPCP6P1FxP7P4Gwp=LP<P3PBPBPCP=P>P9P3PBPBPCP6P7P4GwGwp>0GP7P3PBPBPCP4J0jp=zg01]gS03#4S04#4S05#4S06#@R3#4S07#cR1#tRDQ04#6S08#cS0900uD%c3S0:#tS0;Q06#c#tS0<#y\DQ0<$09S0=Q0=Q0=p,2raR3p,1qREp,2gpRFp,2tpRGp,3s0eRHp,3s1eRIp,3s2eRJp,3s3eRKp,3s4eRLp,3s5eRMp,3s6eRNp,3s7eROp,3s8eRPp,3s9eRQp,4s10eRRp,4s11eRSp,1FRTp,3fc0S0>p,2m0RUp,2loRVp,6canaryRWp,1ARXp,3fmtRYp,2APRZp,2VAR[p,5slotsR\p,3nlaS0?p,3nltS0@NL0`PBp,2FpR]p,1BR^p,2BSR_P3PEPHPIPJPKPLPMPNPOPPPQPRPSPUPVPWPXPYPZP[P\f?NJ07f@Q06#N#^#f,FER`PZQ0?Q0@f=f<f;S0Af:S0Bf9S0CQ02P?P<P=N<173?fAQ03#6S0D#4S0E#@S0F#l#f,FEg01^LRag01_bS0G#0S0H#0S0I#0S0J#0S0K#0S0L#0S0M#0S0N#0S0O$0kRb00==&0<aRc3O3?fBRdQ08#6Re#6S0P#^#f,FE&0cb#S#S#S#S#S#S#S00===Oac3?p,4SINKRbfCPdO2fD%v<=Oac7?ZfF$0_fHRd-0\TfERf#<g01`A,7f'8Q02P]P^P_P3PEPHPIPJPKPLPMPNPOPPPQPRPSPUPVPWPXPYPZP[P\PdNJ07P2fIRf-045P]P^P_PEPVPZJ0TRg?jUf1]UfQ0D#6S0Q#4S0R#4#@#f,FERhP3PHPIPJPKPLPMPNPOPPPQPRPSPWN>0PRi5?fA_fV`PfPX&0OYRjPfP[P\Pf151;#v=OacR;Pf%vW=OacRcC=FC3I3IP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPdPfML>fdRf151`RaPFPGfcRkfbS0SfaRlQ05#6#P#;,51RmQ0Q#6#[S0T#6#\#\#\#\#\#\#;,51Rnf`Rof_S0Uf^S0Vf]Rpf\Rqf[S0WfZS0XfYRrfXRs151d151]RdfWS0YfVS0ZfURtfTRufSRvfRS0[fQRwfPRxfOS0\fNS0]fMRyMODfLRz%@e#P#@S0^#4#l#NS0_R TP g004Ig004Ig005og004Ig004Ig005og004Ig004Ig004Ig005og004Ig005og005og004Ig004Ig004Ig005og005og004Ig01]gO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg004Ig004Ig004Ig005og004Ig005og005og004Ig004Ig005og004Ig005og005og004Ig004Ig004Ig005og005og004Ig01]gO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2MS0`,51RefKR{&0BDR|fJ&0t5R}GAQ0C2045{AjgUz1]UzA?zhiA_zV`PzPXPjPzP[P\PzP;PzPcC=FC3I3IP2AjgUy1]UyA?yhiPyPVP`PyPXPjPyP[P\PyP;PyPcC=FCCp3IP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPzPyML>fhRyPaPFPGfgR{ffS0afeR~PmPnPfPkQ0SPlPoQ0UQ0VPpPq151zPdQ0WQ0XPrPsQ0YQ0ZPtPuPvQ0[PwMODPxPeQ0\P|Q0]P}GAP4Q0\9jgU1]UxA?xhiPxPVP`PxPXPjPxP[P\PxP;PxPcC=FCCp3IP21]UwA?whiA_wV`PwPXPjPwP[P\PwP;PwPcC=FC3IP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPxPwML>flRwPaPFPGfkS0\fjRgfiRzPmPnPyP{Q0aP~PfPkQ0SPlPo151xPdQ0UQ0VPpPqQ0WQ0XPrPsQ0YQ0ZPtMODPuPePvP|Q0[P}GAP41]UvA?uhiA_uV`PuPXPjPuP[P\PuP;PuPcC=FC3IP2A?thiPtPVP`PtPXPjPtP[P\PtP;PtPcC=FCCpP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPuPtML>fpRtPaPFPGfoS0[fnRvfmRxPmPnPwQ0\PgPzPyP{Q0aP~Pf151uPdPkQ0SPlPoQ0UQ0VPpPqQ0WQ0XPrMODPsPeQ0YP|Q0ZP}GAP4Q0Y??hiPsPVP`PsPXPjPsP[P\PsP;PsPcC=FCCpP2A_rV`PrPXPjPrP[P\PrP;PrPcC=FCP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPsPrML>ftRrPaPFPGfsRifrRhfqS0YPmPnPtQ0[PvPxPwQ0\PgPzPy151sPdP{Q0aP~PfPkQ0SPlPoQ0UQ0VPpMODPqPeQ0WP|Q0XP}GAP4Q0W?_V`PqPXPjPqP[P\PqP;PqPcC=FCP2B0?pXjPpP[P\PpP;1rpcJ0FP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPqPpML>fxS0WPaPFPGfwS0XfvR`fuRsPmPnPrPiPhQ0YPtQ0[PvPxPw151qPdQ0\PgPzPyP{Q0aP~PfPkQ0SPlMODPoPeQ0UP|Q0VP}GAP4Q0U@0?XjPoP[P\PoP;1rocJ0FP2Aml[\PlP;PlPcC=P0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPoPlML>f|S0ZPaPFPGf{S0]fzS0bfyS0cPmPnQ0WQ0XP`PsPrPiPhQ0YPt151oPdQ0[PvPxPwQ0\PgPzPyP{Q0aP~MODPfPePkP|Q0SP}GAP4Amk[\PfP;PfPcC=P220>~;1r~cP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPfP~ML>p+01AS0dPaPFPGp+01@S0ef~S0ff}S0gPmPnQ0ZQ0]Q0bQ0cQ0WQ0XP`PsPr151fPdPiPhQ0YPtQ0[PvPxPwQ0\PgPzMODPyPeP{P|Q0aP}GAP420>{;1ryc&0iYQ0</ijS0a1i@YS0h59AS0i&0h\Q0<&0g\'iRjQ0O1iD\S0<+0fS0j59AS0kP5P0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPzPgML>S0lp+01FS0mPaPFPGp+01ES0np+01DS0op+01CS0pPmPnp+01BS0qQ0dQ0eQ0fQ0gQ0ZQ0]Q0bQ0c151zS0rPdQ0WQ0XP`PsPrPiPhQ0YPtQ0[PvMODS0sPxPePwP|Q0\P}Q0:Q08#4S0t#4Rc#4S0u#4#@R;#6#P#@R~#4#P#[#@#P#l#[#;RuQ0:/hu3gRug01a_Q09%;cQ09%;~'h3gQ09Q09%;;'h7g8Q0E#6#cR;Q0t#[R TP g004Ig004Ig004Ig005og005og004Ig005og004Ig01]gO1O1O1O1O1O1O1O1M2MR~1h;~3gS09H0eS0:Q05#;S05PDPDPDPDPDPD&0dDR~11DvP~Q0Z,1DS0vP~F2Q0p,1DS0wPDP~PDP`P~D:S0x11DFS0yPDPDP~Q0r,1DP~Q0d,1DS0rPDP~PDPhP~D:S0zF2F2Q0m,1DS0{PDPDPDP~PDQ0bP~D:S0|11DnS0}PDP~PDPrP~D:S0~Q0n,1DS10PDPDP~PDQ0WP~D:S11Q0f,1DS12PDP~11DtP~K0bS13F2P|PDPDPDPDP~PDQ0]P~D:S1411DmS15PDP~PDPsP~D:S16C311DGS17PDPDP~PDPdP~D:S18Q0e,1DS19PDP~PDQ0YP~D:S1:C311DaS1;PDPDPDP~PDQ0cP~D:S1<Q0q,1DS1=PDP~PDPiP~D:S1>Q0o,1DS1?PDPDP~PDQ0XP~D:S1@Q0g,1DS1APDP~PDQ0[P~D:S1BC3F2F2F2PxP:PD1518S1C:081d#XRcQ0^#6#@#[#PR TP g004Ig004Ig005og005og005og005og005og004Ig005og005og004Ig005og005og004Ig004Ig004Ig005og005og004Ig01]gO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg004Ig004Ig004Ig004Ig004Ig004Ig005og005og005og005og004Ig005og005og004Ig004Ig004Ig005og005og004Ig01]gO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2MS0^,51S1DQ0_#NR TP g004Ig004Ig004Ig005og004Ig005og004Ig004Ig004Ig005og004Ig005og005og004Ig004Ig004Ig005og005og004Ig01]gO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg004Ig004Ig005og005og004Ig005og005og004Ig004Ig005og004Ig005og005og004Ig004Ig004Ig005og005og004Ig01]gO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1N20aS0_,51S1En0100000020000S1FPwP|Q0\P}FbQ0;#yS1GQ0;/1uS0;'JQ1G20^5eQ0;39dQ00,J:&0]u#Gdg01bQS0000[@S0;#yS1GQ0;Q00P@Q0:Q05H0Z'1S0;'JQ1G&0YuQ0;39dg01c=S0;PDPDPDPDPDQ1BQ1AP~C3Q1?Q1@Q0yPDPDP~151g,1DP~Q1=Q1>F2F2p+01GS1B,1DS1GPDPDQ14Q0}Q16Q0{PDQ1<Q19Q1:C3F2P|PDPDPDPDP~Q0vP~C3S0vQ15Q0xC3Q17PDQ18Q0rQ0zC3Q1;PDPDQ0|Q0wQ0~Q10Q13F2F2F2PvP4PxP|PwP}Fb+0XX7DP:PDg01dD:081d#XQ09:0W;1:061eQ05,51:061en0100000020000Q1FPcQ0`Q0^Q0_Q05P;Q09Q0^#RQ0_#RN90VH0UPcP:1J:4A9:c4R;P:P0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPxPvML>PDPDPDPDPDQ0zQ0rP~C3Q1GQ0|Q0yPDPDP~151x,1DP~Q10Q0xF2F2p+01JS0x,1DS0zPDPDPDP~Q12P~C3S12Q0}Q11p+01IS0_,1DS0^PDQ0vQ0wQ0~C3F2P|PDPDPDPDP~Q19P~C3S19Q15Q1<C3Q17PDQ18Q1?Q16C3Q1;PDPDPDP~Q1AP~C3S1AQ0{Q1@p+01HS16,1DS0~PDQ14Q1=Q1>C3F2F2F2Q0YP:PDP7Q1DQ1En0100000020000PtP|Q0[P}GA^0;P7%Hc1J@8Q1C-051S1C99@8S1>dS09Q1>P@Q1C2051dS05/Y4#XS0`#HX8@P7P8P4J0:Q05/Y8#XS1F#HP@Q051Y48#XS13#HX8@P4P]Q0k%ZjS1:Q06#;R;Q0<#ZS06'uRu'QS0:&03AS00&03@S1H%Z7%Z4'QA9A7420S7440RX7AX:AS1IPjQ1:Q1:#RQ0jPuQ0OP;%R;Q0<Q06Q06#RJ0QN901S0jP=CnQ0:Q0iQ0a#ZRuQ0h#ZRA'QS1JQ00Q1HQ1IQ0aPu%RuQ0hPA%RAN901S1IP?CnQ1J%ojS1HQ1:#<S00Q0h#oS0h%<AS1KQ0<#oS0<Q06#<S1LQ0a#oS0a%<uS1MQ04#;RuQ0T#;RA+00S0T1q8uS1N%<A1~uAS1O,q8[[S1P%<uS1Qg01diRjA}uA7UW2S1RQ1QQ1O#<\j]2S1OQ07#;RA-00uS07Q1N%<A1~uAS1S,q8[[S1NQ1QA}uA7VjW2S1TQ1QQ1S#<\j]2S1Qg01eERjQ0L#KQ0K#KS0KQ0I#KQ0H#KQ0G,|@RA'B'BS0G'B'Bg01f1S0H'sQ0O#KQ0N#KQ0M#KQ0J#KS0J/BA'B'B'BQ0H's&0<jS0M5Oj3O&09jS0N&0N@S0O1`@<1`@?7U>7U6Q0O1`@=7U97U7&0M@S0I&0L@RAPA202@8S0LQ0R#VS1U'W&0BBRBPAPAP@Q1Ug01f]S1U%T;S1VQ0t#V60K@S0tCaPBPAPAQ0Q#VS0QQ0t5{@%Tu>19@1S0t'WPBPAPAQ0D#VS0DQ0E#VS0E'WPBPAQ0P#[S0P#P#N#N#P#NR TP g004Ig004Ig004Ig004Ig005og005og004Ig004Ig004Ig005og005og004Ig005og005og005og005og005og005og004Ig01]gO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg004Ig004Ig004Ig004Ig005og005og005og004Ig004Ig005og005og004Ig005og005og005og005og005og005og004Ig01]gO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2MS1W#TS1XQ03-0J@Ru5EAQ0R#6R TP g004Ig004Ig004Ig005og004Ig005og005og01]gO1O1O1O1O1O1O1M2MS0R#T9{@uS03Q0F#@#N#^#^R TP g004Ig004Ig004Ig004Ig004Ig004Ig004Ig004Ig005og004Ig004Ig005og005og004Ig004Ig004Ig004Ig004Ig005og01]gO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg004Ig004Ig004Ig004Ig004Ig004Ig005og004Ig005og004Ig004Ig005og005og004Ig004Ig004Ig004Ig004Ig005og01]gO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2MS0F#T5EA5eAQ0EQ1V5{@S1V=EAuQ03Q0Q5EA5eA60IAPBPAQ0P#6#@#N#^#^R TP g004Ig004Ig004Ig004Ig004Ig004Ig004Ig004Ig004Ig004Ig004Ig004Ig005og004Ig004Ig005og005og005og005og005og005og004Ig01]gO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg004Ig004Ig004Ig004Ig004Ig004Ig004Ig004Ig004Ig004Ig004Ig004Ig005og004Ig004Ig005og005og004Ig004Ig004Ig004Ig005og01]gO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2MS0P#TS03Q04#VS045EAPBPAPAQ04Q0DQ0u#lR TP g004Ig004Ig004Ig004Ig004Ig004Ig005og004Ig004Ig004Ig005og004Ig01]gO1O1O1O1O1O1O1O1O1O1O1O1M2MS0u#TS0Q60H@'WPBQ0L=EAuP@Pug01gDQ0tCa-18A5eADLK0GDLDLDLDL216ACS0tP4P6Q01,J:21546#HdB14@87H13S01b>bFbGX3@X4@X5@X6@XH@XI@XJ@%<<1u;<,Q?1u;?,F<Q1S'717=<Q1W/7>S1WQ0R,F>R:Q0F'7'81F?;/7>Q02,7:'8+0EQ0P/7<Q02Q0u+0;,7?%<?Q1S,q?'8[[[[[[[^3@^4@^5@^6@^H@^I@^J@P4Q1:Q06P[PZPEPVP]Q02Q0Bp,4VAHIp,3HAPS0Bp,5SEP_FS06p,3GLOS1:p,2LOS1SO>b=bBbCbDbEbNbMbLbKb<b;-11]-0}]S0DJ0D1Y]8R:#XS1Y#HRC%G:S1Z\CQ1ZPC[&0|:P4H0CQ1ZP21Y74S1Z#G1Q67S1[#k[S1\1Q74S1]#k1Y67S1^#GRC[1Q96S1_#k\C20{74P7n2001000000120000000X7@X:@Q1\^7@^:@P4P]P8P7O3S1\A9@]8S1`#kp,7HS_EXITP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTQ0>PUPVPWPXPYPZP[P\Q0?Q0@NQ0zP5P0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPiPrML>PDPDPDPDPDQ11Q1GP~C3p+01MS1a,1DS1bPDP~Q0rP~C3S0rQ0yPDPDP~151iS1c,1DP~p+01KS1d,1DS1eQ0vF2F2p+01PS1f,1DPDPDPDP~Q10P~C3S10Q0}Q12p+01OS1g,1DS1hPDPDP~Q0wP~C3S0wQ0^Q0|C3F2P|PDPDPDPDP~Q0{P~Q15Q19F2Q17PDQ18Q0zQ14C3Q1;PDPDPDP~Q1?P~C3S1?p+01LS1i,1DS1jQ1Ap+01NR5,1DS1kPDPDP~Q1=P~Q0~Q1<F2S1<F2F2F2Q0XQ1DP`P|PsP}FbRCQ1fPaPFPGQ1gP5Q1aPmPnQ1iQ1dQ0xQ0_Q16Q1BQ0mQ0nQ0oQ1cPdQ0pQ0qQ0dQ0eQ0fQ0gQ0ZQ0]Q0bQ0cQ0WMODQ0XQ1DP`P|PsP}FbRaQ0;/JCQ0;?9CaeP4Q1fQ1gP5Q1aPmPnQ1iQ1dQ0xQ0_Q16Q1BQ0mQ0nQ0oPdQ0pQ0qQ0dQ0eQ0fQ0gQ0ZQ0]Q0bQ0cQ0WQ0XP`PsPrPiPhQ0YPtQ0[PvPxPwQ0\PgPzPyP{PqPfPkQ0SPlPoQ0UQ0VPpOeJ0yb`b0b1b0b0b0b1W0%GcQ09Q1>P@Q1CQ0`#GX8@P7P8P4J0:Q1F#GP@Q05Q13#GX8@P4P]Q0DJ0DQ1Y#GRc%H:Rp\cPc\p&0x:P4H0CPpP2Q1Z#HQ1[[R2Q1]Q1^#HRp[Q1_\p20s74P7n2001000000120000000X9@XO@P2^9@^O@Q1\Q1`P0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPZPhPiML>PDPDPDPDPDQ1@Q0{P~C3Q1jQ19Q0yPDPDP~151h,1DP~Q0zQ14F2F2Q1hPDPDQ1?Q0}Q1AQ1kQ1<F2P|PDPDPDQ10Q15Q12C3Q17PDQ18Q0^Q0|C3Q1;PDPDQ0wQ1eQ0vQ1bPDQ0rQ1GQ11C3F2F2F2P`Q1EPsP|PrP}GAQ0kQ0:Q0jQ0CCnQ0:Q0iQ1JQ1IQ0ACnQ1JQ1HQ00Q0hQ1KQ0<Q1LQ0aQ1MQ0TQ1PQ1RQ1OQ07Q1NQ1TQ1Qp-0RrQ0KQ0JQ0G'B'BQ0H'sQ0M5OjQ0NQ0O1`@>7U61`@9Q0O7U>7U7Q0IPAPAP@Q08#VRjQ1UQ0LCaPBPAPAQ04Q0E'WPBPAQ1X=EAj1zA<5eAQ1V=EAj1zA?5eA60IAPBPAQ03=EAuPBPAPAQ04Q0Q60H@,WuPBQ02,zADLK0GDLDLQ0tQ01b>bFbGX3@X4@X5@X6@X?rX@rWAA9@68176>Q1W/8<1F=;/7>/8?+0EQ0P/79Q0u-0;=,7>Q0A[[[[[^3@^4@^5@^6@^?r^@r^ArP4g01gkQ0R,F]Rr/7[Q0F,7rPZP]PEPVQ0AQ0BQ06Q1:Q1SO<b=bBbCbDbEbNbMbLbKb<b;+0rb0b1b0b0b0b1W0n0110001020101P4O1b0bkNB0qQ0lQ0sPxPePwP|Q0\P}GAeb\b]WcWbP7P4O2n2001000010121000000W1WeP7P4O2n2001000010121000000W1WQP7P4O2n2001000010121000000W1WdP7P4O2n2001000010121000000W1WWP7P4O2n2001000010121000000W1WfP7P4O2n2001000010121000000W1W_P7P4O2n2001000010121000000W1W^P7P4O2n2001000010121000000bTWZWUWVWPWYWaWRW[WSbgXjDWpWlWnXhDXiDXoDXsDXrDZ0ADXuDXqDXt@Xv0W9WmWXZ0=DZ0<DZ0;DZ0:DZ09DZ08DZ07DZ06DZ05DZ04DZ03DZ02DZ01DX~DX}DX|DX{DXzDXyDXxDZ0@DZ0?DZ0>DWwP0P]P^P_PbP3PEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTQ0>PUPVPWPXPYPZP[P\Q0?Q0@NQ0veo"). Qed.
End PrintfCore.
