(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/A/F_vfprintf_stdout.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 2 of its 333 lines of code are new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)




From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import SFModel Arr SysStep ImageA FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Monad PrintfModel PrintfFormats Stdio.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import FX_lib F_memset F_memcpy F_fwritex F_pop_arg F_printf_iface F_printf_core F_towrite F_pkit R_m2s I_consts F_achk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Printf_pieces.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import Printf_stdio_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_vfprintf_stdout () := "I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4prod00I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio9so_activeK47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6ImageA5asegsK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A9FX_Layout:file_cellsC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Prelim7zlengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio6so_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio8so_firstC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio9so_lbf_nlC56Stdlib6ZArith6BinInt1Z4landC45stdpp9bitvector;definitions;bv_unsignedK47Corelib7Numbers7BinNums1Z01K47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell05K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K47Corelib4Init9Datatypes4list01C47Corelib5Lists7ListDef6firstnC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio8to_bytesC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5wmonoI47Corelib5Lists7ListDef6Forall00I47Corelib4Init5Logic2or00C47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes3fstK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5FrameBrw_cells_transportC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6F_pkitDForall_disjoint_fromC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells:cells_sizeI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00K46Stdlib9micromega7EnvRing5PExpr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A>F_printf_iface?sink_frame_stmt".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_begin_rw sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call asegs m mm MU WM end end.
Import ListNotations.
Import ITree.Exc.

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
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= clear_big; lia3.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
Ltac ienter := lazymatch goal with |- Monad.implM _ _ _ _ _ => unfold Monad.implM; apply impl_from_evt | |- ITree.impl _ _ _ _ _ => apply impl_from_evt | _ => idtac end.
Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
               lazymatch goal with |- ITree.impl _ _ (?c ?s) (epost (fun p => ?Q (fst p) (snd p))) ?ms => change (Monad.implM asegs c s Q ms) | _ => idtac end.

Section StdoutSinkProofs.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Let SINK := SINK_stdout (St:=St) get_so.

  Lemma stdout_sink_frame : sink_frame_stmt RSTDOUT RSTDOUT_BUF 1024 SINK.
  Proof using get_so.
    ltac2:(KReplay.run1 (kr_t_F_vfprintf_stdout ()) [] "p%1p%2p%3p'2g0000S10g000Pg0010S11Q11O2S12O1g001NS13g0021S14g002OS15Q15Q15Q15Q15Q15g0034S16O1O1O1S17O1O1O1S18O1S19O1S1:g003YQ13Q14Q17O1O1S1;O1pB1000S1<Q1<p,2Stp,4SINKf2f0O2g004;S1=g004VS1>g0050S1?g005PS1@p,6get_sof1O1O1g006jS1AO3g007JS1BQ1:Q1:Q1BQ1:Q1:Q1BQ10Q1;O1S1CQ1CQ1BQ1CQ1CQ1=g007dS1Dg009;S1Ef7g00:QS1FQ15Q15Q15Q15Q15g00:oS1GQ15Q1GQ1GQ15Q15Q1GQ1GQ1GQ1GQ1GQ1GQ1GQ15Q16O1O1S1HO1S1IO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1Jg00;TS1Kf3g00=0S1LQ1FQ15Q15Q15Q1GQ15Q1GQ1GQ1GQ1GQ15Q15Q1GQ1GQ1GQ1GQ15Q1GQ15Q15Q15Q15Q1GQ16O1O1S1MO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1NQ1FQ15Q15Q15Q15Q18O1O1O1O1O1S1OO2S1PQ1LQ1Ng00=MS1QQ11g00>fS1Rp,6get_sof5O1O1S1SO2S1TO2Q1NQ1?Q11g00@=S1Up,6get_sof5O1O1Q1FQ15Q15Q1GQ15Q1GQ1GQ1GQ1GQ15Q1GQ15Q1GQ15Q15Q15Q15Q1IO1O1O1O1S1VO1O1O1O1O1O1O1O1O1O1O1O1O1S1WQ1FQ15Q15Q15Q15Q1GQ1GQ1GQ1GQ15Q15Q15Q15Q1VO1O1O1O1O1O1O1O1O1O1O1O1O1S1Xn0100000020000Q1NQ1OQ1FQ16O1f2Q1?Q11g00AVS1Yp,6get_sof5O1O1Q1FQ15Q1HO1O1S1ZQ1FQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ16O1O1S1[O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1\n0100000020001f1O;O4Q1=Q1>Q11g00C0S1]g00CNS1^Q19f3O2Q1FQ15Q15Q15Q1GQ1MO1O1O1O1O1S1_O2g00D8S1`O3S1aQ1=Q1DQ1Ef7Q1Ng00DVS1bg00E6S1cg00FLS1dg00GbS1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eg00HAO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1fO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1gf0O2g00H`S1hQ1cO1O3S1iO4Q1=Q1>Q1Cg00I@S1jQ1;g00I_S1kQ11Q1SO2f0O3g00J?S1lQ1SO1O3g00KXS1mQ1TQ1OO2O2O2O2O2i208bufbytespB0120O2i214tailpB0121O2i224modepB0122O2i235flagspB0123O2g00L4S1nf5f4f3O3g00MIS1oQ1Ef5f4O3g00N^S1pQ12Q12g00O?S1qQ1mg00OYQ11Q11f0O3S1rQ1JO2Q1mQ1LQ1JQ1FQ15Q15Q15Q1GQ15Q1[O1O1O1O1O1O1S1sO2S1tg00P6Q11Q11f0O3S1uO2O2i242ivpB0124S1vf7O3Q1pQ12Q12Q1qQ1mQ1rQ1NO2Q1mQ1PQ1uO2O2pB0124S1wf8O3p,4SINKf7f6O2pB1000pB1000pB1000pB1000f0Q1>Q1?Q1@p,6get_sof3O1O1Q1AO3Q1BQ1:Q1:Q1BQ1:Q1:Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef:Q1JQ1Kf3Q1PQ1LQ1NQ1QQ11Q1Rp,6get_sof8O1O1S1xO2S1yO2Q1NQ1?Q11Q1Up,6get_sof8O1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1f2Q1?Q11Q1Yp,6get_sof8O1O1Q1ZQ1\n0100000020001f1O;O4Q1=Q1aQ1=Q1DQ1Ef:Q1NQ1iO4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q1xO2f0O3Q1lQ1xO1O3Q1mQ1yQ1OO2O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2Q1BQ1:Q1:Q1BQ1:Q1:Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef;Q1JQ1Kf3Q1PQ1LQ1NQ1QQ11Q1Rp,6get_sof9O1O1S1zO2S1{O2Q1NQ1?Q11Q1Up,6get_sof9O1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1f2Q1?Q11Q1Yp,6get_sof9O1O1Q1ZQ1\n0100000020001f1O;O4Q1=Q1aQ1=Q1DQ1Ef;Q1NQ1iO4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q1zO2f0O3Q1lQ1zO1O3Q1mQ1{Q1OO2O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q1nf9f8f7O3Q1oQ1Ef9f8O3Q1pQ12Q1vf;O3Q1pQ12Q1wf<O3p,4SINKf;f:O2pB1000pB1000pB1000pB1000f0Q1:Q1BQ1:Q1:Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef=Q1JQ1Kf3Q1PQ1LQ1NQ1QQ11Q1Rp,6get_sof;O1O1S1|O2S1}O2Q1NQ1?Q11Q1Up,6get_sof;O1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1f2Q1?Q11Q1Yp,6get_sof;O1O1Q1ZQ1\n0100000020001f1O;O4Q1=Q1aQ1=Q1DQ1Ef=Q1NQ1iO4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q1|O2f0O3Q1lQ1|O1O3Q1mQ1}Q1OO2O2O2O2O2pB0120O2pB0121O2pB0122O2Q1BQ1:Q1:Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef>Q1JQ1Kf4Q1PQ1LQ1NQ1QQ11Q1Rp,6get_sof<O1O1S1~O2S20O2Q1NQ1?Q11Q1Up,6get_sof<O1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1f2Q1?Q11Q1Yp,6get_sof<O1O1Q1ZQ1\n0100000020001f1O;O4Q1=Q1>Q11Q1]Q1^Q19f4O2Q1_O2Q1`O3Q1=Q1DQ1Ef>Q1NQ1iO4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q1~O2f0O3Q1lQ1~O1O3Q1mQ20Q1OO2O2O2O2O2pB0120O2pB0121O2pB0122Q1nf=f<f;O3Q1oQ1Ef=f<O3Q1pQ12Q1vf?O3Q1pQ12Q1wf@O3p,4SINKf?f>O2pB1000pB1000pB1000pB1000f0Q1:Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef@Q1JQ1Kf6Q1PQ1LQ1NQ1QQ11Q1Rp,6get_sof>O1O1S21O2S22O2Q1NQ1?Q11Q1Up,6get_sof>O1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1f2Q1?Q11Q1Yp,6get_sof>O1O1Q1ZQ1\n0100000020001f1O;O4Q1=Q1>Q11Q1]Q1^Q19f6O2Q1_O2Q1`O3Q1=Q1DQ1Ef@Q1NQ1iO4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q21O2f0O3Q1lQ21O1O3Q1mQ22Q1OO2O2O2O2O2pB0120O2pB0121O2Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1EfAQ1JQ1Kf7Q1PQ1LQ1NQ1QQ11Q1Rp,6get_sof?O1O1S23O2S24O2Q1NQ1?Q11Q1Up,6get_sof?O1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1f3Q1?Q11Q1Yp,6get_sof?O1O1Q1ZQ1\n0100000020001f1O;O4Q1=Q1>Q11Q1]Q1^Q19f7O2Q1_O2Q1`O3Q1=Q1DQ1EfAQ1NQ1iO4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q23O2f0O3Q1lQ23O1O3Q1mQ24Q1OO2O2O2O2O2pB0120O2pB0121Q1nfAf@f?O3Q1oQ1EfAf@O3Q1pQ12Q1vfCO3Q1pQ12Q1wfDO3p,4SINKfCfBO2pB1000pB1000pB1000pB1000f0Q1CQ1BQ1CQ1CQ1=Q1DQ1EfCQ1JQ1Kf9Q1PQ1LQ1NQ1QQ11Q1Rp,6get_sofAO1O1S25O2S26O2Q1NQ1?Q11Q1Up,6get_sofAO1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1f5Q1?Q11Q1Yp,6get_sofAO1O1Q1ZQ1\n0100000020001f1O;O4Q1=Q1>Q11Q1]Q1^Q19f9O2Q1_O2Q1`O3Q1=Q1DQ1EfCQ1NQ1iO4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q25O2f0O3Q1lQ25O1O3Q1mQ26Q1OO2O2O2O2O2pB0120O2Q1BQ1CQ1CQ1=Q1DQ1EfDQ1JQ1Kf:Q1PQ1LQ1NQ1QQ11Q1Rp,6get_sofBO1O1S27O2S28O2Q1NQ1?Q11Q1Up,6get_sofBO1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1f6Q1?Q11Q1Yp,6get_sofBO1O1Q1ZQ1\n0100000020001f2O;O4Q1=Q1>Q11Q1]Q1^Q19f:O2Q1_O2Q1`O3Q1=Q1DQ1EfDQ1NQ1iO4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q27O2f0O3Q1lQ27O1O3Q1mQ28Q1OO2O2O2O2O2pB0120Q1nfEfDfCO3Q1oQ1EfEfDO3Q1pQ12Q1vfGO3Q1pQ12Q1wfHO3p,4SINKfGfFO2pB1000pB1000pB1000pB1000f0Q1CQ1=Q1DQ1EfFQ1JQ1Kf<Q1PQ1LQ1NQ1QQ11Q1Rp,6get_sofDO1O1S29O2S2:O2Q1NQ1?Q11Q1Up,6get_sofDO1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1f8Q1?Q11Q1Yp,6get_sofDO1O1Q1ZQ1\n0100000020001f4O;O4Q1=Q1>Q11Q1]Q1^Q19f<O2Q1_O2Q1`O3Q1=Q1DQ1EfFQ1NQ1iO4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q29O2f0O3Q1lQ29O1O3Q1mQ2:Q1OO2O2O2O2O2Q1=Q1DQ1EfGQ1JQ1Kf=Q1PQ1LQ1NQ1QQ11Q1Rp,6get_sofEO1O1S2;O2S2<O2Q1NQ1?Q11Q1Up,6get_sofEO1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1f9Q1?Q11Q1Yp,6get_sofEO1O1Q1ZQ1\n0100000020001f5O;O4Q1=Q1>Q11Q1]Q1^Q19f=O2Q1_O2Q1`O3Q1=Q1DQ1EfGQ1NQ1bQ1cQ1dQ1gf1O2Q1hQ1cO1O3O4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q2;O2f1O3Q1lQ2;O1O3Q1mQ2<Q1OO2O2O2O2Q1nfIfHfGO3Q1oQ1EfIfHO3Q1pQ12Q1vfKO3Q1pQ12Q1wfLO3p,4SINKfKfJO2pB1000pB1000pB1000pB1000f0Q1DQ1EfIQ1JQ1Kf?Q1PQ1LQ1NQ1QQ11Q1Rp,6get_sofGO1O1O2O2Q1NQ1?Q11Q1Up,6get_sofGO1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1f;Q1?Q11Q1Yp,6get_sofGO1O1Q1ZQ1\n0100000020001f7O;O4Q1=Q1>Q11Q1]Q1^Q19f@O2Q1_O2Q1`O3Q1=Q1DQ1EfJQ1NQ1bQ1cQ1dQ1gf4O2Q1hQ1cO1O3O4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q1Rp,6get_sofHO1O1S2=O2f4O3Q1lQ2=O1O3Q1mQ1QQ11Q2=O2Q1OO2O2O2O2Q1=Q1>Q11Q1]Q1^Q19fAO2Q1_O2Q1`O3Q1=Q1DQ1EfKQ1NQ1bQ1cQ1dQ1gf5O2Q1hQ1cO1O3O4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q1Rp,6get_sofIO1O1S2>O2f5O3Q1lQ2>O1O3Q1mQ1QQ11Q2>O2Q1OO2O2O2Q1nfMfLfKO3Q1oQ1EfMfLO3Q1pQ12Q1vfOO3Q1pQ12Q1wfPO3p,4SINKfOfNO2pB1000pB1000pB1000pB1000f0Q1>Q11Q1]Q1^Q19fCO2Q1_O2Q1`O3Q1=Q1DQ1EfNQ1NQ1bQ1cQ1dQ1gf8O2Q1hQ1cO1O3O4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q1Rp,6get_sofLO1O1S2?O2f8O3Q1lQ2?O1O3Q1mQ1QQ11Q2?O2Q1OO2O2O2Q1=Q1DQ1EfOQ1NQ1bQ1cQ1dQ1gf9O2Q1hQ1cO1O3O4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q1Rp,6get_sofMO1O1S2@O2f9O3Q1lQ2@O1O3Q1mQ1QQ11Q2@O2Q1OO2O2Q1nfQfPfOO3Q1oQ1EfQfPO3Q1pQ12Q1vfSO3Q1pQ12Q1wfTO3p,4SINKfSfRO2pB1000pB1000pB1000pB1000f0Q1DQ1EfQQ1NQ1bQ1cQ1dQ1gf;O2Q1hQ1cO1O3O4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q1Rp,6get_sofPO1O1S2AO2f<O3Q1lQ2AO1O3Q1mQ1QQ11Q2AO2Q1OO2O2Q1=Q1>Q1CQ1jQ1;Q1kQ11Q1Rp,6get_sofQO1O1S2BO2f=O3Q1lQ2BO1O3Q1mQ1QQ11Q2BO2Q1OO2Q1nfUfTfSO3Q1oQ1EfUfTO3Q1pQ12Q1vfWO3Q1pQ12Q1wfXO3p,4SINKfWfVO2pB1000pB1000pB1000pB1000f0Q1>Q1CQ1jQ1;Q1kQ11Q1Rp,6get_sofSO1O1S2CO2f?O3Q1lQ2CO1O3Q1mQ1QQ11Q1Rp,6get_sofTO1O1O2Q1OO2Q1nfXfWfVO3Q1oQ1EfXfWO3Q1pQ12Q1vfZO3Q1pQ12Q1wf[O3g00PSS2DQ1>Q1?Q1@p,6get_sofYO1O1Q1AO3Q1BQ1:Q1:Q1BQ1:Q1:Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef^Q1JQ1Kf3Q1PQ1LQ1NQ1QQ11Q1Rp,6get_sof]O1O1S2EO2S2FO2Q1NQ1?Q11Q1Up,6get_sof]O1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1f2Q1?Q11Q1Yp,6get_sof]O1O1Q1ZQ1\n0100000020001f1O;O4Q1=Q1aQ1=Q1DQ1Ef^Q1NQ1iO4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q2EO2f0O3Q1lQ2EO1O3Q1mQ2FQ1OO2O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123S2GO2fUg00PnS2HQ1:Q2GfQQ2HQ1:Q1:Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef]Q1JQ1KfTQ1PQ1LQ1NQ1QQ11Q1Rp,6get_sof\O1O1S2IO2S2JO2Q1NQ1?Q11Q1Up,6get_sof\O1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1f2Q1?Q11Q1Yp,6get_sof\O1O1Q1ZQ1\n0100000020001f1O;O4Q1=Q1>Q11Q1]Q1^Q19fTO2Q1_O2Q1`O3Q1=Q1DQ1Ef]Q1NQ1iO4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q2IO2f0O3Q1lQ2IO1O3Q1mQ2JQ1OO2O2O2O2O2pB0120O2pB0121O2pB0122fMQ2HQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef\Q1JQ1KfSQ1PQ1LQ1NQ1QQ11Q1Rp,6get_sof[O1O1S2KO2S2LO2Q1NQ1?Q11Q1Up,6get_sof[O1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1fOQ1?Q11Q1Yp,6get_sof[O1O1Q1ZQ1\n0100000020001f1O;O4Q1=Q1>Q11Q1]Q1^Q19fSO2Q1_O2Q1`O3Q1=Q1DQ1Ef\Q1NQ1iO4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q2KO2f0O3Q1lQ2KO1O3Q1mQ2LQ1OO2O2O2O2O2pB0120O2pB0121fIQ2HQ1CQ1CQ1=Q1DQ1Ef[Q1JQ1KfRQ1PQ1LQ1NQ1QQ11Q1Rp,6get_sofZO1O1S2MO2S2NO2Q1NQ1?Q11Q1Up,6get_sofZO1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1fNQ1?Q11Q1Yp,6get_sofZO1O1Q1ZQ1\n0100000020001fJO;O4Q1=Q1>Q11Q1]Q1^Q19fRO2Q1_O2Q1`O3Q1=Q1DQ1Ef[Q1NQ1iO4Q1=Q1>Q1CQ1jQ1;Q1kQ11Q2MO2f0O3Q1lQ2MO1O3Q1mQ2NQ1OO2O2O2O2O2pB0120fEQ2DQ1DQ1EfZQ1JQ1KfQQ1PQ1LQ1NQ1QQ11Q1Rp,6get_sofYO1O1S2OO2S2PO2Q1NQ1?Q11Q1Up,6get_sofYO1O1Q1WQ1Xn0100000020000Q1NQ1OQ1FQ16O1fMQ1?Q11Q1Yp,6get_sofYO1O1Q1ZQ1\n0100000020001fIO;S2QO4Q1=Q1>Q11Q1]Q1^Q19fQO2Q1_O2Q1`O3S2RQ1=Q1DQ1EfZQ1NQ1bQ1cQ1dQ1gfEO2Q1hQ1cO1O3S2SO4S2TQ1=Q1>Q1CQ1jQ1;Q1kQ11Q2OO2fEO3Q1lQ2OO1O3S2UQ1mQ2PQ1OO2S2VO2S2WO2S2XO2g00QHS2YQ1Ef\f[fZQ1JQ2QfAf3f2g00RjS2Zf\Q1JQ1sQ1Jg00TMS2[g00TmS2\Q2QO1O1S2]f1Q1hg00VGS2^O1Q10Q2^O1g00W3S2_Q11O1g00WQS2`Q11O1g00WoS2ag00XSS2bQ11O1g00Y>S2cg00Y]S2dQ2dg00Z=S2eg00Z]S2fQ11g00[HS2gQ11Q1JO2S2hg00[kS2iQ2hO4g00\RS2jO7g00]2Q2bQ11O1Q2eO2S2kg00]Tf0f2g00^FS2lQ1?Q1AO2Q1>Q1?g00^`f0f2O2Q1AO3dg00_LQ11Q1`f1O3O4S2mi254__ffpB2125i268__varmappB2126i275__witpB2127Q1mQ1JQ1JO2f0i287__arithpB2128g00_kS2nQ1mQ1LQ1JQ2[Q1fO1S2oO2S2pQ1tO2Q1mQ1tQ1tO2S2qg00`VS2rQ11Q11Q1mQ11f0i291xpB0129Q1mQ11Q11g00a;Q1mf1f0O2O1i2:1ypB012:pB0129S2sQ2pQ1tg00aYS2tQ11Q11Q11Q11Q11Q11Q1LQ11f0pB0129Q11f0pB0129Q11f0pB0129Q1LQ11Q11Q2lQ11g00b?Q11Q11g00bbQ1Lf1f0O2O4O2i2;1mpB012;i2<1npB012<S2uQ1JQ1JQ2lQ11Q1JO2Q2oQ1sg00cFS2vg00ckS2wQ11Q11Q11Q2[Q2[Q11f0pB0129Q11f0pB0129Q2wQ2lQ11Q2[f0O1O2pB0129S2xQ1fQ1sQ2lQ11Q1sO2O<S2yOBQ1tQ1tQ2lQ11Q1tO2O<Q1hQ2^O1Q10Q2^O1Q2_Q11O1Q2`Q11O1Q2aQ2bQ11O1Q2cQ2dQ2dQ2eQ2fQ11g00dJS2zQ11Q2hQ2gQ11Q1sO2S2{O3S2|Q2iQ2|O4Q2jO7Q2kQ2mpB2125pB2126pB2127Q2qf0pB2128O4Q1mQ1LQ1JQ2]O2Q1tO2eQ2nQ1mQ1`Q2oO2Q1mQ1`Q1sO2S2}Q2rQ11Q11Q1mQ11f0pB0129Q1mQ2sQ1`Q1`Q2lQ11Q1`O2S2~Q2oQ1sQ2yO<Q1hQ2^O1Q10Q2^O1Q2_Q11O1Q2`Q11O1Q2aQ2bQ11O1Q2cQ2dQ2dQ2eQ2fQ11Q2gQ11Q1`O2S30Q2iQ2{O4Q2jO7Q2kQ2mpB2125pB2126pB2127Q2}f0pB2128O4Q1mQ1`Q2]O2eO9O:Q2DQ2RQ2Xf=Q2DQ2TQ2WQ2YQ1Ef\f[fZQ1NQ2Sf9f3f2Q2Zf\Q1NQ1OQ1NQ2[Q2\Q2SO1O1S31f0Q1hQ2^O1Q10Q2^O1Q2_Q11O1Q2`Q11O1Q2aQ2bQ11O1Q2cQ2dQ2dQ2eQ2fQ11Q2gQ11Q1NO2S32Q2iQ32O4Q2jO7Q2kQ2mpB2125pB2126pB2127Q1mQ1NQ1NO2f0pB2128Q2nQ1mQ1LQ1NQ2[Q1gO1S33O2S34Q1PO2Q1mQ1PQ1PO2S35Q2rQ11Q11Q1mQ11f0pB0129Q1mQ2sQ34Q1PQ2tQ11Q11Q11Q11Q11Q11Q1LQ11f0pB0129Q11f0pB0129Q11f0pB0129Q1LQ2uQ1NQ1NQ2lQ11Q1NO2Q33Q1OQ2vQ2wQ11Q11Q11Q2[Q2[Q11f0pB0129Q11f0pB0129Q2xQ1gQ1OQ2lQ11Q1OO2O<S36OBQ1PQ1PQ2lQ11Q1PO2O<Q1hQ2^O1Q10Q2^O1Q2_Q11O1Q2`Q11O1Q2aQ2bQ11O1Q2cQ2dQ2dQ2eQ2fQ11Q2zQ11Q32Q2gQ11Q1OO2S37O3S38Q2iQ38O4Q2jO7Q2kQ2mpB2125pB2126pB2127Q35f0pB2128O4Q1mQ1LQ1NQ31O2Q1PO2eQ2nQ1mQ1`Q33O2Q1mQ1`Q1OO2S39Q2rQ11Q11Q1mQ11f0pB0129Q1mQ2sQ1`Q1`Q2~Q33Q1OQ36O<Q1hQ2^O1Q10Q2^O1Q2_Q11O1Q2`Q11O1Q2aQ2bQ11O1Q2cQ2dQ2dQ2eQ2fQ11Q30Q2iQ37O4Q2jO7Q2kQ2mpB2125pB2126pB2127Q39f0pB2128O4Q1mQ1`Q31O2eO9O:Q2DQ2UQ2Vf5f4O4O4O4O4O4O4O4O4O4i2=2D2pB012=i2>2D1pB012>i2?2WMpB012?i2@2MUpB012@i2A3LENpB012Ai2B3PFXpB012Bf1f0O2n2001000010121000000i2C1HpB012Ci2D3BUFpB012Df1f0O2n2111000010121000000pB012Ci2E2FLpB012Ef1f0O2n2011000010121000000pB012Ci2F2FCpB012Ff1f0O2n2111000010121000000pB012CpB0120f1f0O2n2011000010121129000pB012CpB0121f1f0O2n2011000010121129000pB012CpB0122f1f0O2n2011000010121129000pB012CpB0123f1f0O2n2011000010121129000pB012Ci2G3ACTpB012Gf1f0O2n2011000010121000000pB012Ci2H2stpB012Hi2I2m'pB012IpB012;i2J1WpB012Jg00dmp,2StQ1JQ1NQ1Op,4SINKO5eo").
Qed.

  Lemma stdout_sink_flags : sink_flags_stmt RSTDOUT SINK.
  Proof using get_so.
    unfold sink_flags_stmt. intros m st (ACT & flags & mode & tail & bufbytes & FC & FL & _).
    exists (Z_to_bv 8 (bv_unsigned flags)). split; [eapply file_cells_flags_byte; exact FC|].
    rewrite Z_to_bv_unsigned. change (bv_wrap 8 (bv_unsigned flags)) with ((bv_unsigned flags) mod 2^8).
    rewrite <- land_mod_low by lia. eapply land_sub_mask; [|exact FL]. reflexivity.
  Qed.

End StdoutSinkProofs.

Section Stdout.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis GS : forall x so, get_so (set_so so x) = so.
  Hypothesis SS : forall x so so', set_so so' (set_so so x) = set_so so' x.
  Hypothesis FWX : fwritex_stdout_stmt.
  Hypothesis RIP : rip_stmt.

  Let OUT := OUT_stdout get_so set_so.
  Let SINK := SINK_stdout (St:=St) get_so.

  Definition vfprintf_stdout_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : mem) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom asegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ stdout_file m' (get_so st')
      /\ ssp_cells m' canary.

  Definition vfprintf_stdout_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (A VA : Z) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
           (lo : Z) (canary : word),
      let q := bv_unsigned sp in
      a0 = Z_to_bv 64 RSTDOUT -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
      stdout_file m (get_so st) ->
      bytes_at asegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      va_area m VA slots -> args_ok RSTDOUT RSTDOUT_BUF 1024 m lo q (q - VF_FRAME) slots args ->
      printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
      stk asegs m lo q -> (lo <= q - VF_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^63) ->
      ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
      (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
      (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->

      (kHighShadowEnd + 8 <= lo) -> ictx m -> (forall p n, lo <= p -> p + n <= q -> chkr m p n) ->
      chkr m A (zlength fmt) -> rod_chk m -> chkr m RSTDOUT_BUF 1024 ->
      Monad.implM asegs (stdout_towrite get_so set_so ;;; outsk OUT ps (mret tt)) st
        (vfprintf_stdout_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0xb0c34) fc None m (seg_rom asegs)).

  Theorem vfprintf_stdout_proof : vfprintf_stdout_stmt.
  Proof using FWX GS SS RIP.
    unfold vfprintf_stdout_stmt. intros until canary. cbv zeta.
    intros -> -> -> SF BY HF P1 VAA AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA QVA VAHI HSH IC STKC FMTC ROD CHBUF.
    unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length fmt) as LZB. rewrite LZB in AB.
    pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232)]%Z m) as MU1.
    destruct SF as (flags & mode & tail & bufbytes & FC & FL72 & BUF & PFX & BLEN & INACT). unfold file_cells in FC.
    pose proof (rw_CB_length _ _ _ _ BUF) as LBB.

    unfold stdout_towrite, upd_so. apply implM_upd_l.
    apply (printf_model_outs asegs OUT (OUTFP_stdout (St:=St)) fmt args ps r (fun _ => mret tt) _ _ _ PP).
    ienter.
    carve_frame 368%nat ST.

    apply (rw_cells_split_CB asegs _ _ [] 368 junk [] [8; 8; 248; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    zidle_begin_rw sp 368%Z MUz WMz.
    do 12 zs. do 14 zs.
    zidle_end MUz WMz.

    pose proof printf_core1_proof as PC1. unfold printf_core1_stmt in PC1.
    eapply evt_cut.
    { eapply PC1; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength;
        [ exact BY | exact HF | exact P1 | reflexivity | exact ST | lia | lia | lia
        | unfold ssp_cells, got_ssp, ssp_guard; split; [exact SSP1 | exact SSP2] | assumption | lia | lia | lia ]. }
    cbv beta. intros ms' P. clear PC1. unfold printf_core1_post in P.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MUc & WMc & MIc & STc & SSPc).
    rewrite !unsigned_lit in MUc, STc by lia.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m' MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear SSP1 SSP2. destruct SSPc as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

    zs. if_lit. zs. zs. if_lit. zs. zs. zs. zs. zs. zs. if_lit. zs. zs. zs.
    destruct (so_active (get_so st)) eqn:ACT.
    -
      if_lit. cbv beta iota in FC.
      zs. zs. zs. zs. zs. zs.
      apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FR. destruct FR as [APC FR]. cbn [cells_size csize Nat.add app] in FR.
      replace (bv_unsigned sp + -368 + Z.of_nat 8) with (bv_unsigned sp + -360) in FR by lia.
      ileave.
      pose proof (printf_core_proof RIP St RSTDOUT RSTDOUT_BUF 1024 SINK TOPOK_none OUT (OUTFP_stdout (St:=St))
                    (stdout_sink_frame get_so) (stdout_sink_flags get_so) topok_none (FWX St get_so set_so GS SS)) as PC2.
      unfold printf_core_stmt in PC2.
      assert (FL' : Z.land (bv_unsigned (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583))) 104 = 0).
      { rewrite unsigned_lit. apply flags_noerr_104. exact FL72.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
        unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
      eapply implM_bind.
      { eapply PC2 with (i := 0%Z) (slots := slots) (lo := lo) (VA := VA) (canary := canary) (args := args) (fmt := fmt);
          clear PC2; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, TOPOK_none, zlength.
        all: try lia. all: try exact I.
        - unfold SINK, SINK_stdout. rewrite GS, ACT. split; [reflexivity|].
          exists (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583)), mode, tail, bufbytes.
          split; [unfold file_cells; exact FC|]. split; [exact FL'|]. split; [exact BUF|]. split; [exact PFX | exact BLEN].
        - exact BY.
        - exact HF.
        - reflexivity.
        - replace (VA + 8 * 0) with VA by lia. exact APC.
        - exact VAA.
        - cbn [skipn Z.to_nat]. eapply args_ok_vf; [exact AOK | lia | exact MU1 | exact HSH | unfold SHADOW_LO; lia].
        - rewrite FPC. apply Forall_nil.
        - exact STc.
        - split; [exact SSP1 | exact SSP2].
        - assumption.
        - ictx_tr IC MU WM.
        - intros p n Hp1 Hp2. apply (chkr_munch _ m _ p n (STKC p n Hp1 ltac:(lia)) MU).
          intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *; lia.
        - chkr_tr FMTC MU.
        - destruct ROD as (R1 & R2 & R3). split; [chkr_tr R1 MU | split; [chkr_tr R2 MU | chkr_tr R3 MU]].
        - chkr_tr CHBUF MU. }
      cbv beta. intros r' st' ms' P. clear PC2 MU1.
      unfold printf_core_post in P. rewrite !unsigned_lit in P by lia.
      destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & apv & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SNK3 & SSP3 & APC3 & Hr).
      unfold SR in MUc. cbn [app] in MUc.
      lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m3 MUc WMc; clear MUc WMc end.
      apply implM_ret. fix_ret.
      destruct SNK3 as (ACT3 & flags2 & mode2 & tail2 & bufbytes2 & FC3 & FL3 & BUF3 & PFX3 & BLEN3). unfold file_cells in FC3.
      clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

      zs. zs. zs. if_lit.
      zs. zs. zs. zs. zs. zs. zs. zs. if_lit.
      zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
      do 9 zs.

      replace (Z.land (bv_unsigned (sx32 flags2)) 32) with 0
        by (rewrite land_low7, sx32_mod128, <- land_low7 by lia; symmetry; revert FL3; apply land_sub_mask; reflexivity).
      change (Z.b2z (0 <? 1) + -1) with 0. change (Z.land (bv_swrap 32 0) 18446744073709551615) with 0.
      rewrite land_W64_small by (unfold INT_MAX in Hr; lia). rewrite Z.lor_0_l.

      lazymatch goal with AP : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _, FR : rw_cells _ ?mm (bv_unsigned sp + -360)%Z ?rest |- _ =>
        assert (FALL : rw_cells asegs mm (bv_unsigned sp + -368) ([C8 apv] ++ rest));
        [ apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact AP|]; cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
        | clear AP FR ] end.
      cbn [app] in FALL.
      release_frame FALL ST3 (bv_unsigned sp).
      apply evt_done. unfold vfprintf_stdout_post. repeat (lazymatch goal with |- ex _ => eexists end).
      split; [cbv delta [mkR]; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
      split; [exact ST3|].
      split.
      { exists (Z_to_bv 64 (Z.lor (bv_unsigned (sx32 flags2)) (Z.land (bv_unsigned (sx32 flags)) 32))), mode2, tail2, bufbytes2.
        rewrite ACT3. split; [unfold file_cells; exact FC3|].
        split; [| split; [exact BUF3 | split; [exact PFX3 | split; [exact BLEN3 | intros; discriminate]]]].
        rewrite unsigned_lit; [apply flags_olderr_72; exact FL3|].
        pose proof (bv_unsigned_in_range 64 (sx32 flags2)) as R1. pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R2.
        unfold bv_modulus in R1, R2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R1, R2.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 32).
        split; [apply Z.lor_nonneg; lia|].
        apply (lor_lt_pow2 _ _ 64); lia. }
      split; [exact SSP1 | exact SSP2].
    -
      if_lit. cbv beta iota in FC. zs. zs. zs.
      pose proof towrite_proof as TW. unfold towrite_stmt in TW.
      eapply evt_cut.
      { eapply TW; clear TW; rewrite ?unsigned_lit by lia; [ exact FC | | lia | lia | lia | assumption ].
        rewrite unsigned_lit; [apply flags_noerr_nowr; exact FL72|].
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
        unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
      cbv beta. intros ms' P. clear TW.
      destruct P as (x5' & x6' & x7' & c1 & c2 & c3 & c4 & c5 & c6 & c7 & x28' & x29' & x30' & x31' & mode' & m'' & -> & MUc & WMc & MIt & FCt).
      rewrite !unsigned_lit in MUc, FCt by lia. clear FC.
      lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m'' MUc WMc; clear MUc WMc; try clear MIc end.
      fix_ret.
      zs. if_lit. zs. zs. zs. zs. zs. zs.
      apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FR. destruct FR as [APC FR]. cbn [cells_size csize Nat.add app] in FR.
      replace (bv_unsigned sp + -368 + Z.of_nat 8) with (bv_unsigned sp + -360) in FR by lia.
      ileave.
      pose proof (printf_core_proof RIP St RSTDOUT RSTDOUT_BUF 1024 SINK TOPOK_none OUT (OUTFP_stdout (St:=St))
                    (stdout_sink_frame get_so) (stdout_sink_flags get_so) topok_none (FWX St get_so set_so GS SS)) as PC2.
      unfold printf_core_stmt in PC2.
      assert (FL' : Z.land (bv_unsigned (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583))) 104 = 0).
      { rewrite unsigned_lit. apply flags_noerr_104. exact FL72.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
        unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
      eapply implM_bind.
      { eapply PC2 with (i := 0%Z) (slots := slots) (lo := lo) (VA := VA) (canary := canary) (args := args) (fmt := fmt);
          clear PC2; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, TOPOK_none, zlength.
        all: try lia. all: try exact I.
        - unfold SINK, SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [reflexivity|].
          exists (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583)), mode', tail, bufbytes.
          change (zlength (@nil Z)) with 0. rewrite Z.add_0_r.
          split; [exact FCt|]. split; [exact FL'|]. split; [exact BUF|]. split; [reflexivity | lia].
        - exact BY.
        - exact HF.
        - reflexivity.
        - replace (VA + 8 * 0) with VA by lia. exact APC.
        - exact VAA.
        - cbn [skipn Z.to_nat]. eapply args_ok_vf; [exact AOK | lia | exact MU1 | exact HSH | unfold SHADOW_LO; lia].
        - rewrite FPC. apply Forall_nil.
        - exact STc.
        - split; [exact SSP1 | exact SSP2].
        - assumption.
        - ictx_tr IC MU WM.
        - intros p n Hp1 Hp2. apply (chkr_munch _ m _ p n (STKC p n Hp1 ltac:(lia)) MU).
          intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *; lia.
        - chkr_tr FMTC MU.
        - destruct ROD as (R1 & R2 & R3). split; [chkr_tr R1 MU | split; [chkr_tr R2 MU | chkr_tr R3 MU]].
        - chkr_tr CHBUF MU. }
      cbv beta. intros r' st' ms' P. clear PC2 MU1.
      unfold printf_core_post in P. rewrite !unsigned_lit in P by lia.
      destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & apv & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SNK3 & SSP3 & APC3 & Hr).
      unfold SR in MUc. cbn [app] in MUc.
      lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m3 MUc WMc; clear MUc WMc end.
      apply implM_ret. fix_ret.
      destruct SNK3 as (ACT3 & flags2 & mode2 & tail2 & bufbytes2 & FC3 & FL3 & BUF3 & PFX3 & BLEN3). unfold file_cells in FC3.
      clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

      zs. zs. zs. if_lit.
      zs. zs. zs. zs. zs. zs. zs. zs. if_lit.
      zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
      do 9 zs.

      replace (Z.land (bv_unsigned (sx32 flags2)) 32) with 0
        by (rewrite land_low7, sx32_mod128, <- land_low7 by lia; symmetry; revert FL3; apply land_sub_mask; reflexivity).
      change (Z.b2z (0 <? 1) + -1) with 0. change (Z.land (bv_swrap 32 0) 18446744073709551615) with 0.
      rewrite land_W64_small by (unfold INT_MAX in Hr; lia). rewrite Z.lor_0_l.

      lazymatch goal with AP : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _, FR : rw_cells _ ?mm (bv_unsigned sp + -360)%Z ?rest |- _ =>
        assert (FALL : rw_cells asegs mm (bv_unsigned sp + -368) ([C8 apv] ++ rest));
        [ apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact AP|]; cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
        | clear AP FR ] end.
      cbn [app] in FALL.
      release_frame FALL ST3 (bv_unsigned sp).
      apply evt_done. unfold vfprintf_stdout_post. repeat (lazymatch goal with |- ex _ => eexists end).
      split; [cbv delta [mkR]; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
      split; [exact ST3|].
      split.
      { exists (Z_to_bv 64 (Z.lor (bv_unsigned (sx32 flags2)) (Z.land (bv_unsigned (sx32 flags)) 32))), mode2, tail2, bufbytes2.
        rewrite ACT3. split; [unfold file_cells; exact FC3|].
        split; [| split; [exact BUF3 | split; [exact PFX3 | split; [exact BLEN3 | intros; discriminate]]]].
        rewrite unsigned_lit; [apply flags_olderr_72; exact FL3|].
        pose proof (bv_unsigned_in_range 64 (sx32 flags2)) as R1. pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R2.
        unfold bv_modulus in R1, R2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R1, R2.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 32).
        split; [apply Z.lor_nonneg; lia|].
        apply (lor_lt_pow2 _ _ 64); lia. }
      split; [exact SSP1 | exact SSP2].
  Qed.
End Stdout.
