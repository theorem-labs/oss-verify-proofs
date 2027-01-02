(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Drv_main_A.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.MallocP Require Import RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Driver Prog.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue InitMem Layout Exit Startup Printf_lib Printf_stdio_iface Zlib_iface Driver_iface Drv_kit Drv_main_defs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Src_zlib_compress_fuzzer_repro.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Drv_main_A () := "C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P:Drv_main_A<stack_piecesI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Image5psegsC45stdpp9bitvector;definitions;bv_unsignedK47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le8C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem4argcC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr4u64sC47Corelib4Init9Datatypes3appI45stdpp9bitvector;definitions2bv00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem9argv_ptrsC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout6ed_topC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P3Rnd8run_drawC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P3Rnd:run_execfnK47Corelib4Init9Datatypes4list02K47Corelib7Numbers7BinNums1Z01K47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem9envp_addrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem9envp_ptrsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem9auxv_addrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P9Startup_B5pauxvC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P3Rnd6run_laC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P3Rnd6run_hwC56Stdlib6ZArith6BinInt1Z4of_NC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit5WorldNSrc_zlib_compress_fuzzer_repro1M7init_pcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P3Rnd7run_gidC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem8rnd_addrC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout7la_rseqC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem8xfn_baseC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem8str_baseC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout?flatten_stringsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem8env_baseC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem9rnd_bytesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit7MallocP;RMallocTree8rauxv_okC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P:Drv_main_A:img_at_endI47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7Startup6img_atC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P:Drv_main_A;str_base_loC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem4envcK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem7geom_okC4ELinuxProcessSemantics?LinuxProcessSem5State<sp_window_hiC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem;str_base_geC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem8head_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem;head_len_eqC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout:auxv_countC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem7gap_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem6lsb_eqC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem3lsbC4ELinuxProcessSemantics?LinuxProcessSem3Run?total_arg_bytesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMemFtotal_arg_bytes_nonnegC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC56Stdlib6ZArith6BinInt1Z2ltC45stdpp9bitvector;definitions:bv_modulusC47Corelib5Lists7ListDef3mapC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout?la_sysinfo_ehdrC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout;cw_l1i_sizeC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout8la_cacheC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout;cw_l1i_geomC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout;cw_l1d_sizeC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout;cw_l1d_geomC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout:cw_l2_sizeC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout:cw_l2_geomC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout:cw_l3_sizeC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout:cw_l3_geomC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout>la_minsigstkszI47Corelib4Init9Datatypes4list00C47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes3nat00C47Corelib5Lists7ListDef3nthK47Corelib4Init9Datatypes3nat01K47Corelib4Init9Datatypes3nat02I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Malloc9MallocRep2wzC46Stdlib5Lists4List:length_mapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit7MallocP;RMallocTree:rauxv_listK47Corelib4Init5Logic2ex01I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit7MallocP:RMallocRep:RAUXV_CELLI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P3Rnd9rr_secretC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib7Ceiling=alloc_ceilingC56Stdlib6ZArith6BinInt1Z3powK47Corelib4Init5Logic3and01C47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit7MallocP=RMalloc_iface5RHEAPC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec4Prog7ps_initC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec4Prog9reservedZC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Malloc<MallocBlocks5blockC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P:Drv_main_A<WithCeiling19InitFacts9heap_initC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MStateCZ_to_bv_bv_unsignedC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem;draw_canaryC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem;draw_secretC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem?rnd_bytes_splitI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem<bytes_at_appC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem:length_le8C45stdpp9bitvector;definitions:bv_extractC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout9ed_randomC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem?rw_cells_recastK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05K45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Layout:file_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Malloc9MallocRep5zerosC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem?rw_cells_image0C46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula01I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame7outsideC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7Startup;crt_writtenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7InitMem:rw_bytes_bC46Stdlib9micromega;ZifyClasses;rew_iff_revK47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_size".
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Notation pph := Src_zlib_compress_fuzzer_repro.M.phdrs.

Ltac rpc := apply ret_pc_even; [lia| reflexivity].

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Rnd.
(* the auxv as P/Startup_B states it (pauxv), named qualified; the image's entry word *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Startup_B.
Notation pentry := (Z_to_bv 64 (Z.of_N Src_zlib_compress_fuzzer_repro.M.init_pc)).
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import CeilWin.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.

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
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call psegs m mm MU WM end end.

Local Ltac zidle_nspZ H A q := lazymatch A with context [q] => fail | _ => zidle1 H end.
Local Ltac zidle_beginZ q n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(q - n, q)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nspZ H A q
    | H : ro_cells segs m ?A _ |- _ => zidle_nspZ H A q
    | H : u8arr segs m ?A _ |- _ => zidle_nspZ H A q
    | H : u32arr segs m ?A _ |- _ => zidle_nspZ H A q
    | H : u64arr segs m ?A _ |- _ => zidle_nspZ H A q
    | H : bytes_at segs m ?A _ |- _ => zidle_nspZ H A q
    | H : u8ro segs m ?A _ |- _ => zidle_nspZ H A q
    end
  end.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma Z_to_bv8_unsigned : forall b : byte, Z_to_bv 8 (bv_unsigned b) = b.
Proof. intros b. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.
Lemma zbytes_map_unsigned' : forall bs : list byte, map (Z_to_bv 8) (map bv_unsigned bs) = bs.
Proof. induction bs as [|b bs IH]; [reflexivity|]. cbn [map]. rewrite IH, Z_to_bv8_unsigned. reflexivity. Qed.
Lemma zb_map_unsigned : forall bs : list byte, zb (map bv_unsigned bs) = bs.
Proof. intros bs. unfold zb. induction bs as [|b bs IH]; [reflexivity|]. cbn [map]. rewrite IH, Z_to_bv8_unsigned. reflexivity. Qed.
Lemma map_unsigned_pos : forall bs : list byte, ~ In (Z_to_bv 8 0) bs -> Forall (fun c => 0 < c < 256) (map bv_unsigned bs).
Proof.
  intros bs NI. apply Forall_forall. intros c Hc. apply in_map_iff in Hc. destruct Hc as (b & <- & Hb).
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R.
  destruct (Z.eq_dec (bv_unsigned b) 0) as [E|NE]; [|lia].
  exfalso. apply NI. replace (Z_to_bv 8 0) with b; [exact Hb|]. apply bv_eq. rewrite E. reflexivity.
Qed.
Lemma ceil8_le : forall e E, E mod 8 = 0 -> e <= E -> e + (- e) mod 8 <= E.
Proof. intros e E H1 H2. Z.div_mod_to_equations. lia. Qed.

Section Pieces.
  Variables (sp : word) (argv envp : list (list byte)) (uid : word) (m : mem).
  Notation usp := (bv_unsigned sp).
  Hypothesis IMG : bytes_at psegs m usp (img_at sp argv envp uid).
  Hypothesis GEOM : launch_ok run_la sp (ed_top run_draw) argv envp run_execfn.

  (* the seven conjuncts, in order, over P/InitMem's forms (the envp pointers and the two string
     blocks are read by no caller of the walk; they still hold, so they are kept) *)
  Lemma stack_pieces :
    bytes_at psegs m usp (le8 (Z_to_bv 64 (argc argv))) /\
    bytes_at psegs m (usp + 8) (u64s (argv_ptrs (ed_top run_draw) argv envp run_execfn ++ [Z_to_bv 64 0])) /\
    bytes_at psegs m (envp_addr sp argv) (u64s (envp_ptrs (ed_top run_draw) argv envp run_execfn ++ [Z_to_bv 64 0])) /\
    bytes_at psegs m (auxv_addr sp argv envp)
      (u64s (Startup_B.pauxv run_la run_hw pentry uid run_gid (Z_to_bv 64 (rnd_addr (la_rseq run_la) sp argv envp))
                             (Z_to_bv 64 (xfn_base (ed_top run_draw) argv envp run_execfn)))) /\
    bytes_at psegs m (str_base (ed_top run_draw) argv envp run_execfn) (flatten_strings argv) /\
    bytes_at psegs m (env_base (ed_top run_draw) argv envp run_execfn) (flatten_strings envp) /\
    bytes_at psegs m (rnd_addr (la_rseq run_la) sp argv envp) (rnd_bytes run_draw).
  Proof.
    destruct GEOM as (G & _).
    destruct (img_pieces psegs run_la pph pentry sp (ed_top run_draw) argv envp run_execfn uid run_gid run_hw run_draw m IMG G)
      as (B0 & B1 & B2 & B3 & B4 & B5 & B6 & _).
    rewrite (Startup_B.pauxv_auxv_words run_la pentry sp (ed_top run_draw) argv envp run_execfn uid run_gid run_hw) in B3.
    rewrite app_assoc in B2. apply bytes_at_app in B2. destruct B2 as [B2 _].
    repeat match goal with |- _ /\ _ => split end.
    - exact B0.
    - exact B1.
    - rewrite u64s_app. cbn [u64s]. rewrite app_nil_r. exact B2.
    - exact B3.
    - exact B5.
    - exact B6.
    - exact B4.
  Qed.

  Lemma argv_cstring : forall i s, nth_error argv i = Some s -> usp mod 8 = 0 ->
    exists p slack, nth_error (argv_ptrs (ed_top run_draw) argv envp run_execfn) i = Some (Z_to_bv 64 p) /\
      str_base (ed_top run_draw) argv envp run_execfn <= p /\
      p + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= usp + Z.of_nat (length (img_at sp argv envp uid)) /\
      bytes_at psegs m p (s ++ Z_to_bv 8 0 :: slack) /\
      (- (p + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack).
  Proof.
    intros i s Hn _. destruct GEOM as (G & _).
    exact (img_argv_cstring psegs run_la pph pentry sp (ed_top run_draw) argv envp run_execfn uid run_gid run_hw run_draw m IMG G i s Hn).
  Qed.
End Pieces.

(* where the strings and the block's end sit relative to [sp] *)
Section Geom.
  Variables (sp : word) (argv envp : list (list byte)) (uid : word).
  Notation usp := (bv_unsigned sp).
  Hypothesis GEOM : launch_ok run_la sp (ed_top run_draw) argv envp run_execfn.

  Lemma str_base_lo : usp + 8 * (argc argv + envc envp) + 184 <= str_base (ed_top run_draw) argv envp run_execfn.
  Proof.
    destruct GEOM as (G & _). pose proof (str_base_ge _ _ _ _ _ _ G) as SB.
    pose proof (head_len_ge (la_rseq run_la) argv envp) as HL.
    assert (ASZ : (160 <= auxv_size (la_rseq run_la))%nat) by (unfold auxv_size, auxv_count; destruct (la_rseq run_la); lia).
    lia.
  Qed.

  Lemma img_at_end : usp + Z.of_nat (length (img_at sp argv envp uid)) = bv_unsigned (ed_top run_draw)
                     /\ bv_unsigned (ed_top run_draw) <= 0x800000000000.
  Proof.
    destruct GEOM as (G & TW). unfold sp_window_hi in TW.
    pose proof (img_length run_la pph pentry sp (ed_top run_draw) argv envp run_execfn uid run_gid run_hw run_draw G) as L.
    unfold img_at. split; lia.
  Qed.
End Geom.

End WithCeiling0.
Ltac img_chunk0 NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  assert (H : rw_cells psegs m A cs);
  [ apply (InitMem.rw_cells_recast psegs m A [CB (length bs) bs] cs);
    [ apply (InitMem.rw_cells_image0 psegs m A bs);
      [ intros a Ha; cbn [length] in Ha; apply NONE; [lia| cbn [outside crt_written]; lia] | vm_compute; reflexivity | lia | cbn [length]; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].

From Stdlib Require PrimString PrimInt63 Uint63.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module PERF_HEX__.
Import PrimInt63 Uint63.
Definition is_hexc__ (c : PrimInt63.int) : bool :=
  ((Uint63.leb 48%uint63 c && Uint63.leb c 57%uint63) || (Uint63.leb 97%uint63 c && Uint63.leb c 102%uint63))%bool.
Fixpoint hex_all_z__ (s : PrimString.string) (z : Z) (n : nat) : bool :=
  match n with
  | O => true
  | S n' => is_hexc__ (PrimString.get s (Uint63.of_Z z)) && hex_all_z__ s (z + 1) n'
  end.
Lemma hex_all_z_spec__ : forall s n z, hex_all_z__ s z n = true ->
  forall k, (z <= k < z + Z.of_nat n)%Z -> is_hexc__ (PrimString.get s (Uint63.of_Z k)) = true.
Proof.
  intros s n. induction n as [|n IH]; intros z H k Hk; [lia|].
  cbn [hex_all_z__] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec k z) as [->|NE]; [exact H1|]. apply (IH (z + 1)%Z H2). lia.
Qed.
Lemma is_hexc_nybble__ : forall c, is_hexc__ c = true -> (hex_nybble c <? 16)%N = true.
Proof.
  intros c H. unfold is_hexc__ in H. unfold hex_nybble.
  pose proof (Uint63.to_Z_bounded c) as B.
  destruct (Uint63.leb 48%uint63 c) eqn:E1; destruct (Uint63.leb c 57%uint63) eqn:E2; cbn [andb orb] in H |- *.
  - apply Uint63.leb_spec in E1, E2. change (Uint63.to_Z 48%uint63) with 48%Z in E1. change (Uint63.to_Z 57%uint63) with 57%Z in E2.
    apply N.ltb_lt. lia.
  - apply andb_prop in H. destruct H as [H3 H4]. rewrite H3, H4. cbn [andb].
    apply Uint63.leb_spec in H3, H4. change (Uint63.to_Z 97%uint63) with 97%Z in H3. change (Uint63.to_Z 102%uint63) with 102%Z in H4.
    apply N.ltb_lt. lia.
  - apply andb_prop in H. destruct H as [H3 H4]. rewrite H3, H4. cbn [andb].
    apply Uint63.leb_spec in H3, H4. change (Uint63.to_Z 97%uint63) with 97%Z in H3. change (Uint63.to_Z 102%uint63) with 102%Z in H4.
    apply N.ltb_lt. lia.
  - apply andb_prop in H. destruct H as [H3 H4]. rewrite H3, H4. cbn [andb].
    apply Uint63.leb_spec in H3, H4. change (Uint63.to_Z 97%uint63) with 97%Z in H3. change (Uint63.to_Z 102%uint63) with 102%Z in H4.
    apply N.ltb_lt. lia.
Qed.
Lemma hex_byte_at_some__ : forall s (i : N),
  (2 * Z.of_N i + 1 < Uint63.to_Z (PrimString.length s))%Z ->
  is_hexc__ (PrimString.get s (Uint63.of_Z (2 * Z.of_N i))) = true ->
  is_hexc__ (PrimString.get s (Uint63.of_Z (2 * Z.of_N i + 1))) = true ->
  exists b, hex_byte_at s i = Some b.
Proof.
  intros s i HL H0 H1. unfold hex_byte_at.
  pose proof (Uint63.to_Z_bounded (PrimString.length s)) as B.
  rewrite N2Z.inj_add, N2Z.inj_mul. change (Z.of_N 2) with 2%Z. change (Z.of_N 1) with 1%Z.
  assert (LT : Uint63.ltb (Uint63.of_Z (2 * Z.of_N i + 1)) (PrimString.length s) = true).
  { apply Uint63.ltb_spec. rewrite Uint63.of_Z_spec. rewrite Z.mod_small; [lia|]. unfold Uint63.wB in *. lia. }
  rewrite LT. cbn [orb].
  rewrite (is_hexc_nybble__ _ H0), (is_hexc_nybble__ _ H1). cbn [andb]. eexists. reflexivity.
Qed.
Lemma stk_of_seg__ : forall segs (m : word -> option byte) (seg : Segment) (c : PrimString.string) (lo hi : Z),
  (0 <= lo)%Z -> (hi <= 2^64)%Z ->
  (forall a : Z, (lo <= a < hi)%Z -> find_segment segs a 1 = Some seg) ->
  seg_readable seg = true -> seg_writable seg = true -> seg_bytes seg = [c] ->
  (Z.of_N (seg_base seg) <= lo)%Z ->
  (2 * (hi - Z.of_N (seg_base seg)) <= Uint63.to_Z (PrimString.length c))%Z ->
  hex_all_z__ c (2 * (lo - Z.of_N (seg_base seg))) (Z.to_nat (2 * (hi - lo))) = true ->
  (forall a : word, (lo <= bv_unsigned a < hi)%Z -> m a = None) ->
  stk segs m lo hi.
Proof.
  intros segs m seg c lo hi L0 H64 FS RD WR SB BL LEN HX NONE'.
  split; [exact L0|]. split; [exact H64|]. intros a Ha.
  assert (Ua : bv_unsigned (wa a) = a) by (apply wa_unsigned; lia).
  assert (Hm : m (wa a) = None) by (apply NONE'; rewrite Ua; exact Ha).
  remember (Z.to_N (a - Z.of_N (seg_base seg))) as off eqn:Hoff.
  assert (Eoff : Z.of_N off = (a - Z.of_N (seg_base seg))%Z) by (rewrite Hoff; rewrite Z2N.id by lia; reflexivity).
  assert (KEY : exists b, segment_byte_at [c] off = Some b).
  { cbn [segment_byte_at].
    assert (LT : (off <? Z.to_N (Uint63.to_Z (PrimString.length c) / 2))%N = true).
    { apply N.ltb_lt. apply N2Z.inj_lt. rewrite Eoff, Z2N.id by (apply Z.div_pos; [apply Uint63.to_Z_bounded| lia]).
      cut (a - Z.of_N (seg_base seg) + 1 <= Uint63.to_Z (PrimString.length c) / 2)%Z; [lia|].
      apply Z.div_le_lower_bound; lia. }
    rewrite LT. apply hex_byte_at_some__.
    - rewrite Eoff. lia.
    - apply (hex_all_z_spec__ c _ _ HX). rewrite Eoff, Z2Nat.id by lia. lia.
    - apply (hex_all_z_spec__ c _ _ HX). rewrite Eoff, Z2Nat.id by lia. lia. }
  destruct KEY as [b KEY].
  split.
  - unfold wview. rewrite Hm, Ua, (FS a Ha), WR, SB. rewrite <- Hoff, KEY. discriminate.
  - exists b. unfold mrd. rewrite Hm. unfold seg_rom, memory_read. rewrite Ua, (FS a Ha), RD, SB. rewrite <- Hoff.
    change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes]. rewrite KEY. reflexivity.
Qed.
End PERF_HEX__.
Lemma find_seg3__ : forall a, (0x2a000 <= a < 0x5c000)%Z -> find_segment psegs a 1 = Some Src_zlib_compress_fuzzer_repro_segment_003.
Proof.
  intros a Ha. unfold Image.psegs, Src_zlib_compress_fuzzer_repro.M.loaded_segments, Src_zlib_compress_fuzzer_repro_loaded_segments.
  cbn [find_segment seg_base seg_size Src_zlib_compress_fuzzer_repro_segment_000 Src_zlib_compress_fuzzer_repro_segment_001 Src_zlib_compress_fuzzer_repro_segment_002 Src_zlib_compress_fuzzer_repro_segment_003 Z.of_N].
  repeat match goal with |- context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E end;
  try reflexivity;
  repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H
  | H : (_ && _)%bool = false |- _ => apply andb_false_iff in H; destruct H
  | H : (_ <=? _)%Z = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _)%Z = false |- _ => apply Z.leb_gt in H
  end; lia.
Qed.

Section WithCeiling1. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Section InitFacts.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid : word) (m : mem).
  Hypothesis NONE : forall a : word, (0x29000 <= bv_unsigned a < 0x5c000)%Z -> outside (crt_written) (bv_unsigned a) -> m a = None.
  Hypothesis LIBC1 : rw_cells psegs m 0x5ab90 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)].
  Hypothesis LIBC2 : rw_cells psegs m 0x5ab98 [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
                                     C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)].
  Hypothesis GOTG : rw_cells psegs m 0x29570 [C8 (Z_to_bv 64 0x5ab70)].
  Hypothesis GUARD : rw_cells psegs m 0x5ab70 [C8 rr_guard].
  Hypothesis MI : mem_inv psegs m.
  Hypothesis IMG : bytes_at psegs m (bv_unsigned sp0) (img_at sp0 argv envp uid).
  Hypothesis GEOM : launch_ok run_la sp0 (ed_top run_draw) argv envp run_execfn.
  Hypothesis CEIL : ceil_ok sp0.

  Lemma heap_init : RHEAP (ps_init (reservedZ psegs)) [] m /\ rw_cells psegs m RAUXV_CELL [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp))].
  Proof.
    apply RMalloc_ifaceP.RHEAP_init_proof; [| exact LIBC1| exact LIBC2| exact GOTG| exact GUARD| exact MI].
    intros a Ha. apply NONE; [lia|]. unfold crt_written. cbn. lia.
  Qed.

  Lemma rauxv_ok_init : rauxv_ok m (bv_unsigned sp0).
  Proof.
    (* the proof over rauxv_ok, keeping CEIL and rr_secret *)
    ltac2:(KReplay.run1 (kr_t_Drv_main_A ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000p,4RN__p,3sp0p,4argvp,4envpp,3uidp,1mp,3IMGp,4GEOMO8g001PS10g001kS11g003BS12p,1mg004XS13g005BS14g005`S15Q15Q15Q15Q15Q15g006ES16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<p,3sp0O2S1=g006jS1>g008<S1?Q1<g008bS1@p,4argvO1O2O1O4S1AQ10Q11Q12p,1mg00:7S1BQ1=g00:TS1CQ18O1S1DO2g00;2S1Eg00<ES1Fg00<bS1GQ1<O1S1Hg00=Eg00>_g00?ZS1Ip,4RN__O1O1S1Jp,4argvp,4envpg00@oS1Kp,4RN__O1O4g00BFS1LQ1HQ1?Q1<g00BfS1MO2S1Ng00CDS1OQ1HO1S1PO3S1QO3O1O4S1RQ10Q11Q12p,1mg00Cdp,3sp0p,4argvO2Q1EQ1FQ1Hg00E>Q1Jp,4argvp,4envpQ1Kp,4RN__O1O4Q1QO3O1O4S1SQ10Q11Q12p,1mg00FXp,3sp0p,4argvp,4envpO3S1TQ1Eg00H2S1Ug00IJS1Vp,4RN__O1g00J]S1Wp,4RN__O1Q1?Q1<g00L0g00LNO1O2S1Xp,3uidg00NCS1Yp,4RN__O1Q1?Q1<g00OWS1Zg00Q0Q1Vp,4RN__O1O1S1[p,3sp0p,4argvp,4envpO4S1\O2Q1?Q1<g00QlQ1Jp,4argvp,4envpQ1Kp,4RN__O1O4O2S1]O7S1^O1O4S1_Q10Q11Q12p,1mg00SEQ1Jp,4argvp,4envpQ1Kp,4RN__O1O4S1`g00T^S1ap,4argvO1O4S1bQ10Q11Q12p,1mg00UbQ1Jp,4argvp,4envpQ1Kp,4RN__O1O4Q1ap,4envpO1O4S1cQ11Q12p,1mQ1\g00W;Q1Ip,4RN__O1O1S1dO4S1eO2S1fO2S1gO2S1hO2S1iO2S1jO2Q10Q1AQ1jg00XUp,4CE__p,4RN__p,1mQ1=O4S1kf0Q1AQ1jQ10Q1RQ1iQ1kf0Q1RQ1iQ10Q1SQ1hQ1kf0Q1SQ1hQ10Q1_Q1gQ1kf0Q1_Q1gQ10Q1bQ1fQ1kf0Q1bQ1fQ10Q1cQ1eQ1kf0Q1cQ1eg00Z8p,4RN__p,3sp0p,4argvp,4envpp,3uidp,4GEOMO6Q10g00[VS1lg00\0S1mQ1BQ1=g00\NS1ng00\nS1oQ1GQ14Q18O1O1S1pg00]Np,3sp0p,4argvp,4envpp,3uidp,4RN__O5O2S1qO1S1rO2Q13Q1<Q1JO2S1sO3S1tg00^eS1uQ1sQ1CQ15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q1;O1S1vO1O1S1wO1O1O1S1xO1O1O1O1O1O1O1O1O1O1O1S1yO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1zO2S1{O2Q10Q1tQ1{Q1kf0Q1tQ1{g00_Ap,4RN__p,3sp0p,4argvp,4envpp,4GEOMO5Q1uQ1BQ1BQ1=g00``S1|Q1DQ1BQ1@p,4argvO1g00a=p,4envpO1O2S1}O2O2Q1CQ15Q15Q15g00bRS1~Q1~Q1~Q15Q16O1O1S20O1S21O1S22O1S23O1O1O1O2Q1`O2p,4GEOMQ10g00c7S24Q1[p,3sp0Q1Jp,4argvp,4envpQ1Kp,4RN__O1O6S25Q1uQ1sg00dOO2S26O2Q10Q25Q26Q1kf0Q25Q26g00eJQ1[p,3sp0Q1Jp,4argvp,4envpQ1Kp,4RN__O1f1O7Q1uQ1BQ1=g00ffS27Q1[p,4argvp,4envpO3S28O2S29Q1`O2g00h?Q1[p,4argvp,4envpO3Q1lQ1mQ28Q1BQ1BQ1BQ1|Q1DQ1BQ1}Q1CQ1~Q16O1O1S2:O2O2S2;Q1|Q1CQ19O1S2<Q1ng00i[S2=Q1[O1S2>O1S2?O2O2Q1ng00jZp,4argvp,4envpO2S2@O1S2AO2Q2<O2O3g00l2p,4argvp,4envpQ1Kp,4RN__O1O3Q1lQ1mg00mIp,4argvp,4envpQ1Kp,4RN__O1O3S2BQ1BQ1BQ1Bg00n]S2Cp,4argvO1Q2Cp,4envpO1O2Q1nQ1oQ1pQ1Kp,4RN__O1O2S2DO1S2EO2Q1CQ16O1O2O3g00oYS2Fp,4argvO1Q1uQ1MQ2Cp,4argvO1O2Q2Fp,4envpO1Q1uQ1MQ2Cp,4envpO1O2g011@Q1<p,3sp0O2Q10Q1uQ1MQ1=O2g0123S2GQ1=g012OQ1<O1O2O2g0138S2HQ1HQ1mQ13Q1<O1Q1LQ1Hg013TQ1Vp,4RN__O1O1S2IQ1LQ1Hg014Xg015XQ1Vp,4RN__O1O1S2JO1S2KQ1LQ1Hg016UQ2JO1S2LQ1LQ1Hg017UQ2JO1S2MQ1LQ1Hg018UQ2JO1S2NQ1LQ1Hg019UQ2JO1S2OQ1LQ1Hg01:TQ2JO1S2PQ1LQ1Hg01;SQ2JO1S2QQ1LQ1Hg01<RQ2JO1S2RQ1LQ1Hg01=QQ1Vp,4RN__O1O1S2SQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ1?Q1<Q1CQ1xO1O2S2TQ1LQ1HQ1?Q1<Q1CQ15Q15Q1~Q15Q15Q1~Q16O1O1S2UO1S2VO1S2WO1O1O1O2S2XQ1LQ1HQ1?Q1<Q1CQ15Q15Q15Q15Q15Q15Q1~Q1wO1O1O1O1O1O1O1O1O2S2YQ1LQ1HQ1?Q1<Q1CQ15Q15Q15Q1~Q1~Q16O1O1S2ZO1S2[O1S2\O1O1O2S2]Q1LQ1HQ1?Q1<Q1CQ15Q20O1S2^O1O2S2_Q1LQ1HQ1NQ1LQ1HQ1NQ1LQ1HQ1XQ1LQ1Hp,3uidQ1LQ1Hp,3uidQ1LQ1HQ1Yp,4RN__O1Q1LQ1HQ1Yp,4RN__O1Q1LQ1HQ1NQ1LQ1HQ1]Q1PO3S2`O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O4S2ag01>TS2bQ1mO1g01?4S2cg01?RS2dQ1oQ1mQ1FQ1mQ1LQ1mQ1CQ1~Q19O1O1S2eQ1LQ1mg01@1S2fQ1mg01@MS2gf0Q1MO4Q1LQ1mQ1CQ15Q15Q2^O1S2hO1O1S2iQ1LQ1mQ2fQ1mg01@lS2jQ2gO1f0Q1MO4Q1LQ1mQ1CQ1~Q2hO1O1S2kQ1LQ1mQ2fQ1mQ2jQ2jQ2gO1O1S2lf0Q1MO4Q1LQ1mQ1CQ15Q1~Q2^O1S2mO1O1S2nQ1LQ1mQ2fQ1mQ2jQ2lO1S2of0Q1MO4Q1LQ1mQ1CQ1~Q2mO1O1S2pQ1LQ1mQ2fQ1mQ2jQ2oO1S2qf0Q1MO4Q1LQ1mQ1CQ15Q15Q21O1S2rO1O1S2sQ1LQ1mQ2fQ1mQ2jQ2qO1S2tf0Q1MO4Q1LQ1mQ1CQ1~Q2rO1O1S2uQ1LQ1mQ2fQ1mQ2jQ2tO1S2vf0Q1MO4Q1LQ1mQ1CQ23O1S2wQ1LQ1mQ2fQ1mQ2jQ2vO1S2xf0Q1MO4Q1LQ1mQ1CQ1~Q22O1O1S2yQ1LQ1mQ2fQ1mQ2jQ2xO1S2zf0Q1MO4Q1LQ1mQ1CQ1~Q2WO1O1S2{Q1LQ1mQ2fQ1mQ2jQ2zO1S2|f0Q1MO4Q1LQ1mQ2<Q1LQ1mQ2fQ1mQ2jQ2|O1S2}f0Q1MO4Q1LQ1mQ1CQ2UO1S2~Q1LQ1mQ2fQ1mQ2jQ2}O1S30f0Q1MO4Q1LQ1mQ1CQ1~Q18O1O1S31Q1LQ1mQ2fQ1mQ2jQ30O1S32f0Q1MO4Q1LQ1mQ2:Q1LQ1mQ2fQ1mQ2jQ32O1S33f0Q1MO4Q1LQ1mQ1CQ17O1S34Q1LQ1mQ2fQ1mQ2jQ33O1S35f0Q1MO4Q1LQ1mQ1CQ20O1S36Q1LQ1mQ2fQ1mQ2jQ35O1S37f0Q1MO4Q1LQ1mQ1CQ2ZO1S38Q1LQ1mQ2fQ1mQ2jQ37O1S39f0Q1MO4Q1LQ1mQ1DQ1LQ1mQ2fQ1mQ2jQ39O1S3:f0Q1MO4Q1LQ1mQ1CQ1~Q17O1S3;O1S3<Q1LQ1mQ2fQ1mQ2jQ3:O1S3=f0Q1MO4Q1LQ1mQ1CQ21O1S3>Q1LQ1mQ2fQ1mQ2jQ3=O1S3?f0Q1MO4Q1LQ1mQ1CQ2VO1S3@Q1LQ1mQ2fQ1mQ2jQ3?O1S3Af0Q1MO4Q1LQ1mQ1CQ1~Q2UO1S3BO1S3CQ1LQ1mQ2fQ1mQ2jQ3AO1S3Df0Q1MO4Q1LQ1mQ1CQ2[O1S3EQ1LQ1mQ2fQ1mQ2jQ3DO1S3Ff0Q1MO4Q1LQ1mQ1CQ22O1S3GQ1LQ1mQ2fQ1mQ2jQ3FO1S3Hf0Q1MO4Q1LQ1mQ1CQ2WO1S3IQ1LQ1mQ1\Q1LQ1mQ1CQ1~Q1~Q2ZO1O1O1S3JQ1LQ1mQ2fQ1mQ2jQ3HO1S3Kf0Q1MO4Q1OQ1mO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q1FQ1mg01AKS3LQ2bQ1mO1Q1[Q1LQ1mQ1CQ1~Q3BO1O1S3MQ1LQ1mQ1CQ2\O1S3NQ1LQ1mQ3NQ1LQ1mQ1CQ1:O1S3OQ1OQ1mO1O3O3O3O3S3PQ1OQ1mO1i201rn0112000020000Q1LQ1mQ1MQ1LQ1mQ1MQ1OQ1mO1O3O3S3QO3O3S3RO2Q2dQ1lQ1mQ1nf0O1Q1|Q1CQ15Q16O1O1S3SQ1nQ3LQ2dQ1[Q2jQ2jQ2jQ2jQ2jQ3KO1O1O1S3TO1O1S3UQ3Ti214rseqn0112100020000O1O2O3i221npB0122Q1[Q3LQ3LQ11Q12p,1mQ1TQ1EQ1UQ1Vp,4RN__O1Q1Wp,4RN__O1Q1Xp,3uidQ1Yp,4RN__O1Q1?Q1<Q1Zf0p,3sp0p,4argvp,4envpO4O2Q1]O7O1O4S3VQ11Q12p,1mQ1Zf1p,3sp0p,4argvp,4envpO4Q1dO4S3WQ24f2p,3sp0Q1Jp,4argvp,4envpQ1Kp,4RN__O1O6S3XQ1uQ1BQ1=Q27f3p,4argvp,4envpO3O2Q1`O2S3YQ1lQ1mQ27f4p,4argvp,4envpO3Q1BQ1BQ1BQ2;Q1|Q2<Q1nQ2=f4O1O1O2O2Q2AO2Q2<O2O3S3ZQ1lQ1mQ1nQ1oQ1mQ1FQ1mQ1LQ1mQ2eQ1LQ1mQ2fQ1mQ2gf7Q1MO4Q1LQ1mQ2iQ1LQ1mQ2fQ1mQ2jQ2gO1f7Q1MO4Q1LQ1mQ2kQ1LQ1mQ2fQ1mQ2lf7Q1MO4Q1LQ1mQ2nQ1LQ1mQ2fQ1mQ2of7Q1MO4Q1LQ1mQ2pQ1LQ1mQ2fQ1mQ2qf7Q1MO4Q1LQ1mQ2sQ1LQ1mQ2fQ1mQ2tf7Q1MO4Q1LQ1mQ2uQ1LQ1mQ2fQ1mQ2vf7Q1MO4Q1LQ1mQ2wQ1LQ1mQ2fQ1mQ2xf7Q1MO4Q1LQ1mQ2yQ1LQ1mQ2fQ1mQ2zf7Q1MO4Q1LQ1mQ2{Q1LQ1mQ2fQ1mQ2|f7Q1MO4Q1LQ1mQ2<Q1LQ1mQ2fQ1mQ2}f7Q1MO4Q1LQ1mQ2~Q1LQ1mQ2fQ1mQ30f7Q1MO4Q1LQ1mQ31Q1LQ1mQ2fQ1mQ32f7Q1MO4Q1LQ1mQ2:Q1LQ1mQ2fQ1mQ33f7Q1MO4Q1LQ1mQ34Q1LQ1mQ2fQ1mQ35f7Q1MO4Q1LQ1mQ36Q1LQ1mQ2fQ1mQ37f7Q1MO4Q1LQ1mQ38Q1LQ1mQ2fQ1mQ39f7Q1MO4Q1LQ1mQ1DQ1LQ1mQ2fQ1mQ3:f7Q1MO4Q1LQ1mQ3<Q1LQ1mQ2fQ1mQ3=f7Q1MO4Q1LQ1mQ3>Q1LQ1mQ2fQ1mQ3?f7Q1MO4Q1LQ1mQ3@Q1LQ1mQ2fQ1mQ3Af7Q1MO4Q1LQ1mQ3CQ1LQ1mQ2fQ1mQ3Df7Q1MO4Q1LQ1mQ3EQ1LQ1mQ2fQ1mQ3Ff7Q1MO4Q1LQ1mQ3GQ1LQ1mQ2fQ1mQ3Hf7Q1MO4Q1LQ1mQ3IQ1LQ1mQ1Zf5p,3sp0p,4argvp,4envpO4S3[Q1LQ1mQ3JQ1LQ1mQ2fQ1mQ3Kf7Q1MO4Q1OQ1mO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q1FQ1mQ3LQ2bQ1mO1f5Q3PQ1OQ1mO1n0112000020000Q3QO3O3O2O1Q1|Q3SQ1nQ3LQ2df5Q3UQ3Tn0112100020000O1O2O3i232HLpB1123i242SBpB1124i251GpB1125i263RNDpB1126i274AUXWpB1127f0Q11Q12p,1mQ1TQ1EQ1UQ1Vp,4RN__O1Q1Wp,4RN__O1Q1Xp,3uidQ1Yp,4RN__O1Q1?Q1<Q1Zg01AkS3\p,3sp0p,4argvp,4envpO4S3]O2S3^Q1]O7O1O4S3_Q11Q12p,1mQ3]Q1dO4S3`Q24Q3\p,3sp0Q1Jp,4argvp,4envpQ1Kp,4RN__O1O6S3aQ1uQ1BQ1=Q27Q3\p,4argvp,4envpO3S3bO2Q1`O2S3cQ1lQ1mQ3bQ1BQ1BQ1BQ2;Q1|Q2<Q1nQ2=Q3\O1O1S3dO2O2Q2AO2Q2<O2O3S3eg01BKS3fQ1mQ1|Q3SQ1nQ3UO1O2O2pB0123pB0124pB0125pB0126pB0127Q11Q12p,1mQ1TQ1EQ1UQ1Vp,4RN__O1Q1Wp,4RN__O1Q1Xp,3uidQ1Yp,4RN__O1Q1?Q1<Q1Zg01BeS3gp,3sp0p,4argvp,4envpO4S3hO2S3iQ1]O7O1O4S3jQ11Q12p,1mQ3hQ1dO4S3kQ24Q3gp,3sp0Q1Jp,4argvp,4envpQ1Kp,4RN__O1O6S3lQ1uQ1BQ1=Q27Q3gp,4argvp,4envpO3S3mO2Q1`O2S3nQ1lQ1mQ3mQ1BQ1BQ1BQ2;Q1|Q2<Q1nQ2=Q3gO1O1S3oO2O2Q2AO2Q2<O2O3S3pQ3fQ1mQ1|Q3SQ1nQ3TO1O2O2pB0123pB0124pB0125pB0126pB0127i281bn0112801020101fLfCf9f7f6O5pB2128Q1oQ1HQ2HQ1mQ1Hg01CES3qQ3RO4O2g01D_Q1mQ1HQ3qQ3RO4O6Q1lQ1mQ1nQ1oQ1Hg01E>S3rf0Q1[Q1\O3O2O1Q1|Q3SQ2?O2S3sO3S3teQ3tg01FcS3uQ1mQ1mg01G=S3vQ2bQ1mO1Q2bQ1mO1Q3vQ3LQ3LQ3vQ1mQ1mQ10g01GWS3wQ12p,1mg01HoS3xQ1Lg01JSS3yg01KjS3zQ3qf3O1O1Q1OQ3yO1O3O4Q10Q11Q12p,1mf3Q1EQ3rf2f1f0O3S3{O1S3|O4Q10Q11Q12p,1mQ1Bf0Q1DO2S3}Q1>g01MAp,4RN__O1O1S3~O4S40Q10Q1ug01NWS41p,4CE__O1Q1=O2S42Q10Q1uQ1=f3O2Q10Q1uQ1Bf3Q1|Q1DQ1nQ1oQ1HQ3{O2O1O2S43O2g01P7Q3SQ1CQ1;O1S44O2S45O2Q10Q1uQ1=Q3}O2Q10Q1uQ1Bf0Q2<O2Q45O2Q10Q1uQ1Mf0O2Q2Gf0Q45O2O2O2O2S46O2O2O2O2O2O2i293rndpB0129O2pB0120O2i2:2vspB012:O2i2;2avpB012;Q1TQ3uQ2bQ1mO1Q2bQ1mO1Q3vQ3LQ3LQ3vQ1mQ1mQ10Q3wQ12p,1mQ3xQ1LQ3yQ3zQ3qQ1TO1O1Q1OQ3yO1O3O4S47Q10Q11Q12p,1mQ1TQ3|O4Q10Q40Q10Q42Q10Q1uQ1=Q1TO2S48Q10Q1uQ1BQ1TQ43O2Q45O2Q46O2O2O2O2O2O2pB0129O2pB0120O2pB012:f1Q3uQ3LQ3LQ3vQ1mQ1mQ10Q47Q10Q11Q12p,1mQ1TQ1EQ3rf3f1f0O3S49O1O4Q10Q40Q10Q42Q10Q48Q10Q1uQ1BQ1TQ1|Q1DQ1nQ1oQ1HQ49O2O1O2O2Q45O2Q46O2O2O2O2O2O2pB0129O2pB0120Q1[Q3uQ1mQ1mQ10Q47Q10Q11Q12p,1mQ1TQ1EQ3rf2Q1[f0O3S4:O1O4Q10Q40Q10Q42Q10Q48Q10Q1uQ1BQ1TQ1|Q1DQ1nQ1oQ1HQ4:O2O1O2O2Q45O2Q46O2O2O2O2O2O2pB0129Q1\g01PTS4;Q47Q10Q11Q12p,1mQ1TQ1EQ3rf1Q1[Q1\O3S4<O1O4S4=Q10Q11Q12p,1mQ1BQ1\Q1DO2S4>Q3~O4S4?Q10Q42Q10Q48Q10Q1uQ1BQ1TQ1|Q1DQ1nQ1oQ1HQ4<O2O1S4@O2O2Q45O2Q10Q1uQ1=Q4>O2Q10Q1uQ1BQ1\Q2<O2Q45O2Q10Q1uQ1MQ1\O2Q2GQ1\Q45O2O2O2O2S4AO2O2O2S4BO2S4CO2g01Pog01QJp,4CE__p,4RN__g01Rlg01TDQ12O1O1Q1Og01U^O1p,1mO5Q3wQ12p,1mQ3xQ1LQ3yQ3zQ1?Q1<Q1TO2O1Q1OQ3yO1O3O4g01W>O3Q4;Q4=Q4CQ1[Q3LQ3LQ3VQ3WQ3XQ3YQ3ZQ1lQ1mQ1nQ1oQ1HQ3rQ2af5Q3[O3O2O1Q1|Q3SQ1nQ2=f5O1O1O2O3Q1lQ2bQ1HO1S4DQ1FQ1HQ1LQ1HQ1?Q1<Q2eO2S4EQ1LQ1HQ2IQ1LQ1HQ1?Q1<Q2iO2S4FQ1LQ1HQ2KQ1LQ1HQ1?Q1<Q2kO2S4GQ1LQ1HQ2LQ1LQ1HQ1?Q1<Q2nO2S4HQ1LQ1HQ2MQ1LQ1HQ1?Q1<Q2pO2S4IQ1LQ1HQ2NQ1LQ1HQ1?Q1<Q2sO2S4JQ1LQ1HQ2OQ1LQ1HQ1?Q1<Q2uO2S4KQ1LQ1HQ2PQ1LQ1HQ1?Q1<Q2wO2S4LQ1LQ1HQ2QQ1LQ1HQ1?Q1<Q2yO2S4MQ1LQ1HQ2RQ1LQ1HQ1?Q1<Q2{O2S4NQ1LQ1HQ2SQ1LQ1HQ1?Q1<Q2<O2S4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ1?Q1<Q2~O2S4PQ1LQ1HQ2TQ1LQ1HQ1?Q1<Q31O2S4QQ1LQ1HQ2XQ1LQ1HQ1?Q1<Q2:O2S4RQ1LQ1HQ2YQ1LQ1HQ1?Q1<Q34O2S4SQ1LQ1HQ2]Q1LQ1HQ1?Q1<Q36O2S4TQ1LQ1HQ2_Q1LQ1HQ1?Q1<Q38O2S4UQ1LQ1HQ1NQ1LQ1HQ1?Q1<Q1DO2S4VQ1LQ1HQ1NQ1LQ1HQ1?Q1<Q3<O2S4WQ1LQ1HQ1XQ1LQ1HQ1?Q1<Q3>O2S4XQ1LQ1Hp,3uidQ1LQ1HQ1?Q1<Q3@O2S4YQ1LQ1Hp,3uidQ1LQ1HQ1?Q1<Q3CO2S4ZQ1LQ1HQ1Yp,4RN__O1Q1LQ1HQ1?Q1<Q3EO2S4[Q1LQ1HQ1Yp,4RN__O1Q1LQ1HQ1?Q1<Q3GO2S4\Q1LQ1HQ1NQ1LQ1HQ1?Q1<Q3IO2S4]Q1LQ1HQ1?Q1<Q1Zf6p,3sp0p,4argvp,4envpO4S4^O2Q1LQ1HQ1?Q1<Q3JO2S4_Q2`O3S4`O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q1FQ1HQ3LQ4Df6Q1LQ1HQ1?Q1<Q3MO2S4aQ1LQ1HQ1?Q1<Q3NO2S4bQ1LQ1HQ4bQ1LQ1HQ1?Q1<Q3OO2S4cQ1PO3O3O3O3S4dQ1Pn0100000020100Q1LQ1HQ1NQ1QO3S4eO3O3Q2HQ1mQ1HQ1mQ1?Q1<f0O2i2<1zpB012<S4fQ1FQ1mQ1LQ1mQ2eQ1LQ1mQ2fQ1mQ2gQ2aQ1MO4S4gQ1LQ1mQ2iQ1LQ1mQ2fQ1mQ2jQ2gO1Q2aQ1MO4S4hQ1LQ1mQ2kQ1LQ1mQ2fQ1mQ2lQ2aQ1MO4S4iQ1LQ1mQ2nQ1LQ1mQ2fQ1mQ2oQ2aQ1MO4S4jQ1LQ1mQ2pQ1LQ1mQ2fQ1mQ2qQ2aQ1MO4S4kQ1LQ1mQ2sQ1LQ1mQ2fQ1mQ2tQ2aQ1MO4S4lQ1LQ1mQ2uQ1LQ1mQ2fQ1mQ2vQ2aQ1MO4S4mQ1LQ1mQ2wQ1LQ1mQ2fQ1mQ2xQ2aQ1MO4S4nQ1LQ1mQ2yQ1LQ1mQ2fQ1mQ2zQ2aQ1MO4S4oQ1LQ1mQ2{Q1LQ1mQ2fQ1mQ2|Q2aQ1MO4S4pQ1LQ1mQ2<Q1LQ1mQ2fQ1mQ2}Q2aQ1MO4S4qQ1LQ1mQ2~Q1LQ1mQ2fQ1mQ30Q2aQ1MO4S4rQ1LQ1mQ31Q1LQ1mQ2fQ1mQ32Q2aQ1MO4S4sQ1LQ1mQ2:Q1LQ1mQ2fQ1mQ33Q2aQ1MO4S4tQ1LQ1mQ34Q1LQ1mQ2fQ1mQ35Q2aQ1MO4S4uQ1LQ1mQ36Q1LQ1mQ2fQ1mQ37Q2aQ1MO4S4vQ1LQ1mQ38Q1LQ1mQ2fQ1mQ39Q2aQ1MO4S4wQ1LQ1mQ1DQ1LQ1mQ2fQ1mQ3:Q2aQ1MO4S4xQ1LQ1mQ3<Q1LQ1mQ2fQ1mQ3=Q2aQ1MO4S4yQ1LQ1mQ3>Q1LQ1mQ2fQ1mQ3?Q2aQ1MO4S4zQ1LQ1mQ3@Q1LQ1mQ2fQ1mQ3AQ2aQ1MO4S4{Q1LQ1mQ3CQ1LQ1mQ2fQ1mQ3DQ2aQ1MO4S4|Q1LQ1mQ3EQ1LQ1mQ2fQ1mQ3FQ2aQ1MO4S4}Q1LQ1mQ3GQ1LQ1mQ2fQ1mQ3HQ2aQ1MO4S4~Q1LQ1mQ3IQ1LQ1mQ4^Q1LQ1mQ3JQ1LQ1mQ2fQ1mQ3KQ2aQ1MO4Q1OQ1mO1O3O3S50O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q1FQ1mQ3LQ2bQ1mO1f6Q3PQ1OQ1mO1n0112000020000Q3QO3O3O4O3i2=2LRpB112=pB1123pB1124pB1125pB1126pB1127f0Q3_Q3`Q3aQ3cQ3eQ1lQ1mQ1nQ1oQ1HQ3rQ2aQ3\Q3]O3O2O1Q1|Q3SQ3dO2O3Q2cQ1HQ2IQ1HQ1lQ4DQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1HQ2_Q1LQ1HQ4UQ1LQ1HQ1NQ1LQ1HQ4VQ1LQ1HQ1NQ1LQ1HQ4WQ1LQ1HQ1XQ1LQ1HQ4XQ1LQ1Hp,3uidQ1LQ1HQ4YQ1LQ1Hp,3uidQ1LQ1HQ4ZQ1LQ1HQ1Yp,4RN__O1Q1LQ1HQ4[Q1LQ1HQ1Yp,4RN__O1Q1LQ1HQ4\Q1LQ1HQ1NQ1LQ1HQ4]Q1LQ1HQ3^Q1LQ1HQ4_Q1LQ1HQ1]Q1LQ1HQ4aQ1LQ1HQ4bQ1LQ1HQ4bQ1LQ1HQ4cQ4eO3O3O3O3S51O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S52Q1LQ1HQ4EQ1LQ1Hf0Q1LQ1HQ4FQ1LQ1HQ1?Q1<Q13Q1<Q2KO2O2S53Q1LQ1HQ4GQ1LQ1HQ1?Q1<Q13Q1<Q2LO2O2S54Q1LQ1HQ4HQ1LQ1HQ1?Q1<Q13Q1<Q2MO2O2S55Q1LQ1HQ4IQ1LQ1HQ1?Q1<Q13Q1<Q2NO2O2S56Q1LQ1HQ4JQ1LQ1HQ1?Q1<Q13Q1<Q2OO2O2S57Q1LQ1HQ4KQ1LQ1HQ1?Q1<Q13Q1<Q2PO2O2S58Q1LQ1HQ4LQ1LQ1HQ1?Q1<Q13Q1<Q2QO2O2S59Q1LQ1HQ4MQ1LQ1HQ1?Q1<Q13Q1<Q2RO2O2S5:Q1LQ1HQ4NQ1LQ1HQ1?Q1<Q13Q1<Q2SO2O2S5;Q1LQ1HQ4OQ1LQ1HQ1?Q1<Q13Q1<Q1Wp,4RN__O1O2O2S5<Q1LQ1HQ4PQ1LQ1HQ1?Q1<Q13Q1<Q2TO2O2S5=Q1LQ1HQ4QQ1LQ1HQ1?Q1<Q13Q1<Q2XO2O2S5>Q1LQ1HQ4RQ1LQ1HQ1?Q1<Q13Q1<Q2YO2O2S5?Q1LQ1HQ4SQ1LQ1HQ1?Q1<Q13Q1<Q2]O2O2S5@Q1LQ1HQ4TQ1LQ1HQ1?Q1<Q13Q1<Q2_O2O2S5AQ1LQ1HQ4UQ1LQ1HQ1?Q1<Q13Q1<Q1NO2O2S5BQ1LQ1HQ4VQ1LQ1HQ5BQ1LQ1HQ4WQ1LQ1HQ1?Q1<Q13Q1<Q1XO2O2S5CQ1LQ1HQ4XQ1LQ1HQ1?Q1<Q13Q1<p,3uidO2O2S5DQ1LQ1HQ4YQ1LQ1HQ5DQ1LQ1HQ4ZQ1LQ1HQ1?Q1<Q13Q1<Q1Yp,4RN__O1O2O2S5EQ1LQ1HQ4[Q1LQ1HQ5EQ1LQ1HQ4\Q1LQ1HQ5BQ1LQ1HQ4]Q1LQ1HQ3^Q1LQ1HQ4_Q1LQ1HQ1?Q1<Q13Q1<Q1]O2O2S5FQ51O3O3O3O3S5GO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S5HO3O3S5IO3O3S5JO3O3S5KO3O3S5LO3O3S5MO3O3S5NO3O3S5OO3O3S5PO3O3S5QO3O3S5RO3O3S5SO3O3S5TO3O3S5UO3O3S5VO3O3O3O3O3pB0128Q2cQ1HQ2KQ1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1Hf0Q5VO3O3O3O3O3pB0128Q2cQ1HQ2LQ1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1Hf0Q5UO3O3O3O3O3O3O3pB0128Q2cQ1HQ2MQ1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1Hf0Q5TO3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2NQ1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1Hf0Q5SO3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2OQ1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1Hf0Q5RO3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2PQ1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1Hf0Q5QO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2QQ1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1Hf0Q5PO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2RQ1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1Hf0Q5OO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2SQ1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1Hf0Q5NO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ1Wp,4RN__O1Q1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1Hf0Q5MO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2TQ1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1Hf0Q5LO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2XQ1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1Hf0Q5KO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2YQ1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1Hf0Q5JO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2]Q1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1Hf0Q5IO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2_Q1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1Hf0Q5HO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ1NQ1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1HQ2_Q1LQ1HQ4UQ1LQ1Hf0Q1LQ1HQ4VQ1LQ1Hf0Q1LQ1HQ4WQ1LQ1HQ5CQ1LQ1HQ4XQ1LQ1HQ5DQ1LQ1HQ4YQ1LQ1HQ5DQ1LQ1HQ4ZQ1LQ1HQ5EQ1LQ1HQ4[Q1LQ1HQ5EQ1LQ1HQ4\Q1LQ1Hf0Q5GO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ1XQ1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1HQ2_Q1LQ1HQ4UQ1LQ1HQ1NQ1LQ1HQ4VQ1LQ1HQ1NQ1LQ1HQ4WQ1LQ1Hf0Q1LQ1HQ4XQ1LQ1HQ5DQ1LQ1HQ4YQ1LQ1HQ5DQ1LQ1HQ4ZQ1LQ1HQ5EQ1LQ1HQ4[Q1LQ1HQ5EQ1LQ1HQ4\Q1LQ1HQ1NQ5GO3O3S5WO3O3O3O3S5XO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1Hp,3uidQ1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1HQ2_Q1LQ1HQ4UQ1LQ1HQ1NQ1LQ1HQ4VQ1LQ1HQ1NQ1LQ1HQ4WQ1LQ1HQ1XQ1LQ1HQ4XQ1LQ1Hf0Q1LQ1HQ4YQ1LQ1Hf0Q5XO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ1Yp,4RN__O1Q1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1HQ2_Q1LQ1HQ4UQ1LQ1HQ1NQ1LQ1HQ4VQ1LQ1HQ1NQ1LQ1HQ4WQ1LQ1HQ1XQ1LQ1HQ4XQ1LQ1Hp,3uidQ1LQ1HQ4YQ1LQ1Hp,3uidQ1LQ1HQ4ZQ1LQ1Hf0Q1LQ1HQ4[Q1LQ1Hf0Q5WO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ1]Q1HQ1lQ4DQ52Q1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1HQ2_Q1LQ1HQ4UQ1LQ1HQ1NQ1LQ1HQ4VQ1LQ1HQ1NQ1LQ1HQ4WQ1LQ1HQ1XQ1LQ1HQ4XQ1LQ1Hp,3uidQ1LQ1HQ4YQ1LQ1Hp,3uidQ1LQ1HQ4ZQ1LQ1HQ1Yp,4RN__O1Q1LQ1HQ4[Q1LQ1HQ1Yp,4RN__O1Q1LQ1HQ4\Q1LQ1HQ1NQ1LQ1HQ4]Q1LQ1HQ3^Q1LQ1HQ4_Q1LQ1Hf0Q51O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q3fQ4DQ52O2Q5Fg01Y2S5YQ1]O1S5ZO6Q5EQ5YQ1Yp,4RN__O1O1S5[O6Q5DQ5Yp,3uidO1O6Q5CQ5YQ1XO1S5\O6Q5BQ5YQ1NO1S5]O6Q5AQ5YQ2_O1S5^O6Q5@Q5YQ2]O1S5_O6Q5?Q5YQ2YO1S5`O6Q5>Q5YQ2XO1S5aO6Q5=Q5YQ2TO1S5bO6Q5<Q5YQ1Wp,4RN__O1O1S5cO6Q5;Q5YQ2SO1S5dO6Q5:Q5YQ2RO1S5eO6Q59Q5YQ2QO1S5fO6Q58Q5YQ2PO1S5gO6Q57Q5YQ2OO1S5hO6Q56Q5YQ2NO1S5iO6Q55Q5YQ2MO1S5jO6Q54Q5YQ2LO1S5kO6Q53Q5YQ2KO1S5lO6Q1?Q1<Q13Q1<Q2IO2O2S5mQ5YQ2IO1S5nO6Q1lQ4DQ1FQ1HQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1HQ2_Q1LQ1HQ4UQ1LQ1HQ1NQ1LQ1HQ4VQ1LQ1HQ1NQ1LQ1HQ4WQ1LQ1HQ1XQ1LQ1HQ4XQ1LQ1Hp,3uidQ1LQ1HQ4YQ1LQ1Hp,3uidQ1LQ1HQ4ZQ1LQ1HQ1Yp,4RN__O1Q1LQ1HQ4[Q1LQ1HQ1Yp,4RN__O1Q1LQ1HQ4\Q1LQ1HQ1NQ1LQ1HQ4]Q1LQ1HQ3^Q4`O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q1FQ1HQ4dQ4eO3O3Q2HQ1mQ1HQ4fQ1FQ1mQ1LQ1mQ2eQ1LQ1mQ4gQ1LQ1mQ2iQ1LQ1mQ4hQ1LQ1mQ2kQ1LQ1mQ4iQ1LQ1mQ2nQ1LQ1mQ4jQ1LQ1mQ2pQ1LQ1mQ4kQ1LQ1mQ2sQ1LQ1mQ4lQ1LQ1mQ2uQ1LQ1mQ4mQ1LQ1mQ2wQ1LQ1mQ4nQ1LQ1mQ2yQ1LQ1mQ4oQ1LQ1mQ2{Q1LQ1mQ4pQ1LQ1mQ2<Q1LQ1mQ4qQ1LQ1mQ2~Q1LQ1mQ4rQ1LQ1mQ31Q1LQ1mQ4sQ1LQ1mQ2:Q1LQ1mQ4tQ1LQ1mQ34Q1LQ1mQ4uQ1LQ1mQ36Q1LQ1mQ4vQ1LQ1mQ38Q1LQ1mQ4wQ1LQ1mQ1DQ1LQ1mQ4xQ1LQ1mQ3<Q1LQ1mQ4yQ1LQ1mQ3>Q1LQ1mQ4zQ1LQ1mQ3@Q1LQ1mQ4{Q1LQ1mQ3CQ1LQ1mQ4|Q1LQ1mQ3EQ1LQ1mQ4}Q1LQ1mQ3GQ1LQ1mQ4~Q1LQ1mQ3IQ1LQ1mQ3]Q50O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q1FQ1mQ3PQ3QO3O3O4O3epB012=pB0123pB0124pB0125pB0126pB0127Q3jQ3kQ3lQ3nQ3pQ1lQ1mQ1nQ1oQ1HQ3rQ2aQ3gQ3hO3O2O1Q1|Q3SQ3oO2O3Q2cQ1HQ2IQ1HQ1lQ4DQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1HQ2_Q1LQ1HQ4UQ1LQ1HQ1NQ1LQ1HQ4VQ1LQ1HQ1NQ1LQ1HQ4WQ1LQ1HQ1XQ1LQ1HQ4XQ1LQ1Hp,3uidQ1LQ1HQ4YQ1LQ1Hp,3uidQ1LQ1HQ4ZQ1LQ1HQ1Yp,4RN__O1Q1LQ1HQ4[Q1LQ1HQ1Yp,4RN__O1Q1LQ1HQ4\Q1LQ1HQ1NQ1LQ1HQ4]Q1LQ1HQ3iQ1LQ1HQ4_Q1LQ1HQ1]Q4eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S5oQ1LQ1HQ4EQ1LQ1Hf0Q1LQ1HQ4FQ1LQ1HQ53Q1LQ1HQ4GQ1LQ1HQ54Q1LQ1HQ4HQ1LQ1HQ55Q1LQ1HQ4IQ1LQ1HQ56Q1LQ1HQ4JQ1LQ1HQ57Q1LQ1HQ4KQ1LQ1HQ58Q1LQ1HQ4LQ1LQ1HQ59Q1LQ1HQ4MQ1LQ1HQ5:Q1LQ1HQ4NQ1LQ1HQ5;Q1LQ1HQ4OQ1LQ1HQ5<Q1LQ1HQ4PQ1LQ1HQ5=Q1LQ1HQ4QQ1LQ1HQ5>Q1LQ1HQ4RQ1LQ1HQ5?Q1LQ1HQ4SQ1LQ1HQ5@Q1LQ1HQ4TQ1LQ1HQ5AQ1LQ1HQ4UQ1LQ1HQ5BQ1LQ1HQ4VQ1LQ1HQ5BQ1LQ1HQ4WQ1LQ1HQ5CQ1LQ1HQ4XQ1LQ1HQ5DQ1LQ1HQ4YQ1LQ1HQ5DQ1LQ1HQ4ZQ1LQ1HQ5EQ1LQ1HQ4[Q1LQ1HQ5EQ1LQ1HQ4\Q1LQ1HQ5BQ1LQ1HQ4]Q1LQ1HQ3iQ1LQ1HQ4_Q1LQ1HQ5FQ4eO3O3O3O3S5pO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S5qO3O3S5rO3O3S5sO3O3S5tO3O3S5uO3O3S5vO3O3S5wO3O3S5xO3O3S5yO3O3S5zO3O3S5{O3O3S5|O3O3S5}O3O3S5~O3O3S60O3O3O3O3O3pB0128Q2cQ1HQ2KQ1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1Hf0Q60O3O3O3O3O3pB0128Q2cQ1HQ2LQ1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1Hf0Q5~O3O3O3O3O3O3O3pB0128Q2cQ1HQ2MQ1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1Hf0Q5}O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2NQ1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1Hf0Q5|O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2OQ1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1Hf0Q5{O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2PQ1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1Hf0Q5zO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2QQ1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1Hf0Q5yO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2RQ1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1Hf0Q5xO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2SQ1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1Hf0Q5wO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ1Wp,4RN__O1Q1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1Hf0Q5vO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2TQ1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1Hf0Q5uO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2XQ1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1Hf0Q5tO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2YQ1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1Hf0Q5sO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2]Q1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1Hf0Q5rO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ2_Q1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1Hf0Q5qO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ1NQ1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1HQ2_Q1LQ1HQ4UQ1LQ1Hf0Q1LQ1HQ4VQ1LQ1Hf0Q1LQ1HQ4WQ1LQ1HQ5CQ1LQ1HQ4XQ1LQ1HQ5DQ1LQ1HQ4YQ1LQ1HQ5DQ1LQ1HQ4ZQ1LQ1HQ5EQ1LQ1HQ4[Q1LQ1HQ5EQ1LQ1HQ4\Q1LQ1Hf0Q5pO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ1XQ1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1HQ2_Q1LQ1HQ4UQ1LQ1HQ1NQ1LQ1HQ4VQ1LQ1HQ1NQ1LQ1HQ4WQ1LQ1Hf0Q1LQ1HQ4XQ1LQ1HQ5DQ1LQ1HQ4YQ1LQ1HQ5DQ1LQ1HQ4ZQ1LQ1HQ5EQ1LQ1HQ4[Q1LQ1HQ5EQ1LQ1HQ4\Q1LQ1HQ1NQ5pO3O3S61O3O3O3O3S62O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1Hp,3uidQ1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1HQ2_Q1LQ1HQ4UQ1LQ1HQ1NQ1LQ1HQ4VQ1LQ1HQ1NQ1LQ1HQ4WQ1LQ1HQ1XQ1LQ1HQ4XQ1LQ1Hf0Q1LQ1HQ4YQ1LQ1Hf0Q62O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ1Yp,4RN__O1Q1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1HQ2_Q1LQ1HQ4UQ1LQ1HQ1NQ1LQ1HQ4VQ1LQ1HQ1NQ1LQ1HQ4WQ1LQ1HQ1XQ1LQ1HQ4XQ1LQ1Hp,3uidQ1LQ1HQ4YQ1LQ1Hp,3uidQ1LQ1HQ4ZQ1LQ1Hf0Q1LQ1HQ4[Q1LQ1Hf0Q61O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q2cQ1HQ1]Q1HQ1lQ4DQ5oQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1HQ2_Q1LQ1HQ4UQ1LQ1HQ1NQ1LQ1HQ4VQ1LQ1HQ1NQ1LQ1HQ4WQ1LQ1HQ1XQ1LQ1HQ4XQ1LQ1Hp,3uidQ1LQ1HQ4YQ1LQ1Hp,3uidQ1LQ1HQ4ZQ1LQ1HQ1Yp,4RN__O1Q1LQ1HQ4[Q1LQ1HQ1Yp,4RN__O1Q1LQ1HQ4\Q1LQ1HQ1NQ1LQ1HQ4]Q1LQ1HQ3iQ1LQ1HQ4_Q1LQ1Hf0Q4eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0128Q3fQ4DQ5oO2Q5FQ5ZO6Q5EQ5[O6Q5DQ5Yp,3uidO1O6Q5CQ5\O6Q5BQ5]O6Q5AQ5^O6Q5@Q5_O6Q5?Q5`O6Q5>Q5aO6Q5=Q5bO6Q5<Q5cO6Q5;Q5dO6Q5:Q5eO6Q59Q5fO6Q58Q5gO6Q57Q5hO6Q56Q5iO6Q55Q5jO6Q54Q5kO6Q53Q5lO6Q5mQ5nO6Q1lQ4DQ1FQ1HQ1LQ1HQ4EQ1LQ1HQ2IQ1LQ1HQ4FQ1LQ1HQ2KQ1LQ1HQ4GQ1LQ1HQ2LQ1LQ1HQ4HQ1LQ1HQ2MQ1LQ1HQ4IQ1LQ1HQ2NQ1LQ1HQ4JQ1LQ1HQ2OQ1LQ1HQ4KQ1LQ1HQ2PQ1LQ1HQ4LQ1LQ1HQ2QQ1LQ1HQ4MQ1LQ1HQ2RQ1LQ1HQ4NQ1LQ1HQ2SQ1LQ1HQ4OQ1LQ1HQ1Wp,4RN__O1Q1LQ1HQ4PQ1LQ1HQ2TQ1LQ1HQ4QQ1LQ1HQ2XQ1LQ1HQ4RQ1LQ1HQ2YQ1LQ1HQ4SQ1LQ1HQ2]Q1LQ1HQ4TQ1LQ1HQ2_Q1LQ1HQ4UQ1LQ1HQ1NQ1LQ1HQ4VQ1LQ1HQ1NQ1LQ1HQ4WQ1LQ1HQ1XQ1LQ1HQ4XQ1LQ1Hp,3uidQ1LQ1HQ4YQ1LQ1Hp,3uidQ1LQ1HQ4ZQ1LQ1HQ1Yp,4RN__O1Q1LQ1HQ4[Q1LQ1HQ1Yp,4RN__O1Q1LQ1HQ4\Q1LQ1HQ1NQ1LQ1HQ4]Q1LQ1HQ3iQ4`O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q1FQ1HQ1PQ4eO3O3Q2HQ1mQ1HQ4fQ1FQ1mQ1LQ1mQ2eQ1LQ1mQ4gQ1LQ1mQ2iQ1LQ1mQ4hQ1LQ1mQ2kQ1LQ1mQ4iQ1LQ1mQ2nQ1LQ1mQ4jQ1LQ1mQ2pQ1LQ1mQ4kQ1LQ1mQ2sQ1LQ1mQ4lQ1LQ1mQ2uQ1LQ1mQ4mQ1LQ1mQ2wQ1LQ1mQ4nQ1LQ1mQ2yQ1LQ1mQ4oQ1LQ1mQ2{Q1LQ1mQ4pQ1LQ1mQ2<Q1LQ1mQ4qQ1LQ1mQ2~Q1LQ1mQ4rQ1LQ1mQ31Q1LQ1mQ4sQ1LQ1mQ2:Q1LQ1mQ4tQ1LQ1mQ34Q1LQ1mQ4uQ1LQ1mQ36Q1LQ1mQ4vQ1LQ1mQ38Q1LQ1mQ4wQ1LQ1mQ1DQ1LQ1mQ4xQ1LQ1mQ3<Q1LQ1mQ4yQ1LQ1mQ3>Q1LQ1mQ4zQ1LQ1mQ3@Q1LQ1mQ4{Q1LQ1mQ3CQ1LQ1mQ4|Q1LQ1mQ3EQ1LQ1mQ4}Q1LQ1mQ3GQ1LQ1mQ4~Q1LQ1mQ3IQ1LQ1mQ3hQ50O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q1FQ1mQ1OQ1mO1Q3QO3O3O4O3epB012=pB0123pB0124pB0125pB0126pB0127n0112801020101fMfDf:f8f7f1O6pB2128Q1lQ4DQ1^Q3rQ2aQ1[Q1\O3O3eQ1lQ4DQ1^Q4<O3g01ZWS63Q4DQ1^Q4DQ11Q12p,1mQ1TQ1Ef0O1O4i2>1lpB012>fMQ3rf2Q1[Q1\O3f0O6i2?2H1pB212?Q4;Q4?Q4BQ63Q2bQ1pO1S64Q1dQ64Q11Q12p,1mQ1\f0O4pB012>fCQ1FQ1pQ1>Q1?Q1<g01[3Q1Ip,4RN__O1O1O2S65O1S66Q1>Q1?Q1<g01\OQ1Ip,4RN__O1O1O2O1S67O3S68g01]kQ1Ip,4RN__O1O1O6Q11Q12p,1mQ1\Q68O4Q2bg01_KS69O1Q1Hg01`JQ1pO1pB1000S6:Q1mQ64Q64Q10Q11f4f3f2Q1FQ1pf1f0O3O4Q10Q11f5f4f3f2O4Q11f5f4Q1Bf3Q1nQ1oQ1pf2O2O1O2f1O4O2pB1000S6;Q10Q11f4f3f2f1O4Q11f4f3Q1Bf2Q1nQ1oQ1pf1O2O1O2f0O4O2Q11f5f4f3Q1FQ1pf2f1O3O4S6<pB1000Q6<Q10Q11f6f5f4f3O4Q11f6f5Q1Bf4Q1nQ1oQ1pf3O2O1O2f2O4O2pB1000g01`lf4f3f2f1f0O5f1n2001000000120000000i2@3bs2pB012@i2A3bs1pB012Ai2B1apB012Bi2C1mpB012Ci2D4segspB012DQ2bQ69O1Q6:Q1mQ64Q64Q6;pB112@pB112ApB112BpB112CpB112Df0Q12p,1mQ1\Q66Q67f1O6Q10Q11Q12p,1mQ1\Q66O4S6=Q11Q12p,1mQ1BQ1\Q1nQ1oQ1pQ66O2S6>O1O2Q67O4S6?O2Q10Q6=Q6?Q4?f0Q6=Q6?Q63Q2dQ6>Q2dQ11Q12p,1mQ1BQ1\Q1nf0O1O2Q67O4pB0122f0Q2zg01bGQ65O1O6Q11Q12p,1mQ1BQ1\Q1nQ2zO1O2S6@Q67O4Q63Q1HQ1?Q1<Q13Q1<g01c`Q14Q1vO1Q1<Q1<g01dIQ1Ip,4RN__O1O1O4S6AO2O2Q1HQ11Q12p,1mQ6@Q1>f0O1O4pB0128f0Q6AQ5YQ6AO1O6Q11Q12p,1mQ6@Q1>Q6AO1O4f0i2E1RpB212EpB212EpB012Ei2F2_HpB012Ff1f0O2n2011000000121000000pB2126pB212?pB2126Q2cQ1mQ3sQ1mQ10Q42Q10Q48Q10Q1uQ1BQ1TQ1|Q1Df0O2O2Q45O2Q4AO2O2O2pB012<Q4;Q42Q10Q1uQ1=Q1BQ1=Q1|Q1DQ1BQ1BQ1nQ1oQ64p,4argvO2S6BO1S6CQ1nQ1oQ64p,4envpO2S6DO1S6EO2Q2:O2O2O2S6FO2S6GQ10Q1uQ1BQ6FQ1|Q1DQ3sO2S6HO2Q45O2S6IQ10Q1uQ1=Q1Bg01eGS6JQ29Q2<O2S6KQ1DO2O2S6LQ10Q1uQ1BQ6KQ2<O2Q45O2S6MQ10Q1uQ1MQ6KO2S6NQ2GQ6KQ45O2S6OO2S6PO2S6QO2S6RO2S6SO2g01edS6TQ1qO1S6UQ1uQ1MQ1rO2S6VQ6TQ2DO1S6WQ1uQ1MQ2EO2S6XQ6TQ6BO1S6YQ1uQ1MQ6CO2S6ZQ6TQ1oQ1HQ3rf4Q1[Q6KO3O2S6[O1S6\Q1uQ1MQ1nQ6[O1O2S6]Q6TQ6DO1S6^Q1uQ1MQ6EO2S6_Q6TQ2@O1S6`Q1uQ1MQ2AO2S6aQ6TQ2>O1S6bQ1uQ1MQ2?O2S6cg01fIQ3SQ44O2S6dQ2GQ1MQ3SO2Q1uQ1MQ44O2Q2GQ1MQ45O2pB1000pB1000S6eQ1uQ1MQ3SO2S6fg01g1S6gg01gMQ3SQ44f1O3pB0000i2G2HapB012GS6hQ6fQ6gQ1uQ1MQ45O2pB1000pB112GS6iQ1mQ1mQ1Og01h1S6jO1Q2bQ6jO1g01h]S6kQ1mg01i;S6lQ1mf2O2S6mf1g01iYS6nQ1mO1O4g01j7S6oQ1mO1g01jUS6pg01k9S6qQ1mO1g01kdS6rg01lCS6sQ6sg01lcS6tg01mCS6uQ6qQ1mO1Q6rQ6sQ6sQ6tg01mgS6vQ1mg01nRS6wQ1mQ16O2S6xg01o5S6yg01o\S6zQ1mQ6wQ1mQ15Q16O1O2S6{g020?S6|Q1mQ1CQ1yO1S6}O2O3O4g020bS6~O7g021BS70Q6sO1Q6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ6xQ6yQ6{O4Q6~O7O8g021dQ6qQ1mO1Q6tO2S71g022Ff0f2Q3fQ3LQ3\O2Q1lQ3Lg0238f0f2O2Q3\O3dg023dQ1mQ1Mf1O3O4S72i2H4__ffpB212Hi2I8__varmappB212Ii2J5__witpB212Ji2K4__x1pB012Ki2L4__x2pB012LQ1mQ1mQ1uf0Q6Jf1Q6}O2O2Q1uf1f2O2pB1000pB112KpB112Lf0Q1=Q41p,4CE__O1p,4CEILO3i2M7__arithpB212Mi2N6__sat6pB212Ni2O6__sat7pB212Oi2P5cstr5pB212Pi2Q5cstr4pB212Qi2R5cstr3pB212Ri2S5cstr2pB212Si2T5cstr1pB212Ti2U5cstr0pB212Ui2V4cstrpB212VQ4;Q6GQ6SQ6UQ6VQ6WQ6XQ6YQ6ZQ6\Q6]Q6^Q6_Q6`Q6aQ6bQ6cQ6dQ6eQ6hQ6iQ1mQ1mQ1mQ1LQ6jg024Cg024oS73Q1mQ2gO2S74g025XS75g026DS76Q1mQ74Q76Q1mQ73Q1mQ2oO2S77Q73Q1mQ2lO2S78O3O3g026mS79O2O2Q1OQ6jO1O3Q2bQ6jO1Q6kQ1mQ6mf1Q6lQ1mf3O2O4Q6oQ1mO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ6|Q1mQ1MO2S7:Q6yQ6wQ1mQ1~Q16O1O2S7;O4Q6~O7Q70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7:Q6yQ6{O4Q6~O7Q70Q6sO1Q6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ6xQ6yg027YS7<Q1mQ6xg028<S7=Q1mQ6|Q1mQ1DO2S7>Q7<Q1mQ7<Q1mQ6{Q7;O3Q6|Q1mQ2:O2S7?O3O3S7@O3S7AO4Q6~O7O8O8Q71Q72pB212HpB212IpB212JpB012KpB012Li2W4__x3pB012WQ1mQ1mQ1mQ1uQ1Mf2O2S7BQ7BQ1uf2Q1Bf2Q1|Q1DQ1BQ1Bf3f4O2Q2:O2O2O2O2pB1000pB1000pB112KpB112LpB112Wf0Q6EQ6CQ1=f5f7O5pB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VQ4;Q6IQ6RQ6UQ6VQ6WQ6XQ6YQ6ZQ6\Q6]Q6^Q6_Q6`Q6aQ6bQ6cQ6dQ6eQ6hQ6iQ1mQ1mQ1mQ1mQ1mQ1mQ1mQ1mQ1mQ1mQ1mQ1LQ6jQ75Q76Q1mQ73Q1mQ2zO2Q76Q1mQ73Q1mQ2xO2S7CQ76Q1mQ73Q1mQ2vO2S7DQ76Q1mQ73Q1mQ2tO2S7EQ76Q1mg028_S7FQ1mg029HQ1mg029iQ16O1O2S7GQ73Q1mQ2qO2S7HO3Q76Q1mQ7FQ1mQ7GQ77O3Q76Q1mQ78Q76Q1mQ73Q1mQ2jQ2gO1O2S7IQ74O3O3O3S7JO3O3O3O3O3Q79O2Q1OQ6jO1O3Q2bQ6jO1Q6kQ1mQ6kQ1mQ6kQ1mQ6lQ1mf6O2S7Kf4Q6lQ1mf:O2O4f2Q6kQ1mQ6lQ1mf8O2f;Q6nQ1mO1O4O4f1Q6kQ1mQ6kQ1mQ6lQ1mf7O2S7Lf;Q6lQ1mf;O2O4f3Q6kQ1mQ6lQ1mf9O2f5Q6nQ1mO1O4O4O4Q6oQ1mO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7:Q6yQ6wQ1mQ2^O2S7MO4Q6~O7S7NQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7:Q6yQ6wQ1mQ3BO2S7OO4Q6~O7S7PQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7:Q6yQ6wQ1mQ2VO2S7QO4Q6~O7S7RQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7:Q6yQ6wQ1mQ21O2S7SO4Q6~O7S7TQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ6wQ1mQ18O2S7Ug02:GS7VQ7<Q1mQ7<Q1mQ7<Q1mQ7SQ7QO3Q7OO3Q6|Q1mQ1CQ16O1O2O3O4Q6~O7S7WQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ6wQ1mQ3;O2S7XQ7VQ7<Q1mQ7<Q1mQ7<Q1mQ7@Q7=Q1mQ6|Q1mQ2<O2S7YQ6wQ1mQ17O2S7ZO3O3Q7MO3Q7YO3O4Q6~O7Q70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7<Q1mQ6xQ7XO3Q6yQ6zQ1mQ6zQ1mQ6wQ1mQ2ZO2S7[Q7>O3Q7UO3O4Q6~O7Q70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7[Q6yQ6|Q1mQ1zO2S7\O4Q6~O7Q70Q6sO1Q6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7<Q1mQ7AQ7=Q1mQ7>Q7=Q1mQ6|Q1mQ3SO2S7]Q7ZO3O3O3Q6yg02:nQ1mQ7]Q1<O3S7^O4Q6~O7O8O8O8O8O8O8O8O8Q71Q72pB212HpB212IpB212JpB012KpB012LpB012Wi2X4__x4pB012Xi2Y4__x5pB012Yi2Z4__x6pB012Zi2[4__x7pB012[i2\4__x8pB012\i2]4__x9pB012]i2^5__x10pB012^i2_5__x11pB012_Q1mQ1mQ1mQ1mQ1mQ1mQ1mQ1mQ1mQ1mQ1mQ1uQ1Mf7O2Q1uQ1Mf;O2S7_Q7_Q7_Q1lQ1mf9Q1BQ1BQ1Bf<f=O2f>O2Q1CQ16O1O2O3Q1lQ1mf;Q1BQ1BQ1BQ1|Q1DQ1BQ1Bf6f7O2S7`Q2:O2O2Q1|Q2<f8O2O2f<O2Q2<O2O3Q1uQ1Bf6f<O2Q6JQ6Jf:Q1DO2f;O2O2Q1uf;Q1zO2Q1uQ1BQ1Bf8Q1|Q1DQ1BQ1Bf9f:O2Q2:O2O2O2Q1|Q1DQ1|Q3Sf;O2O2O2Q45O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112KpB112LpB112WpB112XpB112YpB112ZpB112[pB112\pB112]pB112^pB112_f0Q2EQ2Cp,4envpO1Q2Cp,4argvO1Q2AQ28Q2BQ1sQ2?Q6EQ6CQ1=f4f8f=f>f?f@fAfHOCpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VQ4;Q6LQ6QQ6UQ6VQ6WQ6XQ6YQ6ZQ6\Q6]Q6^Q6_Q6`Q6aQ6bQ6cQ6dQ6eQ6hQ6iQ1mQ1mQ1mQ1mQ1mQ1mQ1mQ1LQ6jQ75Q76Q1mQ7DQ76Q1mg02;QS7aQ1mg02<:Q1mQ1DO2S7bQ7EO3S7cQ76Q1mQ7aQ1mQ7bQ7HO3S7dQ76Q1mQ7aQ1mQ7bQ77O3S7eQ76Q1mQ7aQ1mQ7bQ78O3Q76Q1mQ7FQ1mQ7GQ7IO3Q74O3S7fO3O3O3O3O3Q79O2Q1OQ6jO1O3Q2bQ6jO1Q6kQ1mQ6kQ1mQ6nQ1mO1f2Q6kQ1mQ7Kf3Q7LO4O4f1Q6kQ1mQ6kQ1mQ6lQ1mf5O2f7Q6nQ1mO1O4S7gf7Q6lQ1mf4O2S7hO4O4S7iQ6oQ1mO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7NQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7:Q6yQ7[O4Q6~O7S7jQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7:Q6yQ6wQ1mQ2[O2S7kO4Q6~O7S7lQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7:Q6yQ6wQ1mQ2UO2S7mO4Q6~O7S7nQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7kQ7VQ7=Q1mQ7]Q7XO3O4Q6~O7S7oQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ6{Q7VQ7<Q1mQ7<Q1mQ7<Q1mQ7=Q1mQ7>Q7<Q1mQ7<Q1mQ7mQ7[O3Q7?O3O3Q7=Q1mQ7YQ7XO3O3Q7MO3Q7YO3O4Q6~O7S7pQ70Q6sO1Q6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ6xQ6yQ7<Q1mQ6zQ1mQ7<Q1mQ6xQ6{O3S7qQ7YO3S7rQ7>O3O4Q6~O7O8O8O8O8O8O8Q71Q72pB212HpB212IpB212JpB012KpB012LpB012WpB012XpB012YpB012ZpB012[Q1mQ1mQ1mQ1mQ1mQ1mQ1mQ1uQ1Mf5O2S7sQ1uQ1Mf4O2S7tQ1uQ1Mf8O2S7uQ7sQ1lQ1mf:Q1|Q3Sf8O2O3S7vQ1lQ1mf6Q1BQ1BQ1BQ1|Q1DQ1BQ1Bf7f8O2S7wQ2:O2O2Q1|Q2<f9O2O2f:O2Q2<O2O3Q1uf6Q1BQ6JQ7`Q2<O2S7xQ1DO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB112KpB112LpB112WpB112XpB112YpB112ZpB112[f0Q1nQ1oQ1HQ3rf;Q1[Q6KO3O2O1S7yQ2AQ2?Q6EQ6CQ28Q1=f4f5f6f7f:f@O=pB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VQ4;Q6MQ6PQ6UQ6VQ6WQ6XQ6YQ6ZQ6\Q6]Q6^Q6_Q6`Q6aQ6bQ6cQ6dQ6eQ6hQ6iQ1mQ1mQ1mQ1mQ1mQ1mQ1mQ1LQ6jQ75Q76Q1mQ7DQ76Q1mQ7EQ76Q1mQ7HQ7JO3O3O3Q79O2Q1OQ6jO1O3S7zQ2bQ6jO1Q6kQ1mQ6kQ1mQ6kQ1mQ7hf7Q7KO4f2Q6nQ1mO1O4f1Q6kQ1mQ6kQ1mQ6nQ1mO1f3Q7LO4f7Q7gO4O4S7{Q6oQ1mO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7PQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7RQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7TQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7WQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7qQ6yQ6zQ1mQ6zQ1mQ6wQ1mQ20O2S7|Q7>O3Q7UO3O4Q6~O7S7}Q70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7|Q6yQ7\O4Q6~O7S7~Q70Q6sO1Q6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7<Q1mQ7rQ7YO3Q6yQ7^O4Q6~O7O8O8O8O8O8O8Q71Q72pB212HpB212IpB212JpB012KpB012LpB012WpB012XpB012YpB012ZpB012[Q1mQ1mQ1mQ1mQ1mQ1mQ1mQ1uQ1Mf6O2S80Q80Q80Q1lQ1mf6Q1BQ1BQ7wf9O2Q1CQ16O1O2O3S81Q1uQ1Bf4f5O2Q6JQ6Jf6Q1DO2f7O2O2S82Q1uf7Q1zO2S83Q1uQ1BQ7xQ2<O2Q45O2pB1000pB1000pB1000pB1000pB1000pB1000pB112KpB112LpB112WpB112XpB112YpB112ZpB112[f0Q2EQ2Cp,4envpO1Q2Cp,4argvO1Q2BQ1sQ28Q1=f8f=f>f?fAfHO=S84pB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VQ4;Q6NQ6OQ6UQ6VQ6WQ6XQ6YQ6ZQ6\Q6]Q6^Q6_Q6`Q6aQ6bQ6cQ6dQ6eQ6hQ6ip-0Q1mQ1mQ1mQ1mQ1mQ1mQ1mQ1LQ6jQ75Q76Q1mQ7CQ76Q1mQ7aQ1mQ7bQ7DO3Q76Q1mQ7cQ76Q1mQ7dQ76Q1mQ7eQ76Q1mQ78Q7fO3O3O3O3O3O3Q79O2Q1OQ6jO1O3Q2bQ6jO1Q7iQ6oQ1mO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7NQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7jQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7lQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7nQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7oQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tg02<cQ6qQ1mO1Q6rQ6sQ6sQ6tQ6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7:Q6yQ6xO4Q6~O7g02=GQ6qQ1mO1Q6rQ6sQ6sQ6tf9O6O7Q70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7pQ70Q6sO1Q6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7:Q6yQ7rO4Q6~O7O8O8O8O8O8O8O8Q71Q72pB212HpB212IpB212JpB012KpB012LpB012WpB012XpB012YpB012ZpB012[i2`4__p1pB012`p-0Q1mQ1mQ1mQ1mQ1mQ1mQ1mQ7sQ7tQ7uQ7sQ7vQ10Q7sf<O2Q1lQ1mf7Q1BQ1BQ1BQ1|Q1DQ1BQ1Bf8f9O2Q2:O2O2Q1|Q2<f:O2O2f;O2Q2<O2O3Q1uQ1MQ6JQ7wQ2<O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112KpB112LpB112WpB112XpB112YpB112ZpB112[pB112`f0Q2GQ1=Q45O2Q7yQ2AQ2?Q6EQ6CQ28Q1=f4f5f6f7f:f<f@O?pB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VQ6UQ6VQ6WQ6XQ6YQ6ZQ6\Q6]Q6^Q6_Q6`Q6aQ6bQ6cQ6dQ6eQ6hQ6iQ1mQ1mQ1mQ1mQ1mQ1mQ1mQ7zQ2bQ6jO1Q7{Q6oQ1mO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7PQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7RQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7TQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7WQ70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7}Q70Q6sO1Q6pQ6qQ1mO1Q6rQ6sQ6sQ6tQ7~Q70Q6sO1Q6uQ6qQ1mO1Q6rQ6sQ6sQ6tQ6vQ1mQ7rg02=kQ7^O4Q6~O7O8O8O8O8O8O8Q71Q72pB212HpB212IpB212JpB012KpB012LpB012WpB012XpB012YpB012ZpB012[Q1mQ1mQ1mQ1mQ1mQ1mQ1mQ80Q80Q80Q81Q82Q83Q2GQ7xQ45O2pB1000pB1000pB1000pB1000pB1000pB1000pB112KpB112LpB112WpB112XpB112YpB112ZpB112[Q84pB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VO4O4O4O4O4O4Q10Q42Q10Q48Q10Q1uQ1BQ1TQ6HO2Q45O2Q4AO2O2O2eQ4@f0O6O4O4O4O4O4O4O4pB212=i2a2VSpB212ai2b3RS0pB212bi2c2H0pB212ci2d1HpB212di2e2LEpB212epB2123pB2124pB012FpB0125f1f0O2n2001000000121000000pB212>i2f3SBLpB212fi2g2TWpB012gi2h2PEpB012hf1f0O2n2111000000121000000pB212BpB0126i2i3_H3pB012if1f0O2n2001000000121000000pB012di2j3_H2pB012jf1f0O2n2001000000121000000pB012dpB0127f1f0O2n2101000000121000000pB012di2k3_H1pB012kf1f0O2n2111000000121000000pB012di2l3_H0pB012lf1f0O2n2111000000121000000pB012dpB012Ff1f0O2n2011000000121000000pB212Bo").
Qed.

  Lemma stderr_init : rw_cells psegs m RSTDERR (file_cells (Z_to_bv 64 5) 0 0 0 F_STDIO_WRITE 0x5afd0 0 2 (Z_to_bv 64 0) 0xffffffff (zeros 80)).
  Proof.
    ltac2:(KReplay.run1 (kr_t_Drv_main_A ()) [] "p%1p%2p%3p'2g02>Rg003BS10p,1mg00:TS11g005`S12Q12Q12Q12g00bRS13Q13Q12Q13Q13Q12Q13Q12Q12Q13Q12Q13Q12g006ES14O1O1S15O1S16O1S17O1O1O1S18O1O1O1O1O1O1O1O1O1O1O1S19g00BFS1:g01JSS1;g02@2g00\ng00<bS1<g005BS1=Q12Q12Q12Q14O1O1O1S1>O1S1?O1S1@Q1:Q1@g02AIS1AQ1?Q11Q15O1S1Bg02AlS1CQ1?Q1BO2O3S1DQ1:Q1@Q1AQ1?g00BfS1EQ1CQ1?Q1EO2O3S1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1AQ1?Q11Q12Q12Q12Q1>O1O1O1S1GO1S1HQ1CQ1?Q11Q12Q12Q12Q12Q12Q12Q13Q12Q13Q12Q13Q13Q12Q13Q1>O1O1O1O1S1IO1O1S1JO1O1S1KO1O1O1O1O1O1O1O2O3Q1:Q1@Q1AQ1?Q11Q13Q12Q13Q15O1S1LO1O1S1MO1Q1CQ1?Q11Q1JO1O2O3S1NQ1:Q1@Q1AQ1?Q11Q12Q14O1O1S1OQ1CQ1?Q1OO2O3S1PQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1AQ1?Q11Q12Q12Q13Q13Q12Q13Q14O1O1O1S1QO1O1O1O1Q1CQ1?Q11Q12Q12Q13Q13Q12Q13Q1KO1O1O1O1O1O1O1S1RO2O3Q1:Q1@Q1NQ1:Q1@Q1PQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1AQ1?Q11Q12Q12Q13Q13Q13Q13Q13Q14O1O1S1SO1O1O1S1TO1O1O1Q1CQ1?Q11Q12Q12Q13Q13Q13Q13Q13Q13Q12Q13Q1IO1O1S1UO1O1O1O1O1O1O1O1O1O2O3Q1:Q1@Q1AQ1?Q11Q12Q13Q1LO1O1S1VO1Q1CQ1?Q11Q1UO1O2O3Q1:Q1@Q1PQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1AQ1?Q11Q12Q12Q12Q12Q1QO1O1O1O1O1Q1CQ1?Q11Q12Q12Q12Q12Q13Q12Q13Q13Q13Q13Q13Q13Q12Q1MO1O1S1WO1S1XO1O1S1YO1O1O1O1O1O1O1O1O1S1ZO2O3Q1:Q1@Q1AQ1?Q11Q13Q13Q13Q17O1O1O1O1Q1CQ1?Q11Q1YO1O2O3Q1:Q1@Q1DQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1PQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1AQ1?Q11Q13Q13Q1TO1O1S1[O1S1\Q1CQ1?Q11Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q1[O1O1O1O1O1O1O1O1S1]O1O1O1O1O1O1O1O1S1^O1O1O1O1O1O1O1O1O1S1_O2O3S1`Q1:Q1@Q1AQ1?Q1\Q1CQ1?Q11Q1^O1O2O3S1aQ1:Q1@Q1AQ1?Q1\Q1CQ1?Q11Q1]O1O2O3S1bQ1:Q1@Q1AQ1?Q1\Q1CQ1?Q1\O2O3S1cQ1:Q1@Q1`Q1:Q1@Q1aQ1:Q1@Q1bQ1:Q1@Q1cQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1FQ1:Q1@Q1Fg00CDS1dQ1@O1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S1eO2S1fQ1eO2Q1dQ1;O1O3S1gg02B_g008<S1hQ1=Q1GO1S1iQ1BO2Q1EQ1EQ1EQ1RQ1ZQ1EQ1OQ1hQ1iQ1EO2Q1_g02D9g01@lS1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jg01@MO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1kO1O;S1lg02EVQ10p,1mQ19Q1eQ1<Q1iO1g001PS1mg00^eS1nQ19g004XS1oQ1if0O2S1pO2g0123S1qQ1pg00:7S1rQ19g00\NS1sQ1fO1O2S1tO2O2p,4NONEf1g02G6Q1mQ1nQ19Q1oQ1if1O2S1uO2S1vQ1qQ1uQ1rQ19Q1sQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1jQ1kO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1wO1S1xO2S1yO2S1zO2Q1mQ1vQ1qQ1uQ1rQ19Q11Q12Q12Q12Q13Q12Q1SO1O1O1S1{O1O1O1S1|O2S1}O2O2S1~g02G]Q1vQ1zQ1vQ1qQ1uQ1rQ19g00\0S20f0i201xpB0120Q1|O1S21O2S22O2g02HFQ1vQ1vg01BKS23p-0Q1vO2g00[VS24p-0Q1vQ1vO3eO3g02HlS25Q20Q20Q1qQ20f0pB0120Q1qQ20Q20g02IQS26Q1qf1f0O2O1i211ypB0121pB0120Q1uQ1uQ23Q20Q1uO2Q1yQ22g02IoS27Q20Q20Q20Q20Q20Q20Q1rQ20f0pB0120Q20f0pB0120Q20f0pB0120Q1rQ20Q20Q23Q20g02JUQ20Q20g02K8Q1rf1f0O2O4O2i221mpB0122i231npB0123S28Q19Q19Q23Q20Q19O2S29Q1xQ21g02K\g01?RS2:Q20Q20Q20Q1sQ1sQ20f0pB0120Q20f0pB0120Q2:Q23Q20Q1sf0O1O2pB0120Q1wQ1|Q23Q20Q1|O2O<S2;OBO<O6f0O4S2<Q1~Q20Q1dg01h1S2=O1g01>TS2>Q2=O1g01i;Q20f1O2S2?g01j7S2@Q20O1g01jUS2Ag01k9S2BQ20O1g01kdS2Cg01lCS2DQ2Dg01lcS2Eg02<cS2FQ2BQ20O1Q2CQ2DQ2DQ2Eg01mCS2GQ2BQ20O1Q2CQ2DQ2DQ2Eg01mgS2HQ20g020?S2IQ20Q19O2S2Jg01o5S2Kg01nRQ20Q14O2S2LO4g020bS2MO7Q2GQ2BQ20O1Q2CQ2DQ2DQ2EQ2HQ20Q2Lg02=kS2Ng027YQ20Q2JQ2IQ20Q1|O2O3S2OO4Q2MO7S2PO7g021BS2QQ2DO1Q2FQ2BQ20O1Q2CQ2DQ2DQ2EQ2GQ2BQ20O1Q2CQ2DQ2DQ2EQ2HQ20Q2IQ20Q11Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q13Q12Q16O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2RO2Q2KQ2LO4Q2MO7Q2GQ2BQ20O1Q2CQ2DQ2DQ2EQ2HQ20Q2LQ2NQ2IQ20Q11Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1VO1O1O1O1O1O1O1O1O1O1O1O1O1O1S2SO2O4Q2MO7O7O8g021dQ2BQ20O1Q2EO2S2Tg022Ff0f2Q23g01AKS2Ug01AkS2VO2S2WQ24Q2Ug0238f0f2O2Q2VO3dg023dQ20Q1Ef1O3O4S2Xi244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127Q20Q1mQ1nQ19f0O2Q1qf0Q1}O2S2YO2Q1mQ1nQ2Rf1O2Q1qf1Q2SO2O2pB1000pB1127f0Q1oQ1if3O2S2Zf1O2i287__arithpB2128i293Ha0pB2129Q2<Q1~p-0p-0p-0p-0p-0p-0Q20Q1dQ2=O1Q2>Q2=O1Q2?Q2@Q20O1Q2AQ2BQ20O1Q2CQ2DQ2DQ2EQ2FQ2BQ20O1Q2CQ2DQ2DQ2Eg02=GS2[Q2BQ20O1Q2CQ2DQ2DQ2Ef3O6Q2PO7Q2QQ2DO1Q2FQ2BQ20O1Q2CQ2DQ2DQ2Eg02LAS2\Q2BQ20O1Q2CQ2DQ2DQ2EQ2FQ2BQ20O1Q2CQ2DQ2DQ2EQ2GQ2BQ20O1Q2CQ2DQ2DQ2EQ2HQ20Q2IQ20Q11Q12Q12Q12Q12Q12Q13Q12Q13Q13Q13Q18O1O1O1O1O1O1O1O1O1S2]O1O1S2^O2Q2KQ2LO4Q2MO7Q2[Q2BQ20O1Q2CQ2DQ2DQ2Ef4O6O7O6Q2FQ2BQ20O1Q2CQ2DQ2DQ2EQ2\Q2BQ20O1Q2CQ2DQ2DQ2EQ2FQ2BQ20O1Q2CQ2DQ2DQ2EQ2GQ2BQ20O1Q2CQ2DQ2DQ2EQ2HQ20Q2IQ20Q11Q12Q12Q12Q12Q13Q13Q12Q12Q12Q12Q12Q13Q1{O1O1O1O1O1O1O1O1O1O1O1O1O1S2_O2Q2KQ2LO4Q2MO7Q2[Q2BQ20O1Q2CQ2DQ2DQ2Ef5O6O7O6Q2FQ2BQ20O1Q2CQ2DQ2DQ2EQ2\Q2BQ20O1Q2CQ2DQ2DQ2EQ2FQ2BQ20O1Q2CQ2DQ2DQ2EQ2GQ2BQ20O1Q2CQ2DQ2DQ2EQ2HQ20Q2IQ20Q11Q12Q12Q12Q12Q13Q12Q12Q12Q13Q12Q12Q1WO1S2`O1O1O1S2aO1O1S2bO1O1O1O1O1O1S2cO2Q2KQ2LO4Q2MO7Q2[Q2BQ20O1Q2CQ2DQ2DQ2Ef6O6O7O6Q2FQ2BQ20O1Q2CQ2DQ2DQ2EQ2\Q2BQ20O1Q2CQ2DQ2DQ2EQ2FQ2BQ20O1Q2CQ2DQ2DQ2EQ2GQ2BQ20O1Q2CQ2DQ2DQ2EQ2HQ20Q2IQ20Q11Q12Q12Q12Q12Q13Q13Q13Q12Q13Q13Q2`O1O1S2dO1O1O1O1S2eO1O1O1O1O1S2fO2Q2KQ2LO4Q2MO7Q2[Q2BQ20O1Q2CQ2DQ2DQ2Ef7O6O7O6Q2FQ2BQ20O1Q2CQ2DQ2DQ2EQ2\Q2BQ20O1Q2CQ2DQ2DQ2EQ2FQ2BQ20O1Q2CQ2DQ2DQ2EQ2GQ2BQ20O1Q2CQ2DQ2DQ2EQ2HQ20Q2IQ20Q11Q12Q12Q12Q12Q12Q12Q12Q13Q2dO1O1O1O1O1O1O1O1O1S2gO2Q2KQ2LO4Q2MO7Q2[Q2BQ20O1Q2CQ2DQ2DQ2Ef8O6O7O6g02LeQ2BQ20O1Q2CQ2DQ2DQ2EO5O7O7O7O7O7O8Q2TQ2XpB2124pB2125pB2126pB0127i2:4__p1pB012:i2;4__p2pB012;i2<4__p3pB012<i2=4__p4pB012=i2>4__p5pB012>i2?4__p6pB012?p-0p-0p-0p-0p-0p-0Q20Q1mf1Q2YO2Q1mQ1mQ1nQ2^f1O2f3O2g02MIS2hpB1000Q1mQ1mQ1nQ2_f1O2f4O2Q2hpB1000Q1mQ1mQ1nQ2cf1O2f5O2Q2hpB1000Q1mQ1mQ1nQ2ff1O2f6O2Q2hpB1000Q1mQ1mQ1nQ2gf1O2f7O2Q2hpB1000g01g1S2iO2O2O2O2O2pB1000pB1127pB112:pB112;pB112<pB112=pB112>pB112?f0Q1qQ2ZQ11Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1XO1O1O1O1O1O1O1O1O1O1O1O2Q1qQ2ZQ11Q12Q12Q12Q13Q2eO1O1O1O1O1O2Q1qQ2ZQ11Q12Q12Q12Q13Q12Q12Q13Q2aO1O1O1O1O1O1O1O1O2Q1qQ2ZQ11Q12Q12Q12Q13Q12Q2bO1O1O1O1O1O1O2Q1qQ2ZQ11Q13Q2]O1O1O2Q1nQ19Q2ZO2Q2Zf1O8pB2128pB2129g02Mfg02O>Q1uO2eO3i2@2HapB012@i2A1apB012AQ2WQ24Q2Ug02PZQ10Q19Q1eO3Q2VO3dQ1dQ2=O1Q2>Q2=O1g01iYS2jQ20O1Q2@Q20O1Q2GQ2BQ20O1Q2CQ2DQ2DQ2EQ2HQ20Q2IQ20Q1EO2Q2KQ2JO4Q2MO7Q2TQ2XpB2124pB2125pB2126Q1nQ1EQ19O2f0pB2128g02R5Q1nQ1yg01P7Q1OQ1HO2S2kO2Q1nQ1}Q2kO2S2lQ25Q20Q20Q1nQ20f0pB0120Q1nQ20Q20Q26Q1nf1f0O2O1pB0121pB0120Q1yQ1}Q27Q20Q20Q20Q20Q20Q20Q1rQ20f0pB0120Q20f0pB0120Q20f0pB0120Q1rQ28Q19Q19Q29Q1xQ1|Q2;OBQ2kQ2kQ23Q20Q2kO2O<g01fIQ1OQ1HO2Q1qQ1EQ1OO2Q1nQ1EQ1HO2Q1qQ1EQ2kO2pB1000pB1000Q1nQ1EQ1OO2S2mQ2ig01gMQ1OQ1Hf1O3pB0000pB012@Q2mQ2iQ1nQ1EQ2kO2pB1000pB112@Q1dQ2=O1Q2>Q2=O1Q2jQ20O1Q2@Q20O1Q2GQ2BQ20O1Q2CQ2DQ2DQ2EQ2HQ20Q2OQ2Kg02:nQ20Q2IQ20Q1OO2Q1iO3O4Q2MO7Q2TQ2XpB2124pB2125pB2126Q2lf0pB2128i2B6__sat3pB212Bi2C6__sat4pB212CO4Q1nQ1tQ2kO2eO8g01PTS2nQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ2iQ1mQ24Q2:Q1kQ1kO3S2oQ2iO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2g02R`S37Q2nQ2iQ36Q37Q2nQ2iQ35Q37Q2nQ2iQ34Q37Q2nQ2iQ33Q37Q2nQ2iQ32Q37Q2nQ2iQ31Q37Q2nQ2iQ30Q37Q2nQ2iQ2~Q37Q2nQ2iQ2}Q37Q2nQ2iQ2|Q37Q2nQ2iQ2{Q37Q2nQ2iQ2zQ37Q2nQ2iQ2yQ37Q2nQ2iQ2xQ37Q2nQ2iQ2wQ37Q2nQ2iQ2vQ37Q2nQ2iQ2uQ37Q2nQ2iQ2tQ37Q2nQ2iQ2sQ37Q2nQ2iQ2rQ37Q2nQ2iQ2qQ37Q2nQ2iQ2pQ37Q2nQ2oQ2iQ23Q2:Q1kO2Q37O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4g02S<Q1lO1eQ23Q2>Q1@O1S38Q1eO2Q24Q38g02TUS39Q1lO1Q39Q1gO1O3dQ23Q2:g02V1Q1gO1O2O9g01GWQ10p,1mQ19Q1lO4S3:f0i2D1HpB212DQ3:eo").
Qed.
  Lemma stderr_wfile0_init : stderr_wfile0 m.
  Proof.
    exists (Z_to_bv 64 5), (Z_to_bv 64 0), 0, 0, (zeros 80). split; [apply stderr_init|].
    split; [vm_compute; reflexivity|]. split; [left; reflexivity| lia].
  Qed.
  Lemma stderr_wfile_init : stderr_wfile m.
  Proof. apply stderr_wfile0_wfile, stderr_wfile0_init. Qed.

  Lemma zl_statics_init : zl_statics m.
  Proof.
    unfold zl_statics, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI.
    split; [intros a Ha; apply NONE; [lia| cbn [outside crt_written]; lia]|].
    split; [intros a Ha; apply NONE; [lia| cbn [outside crt_written]; lia]|].
    split; [exists (wz 0), (wz 0); let A := eval cbv delta [ZH_STATICS] in ZH_STATICS in (img_chunk0 NONE m A [C8 (wz 0); C8 (wz 0)] H; exact H)|].
    let A := eval cbv delta [ZL_MREPL] in ZL_MREPL in (img_chunk0 NONE m A [C4 (wz 0)] H; exact H).
  Qed.

  Lemma adp_init : adp_cells ATX0 m.
  Proof.
    unfold adp_cells, RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0. cbn [atx_n atx_head atx_f0 atx_a0].
    split; [img_chunk0 NONE m 0x3a7f0 [C1 (Z_to_bv 8 0)] H; exact H|].
    split; [img_chunk0 NONE m 0x3a7f4 [C1 (Z_to_bv 8 0)] H; exact H|].
    split; [img_chunk0 NONE m 0x5a948 [C1 (Z_to_bv 8 0)] H; exact H|].
    split; [img_chunk0 NONE m 0x5a94c [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] H; exact H|].
    split; [img_chunk0 NONE m 0x5a958 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] H; exact H|].
    img_chunk0 NONE m 0x5aa68 [C8 (Z_to_bv 64 0)] H; exact H.
  Qed.
  Lemma initflag_init : rdrv_statics m.
  Proof. exists ATX0. apply adp_init. Qed.
  Lemma dso_init : rw_cells psegs m 0x2a588 [C8 (wz 0x2a588)].
  Proof. img_chunk0 NONE m 0x2a588 [C8 (wz 0x2a588)] H. exact H. Qed.

  Lemma stage_init : stk psegs m RSTAGE (RSTAGE + 65536).
  Proof.
    apply (PERF_HEX__.stk_of_seg__ psegs m Src_zlib_compress_fuzzer_repro_segment_003 Src_zlib_compress_fuzzer_repro_seg_bytes_003).
    - lia.
    - lia.
    - intros a Ha. apply find_seg3__. lia.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - cbn. lia.
    - apply Z.leb_le. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros a Ha. apply NONE; [lia| cbn [outside crt_written]; lia].
  Qed.
End InitFacts.

End WithCeiling1.
Ltac open_at_main AM :=
  destruct AM as (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & t & P0 & pg & m & EMS
                 & MI & ST & TDa & ERR & TDb & LCa & LCb & MT & SI & G2 & HW & ENVC & DS & GU & GD & GOT0 & GCX & GSE & GFZ & GOT3 & GIN & GG & GFI
                 & INA & FIA & SEP & INI & FIN & EXL & SOU & SEU & SIN & OFL & SOF & SEF & IMG & WR & HP0 & NONE & Ht).

Section WithCeiling2. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Theorem main_to_P1_proof : main_to_P1_stmt.
Proof.
  unfold main_to_P1_stmt. intros sp0 argv envp uid ms VSP CEIL VARGV VENVP FITS GEOM ARGC2 AM.
  open_at_main AM. subst ms.
  exists t. split; [exact Ht|].
  pose proof (bv_unsigned_in_range 64 sp0) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct VSP as (SPLO & SPHI & SP16). unfold sp_window_lo, sp_window_hi in SPLO, SPHI.
  assert (HC2 : argc argv = 2) by (unfold argc; lia).
  clear SEF WR INA INI GOT0 GOT3 GIN GD DS ENVC HW G2 SI MT TDb.
  destruct SOF as (sflags & smode & stail & bufb & SOF1 & SOF2 & SOF3 & SOF4 & SOF5 & SOF6).
  unfold file_cells in SOF1. cbn [so_active so_first so_lbf_nl so_buf stdout_init zlength length Z.of_nat Z.add] in SOF1.
  pose proof (munch_refl [(bv_unsigned sp0 - 6144513, bv_unsigned sp0 + -48)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  rewrite HC2.
  carve_frame 80%nat ST.
  zidle_beginZ (bv_unsigned sp0) 128%Z MUz WMz.
  do 12 lstep.
  zidle_end MUz WMz.
  if_false.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (NONE' : forall a : word, (0x29000 <= bv_unsigned a < 0x5c000)%Z -> outside crt_written (bv_unsigned a) -> mf a = None)
      by (intros a Ha Ho; rewrite (MU a) by (cbn [outside]; lia); apply NONE; [exact Ha| exact Ho]);
    destruct (heap_init sp0 argv envp mf NONE' LCa LCb GG GU MI) as [HEAP AUXC];
    pose proof (rauxv_ok_init sp0 argv envp uid mf NONE' LCa LCb GG GU MI IMG GEOM CEIL) as RAUX;
    pose proof (stderr_wfile0_init mf NONE') as SWF;
    pose proof (zl_statics_init mf NONE') as FLG;
    pose proof (initflag_init mf NONE') as IFL;
    pose proof (dso_init mf NONE') as DSOI;
    pose proof (stage_init mf NONE') as STG0
  end.
  apply evt_done. unfold P1.
  exists t0, t1, t2, a3, a4, a5, a6, a7, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6. eexists. eexists.
  split. { unfold Drv_main_defs.RMAIN_RET, RP1, RATP, RMAIN. cbv delta [mkR]. reflexivity. }
  split. { unfold MFRAME, RMAIN, Drv_main_defs.RMAIN_RET. rewrite HC2. exact FR. }
  split.
  { unfold BASE, LO, ESTAT, RGOT_LLVMINIT. split; [exact ST|]. split; [exact MI|].
    split. { split_spine; hyp_by_addr. }
    split; [exact RAUX|]. split; [split; [exact GG| exact GU]|]. split; [| exact IMG].
    unfold lx_statics. split; [exact GSE | exact SEP]. }
  split; [exact HEAP|].
  split. { unfold RATP. replace (bv_unsigned (wz 0x3a900) + -164)%Z with 0x3a85c%Z by (unfold wz; rewrite unsigned_lit by lia; reflexivity). exact ERR. }
  split. { exists sflags, smode, stail, bufb. unfold file_cells. cbn [so_active so_first so_lbf_nl so_buf stdout_init zlength length Z.of_nat Z.add].
           exact (conj SOF1 (conj SOF2 (conj SOF3 (conj SOF4 (conj SOF5 SOF6))))). }
  split; [exact SWF|]. split; [exact FLG|]. split; [exact IFL| exact STG0].
Qed.

Section Usage.

  Hypothesis FPR : @fprintf_diag_stmt PState.
  Hypothesis FWE : fwritex_stderr_stmt.
  Hypothesis FLS : stdio_write_flush_stmt.

  Theorem main_usage_proof : main_usage_stmt.
  Proof.
    unfold main_usage_stmt. intros sp0 argv envp uid ms VSP CEIL VARGV VENVP FITS GEOM ARGCN AM.
    open_at_main AM. subst ms.
    pose proof (bv_unsigned_in_range 64 sp0) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    destruct VSP as (SPLO & SPHI & SP16). unfold sp_window_lo, sp_window_hi in SPLO, SPHI.
    destruct VARGV as (VA1 & VA2 & VA3 & VA4 & VA5).
    assert (HCR : 0 <= argc argv <= 1024 /\ argc argv <> 2) by (unfold argc; lia).

    assert (Harg0 : exists arg0 rest, argv = arg0 :: rest).
    { destruct argv as [|a r]; [cbn in VA1; lia | exists a, r; reflexivity]. }
    destruct Harg0 as (arg0 & rest & EARGV).
    assert (Hnth : nth_error argv 0 = Some arg0) by (rewrite EARGV; reflexivity).
    destruct (argv_cstring sp0 argv envp uid m IMG GEOM 0 arg0 Hnth ltac:(clear - SP16; Z.div_mod_to_equations; lia))
      as (p & slack & HP & PLO & PHI & STR0 & SLK).
    rewrite HP0 in HP. assert (EW : Z_to_bv 64 P0 = Z_to_bv 64 p) by congruence. clear HP.
    pose proof (str_base_lo sp0 argv envp GEOM) as SBL. unfold argc, envc in SBL. destruct (img_at_end sp0 argv envp uid GEOM) as [IME TW].
    pose proof (bytes_at_bound _ _ _ _ IMG) as IMB.
    pose proof (proj1 (Forall_forall _ _) VA4 arg0 (nth_error_In _ _ Hnth)) as NONUL0. cbn beta in NONUL0.
    pose proof (proj1 (Forall_forall _ _) VA3 arg0 (nth_error_In _ _ Hnth)) as LEN0. cbn beta in LEN0.

    destruct (stack_pieces sp0 argv envp uid m IMG GEOM) as (_ & ARGV & _).
    destruct SOF as (sflags & smode & stail & bufb & SOF1 & SOF2 & SOF3 & SOF4 & SOF5 & SOF6).
    unfold file_cells in SOF1. cbn [so_active so_first so_lbf_nl so_buf stdout_init zlength length Z.of_nat Z.add] in SOF1.
    clear SEF WR INA INI GOT0 GOT3 GIN GD DS ENVC HW G2 SI MT TDb.
    pose proof (munch_refl [(bv_unsigned sp0 - 6144513, bv_unsigned sp0 + -48)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold implM at 1.
    eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
    carve_frame 80%nat ST.
    zidle_beginZ (bv_unsigned sp0) 128%Z MUz WMz.
    do 12 lstep.
    zidle_end MUz WMz.
    if_cases Hc; zify_cond Hc; [| exfalso; rewrite ?unsigned_lit in Hc by lia; lia].

    lstep. lstep. lstep.
    pose proof (rd_u64s_g psegs _ (bv_unsigned sp0 + 8) _ 0 _ (Z_to_bv 64 (bv_unsigned sp0 + 8)) ARGV
                  ltac:(rewrite nth_error_app1 by (rewrite argv_ptrs_length; lia); exact HP0) ltac:(unfold wa; f_equal; lia)) as RD.
    lstep. clear RD. rewrite EW. lstep. lstep. lstep.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mf _) =>
      assert (NONE' : forall a : word, (0x29000 <= bv_unsigned a < 0x5c000)%Z -> outside crt_written (bv_unsigned a) -> mf a = None)
        by (intros a Ha Ho; rewrite (MU a) by (cbn [outside]; lia); apply NONE; [exact Ha| exact Ho]);
      pose proof (stderr_wfile_init mf NONE') as SWF;
      pose proof (adp_init mf NONE') as (AX1 & AX2 & AX3 & AX4 & AX5 & AX6);
      unfold RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0 in AX1, AX2, AX3, AX4, AX5, AX6; cbn [atx_n atx_head atx_f0 atx_a0] in AX1, AX4, AX5, AX6;
      pose proof (dso_init mf NONE') as DSOI; clear NONE NONE'
    end.
    apply evt_done.

    change (io_diag io (DUsage (nth 0 (argv_Z argv) []))) with (s_diag (St:=PState) (DUsage (nth 0 (argv_Z argv) []))).
    replace (nth 0 (argv_Z argv) []) with (map bv_unsigned arg0) by (rewrite EARGV; reflexivity).
    assert (ESP112 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp0 + -128)) = bv_unsigned sp0 + -128) by (apply unsigned_lit; lia).
    eapply implM_bind.
    { eapply (FPR (DUsage (map bv_unsigned arg0))) with (lo := bv_unsigned sp0 - 6144513) (canary := rr_guard);
        [ exact FWE | exact FLS | exact SWF | reflexivity |
        | rewrite ESP112; exact ST | rewrite ESP112; unfold FPRINTF_DEPTH; lia | unfold GLOBALS_TOP; lia | rewrite ESP112; lia
        | split; [exact GG | exact GU] | exact MI | vm_compute; reflexivity ].
      rewrite ?ESP112. cbn [diag_args]. split; [reflexivity|]. exists slack.
      rewrite unsigned_lit by lia. rewrite zb_map_unsigned. unfold zlength. rewrite length_map.
      split; [exact STR0|]. split; [apply map_unsigned_pos; exact NONUL0|]. split; [exact SLK|].
      split; [lia|]. split; [right; lia| unfold GLOBALS_TOP; lia]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & Ft & fc' & m2 & -> & MU1 & WM1 & MI1 & FRM1 & FREGS & ST1 & SWF1 & SSP1 & ->).
    rewrite (ret_pc_even _) by (cbn; lia). rewrite ESP112 in MU1, ST1.
    clear MU WM. lazymatch type of MU1 with munch _ ?mprev m2 => transport_after_call psegs mprev m2 MU1 WM1 end.
    apply implM_ret.

    step. step. do 9 step. step. step.
    try rewrite (ret_pc_even _) by (cbn; lia).
    step.
    release_frame FR ST1 (bv_unsigned sp0 + -48).
    apply evt_done.
    destruct SWF1 as (eflags & emode & ee & ewend & etail & SEF1 & _).
    destruct SSP1 as [GG1 GU1]. unfold got_ssp, ssp_guard in GG1, GU1.
    unfold at_exit.
    do 31 eexists. exists Ft, fc', m2, (bv_unsigned sp0 - 6144513), t. do 4 eexists. exists rr_guard. do 4 eexists.
    split. { cbv delta [mkR]. reflexivity. }
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp0 + -48)) = bv_unsigned sp0 + -48) by (apply unsigned_lit; lia).
    rewrite !ESP.
    split; [exact ST1|].
    split; [exact TDa|]. split; [exact EXL|]. split; [exact GFI|]. split; [exact FIA|]. split; [exact FIN|]. split; [exact GCX|].
    split; [exact DSOI|]. split; [exists ATX0; exact (conj AX1 (conj AX2 (conj AX3 (conj AX4 (conj AX5 AX6)))))|].
    split; [exact LCa|]. split; [exact OFL|]. split; [exact SIN|]. split; [exact SOU|]. split; [exact SEU|].
    split. { cbn [ps_so ps_init]. exists sflags, smode, stail, bufb. unfold file_cells. cbn [so_active so_first so_lbf_nl so_buf stdout_init zlength length Z.of_nat Z.add].
             split; [exact SOF1|]. split; [exact SOF2|]. split; [exact SOF3|]. split; [exact SOF4|]. split; [exact SOF5| exact SOF6]. }
    split. { exists eflags, emode, ee, ewend, etail. exact SEF1. }
    split; [exact GG1|]. split; [exact GU1|]. split; [exact MI1|].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Ht|]. split; lia.
  Qed.
End Usage.
End WithCeiling2.
