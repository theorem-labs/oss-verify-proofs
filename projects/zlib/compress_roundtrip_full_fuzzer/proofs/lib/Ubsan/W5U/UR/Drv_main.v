(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                     Driver_rt.pstage (plain's read_stage) -> W5U/UR/StageU.pstageU, as the donor text had it. *)
(*         gen_twin_r3: made again from the plain text W5P/P/Drv_main.v (md5                                 ) for the UBSan build; hex and decimal addresses by the cross map with the auipc pairing first. *)
(* cli cap part 2 (unit-d           ,           s3): the round-trip driver's main at        ; the pinned 2^29 model (W5P/P/Driver_rt) shadows Spec/Driver's (                 ). *)
(* w5-carry r2 (unit-d): P/Drv_main.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.SysStep ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target
  ubsan_halts.Spec.Driver ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Startup.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Stdio_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Printf_lib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Printf_stdio_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Drv_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Drv_main_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Drv_main_A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Drv_main_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Drv_main_B2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Drv_main_B3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Drv_main_C.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Drv_main_D.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5U.U.Drv_sys.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.F_memcpy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Str_cpy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  ubsan_halts.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Driver_rt.
Local Notation psegs := RtImageU.rtu_psegs.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* w5-carry: psegs is the header's Local Notation (the round-trip image) *)
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Notation pph := Tgt_compress_roundtrip_full_fuzzer_ubsan.M.phdrs.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.ZBridge.flia ::= first [ assumption
  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.ZBridge.mlia ::=
  Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= first [ exact I | lia
  | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Section Main.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis FPR : @fprintf_diag_stmt PState.
  Hypothesis FWX : fwritex_stderr_stmt.
  Hypothesis SWF : stdio_write_flush_stmt.
  Hypothesis FWR : @fwrite_diag_stmt PState.
  Variable run : Z -> list Z -> M PState Z.
  Hypothesis TRUN : rtarget_run_stmtC run.

  Lemma main_from_P1 : forall (sp0 : word) (argv envp : list (list byte)) (uid : word) (arg0 arg1 : list byte) (TID : Z) ms,
    valid_sp sp0 -> ceil_ok sp0 -> valid_argv argv -> valid_envp envp ->
    ubsan_halts.P.InitMem.launch_ok run_la sp0 (ed_top run_draw) argv envp run_execfn -> argv = [arg0; arg1] -> 0 < TID
      < 4194304 ->
    P1 sp0 argv envp uid TID ms ->
    implM psegs (ra <- read_all io raw_malloc raw_free
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5U.UR.StageU.pstageU (map bv_unsigned arg1) ;;
                 match ra with RdExit => mret 2 | RdDone buf content => main_rest run buf content end)
          (ps_init (reservedZ psegs)) (fun code s' ms' => at_exit ps_so code s' ms') ms.
  Proof.
    intros sp0 argv envp uid arg0 arg1 TID ms VSP CEIL VARGV VENVP GEOM EARGV HT HP1.
    destruct HP1 as (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & mm & pad
                     & -> & FR & BA & HP & ERR & SOF & SE & FL & IFL & SG).
    eapply implM_bind.
    { eapply (main_read_all sp0 argv envp uid arg0 arg1 TID pad s4 s5 s6 s7 s8 s9 s10 s11 VSP CEIL VARGV VENVP GEOM EARGV HT MALLOC FREE FPR FWX SWF FWR);
        [exact FR| exact BA| exact HP| | | exact SG| ].
      - split; [exact SOF|]. split; [exact SE|]. split; [exact FL| exact IFL].
      - unfold RATP in ERR. cbv delta [MallocRep.wz] in ERR. unfold errno_addr in ERR. rewrite (unsigned_lit RMallocRep.RATP) in ERR by (unfold RMallocRep.RATP; lia).
        unfold RMallocRep.RERRNO. unfold RMallocRep.RATP in ERR. cbn [Z.add] in ERR. exact ERR.
      - reflexivity. }
    cbv beta. intros ra s' ms' PB. destruct ra as [|buf content]; cbn [POSTB] in PB.
    - apply implM_ret. apply evt_done. exact PB.
    - eapply (phaseC sp0 argv envp uid TID pad s4 s5 s6 s7 s8 s9 s10 s11 VSP CEIL HT FREE FWR run); [exact PB|].
      intros DATA A cap cw L cfg sc s1 ms1 HC R0. rewrite HC.
      exact (phaseDE sp0 argv envp uid TID pad s4 s5 s6 s7 s8 s9 s10 s11 VSP CEIL HT FREE run TRUN buf A cap DATA cw L cfg sc s1 ms1 R0).
  Qed.

  Theorem main_proof : rmain_stmt run.
  Proof.
    unfold rmain_stmt. intros sp0 argv envp uid ms VSP CEIL VARGV VENVP FITS GEOM AM.
    destruct (Z.eq_dec (Z.of_nat (length argv)) 2) as [E2|NE2].
    2:{ unfold main_model. replace (Z.of_nat (length (argv_Z argv)) =? 2) with false by (symmetry; apply Z.eqb_neq; unfold argv_Z; rewrite length_map; exact NE2). cbn [negb].
        exact (main_usage_proof FPR FWX SWF sp0 argv envp uid ms VSP CEIL VARGV VENVP FITS GEOM NE2 AM). }
    destruct argv as [|arg0 [|arg1 [|x l]]] eqn:EARGV; cbn in E2; try lia. rewrite <- EARGV in *.
    rewrite (main_model_eq argv arg0 arg1 EARGV run).
    destruct (main_to_P1_proof sp0 argv envp uid ms VSP CEIL VARGV VENVP FITS GEOM ltac:(rewrite EARGV; reflexivity) AM) as (TID & HT & EV).
    eapply implM_evt; [exact EV|]. cbv beta. intros ms' HP1.
    exact (main_from_P1 sp0 argv envp uid arg0 arg1 TID ms' VSP CEIL VARGV VENVP GEOM EARGV HT HP1).
  Qed.
End Main.
End WithCeiling0.
