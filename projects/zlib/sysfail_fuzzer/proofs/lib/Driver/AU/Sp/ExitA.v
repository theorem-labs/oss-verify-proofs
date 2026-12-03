(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
 
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

 
Ltac xbr := first [ if_true | if_false
                  | let B := fresh "Br" in brF_t B; clear B
                  | let B := fresh "Br" in brF_f B; clear B ].
 
Ltac znorm1 :=
  match goal with
  | |- context [bv_swrap 32 ?e] =>
      let v := eval vm_compute in (bv_swrap 32 e) in is_Zlit v; change (bv_swrap 32 e) with v in *
  | H : context [bv_swrap 32 ?e] |- _ =>
      let v := eval vm_compute in (bv_swrap 32 e) in is_Zlit v; change (bv_swrap 32 e) with v in *
  end.
Ltac xstep := zstep; repeat znorm1; try xbr.
Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q) _ _ _ _) => constr_eq q p end.
Ltac steps_to p := let p' := eval vm_compute in p in repeat (tryif at_pc p' then fail else xstep).

 
 
 
 
Notation EX_TID := (addr! (AddrAUS.d_builtin_tls + 0x20)) (only parsing).    
Notation EX_LOCK := AddrAUS.d_exit__exit_lock (only parsing).        
Notation EX_NEEDLOCKS := (addr! (AddrAUS.d___libc + 0x3)) (only parsing).      
Notation EX_ATX := AddrAUS.d_finished_atexit (only parsing).    
Notation EX_COV := AddrAUS.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE%Z (only parsing).            
Notation EX_FIN := AddrAUS.d___do_fini____finalized (only parsing).    
Notation EX_GREG := AddrAUS.d____asan_globals_registered (only parsing).  
Notation EX_DSO := AddrAUS.d___dso_handle (only parsing).             
Notation EX_OFL := AddrAUS.d_ofl_head (only parsing).                 
Notation EX_STDIN_USED := AddrAUS.d___stdin_used (only parsing).      
Notation EX_STDOUT_USED := AddrAUS.d___stdout_used (only parsing).    
Notation EX_STDERR_USED := AddrAUS.d___stderr_used (only parsing).    
Notation RSTDIN_A := AddrAUS.d___stdin_FILE (only parsing).           
Notation EX_RET := (addr! (AddrAUS.f_exit + 0x6c)) (only parsing).             
Notation EX_GLOBALS := AddrAUS.sec_asan_globals_lo (only parsing).    

Notation EX_NGLOBALS := 171%Z (only parsing).

 
Lemma image_bytes_nthA : forall segs n A bs, image_bytes segs A n = Some bs ->
  forall i, (i < n)%nat -> seg_rom segs (wa (A + Z.of_nat i)) = nth_error bs i.
Proof.
  intros segs. induction n as [|n IH]; intros A bs H i Hi; [lia|].
  cbn in H. destruct (seg_rom segs (wa A)) as [b|] eqn:E; [|discriminate].
  destruct (image_bytes segs (A + 1) n) as [bs'|] eqn:E2; [|discriminate].
  injection H as <-. destruct i as [|i].
  - cbn. rewrite Z.add_0_r. exact E.
  - cbn [nth_error]. replace (A + Z.of_nat (S i)) with (A + 1 + Z.of_nat i) by lia. apply IH; [exact E2| lia].
Qed.

Lemma ro_cells_relroA : forall (m : mem) A cs, DeflPremA.relro_noneA m ->
  ABase.ARELRO_LO <= A -> A + Z.of_nat (cells_size cs) <= ABase.ARELRO_HI -> cells_wf cs ->
  option_map (map bv_unsigned) (image_bytes psegsAUS A (cells_size cs)) = Some (map bv_unsigned (cells_bytes cs)) ->
  ro_cells psegsAUS m A cs.
Proof.
  intros m A cs HR HLO HHI WF HIMG.
  destruct (image_bytes psegsAUS A (cells_size cs)) as [ibs|] eqn:EI; [|discriminate].
  cbn in HIMG. injection HIMG as HM.
  assert (INJ : forall l1 l2 : list byte, map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2).
  { induction l1 as [|x l1 IH]; intros [|y l2]; cbn; intros E; try discriminate; [reflexivity|].
    injection E as E1 E2. f_equal; [apply bv_eq; exact E1| apply IH; exact E2]. }
  apply INJ in HM. subst ibs.
  pose proof (cells_bytes_length cs WF) as LEN.
  unfold DeflPremA.relro_noneA in HR. unfold ABase.ARELRO_LO, ABase.ARELRO_HI in *.
  unfold ro_cells, cells_at, bytes_at. split; [exact WF|]. split; [lia|]. split; [rewrite LEN; lia|].
  intros i Hi. rewrite LEN in Hi. unfold mrd.
  rewrite (HR (A + Z.of_nat i)) by lia.
  exact (image_bytes_nthA psegsAUS _ _ _ EI i Hi).
Qed.
