(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame Cells.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Image ZBridge Tac Walk Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ASpPresSAU A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof SA_A43_proof GzipGetsRejectedModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU GzipGetsOneEntryAU GzipGetsOneContextAU
  GzipGetsOneQueriesAU GzipGetsOneOutputAU GzipGetsPublicEntryAU GzipPrintfPreservationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU SAU_fr_RK A_minvA.
Import ListNotations.
Local Open Scope Z_scope.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Local Notation wz := (Z_to_bv 64).
Local Notation AI := AInstanceFSAU.AI_SA.
Module Op := SA_A43_proof.
Module W := GzipGetsOneContextAU.

Local Notation ordinary := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation valid := KeepDefsSAU.astr_okSAU.

 
Definition library_frame {rc:runConstT} rep :=
  forall F R d s m c, MemInvAc rep hp AI F R d s m c ->
    MemInvAc ordinary hp AI F R d s m c /\
    forall Rx dx sx mx cx, MemInvAc ordinary hp AI F Rx dx sx mx cx ->
      (valid m -> valid mx) -> MemInvAc rep hp AI F Rx dx sx mx cx.

Lemma ordinary_frame {rc:runConstT} : library_frame ordinary.
Proof. intros F R d s m c old;split;[exact old|intros Rx dx sx mx cx after _;exact after]. Qed.

Lemma stack_frame {rc:runConstT} F m mx : actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
  munch [(ac_s1 F-144,ac_s1 F)] m mx -> wmono psegsAUS m mx -> valid m -> valid mx.
Proof.
  intros ok top writes mono. eapply GzipPrintfPreservationAU.outside_writes;[exact writes|exact mono|].
  pose proof ok as (_ & lo & depth & _). pose proof (@ATOP_lo rc).
  assert (AddrAUS.d_sc_astr+40001<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
  cbn [disjoint_from fst snd]. unfold ARM_STACK_A,SAU_DS_FRAME in top,depth. split;[left;lia|exact I].
Qed.

Local Lemma query_frame {rc:runConstT} F FB R d s m mx c sv :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  W.state F FB R d s mx c sv -> munch (GzipGetsOneQueriesAU.changes F FB) m mx -> valid m -> valid mx.
Proof.
  intros ok top block (_ & (la & lib & er & opened) & _) writes.
  assert (cells:sbufs_cellsA mx) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto).
  exact (GzipPrintfPreservationAU.after_query_slot F FB 208 m mx ok top block ltac:(lia) cells writes).
Qed.

Definition post_for {rc:runConstT} rep F FB R d m sv r sx Rx ms :=
  Zone.fpk (ac_L F) R Rx /\ arm_postSAU rep hp AI F FB 43%N d m sv (wz (ac_gp F)) (wz RATP_A) r sx Rx ms.

Theorem finish_for {rc:runConstT} rep F FB R0 R d0 dx sx m0 mx sv k fc a0 s6 s7 s8 s9 s10 s11 ms :
  Zone.fpk (ac_L F) R0 R -> (exists c,GzipGetsPublicEntryAU.state_for rep F FB R dx sx mx c sv) -> frm0 fc ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 mx -> Op.room43 d0 k dx -> 0<=k<=64 ->
  BufferContractAU.ret37 F FB (wz 0) W.SA43_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc mx ms ->
  ExecF.evtF psegsAUS R (post_for rep F FB R0 d0 m0 sv (DSL_LIBERR,dx) sx R) ms.
Proof.
  intros grow (c & fp & opened & (lo & mid & frame) & fake) form keep (_ & _ & effect & _) bound
    (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->).
  unfold arm_regsSAU. zstep. if_false. do 3 zstep. apply ExecF.evtF_done.
  split;[exact grow|]. unfold arm_postSAU.
  exists ra,t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,s6,s7,s8,s9,s10,s11,t3,t4,t5,t6,fr,fc,mx,lo,mid.
  split;[reflexivity|]. split;[exact form|]. split;[unfold DSL_LIBERR;lia|].
  split;[now exists c|]. split;[exact frame|]. split;[exact fake|]. split;[exact keep|].
  exact (SA_A37_proof.mf_arm_frame37 k d0 dx effect bound).
Qed.

Theorem finish {rc:runConstT} F FB R0 R d0 dx sx m0 mx sv k fc a0 s6 s7 s8 s9 s10 s11 ms :
  Zone.fpk (ac_L F) R0 R -> (exists c,W.state F FB R dx sx mx c sv) -> frm0 fc ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 mx -> Op.room43 d0 k dx -> 0<=k<=64 ->
  BufferContractAU.ret37 F FB (wz 0) W.SA43_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc mx ms ->
  ExecF.evtF psegsAUS R (GzipGetsOneEntryAU.post F FB R0 d0 m0 sv (DSL_LIBERR,dx) sx R) ms.
Proof. exact (finish_for ordinary F FB R0 R d0 dx sx m0 mx sv k fc a0 s6 s7 s8 s9 s10 s11 ms). Qed.

Theorem returned_for {rc:runConstT} rep (refile:@library_frame rc rep) resv F FB R0 R d0 dx sx m0 mx c sv k len g idx p s9 s10 fc ms :
  W.ctx resv F FB sv -> GzipGetsPublicEntryAU.state_for rep F FB R dx sx mx c sv -> Op.room43 d0 k dx ->
  0<=k<=60 -> 0<=len<=32768 -> Zone.fpk (ac_L F) R0 R ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 mx -> Op.gzslot43 dx c idx g p ->
  (gz_mode g=GZ_READ \/ gz_mode g=GZ_WRITE) -> frm0 fc ->
  BufferContractAU.ret37 F FB (wz 2) W.SA43_RET_GETS (wz 0) (wz len) (wz p) (wz (FB+208)) s9 s10 (wz (V_A F)) fc mx ms ->
  implMDA R (GzipGetsRejectedModelA.status len g dx) sx (post_for rep F FB R0 d0 m0 sv) ms.
Proof.
  intros ctx state room ticks width grow keep slot mode form
    (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->).
  destruct state as (fp & mc & real & fake).
  destruct (refile _ _ _ _ _ _ mc) as (mem & restore).
  assert (old:W.state F FB R dx sx mx c sv) by exact (conj fp (conj mem (conj real fake))).
  pose proof ctx as (ok & top & block & _).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  eapply (GzipGetsOneQueriesAU.query resv F FB R dx sx mx c sv idx g p len 0);
    try solve [eassumption|exact (proj2 (proj2 (proj2 room)))|lia].
  intros m2 b1 b2 b3 b4 b5 b6 state2 queries writes err eof.
  pose proof (query_frame F FB R dx sx mx m2 c sv ok top block state2 writes) as kept_query.
  unfold arm_regsSAU. do 8 zstep. apply ExecF.evtF_done.
  unfold GzipGetsRejectedModelA.status,bindD at 1. eapply implMDA_bind.
  { eapply (GzipGetsOneOutputAU.note_at_for (fun mz _=>valid m2 -> valid mz) resv F FB R d0 dx sx m2 c sv k len 1 0 None
      (GzqS.gz_errnum g) (GzqS.gzeof_m g) p);try solve [eassumption|lia].
    intros mz changes mono;eapply GzipPrintfPreservationAU.after_note;eassumption. }
  intros [u dy] sy Ry next (more & a0 & fy & my & ret & frm & statey & noted & roomy & kept_note).
  destruct statey as (cy & fpy & mcy & realy & fakey).
  assert (after:GzipGetsPublicEntryAU.state_for rep F FB Ry dy sy my cy sv).
  { split;[exact fpy|]. split;[apply restore;[exact mcy|auto]|now split]. }
  apply implMDA_ret. eapply (finish_for rep F FB R0 Ry d0 dy sy m0 my sv (k+1));first [eassumption|now exists cy|lia|idtac].
  - eapply Zone.fpk_trans;eassumption.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact keep|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;eassumption.
Qed.

Theorem returned {rc:runConstT} resv F FB R0 R d0 dx sx m0 mx c sv k len g idx p s9 s10 fc ms :
  W.ctx resv F FB sv -> W.state F FB R dx sx mx c sv -> Op.room43 d0 k dx ->
  0<=k<=60 -> 0<=len<=32768 -> Zone.fpk (ac_L F) R0 R ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 mx -> Op.gzslot43 dx c idx g p ->
  (gz_mode g=GZ_READ \/ gz_mode g=GZ_WRITE) -> frm0 fc ->
  BufferContractAU.ret37 F FB (wz 2) W.SA43_RET_GETS (wz 0) (wz len) (wz p) (wz (FB+208)) s9 s10 (wz (V_A F)) fc mx ms ->
  implMDA R (GzipGetsRejectedModelA.status len g dx) sx (GzipGetsOneEntryAU.post F FB R0 d0 m0 sv) ms.
Proof. exact (returned_for ordinary ordinary_frame resv F FB R0 R d0 dx sx m0 mx c sv k len g idx p s9 s10 fc ms). Qed.
