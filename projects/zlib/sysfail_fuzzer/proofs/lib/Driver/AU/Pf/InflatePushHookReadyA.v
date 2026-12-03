(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetPreA InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmFrameEntSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt A_irwStmt A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressImageA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InflatePushModel.
Import ListNotations.
Local Open Scope Z_scope.

Definition ready {rc:runConstT} resv F FB R d s m la lbl ra fc :=
  let G:=arm_ctxA F FB in let sp:=wz (ac_s1 F) in let layout:=ac_L F in
  A_irwStmt.zi_hook_preA AI resv layout R d s (ac_lb G++la) lbl (ac_fk G) m ra sp (wz RATP_A) fc
    (ac_lo F) A_infwStmt.INFW_STACK_A /\ bv_unsigned sp<2^47 /\
  In [ABase.AMALLOC_PC;A_hookStmt.A_HOOK_MRA] (ABase.al_U layout) /\
  In [ABase.AMALLOC_PC] (ABase.al_U layout) /\
  uar_on psegsAUS m /\ shbase_ok psegsAUS m /\
  FrameOccA.sm_free layout (map to_ablock ((ac_lb G++la)++lbl)++ac_fk G) 0 /\
  AFake_iface.afake_rng layout R /\ ABase.ablk (ABase.al_fake layout) (ABase.al_fake layout+AFake_iface.FAKESZ) /\
  UncompressImageA.image m.

Theorem from_opened {rc:runConstT} resv F FB R d0 dx d s m c la lbl err sv ra fc :
  InflateCopyBodyA.ctx23 resv F FB sv -> InflateCopyBodyA.room23 d0 21 dx ->
  d_alloc_n d=d_alloc_n dx -> dinv d -> fpA F R ->
  A_minvA.MemInvAo LR HP AI (arm_ctxA F FB) R d s m c la lbl err ->
  bv_unsigned ra mod 2=0 -> frm0 fc -> ready resv F FB R d s m la lbl ra fc.
Proof.
  intros (ctx & top & _ & _ & reserved) (room & _ & model & _) count invariant fp opened even rounding.
  pose proof room as ((_ & budget & _) & _).
  pose proof (ArmKitPA.mf_alloc_nA _ _ _ model) as used.
  pose proof ctx as (_ & floor & stack & height & ceiling & _ & _ & _ & fake_layout & _ & _ &
    _ & _ & singleton & _ & _ & _ & free & _ & traces).
  pose proof fp as (_ & _ & _ & _ & fake & _).
  pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & runtime & _ & _ & _ & globals & _).
  unfold ready. split.
  - eapply (InflateResetPreA.prepare resv F FB R d s m c la lbl err ra fc A_infwStmt.INFW_STACK_A);
      [exact ctx|exact top|exact fp|exact reserved|exact opened|exact invariant|
       unfold ARM_TICKS_MAX in budget;lia|exact even|exact rounding|unfold A_infwStmt.INFW_STACK_A;lia].
  - assert (bounds:0<=ac_s1 F<2^47) by
      (pose proof (@ATOP_lo rc);unfold ATOP_MIN,ARM_STACK_A,SAU_DS_FRAME in *;lia).
    rewrite MState.unsigned_lit by lia. split;[exact (proj2 bounds)|].
    split;[apply atraces_inA;[exact traces|unfold ATRACES_A;repeat first [left;reflexivity|right]]|].
    split;[exact singleton|]. split;[exact (proj1 (proj2 runtime))|]. split;[exact (proj1 runtime)|].
    split.
    + rewrite <-app_assoc. apply (ArmFrameEntSA.sm_free_LBa (arm_ctxA F FB) la lbl 0).
      apply (push_sm_free_neqA F FB 0 SAU_DS_FKC);[unfold SAU_DS_FKC;lia|exact free].
    + exact (conj fake (conj fake_layout (UncompressImageA.globals m globals))).
Qed.



Theorem stage_bounds {rc:runConstT} F dx c m sp dst la lbl er r1 r3 r4 r8 r9 r18 r19 r20 r21
    r22 r23 r24 r25 r26 r27 fr fc s R bytes dy sy Ry msy cap fl dc :
  fpA F R -> stage_siteSA_stmt.stageA_post LR HP AI F dx c m sp dst 8192 la lbl er r1 r3 r4 r8 r9 r18 r19 r20 r21
    r22 r23 r24 r25 r26 r27 fr fc s R (bytes,dy) sy Ry msy ->
  InflatePushModel.operands dy=((cap,fl),dc) -> fpA F Ry /\ d_alloc_n dc=d_alloc_n dx.
Proof.
  intros fp (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & grow & _ & _ & _ & state & _) drawn.
  split;[exact (ArmFrameEntSA.fpA_mono F R Ry grow fp)|].
  pose proof (InflatePushModel.operands_cursor dy) as cursor;rewrite drawn in cursor.
  rewrite cursor. exact (f_equal (@d_alloc_n _ _ _) state).
Qed.
