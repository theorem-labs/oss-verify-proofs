(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU RDriver_ifaceXSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SysfailMainStmtAU.
Import ListNotations.
Local Open Scope Z_scope.

Definition available L blocks :=
  FrameOccA.sm_free L blocks 2 /\ ArmStmtSAU.sm_free2A L blocks 0.

Definition slot F := available (ArmStmtSAU.ac_L F) (ArmStmtSAU.ac_fk F).

Lemma startup L : available L [].
Proof.
  split.
  - exists 0. split; [change (0 <= 0 < 4096);lia|intros []].
  - exists 0, 1. change (AFake_iface.fk_nframes 0) with 16384.
    repeat split; first [lia|intros []].
Qed.

Lemma after_getc L fk fb : ArmStmtSAU.sm_free2A L fk 0 ->
  FrameOccA.sm_free L (ABase.mkABlock (ABase.ABFake 0) fb 64 :: fk) 0.
Proof.
  intros (i & j & ri & rj & apart & fi & fj).
  destruct (Z.eq_dec (AFake_iface.fk_frame L 0 i) fb) as [used|other].
  - exists j. split; [exact rj|]. intros [equal|member]; [|exact (fj member)].
    injection equal as addr. unfold AFake_iface.fk_frame in used,addr.
    change (AFake_iface.fk_fsize 0) with 64 in used,addr. lia.
  - exists i. split; [exact ri|]. intros [equal|member]; [congruence|exact (fi member)].
Qed.

Lemma target_push L LF frame :
  FrameOccA.sm_free L LF 2 ->
  FrameOccA.sm_free L (LF ++ [ABase.mkABlock (ABase.ABFake 5) frame (AFake_iface.fk_fsize 5)]) 2.
Proof.
  intros (i & bounds & free). exists i. split; [exact bounds|].
  intro member. apply in_app_or in member. destruct member as [member|[eq|[]]].
  - exact (free member).
  - discriminate.
Qed.

Lemma target_slot L blocks LF frame :
  FrameOccA.sm_free L (blocks ++ LF) 2 ->
  FrameOccA.sm_free L (LF ++ [ABase.mkABlock (ABase.ABFake 5) frame (AFake_iface.fk_fsize 5)]) 2.
Proof.
  intros (i & bounds & free). apply target_push. exists i. split; [exact bounds|].
  intro member. apply free. apply in_or_app. right. exact member.
Qed.

Lemma target_capacity L blocks LF frame : available L (blocks ++ LF) ->
  available L (LF ++ [ABase.mkABlock (ABase.ABFake 5) frame (AFake_iface.fk_fsize 5)]).
Proof.
  intros [class2 (i & j & ri & rj & apart & fi & fj)]. split; [now apply (target_slot L blocks)|].
  exists i,j. split;[exact ri|]. split;[exact rj|]. split;[exact apart|].
  split; intros member; apply in_app_or in member; destruct member as [member|[equal|[]]];
    first [apply fi;apply in_or_app;now right|apply fj;apply in_or_app;now right|discriminate equal].
Qed.

Lemma operation_push F FB : slot F -> slot (ArmStmtSAU.arm_ctxA F FB).
Proof.
  intros [class2 (i & j & ri & rj & apart & fi & fj)]. split.
  - exact (ArmStmtSAU.push_sm_free_neqA F FB 2 4 ltac:(discriminate) class2).
  - exists i,j. split;[exact ri|]. split;[exact rj|]. split;[exact apart|].
    split; intros [equal|member];first [discriminate equal|exact (fi member)|exact (fj member)].
Qed.



Definition target {rc : runConstT} (with_slot : bool) RESV AI kit runD extra : Prop :=
  ltac:(let T := eval unfold RDriver_ifaceXSAU.target_call in
          (RDriver_ifaceXSAU.target_call RESV AI kit runD extra) in
        let abstracted := eval pattern FrameOccA.sm_free at 1 in T in
        lazymatch abstracted with ?body _ =>
          exact (body (fun L blocks c => if with_slot then
            FrameOccA.sm_free L blocks c /\ available L blocks
          else FrameOccA.sm_free L blocks c))
        end).

Definition main {rc : runConstT} (with_slot : bool) RESV runD AI globals kit : Prop :=
  ltac:(let T := eval unfold SysfailMainStmtAU.amain_stmtA in
          (SysfailMainStmtAU.amain_stmtA RESV runD AI globals kit) in
        let pre := constr:(SysfailMainStmtAU.amain_preA RESV AI globals kit) in
        let abstracted := eval pattern pre in T in
        lazymatch abstracted with ?body _ =>
          exact (body (fun L R s LF m usp AB lo argv => if with_slot then
            pre L R s LF m usp AB lo argv /\ available L LF
          else pre L R s LF m usp AB lo argv))
        end).
