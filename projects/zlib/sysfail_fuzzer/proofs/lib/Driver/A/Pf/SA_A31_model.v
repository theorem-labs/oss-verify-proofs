(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD DslMonad DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS DslZlibS SysState SysAbsentOk GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A31_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
Import ListNotations.
Open Scope Z_scope.

Lemma unlink_fmt31SA : A_nsiteS.fmt_staticA AddrAS.d___str__84 S_A31_proof.FMT_unlinkS = true.
Proof. vm_compute. reflexivity. Qed.

Local Notation md := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Theorem unlink_note_cont31SA {rc : runConstT} resv (zstepS : N -> md Z)
    (kd : ZIface.zstrm -> DeflateState.deflate_state -> md unit)
    (ki : ZIface.zstrm -> InflateState.inflate_state -> md unit) (kg : GzStateS.gzst -> md unit)
    (Z31SA : zstepS 31%N = @SysArmsS.op_file_unlink ModelA.PStateA AsanCtrl.aptr ModelA.psa_so ModelA.set_so_psa)
    d s :
  let t := DState.d_t d in let sy := DslZlibS.zt_sys t in
  SysState.sysm_file_size sy <= SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok sy ->
  let '(r,sy') := SysState.sysm_unlink sy in
  let n := SysState.sysm_nfds sy' in
  (r = 0 \/ r = -1) /\ 0 <= n <= 64 /\ SysAbsentOk.sys_absent_ok sy' /\
  DslZlibDS.z_stepS (ModelA.amallocD resv) ModelA.psa_so ModelA.set_so_psa zstepS kd ki kg 31%N d s =
  DslMonad.bindD (DslZlibDS.znote ModelA.psa_so ModelA.set_so_psa (S_A31_proof.unlink_lineS r n))
    (fun _ => DslMonad.retD (if r =? 0 then DslState.DSL_OK else DslState.DSL_SKIP))
    (DState.sd_t d (DslZlibS.zt_set_sys t sy')) s.
Proof.
  cbv zeta. intros [CAP OK].
  pose proof (S_A31_proof.unlink_r (DslZlibS.zt_sys (DState.d_t d))) as RR.
  destruct (SysState.sysm_unlink (DslZlibS.zt_sys (DState.d_t d))) as [r sy'] eqn:E.
  try rewrite E in RR. split; [exact RR|]. split; [apply S_A31_proof.nfds_range|].
  split; [eapply SysAbsentOk.sysm_unlink_absent_ok; eassumption|].
  transitivity ((@SysArmsS.op_file_unlink ModelA.PStateA AsanCtrl.aptr ModelA.psa_so ModelA.set_so_psa) d s).
  { unfold DslZlibDS.z_stepS. change (31 =? 27)%N with false. change (28 <=? 31)%N with true.
    cbv beta iota zeta delta [DslMonad.bindD DslPrimD.tget DslMonad.pureD Monad.mret Monad.mbind ITree.ebind ITree.bind fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) CAP), Z31SA. reflexivity. }
  unfold SysArmsS.op_file_unlink.
  cbv beta iota zeta delta [DslMonad.bindD DslPrimD.tget DslMonad.pureD].
  rewrite Monad.mbind_mret. cbn [fst snd]. rewrite E.
  cbv beta iota zeta delta [DslPrimD.tput DslPrimD.modify DslMonad.modifyD DslMonad.bindD].
  rewrite Monad.mbind_mret. reflexivity.
Qed.

Lemma unlink_note_frameSA d st r : DState.d_pc d <= DState.d_fe d ->
  let line := S_A31_proof.unlink_lineS r (SysState.sysm_nfds st) in
  ArmSpecSA.arm_frame d (A_nsiteS.vnote_dA true line
    (DState.sd_t d (DslZlibS.zt_set_sys (DState.d_t d) st))).
Proof.
  intros PC line. pose proof (S_A31_proof.unlink_lineS_len r (SysState.sysm_nfds st)) as LEN.
  fold line in LEN. set (n := Prelim.zlength line) in *.
  unfold A_nsiteS.vnote_dA. fold n.
  change (DState.d_terse (DState.sd_t d (DslZlibS.zt_set_sys (DState.d_t d) st))) with (DState.d_terse d).
  change (DState.d_out_written (DState.sd_t d (DslZlibS.zt_set_sys (DState.d_t d) st))) with (DState.d_out_written d).
  destruct (DState.d_terse d); [|lazymatch goal with |- context [if ?limit <? ?sum then _ else _] => destruct (Z.ltb_spec limit sum) end];
    constructor; try reflexivity; try solve [exists []; reflexivity | exists [line]; reflexivity];
    cbv beta iota zeta delta [DState.sd_t DState.sd_digest DState.sd_out_written DState.sd_out_bytes DState.sd_out
      DState.d_pc DState.d_fe DState.d_out_written DState.d_out_bytes DState.d_alloc_n
      ArmSpecSA.ARM_OUT_MAX ArmSpecSA.ARM_NOTES_MAX ArmSpecSA.ARM_TICKS_MAX] in *; try lia; zify; lia.
Qed.
