(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A31_walk.
Open Scope Z_scope.
Local Notation link := (wa (addr! (AddrAUS.f_dsl_step + 0x1700))).

Theorem unlink_note_returnSA F FB RNG gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m r :
  r = 0 \/ r = -1 ->
  let bit := wa (if r =? 0 then 0 else 1) in
  let regs := fun w => arm_regsSAU F FB w link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 bit s7 s8 s9 s10 s11 t3 t4 t5 t6 in
  evtF psegsAUS RNG (fun ms => ms = MS (regs (wa (if r =? 0 then 0 else 2))) FR (wa SAU_DEPI) fc None m (seg_rom psegsAUS))
    (MS (regs (wa r)) FR (ret_pc link) fc None m (seg_rom psegsAUS)).
Proof.
  intros [->| ->]; cbv beta iota zeta delta [arm_regsSAU].
  all: rewrite (ret_pc_even SA31_RET_NOTE) by (vm_compute; repeat split; congruence).
  all: eapply sa31_s3; [first [left; reflexivity | right; reflexivity] | apply evtF_done; reflexivity].
Qed.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU DsFrameSAU.
Open Scope Z_scope.

Lemma unlink_note_fake_frame31SA {rc : runConstT} librep hp AI F FB R d s c m m' :
  actx_okA F -> MemInvAc librep hp AI (arm_ctxA F FB) R d s m' c ->
  presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' -> dfkA FB m -> dfkA FB m'.
Proof.
  intros OK (LA & LBL & err & _ & _ & _ & _ & _ & HEAP & _) PRES (HD & (bs & LOC) & SH).
  destruct (DsFrameSAU.ds_fk_apartSAU AI F FB R _ _ _ HEAP OK) as [_ AP].
  destruct OK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (cl & MEMBER & FIT) & _).
  specialize (AP _ MEMBER). cbn [ABase.ab_addr ABase.ab_size] in AP.
  rewrite DsFrameSAU.ds_fk_fsizeSAU in AP.
  assert (OUT : forall x, FB <= x < FB + 1024 -> ~ winVA (arm_ctxA F FB) x).
  { intros x B. change (~ (ac_fr F + SAU_V_OFF <= x < ac_fr F + SAU_V_OFF + SAU_V_SIZE)).
    unfold SAU_V_OFF in *. lia. }
  assert (BI : In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB))) by (left; reflexivity).
  assert (BR : forall x, FB <= x < FB + 1024 ->
      ABase.ab_addr (ds_fkblkA FB) <= x < ABase.ab_addr (ds_fkblkA FB) + ABase.ab_size (ds_fkblkA FB)).
  { intros x B. exact B. }
  assert (CL : forall x, FB <= x < FB + 1024 -> aclientA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) x).
  { intros x B. right; right; left. exists (ds_fkblkA FB). exact (conj BI (conj (BR x B) (OUT x B))). }
  split.
  - eapply ASpPresSAU.rw_cells_presFA; [exact PRES|exact HD|]. intros x B. apply CL.
    change (FB <= x < FB + 24) in B. lia.
  - split.
    + exists bs. eapply ASpPresSAU.rw_cells_presFA; [exact PRES|exact LOC|]. intros x B. apply CL.
      change (FB + 32 <= x < FB + 32 + 832) in B. lia.
    + eapply ASpPresSAU.rw_cells_presFA; [exact PRES|exact SH|]. intros x B.
      rewrite sau_ds_shcells_size in B. change (shadow_of FB <= x < shadow_of FB + 108) in B.
      set (k := x - shadow_of FB). assert (BK : 0 <= k < 108) by (unfold k; lia).
      assert (BY : FB <= FB + k * 8 < FB + 1024) by lia.
      right; right; right; right. exists (FB + k * 8). split.
      * right. exists (ds_fkblkA FB). exact (conj BI (BR _ BY)).
      * split; [exact (OUT _ BY)|]. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8. rewrite Z.div_add by lia.
        unfold k, shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. lia.
Qed.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Mem Step Frame FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ASpPresSAU KillKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A31_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A31_model.
Open Scope Z_scope.


Lemma note_keeps_real31SA F FB lo mid sv m m' :
  dframeA F FB lo mid sv m ->
  (forall a, ac_s1 F <= a < 2^64 -> m' (wa a) = m (wa a)) ->
  wmono psegsAUS m m' -> dframeA F FB lo mid sv m'.
Proof.
  unfold dframeA. intros H KEEP W.
  pose proof (rw_cells_bound psegsAUS m _ _ H) as B.
  eapply RtCellsHeapA.rw_cells_keep; [exact H|]. intros x X.
  split; [unfold mrd; rewrite (KEEP x ltac:(lia)); reflexivity|apply W].
Qed.

Theorem unlink_note_continuation31SA {rc : runConstT} librep hp AI F FB d st s' c sv lo mid R0 R m0 m2
    s7 s8 s9 s10 s11 ms ret r :
  let FA := arm_ctxA F FB in
  let line := S_A31_proof.unlink_lineS r (SysState.sysm_nfds st) in
  let bit := wa (if r =? 0 then 0 else 1) in
  let code := if r =? 0 then 0 else 2 in
  let d1 := DState.sd_t d (DslZlibS.zt_set_sys (DState.d_t d) st) in
  actx_okA F -> DState.d_pc d <= DState.d_fe d -> (r = 0 \/ r = -1) ->
  AFpZone.fpk (ac_L F) R0 R -> dframeA F FB lo mid sv m2 -> dfkA FB m2 ->
  presFA AI FA (winArmSAU F FB) m0 m2 ->
  A_nsiteS.note_postA librep hp AI FA d1 c line m2 (ac_s1 F) link
    (wa (ac_sp F)) (wa (ac_s1 F)) (wa FB) (wa (shadow_of FB)) (wa FB)
    (wa r) bit s7 s8 s9 s10 s11 ret s' R ms ->
  ImplA.implMDA R (DslMonad.retD code (snd ret)) s'
    (fun res s'' R' ms' => AFpZone.fpk (ac_L F) R0 R' /\
      arm_postSAU librep hp AI F FB 31%N d m0 sv (wa (ac_gp F)) (wa RATP_A) res s'' R' ms') ms.
Proof.
  intros FA line bit code d1 OK PC RR FK DF DK PF
    (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR & fc & m' & -> & FC & RET & MI & NP & _ & W & HIGH).
  apply KillKeepSA.implMDA_retDS. eapply evtF_mono.
  - exact (unlink_note_returnSA F FB R (wa (ac_gp F)) (wa RATP_A)
      t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m' r RR).
  - intros ms' ->. split; [exact FK|]. unfold arm_postSAU.
    exists link,t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,bit,s7,s8,s9,s10,s11,t3,t4,t5,t6,FR,fc,m',lo,mid.
    split; [reflexivity|]. split; [exact FC|]. split; [unfold code; destruct (r =? 0); lia|].
    split; [eexists; exact MI|]. split; [eapply note_keeps_real31SA; eassumption|].
    split; [eapply unlink_note_fake_frame31SA; [exact OK|exact MI|exact NP|exact DK]|].
    split.
    + eapply ASpPresSAU.presFA_trans; [exact PF|]. eapply ASpPresSAU.presFA_weaken; [exact NP|].
      intros a V. right. exact V.
    + rewrite RET. apply SAU_A31_model.unlink_note_frameSA. exact PC.
Qed.
