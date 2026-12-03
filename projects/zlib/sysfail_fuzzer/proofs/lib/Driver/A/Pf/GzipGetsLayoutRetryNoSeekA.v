(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchIndexedA GzipFetchLayoutA.
 
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel GzGetsM GzReadLfrS GzReadRun GzReadRunL ZHooksS StrError GzErrorS GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzLiftSeqA ZliftTblA GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipGetsNativeFetchA GzipGetsRetryPreparedA GzipGetsRetryStartA GzipGetsLayoutLineResumeA
  GzipGetsRetryServiceA GzipGetsLayoutServiceA GzipGetsRemainingCallA GzipGetsOneInputsA
  GzipGetsOneModelA GzipGetcEffectSiteA GzipReadCallFrameA GzipGetcInvokeA GzipGetsFetchFiledA GzipGetsSkipTraceA GzipGetcCallerA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGrowS_proof GzipGetsRetryModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2.
Local Open Scope Z_scope.
Module Op := SA_A43_proof.
Module M := gzgets_siteP_prefix.

Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation sf g := (GzRdSFuel.GZ_RD_SFUEL g).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation returned := GzipGetsRemainingCallA.returned.
Local Notation de := GzStackDepthsSA.GZERROR_STACK_SA.
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.

Module Retry := GzipGetsRetryServiceA.
Module Prepared := GzipGetsRetryPreparedA.
Module Line := GzipGetsLayoutLineResumeA.
Definition remaining {rc:runConstT} resv D := Retry.resumed_for resv D (fun h=>gz_skip h<>0).

Theorem run {rc:runConstT} resv D child :
  GzipFetchIndexedA.specification resv child -> 0<child<=D-176 -> child mod 8=0 ->
  4528<=D<=ARM_STACK_A-SA_DS_FRAME -> remaining resv D -> Retry.resumed resv D.
Proof.
  intros fetch fits aligned depth pending F FB R d0 d s m c sv i e g p b fc h dx sx Rx ms _ reached again
    args chosen payload kind room slot bound ctx state width form runtime trace native.
  destruct (Z.eq_dec (gz_skip h) 0) as [cleared|seeking].
  2: exact (pending F FB R d0 d s m c sv i e g p b fc h dx sx Rx ms seeking reached again args chosen payload
       kind room slot bound ctx state width form runtime trace native).
  destruct reached as (_ & mode & cond & want & file).
  pose proof room as (arm & previous & effect & dinv). pose proof (proj1 (proj2 state)) as ordinary.
  destruct (GzipGetsOneInputsA.selected_handle F FB R d s m c i e g p ordinary dinv slot payload)
    as (la & lib & er & opened & hand).
  assert (er=Z_to_bv 64 (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened; repeat lazymatch type of opened with | ?A /\ _ => first [exact (proj1 opened)|apply proj2 in opened] end). subst er.
  destruct (GzipGetsLayoutServiceA.read_files d0 b d args file) as [cap absent]. pose proof (ArmKitPA.mf_stepsA _ _ _ effect) as steps.
  destruct (GzipGetcEffectSiteA.environment F FB R d s m c sv g 0 (proj1 (proj2 (proj2 (proj2 ctx)))) dinv ltac:(lia)
    la lib opened ltac:(pose proof (proj1 previous);lia) bound cap absent) as [bounded files].
  set (n:=Z.of_N b) in *. set (T:=if n=?1 then 0 else 15).
  assert (charge:0<=T<=15) by (unfold T;destruct (n=?1);lia).
  pose proof (Prepared.run resv D T F FB R d0 d s m c sv p g n fc h dx sx Rx ms depth charge ltac:(lia) ctx state room
      runtime trace native) as ready.
  pose proof ready as (la0 & lib0 & libx & junk & scratch & s9 & s10 & old & _ & _ & _ & _ & _ & _ & current & _ & _ & _ & _ & model & sys & err & _).
  assert (hmode:gz_mode h=GZ_READ) by (rewrite model;exact mode).
  pose proof (proj1 ((proj1 (proj2 (proj1 current))) hmode)) as rh.
  assert (filex:GzReadSAW2.rd_f2sA h dx).
  { unfold GzReadSAW2.rd_f2sA,GzReadSAW2.rd_f2A;rewrite sys,err,model;exact files. }
  pose proof trace as (_ & _ & _ & _ & [_ low] & position & stationary & _).
  pose proof (proj1 ((proj1 (proj2 (proj1 hand))) mode)) as original_rh.
  pose proof (GzGrowS_proof.rhinv_have g original_rh) as available.
  assert (up:gz_pos h+(n-1)<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP).
  { pose proof (proj2 bounded) as maximum;unfold GzBoundS.gz_sum,GzBoundS.GZ_STEP in *;lia. }
  eapply ZliftTblA.zliftS_eqrunA with (m1:=M.RESTm n fuel (0,h)).
  - intros; symmetry;apply GzipGetsRetryModel.without_skip;exact cleared.
  - apply Op.implMDA_prefix43. eapply evtF_mono.
    + exact (GzipGetsRetryStartA.without_skip resv D T F FB R d s m c p g n fc h dx sx Rx ms ltac:(lia) ltac:(lia) cleared ready).
    + intros at_head start. destruct (Z.eq_dec n 1) as [one|long].
      * subst n. rewrite one in start |- *. unfold T in start;rewrite one in start;change (1=?1) with true in start.
        exact (Line.one resv D 1 F FB R d s m c p g fc h dx sx Rx at_head ltac:(lia) start).
      * unfold T in start. rewrite (proj2 (Z.eqb_neq n 1) long) in start.
        exact (Line.read resv D child 1 F FB R d s m c p g n fc h dx sx Rx at_head fetch (GzipFetchIndexedA.driver F FB (proj1 ctx) (proj1 (proj2 (proj2 ctx)))) fits aligned ltac:(lia)
          (proj1 slot) ltac:(lia) cleared rh stationary filex low up start).
Qed.
