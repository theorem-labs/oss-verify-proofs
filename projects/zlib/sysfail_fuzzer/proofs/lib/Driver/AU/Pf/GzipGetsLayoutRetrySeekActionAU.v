(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchIndexedAU GzipFetchLayoutAU.
 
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipGetsOneModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU DriverAstrRepAU DriverAstrGetsContextAU DriverAstrGetsAU GzipGetsNativeFetchAU GzipGetsRetryPreparedAU
  GzipGetsRetryServiceAU GzipGetsLayoutServiceAU GzipGetsOneInputsAU
  GzipGetcEffectSiteAU GzipReadFieldsAU GzipGetcInvokeAU GzipGetsFetchFiledAU GzipGetsSkipTraceAU GzipGetcCallerAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGrowS_proof GzipGetsRetryModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2.
Local Open Scope Z_scope.
Module Op := SA_A43_proof.
Module M := gzgets_siteP_prefix.

Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation sf g := (GzRdSFuel.GZ_RD_SFUEL g).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation returned := DriverAstrGetsAU.call_return.
Local Notation de := GzStackDepthsSA.GZERROR_STACK_SA.
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.

Module Retry := GzipGetsRetryServiceAU.
Module Prepared := GzipGetsRetryPreparedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsRetrySeekEntryAU GzipGetsLayoutRetrySeekRunAU GzipGetsLayoutRetrySeekExitAU GzipReadFieldsAU.
Module Skip := GzipGetsLayoutRetrySeekRunAU.
Module Finish := GzipGetsLayoutRetrySeekExitAU.
Theorem retry {rc:runConstT} resv D child :
  GzipFetchIndexedAU.specification resv (child-144) -> 144<child<=D-144 -> (child-144) mod 8=0 -> de<=child-144 ->
  4528<=D<=ARM_STACK_A-SAU_DS_FRAME -> Retry.resumed_for resv D (fun h=>gz_skip h<>0).
Proof.
  intros fetch fits aligned diagnostic depth F FB R d0 d s m c sv i e g p b fc h dx sx Rx ms pending reached again
    args chosen payload kind room slot bound ctx state width form runtime trace native.
  destruct reached as (_ & mode & cond & want & file).
  pose proof room as (arm & previous & effect & dinv). destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) (proj1 (proj2 state))) as [ordinary format].
  destruct (GzipGetsOneInputsAU.selected_handle F FB R d s m c i e g p ordinary dinv slot payload)
    as (la & lib & er & opened & hand).
  assert (er=Z_to_bv 64 (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened; repeat lazymatch type of opened with | ?A /\ _ => first [exact (proj1 opened)|apply proj2 in opened] end). subst er.
  destruct (GzipGetsLayoutServiceAU.read_files d0 b d args file) as [cap absent]. pose proof (ArmKitPA.mf_stepsA _ _ _ effect) as steps.
  destruct (GzipGetcEffectSiteAU.environment F FB R d s m c sv g 0 (proj1 (proj2 (proj2 (proj2 ctx)))) dinv ltac:(lia)
    la lib opened ltac:(pose proof (proj1 previous);lia) bound cap absent) as [bounded files].
  set (n:=Z.of_N b) in *. set (T:=if n=?1 then 0 else 15).
  assert (charge:0<=T<=15) by (unfold T;destruct (n=?1);lia).
  pose proof (Prepared.run resv D 15 F FB R d0 d s m c sv p g n fc h dx sx Rx ms depth ltac:(lia) ltac:(lia)
    ctx state room runtime trace native) as ready.
  pose proof ready as (la0 & lib0 & libx & junk & s9 & old & _ & _ & _ & _ & _ & _ & current &
    _ & _ & _ & _ & model & sys & err & _).
  assert (hmode:gz_mode h=GZ_READ) by (rewrite model;exact mode).
  assert (hwant:0<gz_want h) by (rewrite model;exact want).
  assert (hconditions:GzipGetcInvokeAU.conditions h) by (rewrite model;exact (GzipGetcInvokeAU.clear g cond)).
  assert (hbound:GzBoundS.gz_bndU h) by (rewrite model;exact bounded).
  assert (filex:GzReadSAUW2.rd_f2sA h dx).
  { unfold GzReadSAUW2.rd_f2sA,GzReadSAUW2.rd_f2A;rewrite sys,err,model;exact files. }
  destruct ((proj1 (proj2 (proj1 current))) hmode) as (rh & wq & ui & wb & copy).
  assert (valid:GzReadSkipW.INVW h) by (exact (conj (conj rh (GzipGetcInvokeAU.msgok _ _ _ p h current)) (conj wb (conj wq ui)))).
  pose proof trace as (_ & _ & _ & _ & [low _] & _ & _ & count).
  pose proof (GzipReadFieldsAU.status_fields _ _ _ _ (proj1 (proj1 current))) as (ranges & _).
  pose proof (GzUngetcRepP.ranges_facts h ranges) as (_ & _ & signed_skip & _).
  assert (sk:0<gz_skip h<2^63) by lia.
  assert (budget:d_alloc_n dx+31<2^31).
  { destruct arm as ((_ & cap0 & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect);unfold ARM_TICKS_MAX in cap0;lia. }
  assert (maxpos:gz_pos h+gz_skip h<=GzBoundS.GZ_BND).
  { pose proof (GzGrowS_proof.rhinv_have h rh) as have. pose proof (proj2 hbound) as max_;unfold GzBoundS.gz_sum in max_;lia. }
  assert (sf_equal:sf h=sf g) by (rewrite model;reflexivity).
  eapply ZliftTblA.zliftS_eqrunA with (m1:=M.SKm n fuel (sf h) h).
  - rewrite sf_equal; symmetry;apply GzipGetsRetryModel.with_skip;exact pending.
  - unfold M.SKm. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD Rx _ _ ZHooksD.G0
      (M.skl fuel (sf h) h) (M.RESTm n fuel) dx (GzReadRunL.gz_psiL h) (GzReadRunL.gz_psiL h) 7 7 (gz_blks h)
      (GzReadRun.rrelI GzReadSkipW.INVW h) (fun r=>gz_blks (snd r)) (fun _ _ _=>True) sx
      (Skip.result resv D T F FB R d s m c p g n fc dx h) (GzipGetsFetchFiledAU.witness F FB R d m p n g D s c) ms).
    + exact (proj1 (proj2 filex)).
    + exact (M.run_skl fuel (sf h) h valid).
    + intros v kept [inv _]. exact (M.run_REST n fuel v ltac:(lia) inv).
    + intros v;apply GzReadLfrS.lfr_of_lf;apply M.lf_REST.
    + apply BufferContractAU.implMDA_prefix37. eapply evtF_mono.
      * exact (GzipGetsRetrySeekEntryAU.enter resv D 15 F FB R d s m c p g n fc h dx sx Rx ms ltac:(lia) ltac:(lia) sk ready).
      * intros head at_skip. exact (Skip.run resv D child T F FB R d s m c p g n fc h dx sx Rx head fetch (GzipFetchIndexedAU.driver F FB (proj1 ctx) (proj1 (proj2 (proj2 ctx)))) fits aligned diagnostic ltac:(lia)
          charge (proj1 slot) hmode (proj1 sk) ltac:(lia) hconditions hwant filex hbound budget at_skip).
    + intros [code v] dy sy Ry last ended. exact (Finish.finish resv D (child-144) F FB R d s m c p g n fc dx h code v dy sy Ry last
        fetch (GzipFetchIndexedAU.driver F FB (proj1 ctx) (proj1 (proj2 (proj2 ctx)))) ltac:(lia) aligned ltac:(lia) (proj1 slot) ltac:(lia) maxpos ended).
Qed.
