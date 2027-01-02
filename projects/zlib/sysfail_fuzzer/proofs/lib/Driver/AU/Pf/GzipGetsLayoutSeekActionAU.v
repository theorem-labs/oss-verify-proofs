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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU DriverAstrRepAU DriverAstrGetsContextAU DriverAstrGetsAU GzipGetsNativeFetchAU GzipGetsLayoutSkipInvokeAU
  GzipGetsSeekEntryAU GzipGetsRetryServiceAU GzipGetsLayoutRetryNoSeekAU GzipGetsLayoutServiceAU GzipGetsOneInputsAU
  GzipGetcEffectSiteAU GzipReadFieldsAU GzipGetcInvokeAU GzipGetsFetchFiledAU GzipGetsSeekFailedAU GzipGetsSeekOneAU GzipGetsLayoutSeekReadAU GzipGetsSkipTraceAU GzipGetcCallerAU.
Local Open Scope Z_scope.
Module Op := SA_A43_proof.
Module M := gzgets_siteP_prefix.
Module I := GzipGetsLayoutSkipInvokeAU.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation sf g := (GzRdSFuel.GZ_RD_SFUEL g).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation returned := DriverAstrGetsAU.call_return.
Local Notation de := GzStackDepthsSA.GZERROR_STACK_SA.
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.

Lemma split_seek n g hk gh :
  1<=n -> gz_mode g=GZ_READ -> gz_again g=0 -> gz_skip g<>0 -> (gz_err g=0 \/ gz_err g= -5 \/ 0<gz_have g) ->
  M.SKm n fuel (sf g) g hk gh =
    GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk (sf g) fuel n g gh.
Proof.
  intros width mode again pending allowed. unfold GzGetsM.gzgets_m.
  rewrite (proj2 (Z.ltb_ge n 1) width),mode,again,!Z.eqb_refl. cbn [negb]. rewrite Bool.andb_true_r.
  assert (gate:negb (gz_err g=?ZIface.Z_OK) && negb (gz_err g=?ZIface.Z_BUF_ERROR) && (gz_have g=?0)=false).
  { unfold ZIface.Z_OK,ZIface.Z_BUF_ERROR. destruct allowed as [zero|[buf|have]].
    - rewrite zero,Z.eqb_refl;reflexivity.
    - rewrite buf,Z.eqb_refl;cbn [negb];rewrite Bool.andb_false_r;reflexivity.
    - rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)),Bool.andb_false_r;reflexivity. }
  rewrite gate. unfold ZIface.sbind,ZIface.sret;cbn [Prog.mbind fst snd].
  rewrite (proj2 (Z.eqb_neq _ _) pending);reflexivity.
Qed.

Theorem seek {rc:runConstT} resv D child :
  GzipFetchIndexedAU.specification resv (child-144) -> 144<child<=D-144 -> (child-144) mod 8=0 -> de<=child-144 ->
  4528<=D<=ARM_STACK_A-SAU_DS_FRAME -> GzipGetsRetryServiceAU.seek resv.
Proof.
  intros refill fits align diagnostic depth F FB R d0 d s m c sv i e g p b fc ms
    ((outside & mode & conditions & want & file) & again & pending) args chosen payload kind ctx state room slot bound width formed runtime entry.
  pose proof outside as (j & f & h & pick & stored & _ & allowed & _).
  rewrite chosen in pick;injection pick as <- <-;rewrite payload in stored;injection stored as <-.
  pose proof room as (arm & previous & effect & dinv). destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) (proj1 (proj2 state))) as [ordinary format].
  destruct (GzipGetsOneInputsAU.selected_handle F FB R d s m c i e g p ordinary dinv slot payload)
    as (la & lib & er & opened & hand).
  assert (er=Z_to_bv 64 (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened; repeat lazymatch type of opened with | ?A /\ _ => first [exact (proj1 opened)|apply proj2 in opened] end). subst er.
  destruct (GzipGetsLayoutServiceAU.read_files d0 b d args file) as [cap absent]. pose proof (ArmKitPA.mf_stepsA _ _ _ effect) as steps.
  destruct (GzipGetcEffectSiteAU.environment F FB R d s m c sv g 0 (proj1 (proj2 (proj2 (proj2 ctx)))) dinv ltac:(lia)
    la lib opened ltac:(pose proof (proj1 previous);lia) bound cap absent) as [bounded files].
  pose proof (GzipGetcInvokeAU.msgok m d lib p g hand) as msg.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & _).
  assert (valid:GzReadSkipW.INVW g) by exact (conj (conj rh msg) (conj wb (conj wq ui))).
  destruct (GzUngetcRepP.ranges_facts g (proj1 (GzipReadFieldsAU.status_fields _ _ _ _ (proj1 (proj1 hand)))))
    as (_ & _ & _ & [sk _] & _).
  assert (guard:gz_err g=0 \/ gz_err g=(-5) \/ 0<gz_have g).
  { destruct (Z.eq_dec (gz_err g) 0) as [->|bad0];[now left|].
    destruct (Z.eq_dec (gz_err g) (-5)) as [->|bad5];[right;now left|].
    right;right. pose proof (GzipReadFieldsAU.have_range g rh) as range.
    destruct (Z_lt_dec 0 (gz_have g));[assumption|]. exfalso;apply allowed. right.
    split;[|split;lia]. unfold GzReadM.gz_serious, ZIface.Z_OK,ZIface.Z_BUF_ERROR.
    now rewrite (proj2 (Z.eqb_neq _ _) bad0),(proj2 (Z.eqb_neq _ _) bad5). }
  assert (budget:d_alloc_n d+15<2^31).
  { destruct arm as ((_ & budget & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect);unfold ARM_TICKS_MAX in budget;lia. }
  pose proof ctx as (ok & ds & fake & len & reserved).
  pose proof (proj1 state) as footprint.
  pose proof (proj1 (GzipGetcCallerAU.ready resv F FB R d s m c la lib (Z_to_bv 64 DriverAstrGetsContextAU.SA43_RET_GETS) fc D 15
    ok ds footprint opened dinv ltac:(lia) budget formed eq_refl reserved runtime)) as parent.
  pose proof (proj2 parent) as (_ & _ & _ & _ & _ & _ & _ & nonnegative & _ & _ & [old unique] & _).
  set (n:=Z.of_N b) in *.
  eapply (GzipGetsFetchFiledAU.join_witness F FB R d m p n g resv D d0 s c sv i e la lib ms);
    first [eassumption|lia|idtac].
  unfold Op.mGG43. eapply ZliftTblA.zliftS_eqrunA with (m1:=M.SKm n fuel (sf g) g).
  - apply split_seek;[lia|exact mode|exact again|exact pending|exact guard].
  - unfold M.SKm. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
      (M.skl fuel (sf g) g) (M.RESTm n fuel) d (GzReadRunL.gz_psiL g) (GzReadRunL.gz_psiL g) 7 7 (gz_blks g)
      (GzReadRun.rrelI GzReadSkipW.INVW g) (fun r=>gz_blks (snd r)) (fun _ _ _=>True) s
      (fun '((k,v),dy) sy Ry y=>GzipGetsSkipTraceAU.result d g dy v /\ I.returned resv D F FB R d s m c p g n ((k,v),dy) sy Ry y) (GzipGetsFetchFiledAU.witness F FB R d m p n g D s c) ms).
    + exact (proj1 (proj2 files)).
    + exact (M.run_skl fuel (sf g) g valid).
    + intros v kept [inv _]. exact (M.run_REST n fuel v ltac:(lia) inv).
    + intros v;apply GzReadLfrS.lfr_of_lf;apply M.lf_REST.
    + eapply (GzipGetsSkipTraceAU.observe resv fuel (sf g) R m d lib p g s ms);try eassumption;[exact (proj2 conditions)|].
      apply BufferContractAU.implMDA_prefix37. eapply evtF_mono.
      * exact (GzipGetsSeekEntryAU.run resv D F FB R d0 d s m c sv i e g p n fc ms depth ctx state room slot
          payload mode again ltac:(lia) guard ltac:(lia) formed runtime entry).
      * intros reached at_head.
        exact (I.run resv D child F FB R d s m c p g n fc reached refill (GzipFetchIndexedAU.driver F FB (proj1 ctx) (proj1 (proj2 (proj2 ctx)))) fits align diagnostic (proj1 slot) mode ltac:(lia)
          ltac:(lia) conditions files bounded budget at_head).
    + intros [code h] dx sx Rx last [trace result].
      assert (outcome:code= -1 \/ code=0).
      { destruct result as (la1 & lib1 & er1 & start1 & libx & junk & nine & data & u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 &
          u3 & u4 & u5 & u6 & fr & es & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [failed|[done clear]] & _);auto. }
      destruct outcome as [failed|done];subst code.
      * exact (GzipGetsSeekFailedAU.run resv D F FB R d0 d s m c sv g p n h dx sx Rx last result ltac:(lia) ctx state room ltac:(lia) runtime).
      * destruct (Z.eq_dec n 1) as [capacity|larger].
        -- rewrite capacity in result |- *. exact (GzipGetsSeekOneAU.run resv D F FB R d0 d s m c sv g p h dx sx Rx last
             trace result ltac:(lia) ctx state room runtime).
        -- pose proof (GzipReadFieldsAU.have_range g rh) as have. pose proof (proj2 bounded) as sum.
           unfold GzBoundS.gz_sum in sum. exact (GzipGetsLayoutSeekReadAU.run resv D (child-144) F FB R d0 d s m c sv g p n h dx sx Rx last refill
             ltac:(lia) align (proj1 slot) ltac:(lia) ltac:(lia) trace result depth ctx state room runtime).
Qed.

Definition remaining {rc:runConstT} resv :=
  GzipGetsLayoutRetryNoSeekAU.remaining resv (ARM_STACK_A-SAU_DS_FRAME).

Definition fetch_depth := GzipGetsLayoutServiceAU.fetch_depth-144.

Theorem operation {rc:runConstT} resv :
  GzipFetchIndexedAU.specification resv fetch_depth -> remaining resv ->
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 43%N.
Proof.
  intros fetch after_retry. apply (GzipGetsLayoutServiceAU.at_dispatch resv (ARM_STACK_A-SAU_DS_FRAME) fetch_depth);
    try assumption;try solve [unfold fetch_depth,GzipGetsLayoutServiceAU.fetch_depth,GzipGetsNativeFetchAU.frame_size,ARM_STACK_A,SAU_DS_FRAME;cbn;lia].
  apply GzipGetsRetryServiceAU.from_remaining. split.
  2: { apply (GzipGetsLayoutRetryNoSeekAU.run resv (ARM_STACK_A-SAU_DS_FRAME) fetch_depth);try assumption.
       all:unfold fetch_depth,GzipGetsLayoutServiceAU.fetch_depth,GzipGetsNativeFetchAU.frame_size,ARM_STACK_A,SAU_DS_FRAME;cbn;lia. }
  apply (seek resv (ARM_STACK_A-SAU_DS_FRAME) GzipGetsLayoutServiceAU.fetch_depth);try assumption.
  all:unfold GzipGetsLayoutServiceAU.fetch_depth,GzipGetsNativeFetchAU.frame_size,ARM_STACK_A,SAU_DS_FRAME,GzStackDepthsSA.GZERROR_STACK_SA;cbn;lia.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsLayoutRetrySeekActionAU.
Theorem complete {rc:runConstT} resv :
  GzipFetchIndexedAU.specification resv fetch_depth ->
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 43%N.
Proof.
  intros fetch. apply (operation resv fetch).
  apply (GzipGetsLayoutRetrySeekActionAU.retry resv (ARM_STACK_A-SAU_DS_FRAME) GzipGetsLayoutServiceAU.fetch_depth);try assumption.
  all:unfold GzipGetsLayoutServiceAU.fetch_depth,GzipGetsNativeFetchAU.frame_size,ARM_STACK_A,SAU_DS_FRAME,GzStackDepthsSA.GZERROR_STACK_SA;cbn;lia.
Qed.
