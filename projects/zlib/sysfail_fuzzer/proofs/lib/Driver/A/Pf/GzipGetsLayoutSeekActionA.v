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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipGetsNativeFetchA GzipGetsLayoutSkipInvokeA
  GzipGetsSeekEntryA GzipGetsRetryServiceA GzipGetsLayoutRetryNoSeekA GzipGetsLayoutServiceA GzipGetsRemainingCallA GzipGetsOneInputsA
  GzipGetsOneModelA GzipGetcEffectSiteA GzipReadCallFrameA GzipGetcInvokeA GzipGetsFetchFiledA GzipGetsSeekFailedA GzipGetsSeekOneA GzipGetsLayoutSeekReadA GzipGetsSkipTraceA GzipGetcCallerA.
Local Open Scope Z_scope.
Module Op := SA_A43_proof.
Module M := gzgets_siteP_prefix.
Module I := GzipGetsLayoutSkipInvokeA.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation sf g := (GzRdSFuel.GZ_RD_SFUEL g).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation returned := GzipGetsRemainingCallA.returned.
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
  GzipFetchIndexedA.specification resv child -> 0<child<=D-176 -> child mod 8=0 -> de<=child ->
  4528<=D<=ARM_STACK_A-SA_DS_FRAME -> GzipGetsRetryServiceA.seek resv.
Proof.
  intros refill fits align diagnostic depth F FB R d0 d s m c sv i e g p b fc ms
    ((outside & mode & conditions & want & file) & again & pending) args chosen payload kind ctx state room slot bound width formed runtime entry.
  pose proof (proj1 outside) as (j & f & h & pick & stored & _ & allowed & _).
  rewrite chosen in pick;injection pick as <- <-;rewrite payload in stored;injection stored as <-.
  pose proof room as (arm & previous & effect & dinv). pose proof (proj1 (proj2 state)) as ordinary.
  destruct (GzipGetsOneInputsA.selected_handle F FB R d s m c i e g p ordinary dinv slot payload)
    as (la & lib & er & opened & hand).
  assert (er=Z_to_bv 64 (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened; repeat lazymatch type of opened with | ?A /\ _ => first [exact (proj1 opened)|apply proj2 in opened] end). subst er.
  destruct (GzipGetsLayoutServiceA.read_files d0 b d args file) as [cap absent]. pose proof (ArmKitPA.mf_stepsA _ _ _ effect) as steps.
  destruct (GzipGetcEffectSiteA.environment F FB R d s m c sv g 0 (proj1 (proj2 (proj2 (proj2 ctx)))) dinv ltac:(lia)
    la lib opened ltac:(pose proof (proj1 previous);lia) bound cap absent) as [bounded files].
  pose proof (GzipGetcInvokeA.msgok m d lib p g hand) as msg.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & _).
  assert (valid:GzReadSkipW.INVW g) by exact (conj (conj rh msg) (conj wb (conj wq ui))).
  destruct (GzUngetcRepP.ranges_facts g (proj1 (GzipReadCallFrameA.status_fields _ _ _ _ (proj1 (proj1 hand)))))
    as (_ & _ & _ & [sk _] & _).
  assert (guard:gz_err g=0 \/ gz_err g=(-5) \/ 0<gz_have g).
  { destruct (Z.eq_dec (gz_err g) 0) as [->|bad0];[now left|].
    destruct (Z.eq_dec (gz_err g) (-5)) as [->|bad5];[right;now left|].
    right;right. pose proof (GzipReadCallFrameA.have_range g rh) as range.
    destruct (Z_lt_dec 0 (gz_have g));[assumption|]. exfalso;apply allowed. right.
    split;[|split;lia]. unfold GzReadM.gz_serious, ZIface.Z_OK,ZIface.Z_BUF_ERROR.
    now rewrite (proj2 (Z.eqb_neq _ _) bad0),(proj2 (Z.eqb_neq _ _) bad5). }
  assert (budget:d_alloc_n d+15<2^31).
  { destruct arm as ((_ & budget & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect);unfold ARM_TICKS_MAX in budget;lia. }
  pose proof ctx as (ok & ds & fake & len & reserved).
  pose proof (proj1 state) as footprint.
  pose proof (proj1 (GzipGetcCallerA.ready resv F FB R d s m c la lib (Z_to_bv 64 SA_A43_walk.SA43_RET_GETS) fc D 15
    ok ds footprint opened dinv ltac:(lia) budget formed eq_refl reserved runtime)) as parent.
  pose proof (proj2 parent) as (_ & _ & _ & _ & _ & _ & _ & nonnegative & _ & _ & [old unique] & _).
  set (n:=Z.of_N b) in *.
  eapply (GzipGetsFetchFiledA.join_witness F FB R d m p n g resv D d0 s c sv i e la lib ms);
    first [eassumption|lia|idtac].
  unfold Op.mGG43. eapply ZliftTblA.zliftS_eqrunA with (m1:=M.SKm n fuel (sf g) g).
  - apply split_seek;[lia|exact mode|exact again|exact pending|exact guard].
  - unfold M.SKm. eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
      (M.skl fuel (sf g) g) (M.RESTm n fuel) d (GzReadRunL.gz_psiL g) (GzReadRunL.gz_psiL g) 7 7 (gz_blks g)
      (GzReadRun.rrelI GzReadSkipW.INVW g) (fun r=>gz_blks (snd r)) (fun _ _ _=>True) s
      (fun '((k,v),dy) sy Ry y=>GzipGetsSkipTraceA.result d g dy v /\ I.returned resv D F FB R d s m c p g n ((k,v),dy) sy Ry y) (GzipGetsFetchFiledA.witness F FB R d m p n g D s c) ms).
    + exact (proj1 (proj2 files)).
    + exact (M.run_skl fuel (sf g) g valid).
    + intros v kept [inv _]. exact (M.run_REST n fuel v ltac:(lia) inv).
    + intros v;apply GzReadLfrS.lfr_of_lf;apply M.lf_REST.
    + eapply (GzipGetsSkipTraceA.observe resv fuel (sf g) R m d lib p g s ms);try eassumption;[exact (proj2 conditions)|].
      apply Op.implMDA_prefix43. eapply evtF_mono.
      * exact (GzipGetsSeekEntryA.start resv D F FB R d0 d s m c sv i e g p n fc ms depth ctx state room slot
          payload mode again ltac:(lia) guard ltac:(lia) formed runtime entry).
      * intros reached at_head.
        exact (I.run resv D child F FB R d s m c p g n fc reached refill (GzipFetchIndexedA.driver F FB (proj1 ctx) (proj1 (proj2 (proj2 ctx)))) fits align diagnostic mode ltac:(lia)
          ltac:(lia) conditions files bounded budget at_head).
    + intros [code h] dx sx Rx last [trace result].
      assert (outcome:code= -1 \/ code=0).
      { destruct result as (la1 & lib1 & er1 & start1 & old1 & libx & junk & nine & ten & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
          _ & _ & _ & _ & _ & _ & _ & _ & pc & _).
        unfold I.pc_result in pc. destruct (code=?0) eqn:zero;[right;now apply Z.eqb_eq|now left;exact (proj1 pc)]. }
      destruct outcome as [failed|done];subst code.
      * exact (GzipGetsSeekFailedA.run resv D F FB R d0 d s m c sv g p n h dx sx Rx last result ltac:(lia) ctx state room ltac:(lia) runtime).
      * destruct (Z.eq_dec n 1) as [capacity|larger].
        -- rewrite capacity in result |- *. exact (GzipGetsSeekOneA.run resv D F FB R d0 d s m c sv g p h dx sx Rx last
             trace result ltac:(lia) ctx state room runtime).
        -- pose proof (GzipReadCallFrameA.have_range g rh) as have. pose proof (proj2 bounded) as sum.
           unfold GzBoundS.gz_sum in sum. exact (GzipGetsLayoutSeekReadA.run resv D child F FB R d0 d s m c sv g p n h dx sx Rx last refill
             ltac:(lia) align (proj1 slot) ltac:(lia) ltac:(lia) trace result depth ctx state room runtime).
Qed.

Definition remaining {rc:runConstT} resv :=
  GzipGetsLayoutRetryNoSeekA.remaining resv (ARM_STACK_A-SA_DS_FRAME).

Theorem pending {rc:runConstT} resv :
  GzipFetchIndexedA.specification resv GzipGetsLayoutServiceA.fetch_depth -> remaining resv ->
  GzipGetsLayoutServiceA.pending resv.
Proof.
  intros fetch after_retry. apply GzipGetsRetryServiceA.from_remaining.
  split.
  2: { apply (GzipGetsLayoutRetryNoSeekA.run resv (ARM_STACK_A-SA_DS_FRAME) GzipGetsLayoutServiceA.fetch_depth);try assumption.
       all:unfold GzipGetsLayoutServiceA.fetch_depth,GzipGetsNativeFetchA.frame_size,ARM_STACK_A,SA_DS_FRAME,GzStackDepthsSA.GZERROR_STACK_SA;cbn;lia. }
  apply (seek resv (ARM_STACK_A-SA_DS_FRAME) GzipGetsLayoutServiceA.fetch_depth);try assumption.
  all:unfold GzipGetsLayoutServiceA.fetch_depth,GzipGetsNativeFetchA.frame_size,ARM_STACK_A,SA_DS_FRAME,GzStackDepthsSA.GZERROR_STACK_SA;cbn;lia.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsLayoutRetrySeekActionA.
Theorem complete {rc:runConstT} resv :
  GzipFetchIndexedA.specification resv GzipGetsLayoutServiceA.fetch_depth -> GzipGetsLayoutServiceA.pending resv.
Proof.
  intros fetch. apply (pending resv fetch).
  apply (GzipGetsLayoutRetrySeekActionA.retry resv (ARM_STACK_A-SA_DS_FRAME) GzipGetsLayoutServiceA.fetch_depth);try assumption.
  all:unfold GzipGetsLayoutServiceA.fetch_depth,GzipGetsNativeFetchA.frame_size,ARM_STACK_A,SA_DS_FRAME,GzStackDepthsSA.GZERROR_STACK_SA;cbn;lia.
Qed.
