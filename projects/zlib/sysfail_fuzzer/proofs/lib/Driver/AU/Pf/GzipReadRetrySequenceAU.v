(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadLfrS GzReadRunPf GzReadRun GzErrorRun GzErrorS
  ZHooksS GzRunFacts GzReadFuel DslZlibS StrError SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzCallInstSAU GzWriteSAU GzRepsCAU GzLiftSeqA ZliftTblA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadRunW2PfS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcAgainP GzGetcBytesP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadAfterAU GzipReadPublicZeroAU GzipReadRegularAU GzipGetcReadTraceAU GzipGetcRefillModelAU GzipGetcInvokeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation hz := (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation cleared g := (gz_error_m g 0 None None).

Definition report (bytes:list Z) g := match bytes with
  | [] => negb (GzReadM.gz_serious g) && negb (gz_again g=?0)
  | _ => false
  end.
Definition finish (r:list Z*gzst) (hk:hz) :=
  let '(bytes,g):=r in if (length bytes=?0)%nat then
    if GzReadM.gz_serious g then ZIface.sret (-1,bytes,g)
    else if negb (gz_again g=?0) then ZIface.sbind (ZHooksS.gh_errno hk) (fun e=>
      ZIface.sbind (GzErrorS.gz_error_h hk g (-1) (Some (StrError.strerror_m e))) (fun h=>ZIface.sret (-1,bytes,h)))
    else ZIface.sret (0,bytes,g)
  else ZIface.sret (Z.of_nat (length bytes),bytes,g).
Lemma routed bytes g : finish (bytes,g)=
  if report bytes g then fun hk=>ZIface.sbind (ZHooksS.gh_errno hk) (fun e=>
    ZIface.sbind (GzErrorS.gz_error_h hk g (-1) (Some (StrError.strerror_m e))) (fun h=>ZIface.sret (-1,bytes,h)))
  else fun _=>ZIface.sret (GzipReadRegularAU.result (bytes,g)).
Proof.
  destruct bytes as [|b bytes];[|reflexivity].
  unfold finish,report,GzipReadRegularAU.result,GzipReadAfterAU.value,GzipReadPublicZeroAU.answer,GzReadM.gz_serious.
  change ZIface.Z_OK with 0. change ZIface.Z_BUF_ERROR with (-5). cbn [length Nat.eqb Z.of_nat].
  destruct ((gz_err g=?0) || (gz_err g=?(-5)))%bool,(gz_again g=?0);reflexivity.
Qed.
Definition tail n f sf g (hk:hz) := ZIface.sbind (GzipGetcReadTraceAU.read_n n g f sf hk) (fun r=>finish r hk).

Lemma ordinary bytes g : report bytes g=false -> GzipReadRegularAU.ordinary bytes g.
Proof.
  intros quiet -> regular. cbn [report] in quiet. rewrite regular in quiet;cbn [negb andb] in quiet.
  apply Bool.negb_false_iff in quiet. now apply Z.eqb_eq.
Qed.

Lemma public_equal n g f sf hk start :
  gz_mode g=GZ_READ -> gz_again g<>0 -> 0<=n<=32768 ->
  GzipReadRegularAU.public n g f sf hk start = ZIface.sbind (GzErrorS.gz_error_h hk g 0 None) (fun h=>tail n f sf h hk) start.
Proof.
  intros mode retry width. unfold GzipReadRegularAU.public,GzReadM.gzread_m. rewrite mode,Z.eqb_refl,(proj2 (Z.eqb_neq _ _) retry),Bool.andb_false_r.
  cbn [andb negb]. rewrite (proj2 (Z.leb_gt 2147483648 n) ltac:(lia)).
  reflexivity.
Qed.

Lemma idle_equal n g f sf hk start :
  gz_mode g=GZ_READ -> gz_again g=0 -> (GzReadM.gz_serious g && (gz_have g=?0))%bool=false -> 0<=n<=32768 ->
  GzipReadRegularAU.public n g f sf hk start=tail n f sf g hk start.
Proof.
  intros mode idle ready width. unfold GzipReadRegularAU.public,GzReadM.gzread_m.
  rewrite mode,idle,!Z.eqb_refl,Bool.andb_true_r,ready.
  cbn [negb ZIface.sbind ZIface.sret Prog.mbind fst snd].
  rewrite (proj2 (Z.leb_gt 2147483648 n) ltac:(lia)). reflexivity.
Qed.

Lemma finish_run bytes g own :
  Permutation (gz_blks g) own -> GzReadRun.gz_rhinvE g ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (finish (bytes,g)) own (fun _ _=>True).
Proof.
  intros perm [rh msgok]. rewrite routed. destruct (report bytes g).
  - eapply (GzRunFacts.gz_runL_bind 0 0 1 1 ZHooksD.G0 (fun hk=>ZHooksS.gh_errno hk)
      (fun e hk=>ZIface.sbind (GzErrorS.gz_error_h hk g (-1) (Some (StrError.strerror_m e)))
        (fun h=>ZIface.sret (-1,bytes,h))) own (fun _ kept=>kept=own));[lia|apply GzRunFacts.gz_runL_errno;auto|].
    intros e kept ->. eapply (GzRunFacts.gz_runL_bind 1 1 0 0 ZHooksD.G0 (fun hk=>GzErrorS.gz_error_h hk g (-1) (Some (StrError.strerror_m e)))
       (fun h _=>ZIface.sret (-1,bytes,h)));[lia| |intros;apply GzRunFacts.gz_runL_ret;auto;lia].
    apply GzErrorRun.gz_error_runL;[exact msgok|exact perm|].
    intros txt same b;injection same as <-;apply GzReadRunPf.req_ok_msg;[apply GzReadM.gz_rhinv_path;exact rh|apply GzReadRunPf.strerror_short].
  - apply GzRunFacts.gz_runL_ret;auto;lia.
Qed.
Lemma finish_lfr r : GzRunFacts.gz_lfr ZHooksD.G0 (finish r).
Proof.
  destruct r as [bytes g];rewrite routed. destruct (report bytes g).
  - apply GzRunFacts.gz_lfr_bind;[apply GzRunFacts.gz_lfr_errno|]. intros e;apply GzRunFacts.gz_lfr_bind;[apply GzReadLfrS.gz_error_h_lfr|intros;apply GzRunFacts.gz_lfr_ret].
  - apply GzRunFacts.gz_lfr_ret.
Qed.

Section Model.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0).
Lemma enter R m d lib p g n f sf st ms (E:_ -> _ -> _ -> _ -> Prop) Q :
  handle m d lib p g -> gz_mode g=GZ_READ -> gz_again g<>0 -> 0<=n<=32768 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  impl R (GzOpenSAU.gz_error_zA resv g 0 None d) st E ms ->
  (forall h d1 s1 R1 ms1,E (h,d1) s1 R1 ms1 -> impl R1 (lift (tail n f sf h) d1) s1 Q ms1) ->
  impl R (lift (GzipReadRegularAU.public n g f sf) d) st Q ms.
Proof.
  intros hand mode retry width wf first second.
  eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (GzErrorS.gz_error_h hk g 0 None) (fun h=>tail n f sf h hk)).
  - symmetry;apply public_equal;assumption.
  - eapply (GzLiftSeqA.gzl_seqA (amallocD resv) afreeD R _ _ ZHooksD.G0 (fun hk=>GzErrorS.gz_error_h hk g 0 None)
       (tail n f sf) d 0 0 9 9 (gz_blks g) _ gz_blks (fun _ _ _=>True) st E Q ms);try assumption.
    + exact (GzErrorRun.gz_error_none_runL ZHooksD.G0 g 0 (gz_blks g) (GzipGetcInvokeAU.msgok m d lib p g hand) (Permutation_refl _)).
    + intros h kept [_ ->]. unfold tail. apply (GzRunFacts.gz_runL_bind 8 8 1 1 ZHooksD.G0 (GzipGetcReadTraceAU.read_n n (cleared g) f sf) finish
         (gz_blks (cleared g)) (fun x ks=>GzReadRun.rrelW (cleared g) x ks));[lia| |].
      * destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & copy).
        apply GzReadRunW2PfS.gz_read_runW2C;[lia|split;[apply GzGetcAgainP.ag_rhinv0;exact rh|unfold GzReadRun.gz_msgok;intros;reflexivity]|exact (conj wb (conj wq ui))].
      * intros [bs g1] ks ((perm & same & inv) & stream). eapply finish_run;eassumption.
    + intros h;unfold tail;apply GzRunFacts.gz_lfr_bind;[apply GzReadLfrS.gz_read_m_lfr_rd|apply finish_lfr].
Qed.

Lemma read R m d lib p g n f sf st ms (E:_ -> _ -> _ -> _ -> Prop) Q :
  handle m d lib p g -> gz_mode g=GZ_READ -> 0<=n<=32768 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  impl R (lift (GzipGetcReadTraceAU.read_n n g f sf) d) st E ms ->
  (forall a dx sx Rx mx,E (a,dx) sx Rx mx -> impl Rx (lift (finish a) dx) sx Q mx) ->
  impl R (lift (tail n f sf g) d) st Q ms.
Proof.
  intros hand mode width wf first second. unfold tail. eapply (GzLiftSeqA.gzl_seqA (amallocD resv) afreeD R _ _ ZHooksD.G0
    (GzipGetcReadTraceAU.read_n n g f sf) finish d 8 8 1 1 (gz_blks g) _ (fun a=>gz_blks (snd a)) (fun _ _ _=>True) st E Q ms);try assumption.
  - exact (GzipGetcReadTraceAU.read_facts_at n m d lib p g f sf ltac:(lia) hand mode).
  - intros [bs g1] ks [((perm & self & inv) & stream) octets]. apply finish_run;[apply Permutation_refl|exact perm].
  - apply finish_lfr.
Qed.

Lemma returned R bytes g d st ms (Q:_ -> _ -> _ -> _ -> Prop) :
  report bytes g=false -> ExecF.evtF DAUSImg.psegsAUS R (Q (GzipReadRegularAU.result (bytes,g),d) st R) ms ->
  impl R (lift (finish (bytes,g)) d) st Q ms.
Proof. intros quiet native. rewrite routed,quiet. eapply ZliftSKitA.zliftS_idleA;[reflexivity|exact native]. Qed.

Lemma diagnostic R bytes g d st ms (Q:_ -> _ -> _ -> _ -> Prop) :
  report bytes g=true ->
  impl R (GzOpenSAU.gz_error_zA resv g (-1) (Some (StrError.strerror_m (DslZlibS.zt_errno (DState.d_t d)))) d) st
    (fun r=>Q ((-1,bytes,fst r),snd r)) ms -> impl R (lift (finish (bytes,g)) d) st Q ms.
Proof.
  intros retry native. rewrite routed,retry.
  eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind
    (GzErrorS.gz_error_h hk g (-1) (Some (StrError.strerror_m (DslZlibS.zt_errno (DState.d_t d))))) (fun h=>ZIface.sret (-1,bytes,h))).
  - reflexivity.
  - eapply GzipGetcRefillModelAU.map_result;[intros;reflexivity|exact native].
Qed.
End Model.
