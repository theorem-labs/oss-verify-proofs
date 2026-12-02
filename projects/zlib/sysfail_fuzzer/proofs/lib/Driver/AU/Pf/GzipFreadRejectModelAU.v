(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzReadM GzReadRun GzReadRunPf
  GzReadLfrS GzRunFacts GzErrorRun GzErrorS ZHooksS DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzWriteSAU GzRepsCAU GzLiftSeqA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU GzipGetcRefillModelAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation cleared g := (gz_error_m g 0 None None).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation msg := (Some GzRdOpsM.msg_fread_ovf).
Definition empty (g:gzst) := (0,[]:list Z,g).
Definition reject g (hk:ZHooksS.gzhooks ZHooksS.zgS) :=
  if GzReadM.gz_serious g then ZIface.sret (empty g)
  else ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_STREAM_ERROR msg) (fun h=>ZIface.sret (empty h)).
Lemma idle size count g hk gs : gz_mode g=GZ_READ -> gz_again g=0 -> 0<size -> 2^64<=size*count ->
  GzipFreadModel.fread size count g hk gs=reject g hk gs.
Proof.
  intros mode again pos high. unfold GzipFreadModel.fread,GzRdOpsM.gzfread_m,GzRdOpsM.gz_again_clear,reject.
  rewrite mode,again,!Z.eqb_refl,(proj2 (Z.eqb_neq size 0) ltac:(lia)),(proj2 (Z.leb_le _ _) high).
  destruct (GzReadM.gz_serious g) eqn:status,(gz_have g=?0);
    cbn [negb andb];unfold ZIface.sbind,ZIface.sret;cbn [Prog.mbind fst snd];now rewrite ?status.
Qed.
Lemma retry size count g hk gs : gz_mode g=GZ_READ -> gz_again g<>0 -> 0<size -> 2^64<=size*count ->
  GzipFreadModel.fread size count g hk gs=ZIface.sbind (GzErrorS.gz_error_h hk g 0 None) (fun h=>reject h hk) gs.
Proof.
  intros mode again pos high. unfold GzipFreadModel.fread,GzRdOpsM.gzfread_m,GzRdOpsM.gz_again_clear.
  rewrite mode,Z.eqb_refl,(proj2 (Z.eqb_neq _ _) again),Bool.andb_false_r,(proj2 (Z.eqb_neq size 0) ltac:(lia)),(proj2 (Z.leb_le _ _) high);reflexivity.
Qed.
Lemma trace m d lib p g : handle m d lib p g -> gz_mode g=GZ_READ ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (reject g) (gz_blks g)
    (fun r ks=>gz_mode (snd r)=GZ_READ /\ GzReadRun.gz_rdWB (snd r) /\ fst r=(0,[])).
Proof.
  intros hand mode. destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & _ & _ & wb & _).
  unfold reject. destruct (GzReadM.gz_serious g).
  - apply GzRunFacts.gz_runL_ret;auto;lia.
  - eapply (GzRunFacts.gz_runL_bind 1 1 0 0 ZHooksD.G0 (fun hk=>GzErrorS.gz_error_h hk g ZIface.Z_STREAM_ERROR msg)
      (fun h _=>ZIface.sret (empty h)));[lia| |].
    + eapply GzErrorRun.gz_error_runL;[eapply GzipGetcInvokeAU.msgok;exact hand|reflexivity|].
      intros txt same b;injection same as <-. apply GzReadRunPf.req_ok_msg;[exact (GzReadM.gz_rhinv_path g rh)|vm_compute;lia].
    + intros h ks [_ [b ->]]. apply GzRunFacts.gz_runL_ret;try lia. destruct b;exact (conj mode (conj wb eq_refl)).
Qed.
Lemma trace_clear g : GzReadM.gz_rhinv g -> GzReadRun.gz_rdWB g ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (reject (cleared g)) (gz_blks (cleared g))
    (fun r ks=>gz_mode (snd r)=GZ_READ /\ GzReadRun.gz_rdWB (snd r) /\ fst r=(0,[])).
Proof.
  intros rh wb. unfold reject. change (GzReadM.gz_serious (cleared g)) with false.
  eapply (GzRunFacts.gz_runL_bind 1 1 0 0 ZHooksD.G0 (fun hk=>GzErrorS.gz_error_h hk (cleared g) ZIface.Z_STREAM_ERROR msg)
      (fun h _=>ZIface.sret (empty h)));[lia| |].
  - eapply GzErrorRun.gz_error_runL;[intros;reflexivity|reflexivity|].
    intros txt same b;injection same as <-. apply GzReadRunPf.req_ok_msg;[exact (GzReadM.gz_rhinv_path g rh)|vm_compute;lia].
  - intros h ks [_ [b ->]]. apply GzRunFacts.gz_runL_ret;try lia. destruct b;exact (conj (proj1 rh) (conj wb eq_refl)).
Qed.
Lemma facts size count g m d lib p v bs gx gh : gz_mode g=GZ_READ -> 0<size -> 2^64<=size*count ->
  handle m d lib p g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  GzipFreadModel.fread size count g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet ((v,bs,gx),gh) ->
  gz_mode gx=GZ_READ /\ GzReadRun.gz_rdWB gx /\ Forall (fun b=>0<=b<256) bs.
Proof.
  intros mode pos high hand wf run. destruct (Z.eq_dec (gz_again g) 0) as [zero|pending].
  - rewrite idle in run by assumption.
    destruct (trace m d lib p g hand mode (ZHooksS.gs0 d) wf) as (a & gs & es & step & _ & _ & _ & _ & _ & _ & _ & _ & _ & result).
    rewrite run in step;injection step as <- <-. destruct result as [mode' [wb equal]]. injection equal as _ ->. auto.
  - rewrite retry in run by assumption. unfold ZIface.sbind in run.
    destruct (GzErrorRun.gz_error_none_runL ZHooksD.G0 g 0 (gz_blks g) (GzipGetcInvokeAU.msgok m d lib p g hand)
      (Permutation_refl _) (ZHooksS.gs0 d) wf) as (h & gs & es & step & _ & _ & _ & _ & _ & _ & _ & _ & wf' & _ & ->).
    rewrite step in run;cbn [Prog.mbind fst snd] in run.
    destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & _ & _ & wb & _).
    destruct (trace_clear g rh wb gs wf') as (a & gs' & es' & step' & _ & _ & _ & _ & _ & _ & _ & _ & _ & result).
    rewrite run in step';injection step' as <- <-. destruct result as [mode' [wb' equal]]. injection equal as _ ->. auto.
Qed.
Section Lift.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Lemma enter_idle R size count g d st ms Q : gz_mode g=GZ_READ -> gz_again g=0 -> 0<size -> 2^64<=size*count ->
  impl R (lift (reject g) d) st Q ms -> impl R (GzipFreadModel.read resv size count g d) st Q ms.
Proof. intros mode again pos high. eapply ZliftTblA.zliftS_eqrunA. symmetry;rewrite idle by assumption;reflexivity. Qed.
Lemma enter_retry R m d lib p g size count st ms (E:_ -> _ -> _ -> _ -> Prop) Q :
  handle m d lib p g -> gz_mode g=GZ_READ -> gz_again g<>0 -> 0<size -> 2^64<=size*count ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  impl R (GzOpenSAU.gz_error_zA resv g 0 None d) st E ms ->
  (forall h dx sx Rx mx,E (h,dx) sx Rx mx -> impl Rx (lift (reject h) dx) sx Q mx) ->
  impl R (GzipFreadModel.read resv size count g d) st Q ms.
Proof.
  intros hand mode again pos high wf first second. eapply ZliftTblA.zliftS_eqrunA with
    (m1:=fun hk=>ZIface.sbind (GzErrorS.gz_error_h hk g 0 None) (fun h=>reject h hk)).
  - symmetry;rewrite retry by assumption;reflexivity.
  - eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 (fun hk=>GzErrorS.gz_error_h hk g 0 None)
      reject d 0 0 1 1 (gz_blks g) _ gz_blks (fun _ r _=>gz_mode (snd r)=GZ_READ /\ GzReadRun.gz_rdWB (snd r) /\ fst r=(0,[])) st E Q ms);try assumption.
    + exact (GzErrorRun.gz_error_none_runL ZHooksD.G0 g 0 (gz_blks g) (GzipGetcInvokeAU.msgok m d lib p g hand) (Permutation_refl _)).
    + intros h ks [_ ->]. destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & _ & _ & wb & _). exact (trace_clear g rh wb).
    + intros h;unfold reject;destruct (GzReadM.gz_serious h);[apply GzRunFacts.gz_lfr_ret|].
      apply GzRunFacts.gz_lfr_bind;[apply GzReadLfrS.gz_error_h_lfr|intros;apply GzRunFacts.gz_lfr_ret].
Qed.
Lemma report R g d st ms Q : GzReadM.gz_serious g=false ->
  impl R (GzOpenSAU.gz_error_zA resv g ZIface.Z_STREAM_ERROR msg d) st (fun r=>Q (empty (fst r),snd r)) ms ->
  impl R (lift (reject g) d) st Q ms.
Proof. intros normal. unfold reject. rewrite normal. eapply GzipGetcRefillModelAU.map_result;intros;reflexivity. Qed.
End Lift.
