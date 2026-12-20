(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipReader Require Results.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadRegularAU GzipGetcReadTraceAU GzipGetcRefillModelAU GzipGetcInvokeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation hz := (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation cleared g := (gz_error_m g 0 None None).

Definition report := GzipReader.Results.report.
Definition finish := GzipReader.Results.finish.
Definition tail := GzipReader.Results.tail.

Lemma routed bytes g : finish (bytes,g)=
  if report bytes g then fun hk=>ZIface.sbind (ZHooksS.gh_errno hk) (fun e=>
    ZIface.sbind (GzErrorS.gz_error_h hk g (-1) (Some (StrError.strerror_m e))) (fun h=>ZIface.sret (-1,bytes,h)))
  else fun _=>ZIface.sret (GzipReadRegularAU.result (bytes,g)).
Proof. exact (GzipReader.Results.routed bytes g). Qed.

Definition ordinary := GzipReader.Results.quiet.
Definition public_equal := GzipReader.Results.public_equal.
Definition idle_equal := GzipReader.Results.idle_equal.
Definition finish_run := GzipReader.Results.finish_run.
Definition finish_lfr := GzipReader.Results.finish_lfr.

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
    + intros h kept [_ ->]. unfold tail, GzipReader.Results.tail. apply (GzRunFacts.gz_runL_bind 8 8 1 1 ZHooksD.G0 (GzipGetcReadTraceAU.read_n n (cleared g) f sf) finish
         (gz_blks (cleared g)) (fun x ks=>GzReadRun.rrelW (cleared g) x ks));[lia| |].
      * destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & copy).
        apply GzReadRunW2PfS.gz_read_runW2C;[lia|split;[apply GzGetcAgainP.ag_rhinv0;exact rh|unfold GzReadRun.gz_msgok;intros;reflexivity]|exact (conj wb (conj wq ui))].
      * intros [bs g1] ks ((perm & same & inv) & stream). eapply finish_run;eassumption.
    + intros h;unfold tail, GzipReader.Results.tail;apply GzRunFacts.gz_lfr_bind;[apply GzReadLfrS.gz_read_m_lfr_rd|apply finish_lfr].
Qed.

Lemma read R m d lib p g n f sf st ms (E:_ -> _ -> _ -> _ -> Prop) Q :
  handle m d lib p g -> gz_mode g=GZ_READ -> 0<=n<=32768 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  impl R (lift (GzipGetcReadTraceAU.read_n n g f sf) d) st E ms ->
  (forall a dx sx Rx mx,E (a,dx) sx Rx mx -> impl Rx (lift (finish a) dx) sx Q mx) ->
  impl R (lift (tail n f sf g) d) st Q ms.
Proof.
  intros hand mode width wf first second. unfold tail, GzipReader.Results.tail. eapply (GzLiftSeqA.gzl_seqA (amallocD resv) afreeD R _ _ ZHooksD.G0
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
