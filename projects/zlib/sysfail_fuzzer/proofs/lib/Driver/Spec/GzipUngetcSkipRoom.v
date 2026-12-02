(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadRunPd SysState ZHooksS GzGrowS_proof GzReadSzPf GzipUngetcRetryModel GzipUngetcTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW.
Local Open Scope Z_scope.
Local Notation run := gzgets_siteP_prefix.skl.

Lemma cursor f turns g gh h ghx :
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  0<gz_skip g -> run f turns g (ZHooksS.hooksS ZHooksD.G0) gh=Prog.MRet ((0,h),ghx) ->
  gz_have h=0 \/ 0<gz_next h.
Proof.
  revert g gh h ghx. induction turns as [|turns IH];intros g gh h ghx read words sys pending outcome;
    cbn [gzgets_siteP_prefix.skl GzReadM.gz_skip_loop] in outcome.
  { discriminate. }
  cbv zeta in outcome. destruct (negb (gz_have g=?0)) eqn:has.
  - apply negb_true_iff,Z.eqb_neq in has.
    destruct (GzGrowS_proof.rhinv_parts g (proj1 read)) as (available & extent & debt).
    destruct (extent ltac:(lia)) as (start & last).
    cbv beta in outcome. unfold GzReadM.gz_skip_have_m in outcome. cbv zeta in outcome.
    set (n:=Z.min (gz_have g) (gz_skip g)) in outcome.
    set (next:=GzReadM.gz_set_xfer (gz_have g-n) (gz_next g+n) (SysState.s64 (gz_pos g+n)) (gz_skip g-n) g) in outcome.
    assert (used:0<n /\ n<=gz_have g /\ n<=gz_skip g) by (unfold n;lia).
    destruct (gz_skip next=?0) eqn:finished.
    + injection outcome as <- _. right;change (0<gz_next g+n);lia.
    + apply Z.eqb_neq in finished. eapply (IH next gh h ghx).
      * unfold next;apply GzGrowS_proof.rhinvE_xfer;[exact read|lia|intros;lia|lia].
      * unfold next;now apply GzGrowS_proof.rdW_xfer.
      * exact sys.
      * change (gz_skip g-n<>0) in finished;change (0<gz_skip g-n);lia.
      * exact outcome.
  - apply negb_false_iff,Z.eqb_eq in has.
    destruct ((negb (gz_eof g=?0)) && (gz_avail_in g=?0)).
    + apply GzGrowS_proof.sbind_inv in outcome as (next & s & report & done).
      injection done as <- _. left;change (gz_have next=0).
      destruct ((gz_how g=?GZIP) && (gz_err g=?Z_OK)).
      * destruct (GzGrowS_proof.error_h_rh _ _ g ZIface.Z_BUF_ERROR _ read words ltac:(unfold GzGrowS_proof.InE;right;now left) gh next s report)
          as (_ & _ & _ & kept). now rewrite kept.
      * injection report as <- _;exact has.
    + apply GzGrowS_proof.sbind_inv in outcome as ([status next] & s & fetch & rest). cbv beta iota in rest.
      assert (empty:GzReadRun.gz_rinvE g) by (destruct read as [rh msg];exact (conj (conj rh has) msg)).
      destruct (GzGrowS_proof.runL_res _ _ _ _ _ gh (status,next) s (GzReadRunPd.gz_fetch_runW g f empty words) sys fetch)
        as (sys1 & _ & (read1 & _ & _) & words1).
      destruct (GzGrowS_proof.fetch_FR _ _ f f g gh (status,next) s fetch) as [_ skip]. cbn [snd] in skip.
      destruct ((status=? -1) && (gz_have next=?0));[discriminate|]. cbv beta in rest.
      rewrite (proj2 (Z.eqb_neq (gz_skip next) 0) ltac:(lia)) in rest.
      eapply (IH next s h ghx);[exact read1|exact words1|exact sys1|lia|exact rest].
Qed.

Theorem direct f turns g gh h ghx :
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  0<gz_skip g -> 0<gz_size g -> run f turns g (ZHooksS.hooksS ZHooksD.G0) gh=Prog.MRet ((0,h),ghx) ->
  gz_mode h=GZ_READ -> GzReadM.gz_rhinv h -> GzipUngetcRetryModel.direct h.
Proof.
  intros read words sys pending allocated outcome mode represented.
  pose proof (cursor f turns g gh h ghx read words sys pending outcome) as position.
  pose proof (GzReadM.gz_rhinv_want g (proj1 read)) as want.
  destruct (GzReadSzPf.skip_loop_sz ZHooksD.G0 f turns f g ltac:(unfold GzReadSzPf.SZ0;lia) ltac:(lia)
    gh (0,h) ghx outcome) as (_ & _ & positive). specialize (positive allocated);cbn [snd] in positive.
  destruct (GzGrowS_proof.rhinv_parts h represented) as (nonnegative & extent & _).
  unfold GzipUngetcRetryModel.direct,GzipUngetcTail.space.
  split;[repeat split;try assumption;destruct (Z.eq_dec (gz_have h) 0);[lia|destruct (extent ltac:(lia));lia]|lia].
Qed.

Corollary success f turns g gh code h ghx :
  GzReadSkipW.INVW g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> 0<gz_skip g -> 0<gz_size g ->
  run f turns g (ZHooksS.hooksS ZHooksD.G0) gh=Prog.MRet ((code,h),ghx) -> GzReadSkipW.INVW h ->
  code=0 -> GzipUngetcTail.space h.
Proof.
  intros [read words] sys pending capacity execution [[out _] _] ->.
  exact (proj1 (direct f turns g gh h ghx read words sys pending capacity execution (proj1 out) out)).
Qed.
