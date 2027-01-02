(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia FunctionalExtensionality.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzipReadPendingSkipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileLoopRunA GzipReadSkipLoopA GzipReadSkipLoopEndA
  GzipReadSkipFailureA GzipReadStaticCallA GzipReadPendingEntryA GzipReadFileReportedReturnA.
Import ListNotations. Local Open Scope Z_scope.
Module Model := GzipReadPendingSkipModel.
Module Skip := GzipReadSkipLoopA.
Module Run := GzipReadFileLoopRunA.
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Definition stopped g := if gz_eof g=?0 then (GzReadM.gz_serious g && (gz_again g=?0))%bool=true
  else gz_avail_in g=0 /\ (gz_how g<>GZIP \/ gz_err g<>0).
Definition beyond g := gz_mode g=GZ_READ /\ 0<=gz_have g<gz_skip g /\ stopped g.

Lemma beyond_dec g : {beyond g}+{~beyond g}.
Proof.
  unfold beyond,stopped. destruct (Z.eq_dec (gz_mode g) GZ_READ),(Z_le_dec 0 (gz_have g)),(Z_lt_dec (gz_have g) (gz_skip g));
    try (right;intuition lia).
  destruct (gz_eof g=?0).
  - destruct (GzReadM.gz_serious g && (gz_again g=?0))%bool;[left;tauto|right;intros (_ & _ & bad);discriminate].
  - destruct (Z.eq_dec (gz_avail_in g) 0),(Z.eq_dec (gz_how g) GZIP),(Z.eq_dec (gz_err g) 0);intuition.
Qed.

Lemma last {rc:runConstT} resv D n sf f L R st lb lib fk lo B p ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms :
  4368<=D -> 0<n<=32768 -> gz_mode g=GZ_READ -> 0<gz_skip g ->
  gz_have g=0 -> stopped g ->
  Skip.frame resv D tc L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms ->
  ImplA.implMDA R (lift resv (Model.program (S sf) f f n g) d) st
    (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof.
  intros deep width mode pending empty stop frame. unfold stopped in stop. destruct (Z.eqb_spec (gz_eof g) 0) as [readable|end_].
  - rename stop into gate.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ ([],g) d st).
    + rewrite Model.stopped_fetch by (first [exact empty|exact readable|now right]);reflexivity.
    + apply Bool.andb_true_iff in gate as (serious & retry). apply Z.eqb_eq in retry.
      unfold GzReadM.gz_serious in serious. apply Bool.negb_true_iff,Bool.orb_false_iff in serious as (normal & buffer).
      apply Z.eqb_neq in normal,buffer. eapply evtF_cut;[eapply (Skip.fetch resv D tc);eassumption|].
      intros cut call;eapply GzipReadSkipFailureA.guarded_read;first [eassumption].
  - destruct stop as (avail & ordinary). apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ ([],Model.eof_handle g) d st).
    + rewrite Model.at_end by (first [eassumption|lia]);reflexivity.
    + eapply GzipReadSkipLoopEndA.at_end;first [eassumption|lia].
Qed.

Theorem at_handle_pinned {rc:runConstT} resv D g n : 4368<=D -> 0<n<=32768 -> beyond g ->
  GzipReadStaticCallA.at_handle_pinned resv D g n.
Proof.
  intros deep width (mode & short & stop).
  apply GzipReadPendingEntryA.from_frame;[lia|exact width|lia|].
  intros f sf fuel sfuel L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d junk fc ms
    rh copy margin enough frame.
  destruct sf as [|sf];[pose proof (Model.positive_bound g ltac:(lia));cbn in enough;lia|].
  destruct (Z.eq_dec (gz_have g) 0) as [empty|have].
  - eapply last;first [eassumption|lia].
  - destruct sf as [|sf].
    { unfold Model.turn_bound in enough. rewrite (proj2 (Z.eqb_neq _ _) have) in enough;cbn in enough;lia. }
    set (h:=GzReadM.gz_skip_have_m g).
    assert (same:Model.program (S (S sf)) f f n g=Model.program (S sf) f f n h) by (extensionality hk;apply Model.partial;lia).
    rewrite same. apply A_zallocA.implMDA_prefix. eapply evtF_mono;[eapply (Skip.partial resv D tc);first [eassumption|lia]|].
    intros cut (mid & ready & first). eapply ImplAKit.implMDA_mono.
    + eapply (last resv D n sf f L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mid d h junk fc cut);
        first [exact deep|exact width|exact mode|exact stop|exact ready|
          change (gz_have g-Z.min (gz_have g) (gz_skip g)=0);lia|
          change (0<gz_skip g-Z.min (gz_have g) (gz_skip g));lia].
    + intros [[out h2] dx] sx Rx ret result. eapply GzipReadFileReportedReturnA.prefix with (di:=d)(gi:=h)(first:=mid)(fc:=fc);
        [reflexivity|reflexivity|reflexivity|exact first|exact result].
Qed.
