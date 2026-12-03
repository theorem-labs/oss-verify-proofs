(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia FunctionalExtensionality.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzErrorS StrError SysState ZHooksS
  GzipReadSmallCopyModel GzipReadFileErrorModel GzipReadBufferedPrefix GzipBufferedRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadTurnFetchP GzLoadKitP GzFetchCopyRepP.
Import ListNotations. Local Open Scope Z_scope.
Module Small := GzipReadSmallCopyModel.
Module Buffer := GzipBufferedRead.
#[local] Abbreviation count bs := (Z.of_nat (length bs)).
#[local] Abbreviation hk := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation ghost := ZHooksS.mkGS.
#[local] Abbreviation loop f fuel := (GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk fuel f).
#[local] Abbreviation message e := (Some (StrError.strerror_m e)).

Definition flagged g err := GzipReadFileErrorModel.flagged
  (gz_set_again 0 (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g)) err.

Definition drain n (acc bytes:list Z) ready :=
  let k:=Z.min n (count bytes) in
  (acc++firstn (Z.to_nat k) bytes, if k=?0 then ready else Buffer.consumed ready k).

Definition delivered n acc bo oo bytes h := drain n acc bytes (Small.stored bo oo bytes h).

Lemma after_fetch f fuel n acc bo oo bytes h :
  0<n<=4294967295 -> (length bytes<=length oo)%nat -> gz_next h=0 -> gz_err h<>ZIface.Z_OK ->
  GzReadTurnFetchP.rtf_K f (S fuel) n acc (-1,Small.stored bo oo bytes h) hk=
  ZIface.sret (delivered n acc bo oo bytes h).
Proof.
  intros width fits cursor error. rewrite Small.continue by lia. unfold delivered,drain.
  change (gz_have (Small.stored bo oo bytes h)) with (count bytes).
  change (-1 =? -1) with true. cbn [andb].
  destruct (Z.eqb_spec (count bytes) 0) as [none|nonempty].
  - rewrite Z.min_r by lia. rewrite none,Z.eqb_refl. cbn [firstn]. now rewrite app_nil_r.
  - destruct (Z_le_dec n (count bytes)) as [full|partial].
    + rewrite Z.min_l, (proj2 (Z.eqb_neq n 0) ltac:(lia)) by lia.
      rewrite Buffer.full_turn by (change (gz_have (Small.stored bo oo bytes h)) with (count bytes);lia).
      now rewrite Small.stored_bytes by (first [assumption|lia]).
    + rewrite Z.min_r, (proj2 (Z.eqb_neq _ _) nonempty) by lia.
      rewrite GzipReadBufferedPrefix.consume by (change (gz_have (Small.stored bo oo bytes h)) with (count bytes);lia). cbv zeta.
      change (gz_err (Small.stored bo oo bytes h)) with (gz_err h).
      change (gz_have (Small.stored bo oo bytes h)) with (count bytes).
      rewrite (proj2 (Z.eqb_neq _ _) error),Small.stored_bytes by (first [assumption|lia]). reflexivity.
Qed.

Lemma after_diagnosis {A} g e (f k:gzst->ZIface.SM ZHooksS.zgS A) :
  (forall alloc,f (gz_error_m g (-1) (message e) alloc)=k (gz_error_m g (-1) (message e) alloc)) ->
  ZIface.sbind (GzErrorS.gz_error_h hk g (-1) (message e)) f =
  ZIface.sbind (GzErrorS.gz_error_h hk g (-1) (message e)) k.
Proof.
  intros same. unfold GzErrorS.gz_error_h. rewrite !ZIface.sbind_assoc.
  f_equal. extensionality u. change (-1 =? ZIface.Z_MEM_ERROR) with false. cbn [negb].
  f_equal. extensionality a. apply same.
Qed.

Theorem turn f fuel n acc g bo oo t sc cfg sy e log r bytes next err :
  0<n<2*gz_size g -> n<=4294967295 -> gz_have g=0 -> gz_eof g=0 -> gz_how g=COPY ->
  gz_out g=Some (bo,oo) -> 2*gz_size g<=count oo -> (GzReadM.gz_serious g && (gz_again g=?0))%bool=false ->
  SysState.sys_wf sy -> r<0 -> GzipReadFileErrorModel.report err bytes ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0=(r,bytes,next,err) ->
  loop (S f) (S (S fuel)) n acc g (ghost t sc cfg sy e log) =
  ZIface.sbind (GzErrorS.gz_error_h hk (flagged g err) (-1) (message err))
     (fun h=>ZIface.sret (delivered n acc bo oo bytes h)) (ghost t sc cfg next err log).
Proof.
  intros small width empty eof copy allocated capacity allowed wf failed reports trace.
  pose proof (Small.fill_length g sy r bytes next err ltac:(lia) wf trace) as short.
  rewrite (proj2 (Z.ltb_ge 0 r) ltac:(lia)) in short.
  rewrite (Small.turn f (S fuel) n acc g bo oo t sc cfg sy e log r bytes next err small empty (or_introl eof) copy allocated allowed trace).
  unfold Small.result. rewrite (proj2 (Z.ltb_lt r 0) failed).
  assert (no_retry:((err=?SysState.EAGAIN) && negb (length bytes=?0)%nat)%bool=false).
  { destruct reports as [other| ->];[now rewrite (proj2 (Z.eqb_neq _ _) other)|now rewrite Bool.andb_false_r]. }
  rewrite no_retry,ZIface.sbind_assoc. apply (f_equal (fun m=>m (ghost t sc cfg next err log))).
  apply after_diagnosis. intros alloc. apply after_fetch;[lia|lia| |].
  - unfold flagged,GzipReadFileErrorModel.flagged;destruct (err=?SysState.EAGAIN),alloc;reflexivity.
  - destruct alloc;discriminate.
Qed.

 
Lemma filed_bind {G A} (hk:ZHooksS.gzhooks G) bo oo bytes g err (k:gzst->ZIface.SM G A) :
  ZIface.sbind (GzErrorS.gz_error_h hk g (-1) (message err)) (fun h=>k (Small.stored bo oo bytes h)) =
  ZIface.sbind (GzErrorS.gz_error_h hk (Small.stored bo oo bytes g) (-1) (message err)) k.
Proof.
  unfold GzErrorS.gz_error_h. rewrite !ZIface.sbind_assoc.
  change (GzErrorS.gz_msg_free_h hk (Small.stored bo oo bytes g)) with (GzErrorS.gz_msg_free_h hk g).
  f_equal. extensionality u.
  change (gz_msg_size (Small.stored bo oo bytes g) (StrError.strerror_m err)) with (gz_msg_size g (StrError.strerror_m err)).
  f_equal. extensionality a. unfold Small.stored.
  rewrite GzFetchCopyRepP.gz_error_m_setho. reflexivity.
Qed.

Lemma drain_eof n acc bytes g : gz_eof (snd (drain n acc bytes g))=gz_eof g.
Proof. unfold drain. cbn [snd]. destruct (Z.min n (count bytes)=?0);reflexivity. Qed.
