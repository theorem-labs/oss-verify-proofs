(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFacts GzipLookCopyModel GzipLookAvailModel GzipAvailModel StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
Import ListNotations. Local Open Scope Z_scope.
Definition suitable g := 0<gz_avail_in g /\ (3<gz_avail_in g \/ gz_again g=0) /\ GzipLookCopyModel.recognised g=false.
Definition raw g sys :=
  (gz_err g=0 \/ gz_err g= -5) /\
  if gz_eof g=?0 then
    let n:=gz_size g-gz_avail_in g in let '(rc,bytes,_,er):=GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sys 0 in
    match gz_in g with Some (bi,ii)=>GzipAvailModel.accepted rc er bytes /\ suitable (GzipAvailModel.result_flag (rc<?0) g bi ii rc bytes) | None=>False end
  else suitable g.

Theorem outcome garb g t sc cfg sys er log code h fs :
  GzReadM.gz_rhinv g -> 0<gz_size g -> raw g sys ->
  GzipLookAvailModel.refill (ZHooksS.hooksS garb) g (ZHooksS.mkGS t sc cfg sys er log)=Prog.MRet ((code,h),fs) ->
  code=0 /\ suitable h /\ gz_have h=gz_have g /\ gz_out h=gz_out g /\ gz_blks h=gz_blks g /\ gz_pos h=gz_pos g /\ gz_skip h=gz_skip g /\ ZHooksS.gs_log fs=log.
Proof.
  intros rh size selected read. unfold raw in selected;destruct selected as (allowed & choice). unfold GzipLookAvailModel.refill in read.
  destruct (Z.eqb_spec (gz_eof g) 0) as [eof|eof].
  - destruct (GzReadM.gz_rhinv_bufs g rh ltac:(lia)) as [[bi [ii input]] _].
    set (n:=gz_size g-gz_avail_in g) in *. destruct (GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sys 0) as [[[r got] sy] errno] eqn:ran.
    rewrite input in choice;cbn [fst snd] in choice;destruct choice as [yes bytestream].
    rewrite (GzipAvailModel.run_accepted StrError.strerror_m garb g bi ii t sc cfg sys er log r got sy errno allowed eof input ran yes) in read.
    injection read as <- <- <-. split;[reflexivity|]. split;[exact bytestream|]. split;[reflexivity|]. split;[reflexivity|].
    split;[unfold gz_blks;rewrite input;reflexivity|repeat split;reflexivity].
  - rewrite (GzReadFacts.gz_avail_m_eof StrError.strerror_m _ _ _ _ allowed eof) in read.
    injection read as <- <- <-;split;[reflexivity|]. split;[exact choice|]. repeat split;reflexivity.
Qed.
