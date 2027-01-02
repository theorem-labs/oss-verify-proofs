(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzReadFacts GzipLookCopyModel GzipLookAvailModel GzipLookResetModel GzipAvailModel ZHooksS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
Import ListNotations. Local Open Scope Z_scope.
Definition suitable g h:=0<gz_avail_in h /\ (gz_junk g<>0 -> GzipLookCopyModel.recognised h=true).
Definition accepted g sys:=
  (gz_err g=0 \/ gz_err g= -5) /\
  if gz_eof g=?0 then
    let n:=gz_size g-gz_avail_in g in let '(rc,bytes,_,er):=GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sys 0 in
    match gz_in g with Some (bi,ii)=>GzipAvailModel.accepted rc er bytes /\ suitable g (GzipAvailModel.result_flag (rc<?0) g bi ii rc bytes) | None=>False end
  else suitable g g.
Theorem outcome garb g t sc cfg sys er log code h fs :
  GzReadM.gz_rhinv g -> 0<gz_size g -> accepted g sys ->
  GzipLookAvailModel.refill (ZHooksS.hooksS garb) g (ZHooksS.mkGS t sc cfg sys er log)=Prog.MRet ((code,h),fs) ->
  code=0 /\ suitable g h /\ gz_size h=gz_size g /\ gz_strm h=gz_strm g /\ gz_self h=gz_self g /\ gz_blks h=gz_blks g /\
    ZHooksS.gs_tick fs=t /\ ZHooksS.gs_log fs=log.
Proof.
  intros rh size admission read;unfold accepted in admission;destruct admission as [allowed selected];unfold GzipLookAvailModel.refill in read.
  destruct (Z.eqb_spec (gz_eof g) 0) as [eof|eof].
  - destruct (GzReadM.gz_rhinv_bufs g rh ltac:(lia)) as [[bi [ii input]] _].
    set (n:=gz_size g-gz_avail_in g) in *.
    destruct (GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sys 0) as [[[r got] sy] errno] eqn:ran.
    rewrite input in selected;cbn [fst snd] in selected;destruct selected as [yes wanted].
    rewrite (GzipAvailModel.run_accepted StrError.strerror_m garb g bi ii t sc cfg sys er log r got sy errno allowed eof input ran yes) in read.
    injection read as <- <- <-. split;[reflexivity|]. split;[exact wanted|]. do 3 (split;[reflexivity|]).
    split;[unfold gz_blks;rewrite input;reflexivity|split;reflexivity].
  - rewrite (GzReadFacts.gz_avail_m_eof StrError.strerror_m _ _ _ _ allowed eof) in read;injection read as <- <- <-.
    split;[reflexivity|]. split;[exact selected|repeat split;reflexivity].
Qed.

Definition sniff g:=negb (gz_junk g=?0).
Definition flag g h:=if sniff g then 0 else GzipLookResetModel.pending h.
Theorem look garb g h z ist gs fs :
  0<gz_size g -> GzipLookAvailModel.input_call g -> suitable g h ->
  GzipLookAvailModel.refill (ZHooksS.hooksS garb) g gs=Prog.MRet ((0,h),fs) ->
  gz_strm h=GzInf z ist -> InflateState.is_wbits ist=InflateState.is_reqbits ist ->
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS garb) g gs=Prog.MRet ((0,GzipLookResetModel.commit (flag g h) h (GzipLookResetModel.value ist z)),fs).
Proof.
  intros size [pending direct] [positive magic] got stream bits;unfold flag,sniff.
  destruct (Z.eqb_spec (gz_junk g) 0) as [zero|nonzero].
  - apply GzipLookResetModel.after_refill;auto.
  - specialize (magic nonzero);apply GzipLookResetModel.header;try assumption;[auto|].
    unfold GzipLookCopyModel.recognised in magic;apply Bool.andb_true_iff in magic;apply Z.ltb_lt;exact (proj1 magic).
Qed.
