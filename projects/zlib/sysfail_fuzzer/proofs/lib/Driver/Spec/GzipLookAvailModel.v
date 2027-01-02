(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzReadFacts GzErrorS StrError ZHooksS GzipAvailFailedModel GzipAvailModel GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
Import ListNotations. Local Open Scope Z_scope.

Definition input_call g := (gz_junk g=0 -> gz_avail_in g=0) /\ (gz_junk g<>0 -> gz_direct g<> -1).
Definition terminal g code h :=
  code= -1 \/ (code=0 /\ (gz_avail_in h=0 \/ (gz_junk g<>0 /\ gz_again h<>0 /\ gz_avail_in h<4))).
Definition refill (hk:ZHooksS.gzhooks ZHooksS.zgS) g := GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g.

Lemma look_run garb g gs code h final :
  gz_size g<>0 -> input_call g -> terminal g code h ->
  refill (ZHooksS.hooksS garb) g gs=Prog.MRet ((code,h),final) ->
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS garb) g gs=Prog.MRet ((code,h),final).
Proof.
  intros size [empty direct] result read.
  unfold GzReadFuel.rd_look,GzReadM.gz_look_m,GzReadM.gz_look_alloc.
  apply Z.eqb_neq in size. rewrite size. cbn [negb].
  unfold ZIface.sbind at 1. cbn [ZIface.sret Prog.mbind fst snd negb].
  unfold refill in read.
  destruct (Z.eqb_spec (gz_junk g) 0) as [zero|junk].
  - rewrite (empty zero),Z.eqb_refl,Bool.orb_true_r. cbn [andb].
    unfold ZIface.sbind at 1;rewrite read;cbn [Prog.mbind fst snd].
    destruct result as [->|[-> [none|[present _]]]];[reflexivity|rewrite none;reflexivity|contradiction].
  - specialize (direct junk);apply Z.eqb_neq in direct. rewrite direct. cbn [orb].
    unfold ZIface.sbind at 1;rewrite read;cbn [Prog.mbind fst snd].
    destruct result as [->|[-> [none|[_ [retry small]]]]];[reflexivity|rewrite none;reflexivity|].
    apply Z.eqb_neq in retry. apply Z.ltb_lt in small. rewrite retry,small,Bool.orb_true_r;reflexivity.
Qed.

Lemma report_code garb g bi ii t sc cfg s e log got sy er code h end_ :
  let n:=gz_size g-gz_avail_in g in
  (gz_err g=0 \/ gz_err g= -5) -> gz_eof g=0 -> gz_in g=Some (bi,ii) ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] s 0=(-1,got,sy,er) -> GzipReadFileErrorModel.report er got ->
  refill (ZHooksS.hooksS garb) g (ZHooksS.mkGS t sc cfg s e log)=Prog.MRet ((code,h),end_) -> code= -1.
Proof.
  intros n errors eof input read failure eval. unfold refill in eval.
  rewrite (GzipAvailFailedModel.reported StrError.strerror_m garb g bi ii t sc cfg s e log (-1) got sy er
    errors eof input read ltac:(lia) failure) in eval.
  unfold ZIface.sbind,ZIface.sret in eval.
  destruct (GzErrorS.gz_error_h _ _ _ _ _) as [[v gs]| | |] eqn:out;cbn [Prog.mbind] in eval;try discriminate.
  inversion eval;reflexivity.
Qed.
