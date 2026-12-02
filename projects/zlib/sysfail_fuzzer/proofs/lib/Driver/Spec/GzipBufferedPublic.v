(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdOpsM GzReadFuel GzErrorS StrError GzipBufferedRead ZHooksS.
Import ListNotations.
Local Open Scope Z_scope.

Section Buffered.
Context {G:Type} (hk:ZHooksS.gzhooks G).
Variables (fuel skip_fuel fetch_fuel inflate_fuel:nat) (st:G).
Local Notation inner := (GzipBufferedRead.read hk).
Local Notation output := GzipBufferedRead.bytes.
Local Notation consumed := GzipBufferedRead.consumed.

Lemma read g n : GzReadM.gz_rhinv g -> gz_mode g=GZ_READ -> gz_again g=0 -> gz_skip g=0 ->
  0<n<=gz_have g -> n<2^31 ->
  GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m inflate_fuel) hk (S fuel) skip_fuel fetch_fuel n g st =
  Prog.MRet ((n,output g n,consumed g n),st).
Proof.
  intros rh reading again skip count width.
  unfold GzReadM.gzread_m. rewrite reading,Z.eqb_refl,again,Z.eqb_refl,(proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)).
  rewrite Bool.andb_false_r. cbn [negb ZIface.sbind ZIface.sret Prog.mbind].
  rewrite (proj2 (Z.leb_gt 2147483648 n) ltac:(lia)).
  unfold ZIface.sbind,Prog.mbind. cbn [fst snd]. rewrite (inner g n fuel skip_fuel fetch_fuel inflate_fuel st rh skip count ltac:(lia)).
  cbn [fst snd]. pose proof (GzipBufferedRead.bytes_length _ _ rh count) as exact_len.
  assert (positive:(length (output g n) =? 0)%nat=false) by (apply Nat.eqb_neq;lia).
  rewrite positive,exact_len. reflexivity.
Qed.

Lemma fread g size items : GzReadM.gz_rhinv g -> gz_mode g=GZ_READ -> gz_again g=0 -> gz_skip g=0 ->
  0<size -> 0<size*items<=gz_have g -> size*items<=4294967295 ->
  GzRdOpsM.gzfread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m inflate_fuel) hk (S fuel) skip_fuel fetch_fuel size items g st =
  Prog.MRet ((items,output g (size*items),consumed g (size*items)),st).
Proof.
  intros rh reading again skip positive count width.
  unfold GzRdOpsM.gzfread_m,GzRdOpsM.gz_again_clear.
  rewrite reading,Z.eqb_refl,again,Z.eqb_refl,(proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)).
  rewrite Bool.andb_false_r. cbn [negb ZIface.sbind ZIface.sret Prog.mbind].
  rewrite (proj2 (Z.eqb_neq size 0) ltac:(lia)),(proj2 (Z.leb_gt (2^64) (size*items)) ltac:(lia)).
  rewrite (proj2 (Z.eqb_neq (size*items) 0) ltac:(lia)).
  cbn [andb negb]. unfold ZIface.sbind,Prog.mbind. cbn [fst snd].
  rewrite (inner g (size*items) fuel skip_fuel fetch_fuel inflate_fuel st rh skip count width).
  cbn [fst snd]. rewrite (GzipBufferedRead.bytes_length _ _ rh count).
  replace (size*items/size) with items by (rewrite Z.mul_comm,Z.div_mul by lia;reflexivity).
  reflexivity.
Qed.
End Buffered.
