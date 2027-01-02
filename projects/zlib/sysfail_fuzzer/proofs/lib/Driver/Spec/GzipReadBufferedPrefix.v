(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzipBufferedRead ZHooksS.
Import ListNotations.
Local Open Scope Z_scope.

Section Prefix.
Variables (message:Z -> list Z)
  (fail:forall {G:Type},ZHooksS.gzhooks G -> gzst -> Z -> option (list Z) -> ZIface.SM G gzst).
Context {G:Type} (hk:ZHooksS.gzhooks G).
Variable look : forall G,ZHooksS.gzhooks G -> gzst -> ZIface.SM G (Z*gzst).
Variable decomp : forall G,ZHooksS.gzhooks G -> gzst -> GzReadM.gz_target -> Z -> ZIface.SM G (Z*list Z*gzst).
Local Notation loop := (GzReadM.gz_read_loop message (@fail) look decomp hk).

Lemma consume f ff n acc g : 0<gz_have g<n -> n<=4294967295 ->
  loop (S f) ff n acc g =
  let k:=gz_have g in let out:=acc++GzipBufferedRead.bytes g k in let h:=GzipBufferedRead.consumed g k in
  if gz_err g =? ZIface.Z_OK then loop f ff (n-k) out h else ZIface.sret (out,h).
Proof.
  intros short width. cbn [GzReadM.gz_read_loop]. rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)).
  cbn [negb]. rewrite (Z.min_l n 4294967295) by lia. rewrite (Z.min_r n (gz_have g)) by lia.
  rewrite (proj2 (Z.eqb_neq (n-gz_have g) 0) ltac:(lia)).
  cbn [orb]. destruct (gz_err g =? ZIface.Z_OK);reflexivity.
Qed.

Definition stops g := gz_err g<>ZIface.Z_OK \/ (gz_eof g<>0 /\ gz_avail_in g=0 /\ gz_how g<>GZIP).

Lemma read f sf ff n g gs :
  GzReadM.gz_rhinv g -> gz_skip g=0 -> 0<gz_have g<n -> n<=4294967295 -> stops g ->
  let k:=gz_have g in let h:=GzipBufferedRead.consumed g k in
  GzReadM.gz_read_m message (@fail) look decomp hk (S f) sf ff n g gs =
    Prog.MRet ((GzipBufferedRead.bytes g k,if gz_eof g =? 0 then h else gz_set_past 1 h),gs).
Proof.
  intros rh skip short width why. cbv zeta.
  set (k:=gz_have g). set (h:=GzipBufferedRead.consumed g k). set (out:=GzipBufferedRead.bytes g k).
  assert (done:loop (S f) ff n [] g gs=Prog.MRet ((out,h),gs)).
  { rewrite consume by assumption. fold k h out. cbn [app]. destruct (Z.eqb_spec (gz_err g) ZIface.Z_OK) as [ok|error];[|reflexivity].
    destruct why as [error|(eof & avail & how)];[contradiction|].
    destruct f;[reflexivity|]. change (loop (S f) ff (n-k) out h gs=Prog.MRet ((out,h),gs)). cbn [GzReadM.gz_read_loop].
    assert (empty:gz_have h=0) by (change (k-k=0);lia).
    change (gz_eof h) with (gz_eof g). change (gz_avail_in h) with (gz_avail_in g). change (gz_how h) with (gz_how g).
    rewrite empty,avail,(proj2 (Z.eqb_neq _ _) eof),(proj2 (Z.eqb_neq _ _) how),Z.eqb_refl. reflexivity. }
  unfold GzReadM.gz_read_m. rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)),skip,Z.eqb_refl.
  cbn [ZIface.sbind ZIface.sret Prog.mbind fst snd]. change (0 =? -1) with false.
  unfold ZIface.sbind. rewrite done. cbn [Prog.mbind fst snd].
  assert (len:Z.of_nat (length out)=k) by (apply GzipBufferedRead.bytes_length;[exact rh|unfold k;lia]).
  rewrite len,(proj2 (Z.eqb_neq (n-k) 0) ltac:(unfold k;lia)).
  change (gz_eof h) with (gz_eof g). destruct (gz_eof g =? 0);reflexivity.
Qed.
End Prefix.
