(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsM GzReadM GzReadFuel GzErrorS StrError ZHooksS GzipReadSmallCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
Import ListNotations.
Local Open Scope Z_scope.
Module File := GzipReadSmallCopyModel.

Section Refill.
  Variable message : Z->list Z.
  Variable clear : forall {G},ZHooksS.gzhooks G->gzst->Z->option (list Z)->ZIface.SM G gzst.
  Variable look : forall {G},ZHooksS.gzhooks G->gzst->ZIface.SM G (Z*gzst).
  Variable decompress : forall {G},ZHooksS.gzhooks G->gzst->GzReadM.gz_target->Z->ZIface.SM G (Z*list Z*gzst).
  Context {G} (hooks:ZHooksS.gzhooks G).
  Local Notation loop := (GzGetsM.gzgets_loop message (@clear) (@look) (@decompress) hooks).
  Local Notation fetch := (GzReadM.gz_fetch_m message (@clear) (@look) (@decompress) hooks).

  Lemma filled fuel ff left acc g h s sx :
    gz_have g=0 -> fetch ff g s=Prog.MRet ((0,h),sx) ->
    loop (S fuel) ff left acc g s=
      if gz_have h=?0 then Prog.MRet ((acc,gz_set_past 1 h),sx)
      else loop (S fuel) ff left acc h sx.
  Proof.
    intros empty fetched. cbn [GzGetsM.gzgets_loop]. rewrite empty,Z.eqb_refl.
    unfold ZIface.sbind at 1;rewrite fetched. cbn [Prog.mbind fst snd].
    destruct (gz_have h=?0) eqn:ready;[reflexivity|].
    cbn [ZIface.sbind ZIface.sret Prog.mbind fst snd andb]. rewrite ready;reflexivity.
  Qed.
End Refill.

Local Notation hooks := (ZHooksS.hooksS ZHooksD.G0).
Local Notation ghost := ZHooksS.mkGS.
Local Notation loop f := (GzGetsM.gzgets_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
  (@GzReadFuel.rd_decomp StrError.strerror_m (S f)) hooks).

Theorem ordinary f fuel left acc g bo oo t sc cfg sy e log r bytes next err :
  gz_have g=0 -> gz_how g=COPY -> gz_out g=Some (bo,oo) -> (GzReadM.gz_serious g && (gz_again g=?0))%bool=false ->
  File.ordinary r err bytes -> GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0=(r,bytes,next,err) ->
  let h:=File.fetched g bo oo r bytes in let sx:=ghost t sc cfg next err log in
  loop f (S fuel) (S f) left acc g (ghost t sc cfg sy e log)=
    if gz_have h=?0 then Prog.MRet ((acc,gz_set_past 1 h),sx) else loop f (S fuel) (S f) left acc h sx.
Proof.
  intros empty mode out allowed ok trace h sx. apply filled;[exact empty|].
  rewrite (File.fetch_result f g bo oo t sc cfg sy e log r bytes next err mode out allowed trace).
  rewrite File.ordinary_result by exact ok. reflexivity.
Qed.
