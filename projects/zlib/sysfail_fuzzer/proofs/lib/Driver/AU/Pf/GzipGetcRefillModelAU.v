(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzRdOpsM GzReadM GzErrorS GzReadFuel StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Notation model := GzipGetcInvokeAU.read_one.
Definition result (x:list Z * GzStateS.gzst) := (hd (-1) (fst x),snd x).
Section Refill.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Lemma map_result R (A B:Type) (f:A->B) (finish:A->ZIface.SM ZHooksS.zgS B) native d s ms (Q:_ -> _ -> _ -> _ -> Prop) :
  (forall a gs,finish a gs=ZIface.sret (f a) gs) ->
  impl R (lift native d) s (fun r=>Q (f (fst r),snd r)) ms ->
  impl R (lift (fun hk=>ZIface.sbind (native hk) finish) d) s Q ms.
Proof.
  intros pure call. unfold ZHooksS.zliftS in *.
  apply ZliftSKitF.implMF_get_l. apply ZliftSKitF.implMF_get_r in call.
  cbv beta in call |- *. unfold ZIface.sbind.
  destruct (native (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)) as [[a gh]|bs tail|code|branch].
  all: cbn [Prog.mbind ZIface.sret fst snd] in call |- *;try apply IK.implMDA_unr.
  rewrite pure;cbn [ZIface.sret].
  eapply ZliftSKitF.implMF_bind_contP with (P:=fun _ _=>True);[|exact call|].
  - intro state. unfold ZcLift.mleaves. match goal with |- ZcLift.leaves _ ?tree => induction tree as [e|n k IH] end.
    + destruct e;exact I.
    + exact IH.
  - intros a1 d1 s1 R1 ms1 _ previous;exact previous.
Qed.
Theorem empty R g fuel skip_fuel d s ms Q :
  GzStateS.gz_mode g=GzStateS.GZ_READ -> GzStateS.gz_again g=0 -> GzStateS.gz_have g=0 ->
  GzReadM.gz_serious g=false ->
  impl R (lift (model g fuel skip_fuel) d) s (fun r=>Q (result (fst r),snd r)) ms ->
  impl R (lift (fun hk=>GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk fuel skip_fuel fuel g) d) s Q ms.
Proof.
  intros read again none normal native.
  set (finish:=fun r:list Z*GzStateS.gzst=>match fst r with []=>@ZIface.sret ZHooksS.zgS _ (-1,snd r) | h::_=>ZIface.sret (h,snd r) end).
  eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (model g fuel skip_fuel hk) finish).
  - cbv beta. unfold GzRdOpsM.gzgetc_m,GzRdOpsM.gz_again_clear.
    rewrite read,again,none,normal,Z.eqb_refl;cbn [negb andb Z.eqb ZIface.sbind ZIface.sret Prog.mbind fst snd].
    now rewrite none.
  - apply (map_result R _ _ result finish);[intros [[|h tail] g'] gs;reflexivity|exact native].
Qed.
End Refill.
