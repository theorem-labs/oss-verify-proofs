(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzReadM GzReadFuel GzRdSFuel GzErrorS StrError GzipBufferedRead GzipBufferedPublic ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
Import ListNotations.
Local Open Scope Z_scope.

Definition fread size items g := fun (hk:ZHooksS.gzhooks ZHooksS.zgS) =>
  GzRdOpsM.gzfread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk
    GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL size items g.
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition read size items g := ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (fread size items g).
Local Lemma idle size items g value d s :
  fread size items g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (value,ZHooksS.gs0 d) ->
  read size items g d s = retD value d s.
Proof.
  intro result. unfold read,ZHooksS.zliftS. cbn [bindD getD mbind mret ITree.ebind ITree.bind fst snd]. rewrite result.
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD bindD modifyD retD mbind mret ITree.ebind ITree.bind fst snd].
  change (mret (value,ZliftSKitP.zexit (ZHooksS.gs0 d) d) s = mret (value,d) s).
  rewrite ZliftSKitP.zexit_gs0. reflexivity.
Qed.

Lemma wrong_mode size items g d s : gz_mode g<>GZ_READ -> read size items g d s = retD (0,[],g) d s.
Proof. intro mode. apply idle. unfold fread,GzRdOpsM.gzfread_m. rewrite (proj2 (Z.eqb_neq _ _) mode). reflexivity. Qed.

Lemma serious_empty size items g d s : gz_mode g=GZ_READ -> GzReadM.gz_serious g=true ->
  gz_again g=0 -> gz_have g=0 -> read size items g d s=retD (0,[],g) d s.
Proof. intros mode serious again have. apply idle. unfold fread,GzRdOpsM.gzfread_m. rewrite mode,serious,again,have,!Z.eqb_refl. reflexivity. Qed.

Lemma empty_request size items g d s : gz_mode g=GZ_READ -> gz_again g=0 -> size*items=0 ->
  read size items g d s=retD (0,[],g) d s.
Proof.
  intros mode again empty. apply idle. unfold fread,GzRdOpsM.gzfread_m,GzRdOpsM.gz_again_clear.
  rewrite mode,again,!Z.eqb_refl. destruct (GzReadM.gz_serious g && true && (gz_have g =? 0))%bool;[reflexivity|].
  cbn [negb ZIface.sbind ZIface.sret Prog.mbind fst snd]. rewrite empty,Bool.andb_false_r;reflexivity.
Qed.

Lemma buffered size items g d s : GzReadM.gz_rhinv g -> gz_mode g=GZ_READ -> gz_again g=0 -> gz_skip g=0 ->
  0<size -> 0<size*items<=gz_have g -> size*items<=32768 ->
  read size items g d s=retD (items,GzipBufferedRead.bytes g (size*items),GzipBufferedRead.consumed g (size*items)) d s.
Proof.
  intros invariant mode again skip pos fits cap. apply idle. unfold fread.
  replace GzReadM.GZ_RD_FUEL with (S (Nat.pred GzReadM.GZ_RD_FUEL)) at 2 by reflexivity.
  apply GzipBufferedPublic.fread;first [eassumption|lia].
Qed.
End Driver.
