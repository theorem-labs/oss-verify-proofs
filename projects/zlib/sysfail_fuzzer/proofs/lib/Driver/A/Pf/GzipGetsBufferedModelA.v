(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedGets GzGetsM GzReadM GzRdSFuel GzReadFuel GzErrorS StrError ZHooksS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsOneValueA GzipGetsRejectedModelA SA_A43_proof.
Import ListNotations. Local Open Scope Z_scope.
Module M := GzipGetsRejectedModelA.
Module Op := SA_A43_proof.
Module Line := GzipBufferedGets.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).

Definition available n g := gz_mode g=GZ_READ /\ gz_again g=0 /\ gz_skip g=0 /\ 0<gz_have g /\ 1<n /\
  (n-1<=gz_have g \/ In 10 (Line.chunk g (n-1))).
Definition contents n g := Line.line (Line.chunk g (n-1)).
Definition raw n g := contents n g++[0].
Definition after n g := GzGetsM.gz_x_consume (Z.of_nat (length (contents n g))) g.
Definition report n g := bindD (Op.mNT43 n 0 (GzqS.gz_errnum (after n g)) (GzqS.gzeof_m (after n g)))
  (fun _=>bindD (Op.mRP43 (raw n g)) (fun _=>retD DSL_OK)).

Lemma call {rc:runConstT} resv n g d s : available n g -> GzReadM.gz_rhinv g ->
  Op.mGG43 resv n g d s=retD (Some (raw n g),after n g) d s.
Proof.
  intros (mode & again & skip & have & capacity & stops) rh.
  apply GzipGetsOneValueA.immediate,Line.buffered;assumption.
Qed.

Lemma operation_result {rc:runConstT} resv sc (d:DS) s i e g b dx h dy :
  fst (M.Calc.hgetDA K_GZ d)=Some (i,e) -> h_p e=Some (ZO_gz g) -> M.Input.length_arg d=(b,dx) ->
  Op.mGG43 resv (Z.of_N b) g dx s=retD (Some (raw (Z.of_N b) h),after (Z.of_N b) h) dy s ->
  ZArmsModelSA.ZSTEPSA resv sc 43%N d s=report (Z.of_N b) h (Op.hs43 dy i (after (Z.of_N b) h) (h_n e)) s.
Proof.
  intros chosen payload bound result. pose proof (proj1 (M.Select.selector d)) as next.
  assert (pick:M.Calc.hgetDA K_GZ d=(Some (i,e),M.Input.next d)) by
    (destruct (M.Calc.hgetDA K_GZ d);cbn [fst snd] in next,chosen;congruence).
  change (GzGetsArmS.op_gz_gets (amallocD resv) afreeD psa_so set_so_psa d s=
    report (Z.of_N b) h (Op.hs43 dy i (after (Z.of_N b) h) (h_n e)) s).
  unfold GzGetsArmS.op_gz_gets,bindD,mbind. rewrite M.Calc.dsl_hget_runA,pick.
  cbn [mret ITree.ebind ITree.bind fst snd]. rewrite M.Calc.dsl_bounded_runA.
  fold (M.Input.length_arg d). rewrite bound. cbn [mret ITree.ebind ITree.bind fst snd]. rewrite payload.
  fold (Op.mGG43 resv (Z.of_N b) g). rewrite result.
  cbn [retD mret ITree.ebind ITree.bind fst snd ZArmsGen.hstore modifyD mbind]. reflexivity.
Qed.

Theorem operation {rc:runConstT} resv sc (d:DS) s i e g b dx :
  fst (M.Calc.hgetDA K_GZ d)=Some (i,e) -> h_p e=Some (ZO_gz g) -> M.Input.length_arg d=(b,dx) ->
  available (Z.of_N b) g -> GzReadM.gz_rhinv g ->
  ZArmsModelSA.ZSTEPSA resv sc 43%N d s=report (Z.of_N b) g (Op.hs43 dx i (after (Z.of_N b) g) (h_n e)) s.
Proof. intros. eapply operation_result;[eassumption|eassumption|eassumption|apply call;assumption]. Qed.

Definition selected (d:DS) := exists i e g,fst (M.Calc.hgetDA K_GZ d)=Some (i,e) /\
  h_p e=Some (ZO_gz g) /\ available (Z.of_N (fst (M.Input.length_arg d))) g.
