(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobShzTopSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt.
Import ListNotations. Local Open Scope Z_scope.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.
Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module G := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GlobShzTopSAU.
Module D := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.
Module Inf := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.
Module Ck := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.
Section Tables.
Context {rc : runConstT}.
Local Notation mem := (word -> option byte).
Section Agree.
Variables (CI : list (Z * Z)) (m m' : mem).
 
Hypothesis AG : forall a, ABase.in_ranges CI a ->
  m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
  /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None).

 
Lemma bytes_at_agreeA : forall P n bs, 0 <= P -> 0 < n -> (forall a, P <= a < P + n -> ABase.in_ranges CI a) ->
  length bs = nshz P n -> bytes_at psegsAUS m (shadow_of P) bs -> bytes_at psegsAUS m' (shadow_of P) bs.
Proof.
  intros P n bs HP Hn HR HL (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|].
  intros i Hi. rewrite <- (B2 i Hi). unfold mrd.
  destruct (K.sh_coverSAU P n (shadow_of P + Z.of_nat i) HP Hn ltac:(rewrite <- HL; lia)) as (a & Ha & Ea).
  rewrite <- Ea. rewrite (proj1 (AG a (HR a Ha))). reflexivity.
Qed.

 
Lemma wr_at_agreeA : forall P n, 0 <= P -> 0 < n -> (forall a, P <= a < P + n -> ABase.in_ranges CI a) ->
  wr_at psegsAUS m (shadow_of P) (Z.of_nat (nshz P n)) -> wr_at psegsAUS m' (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros P n HP Hn HR (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
  intros i Hi. destruct (K.sh_coverSAU P n (shadow_of P + i) HP Hn ltac:(lia)) as (a & Ha & Ea).
  rewrite <- Ea. apply (proj2 (AG a (HR a Ha))). rewrite Ea. exact (W2 i Hi).
Qed.

Lemma shz_agreeA : forall P n, 0 <= P -> 0 < n -> (forall a, P <= a < P + n -> ABase.in_ranges CI a) ->
  shz psegsAUS m P n -> shz psegsAUS m' P n.
Proof.
  intros P n HP Hn HR (r & Hr & U). exists r. split; [exact Hr|]. unfold u8ro in *.
  apply (bytes_at_agreeA P n); [exact HP| exact Hn| exact HR| | exact U].
  unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
  pose proof (nshz_pos P n HP Hn). lia.
Qed.

Lemma shz0_agreeA : forall P n, 0 <= P -> 0 < n -> (forall a, P <= a < P + n -> ABase.in_ranges CI a) ->
  shz0 psegsAUS m P n -> shz0 psegsAUS m' P n.
Proof.
  intros P n HP Hn HR U. unfold shz0, u8ro in *.
  apply (bytes_at_agreeA P n); [exact HP| exact Hn| exact HR| apply repeat_length| exact U].
Qed.

End Agree.
Definition facts (m : mem) :=
  shz0 psegsAUS m Inf.INF_LENFIX_A 2048 /\ shz0 psegsAUS m Inf.INF_DISTFIX_A 128 /\
  shz psegsAUS m Inf.INF_ORDER_A 38 /\ Ck.ck_tabs_shz0 m.
Definition trees (m : mem) :=
  shz psegsAUS m D.d_inflate_table__lbase 62 /\ shz psegsAUS m D.d_inflate_table__lext 62 /\
  shz0 psegsAUS m D.d_inflate_table__dbase 64 /\ shz0 psegsAUS m D.d_inflate_table__dext 64.
Definition image m := facts m /\ trees m.

Lemma globals m : Arm.glob_shzSAU m -> image m.
Proof.
  intros H. apply K.gs_tabTopSAU in H. unfold image, facts, trees, Ck.ck_tabs_shz0.
  unfold Inf.INF_ORDER_A, Inf.INF_LENFIX_A, Inf.INF_DISTFIX_A.
  repeat match goal with |- _ /\ _ => split end; first
  [ eapply G.glob_shz0A; [exact H|G.row_in|unfold G.relro_globA; lia|reflexivity]
  | match goal with |- shz _ m ?p ?n => exact (proj1 (G.glob_okA m p n H ltac:(G.row_in) ltac:(unfold G.relro_globA; lia))) end
  ].
Qed.

Lemma frame m m' : image m ->
  (forall a, B.in_ranges (AM.aci I.AI_SA) a ->
     m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a)) /\
     (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
  image m'.
Proof.
  intros [[lenfix [distfix [order [crc [braid x2n]]]]] [lbase [lext [dbase dext]]]] agree.
  assert (row : In (D.img_lo, addr! (D.seg1_lo + 0x1000)) (AM.aci I.AI_SA)).
  { rewrite I.AI_SA_aci. apply in_or_app. left. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AciLocaleSAU.drv_img_rangesL_incl. left. reflexivity. }
  unfold image, facts, trees, Ck.ck_tabs_shz0.
  repeat apply conj; first [eapply (shz0_agreeA _ _ _ agree); [| | |eassumption] | eapply (shz_agreeA _ _ _ agree); [| | |eassumption]];
    try (unfold Inf.INF_ORDER_A, Inf.INF_LENFIX_A, Inf.INF_DISTFIX_A; lia).
  all: intros a range; exists (D.img_lo, addr! (D.seg1_lo + 0x1000)); split; [exact row|];
       cbn [fst snd]; unfold Inf.INF_ORDER_A, Inf.INF_LENFIX_A, Inf.INF_DISTFIX_A in *; lia.
Qed.
End Tables.
