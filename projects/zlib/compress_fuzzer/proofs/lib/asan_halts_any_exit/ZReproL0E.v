(* SPDX-License-Identifier: MIT *)
(** * ZReproL0E — the (0,15) pump FACE: flush transfer for the one-shot read.

    The pump half.
    [ZReproL0C.zr_inflate_l0_stream] runs the whole
    inflate walk at [Z_FINISH]; [ZR_PumpSucceeds] quantifies the flush over
    [ZR_Flush1] ([Z_NO_FLUSH] or [Z_FINISH]).  Rather than replaying the
    walk, this file proves the TRANSFER: for any flush that is neither
    [Z_BLOCK] nor [Z_TREES], the step machine is flush-blind (its only
    [InfCtx] reads are [n_flush =? Z_BLOCK/Z_TREES] tests:
    Inflate.v:1289/1408/1435/1449 are the only [n_flush] sites in the step
    cone, and [n_walloc]/[n_wfresh] are read only by [inf_leave]), and at
    the leave the two flushes can differ only in (a) the [updatewindow]
    branch, which touches window fields the result projections never read,
    and (b) the [Z_BUF_ERROR] rewrite, dead on a [Z_STREAM_END] return.
    So a [Z_STREAM_END] answer at [Z_FINISH] IS a [Z_STREAM_END] answer at
    [Z_NO_FLUSH], byte-for-byte on the output.

    Why the face excludes [Z_BLOCK]/[Z_TREES]: at those flushes the TYPE
    arm leaves the loop at the first block boundary with [Z_OK], and the
    one-shot read's [Z_STREAM_END] gate fails — the face would be FALSE
    there.  The negative control at the bottom pins that.

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool Setoid.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk ZBitsIn ZBitsOut InflateFast Inflate Deflate Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import
  GtAdlerChunk GtAdlerLoop ZRepro ZReproL0 ZReproL0B ZReproL0C.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZReproL0E () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6InfCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5InfSt00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproL0E<zr_cflush_okC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic2eq00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7InfStep00I47Corelib4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6ClStep00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7cl_loopK47Corelib4Init9Datatypes3nat02C56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6b_nlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5s_bldC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4q_stC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7b_ndistC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6tbl_ofC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9t_lencodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5s_tabC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9t_lenbitsK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4ClSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6b_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6b_lensC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4q_brK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7InfStep05C56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7cl_lensK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7InfStep01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4qbadC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7qset_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7qset_stC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8set_lensC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8set_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7cl_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5cl_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;InflateFast:MSG_NO_EOBI47Corelib4Init9Datatypes4prod00I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4ztblC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9inf_tableC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7CT_LENSK47Corelib7Numbers7BinNums8positive01C47Corelib4Init9Datatypes4negbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8qset_retC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9set_codesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8set_nextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate;set_lenbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate;set_lencodeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6TblRef01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;InflateFast?MSG_LIT_LEN_SETC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8CT_DISTSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate<set_distbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate<set_distcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;InflateFast<MSG_DIST_SETK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7InfStep02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5qmodeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0DC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8inf_LEN_C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7n_flushC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7Z_TREESK47Corelib4Init5Logic2eq01C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproL0E9zr_eqb_nTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate<inf_CODELENS".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  Flush-blindness of the step machine.
   ========================================================================== *)

Definition zr_cflush_ok (c : InfCtx) : Prop :=
  n_flush c <> Z_BLOCK /\ n_flush c <> Z_TREES.

Lemma zr_eqb_nB : forall c, zr_cflush_ok c -> (n_flush c =? Z_BLOCK) = false.
Proof. intros c [H _]. apply Z.eqb_neq. exact H. Qed.

Lemma zr_eqb_nT : forall c, zr_cflush_ok c -> (n_flush c =? Z_TREES) = false.
Proof. intros c [_ H]. apply Z.eqb_neq. exact H. Qed.

Lemma zr_CODELENS_ctx : forall c1 c2 q,
  zr_cflush_ok c1 -> zr_cflush_ok c2 ->
  inf_CODELENS c1 q = inf_CODELENS c2 q.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZReproL0E ()) [] "p%1p%2p'2g0000S10Q10g001Og002mS11f2O1Q11f2O1g004DS12g004bS13g005BS14Q13g005bS15g006<S16g007\S17g008>S18Q16g009]S19g00;;S1:g00;ZS1;g00<:S1<g00<WS1=g00>4S1>g00?PS1?f3O1O1S1@O1g00@kS1AQ1@O1O2S1BO1O1g00BIS1CQ1?f3O1g00CfS1Dg00EFS1EQ1?f3O1O1S1FO1O2g00FbS1GQ1FO1Q1Bg00HBS1Hg00I_S1IQ1@O1g00K<S1JQ1@O1g00LYS1Kf3O1O3O5S1LQ18Q16f0g00N4S1MQ13Q16g00OTS1Ng00P1S1Of0g00QOS1Pg00QmS1QQ1QQ1QQ1QQ1QQ1QQ1QQ1Qg00RRS1RO1O1S1SO1O1O1O1O1O1O1O2g00S7S1TO2S1Ug00SUS1Vg00U5S1Wg00VPS1Xg00WnS1Yf5g00YLS1Zg00ZkS1[Q1?f5O1g00\JS1\f0O1O2Q1Of0O1O2O2g00]hS1]f0O1O2S1^g00_DS1_O2O1S1`Q17g00`iS1aQ1aQ1ag00aIS1bQ1bO2S1cQ1bO2S1dg00agS1eO2S1fQ16g00c?S1gQ1?Q1^O1g00d_S1hQ1Of0O1Q1=Q1>Q1?f5O1O1O1Q1Pg00f>S1iQ1SO1O1S1jQ1TO6S1kQ1aQ1dQ1eQ16f0Q1aQ1cQ1bQ16f1Q1aQ1bQ1bQ16f1Q13Q16g00fcQ1Nf1Q1TO2O1S1lQ1VQ1Wg00gAS1mQ1YQ1XQ1Yf<Q1ZQ1[Q1?f<O1Q1\f7O1O2Q1Of7O1O2O2Q1]f7O1O2S1ng00h`S1og00j@S1pg00k_S1qg00mAS1rQ1?Q1nO1g00ncS1sQ1TO1O2f0O2f2O2f4O2S1tO2f1O2g010BS1uO2O1S1vQ17Q1fQ16Q1gQ1tg011lS1wQ1bQ1Of8Q1<f0Q1=Q1>Q1?f=O1O1O1O2O2i201ipB0120Q1AQ1>Q1?f<O1O1S1xO1Q1PQ1QQ1iQ1RO1O1O1S1yf2O6S1zQ1aQ1dQ1eQ16f0Q1aQ1cQ1bQ16f1Q1aQ1bQ1bQ16f1Q13Q16Q1lQ1VQ1WQ1mQ1YQ1mQ1YQ1XQ1YfCQ1ZQ1[Q1?fCO1Q1\f>O1O2Q1Of>O1O2O2Q1]f>O1O2S1{Q1oQ1pQ1qQ1rQ1?Q1{O1Q1sQ1TO1O2f7O2f9O2f;O2S1|O2f8O2Q1oQ1pg013LS1}g014oS1~Q1|Q1sf9O1O2f0O2f2O2f4O2O2f1O2S20g016RS21O2O1S22Q13Q16f@g0189S23g019YS24Q20g01;5S25O2S26O1S27g01<RS28Q26O1S29n0100000020101n0100000020101i212p1i222rdi234bdstn2001121000121122123i242p0i253nx2n2001124000121121125i261pi273cd2n2001126000121124127Q1Mi281xn10112800021112600n0100000020101i292rli2:2bln200112100012112912:i2;2nxn200112400012112112;i2<2cdn200112600012112412<Q1Mn10112800021112600n0100000020001Q1VQ1WQ1XQ1Yf6Q1ZQ1[Q1?f6O1Q1\f1O1O2Q1Of1O1O2O2Q1]f1O1O2f0O2O1S2:Q23Q1^O1S2;Q1Mi2=2c0i2>1si2?1mn0112=00051012>1112>2012>12?1012>00Q1Mn10112800021112=00S2<Q17Q18Q16Q1LQ18Q16f0Q1MQ13Q16Q1UQ1`Q17Q1fQ16Q1kQ1aQ1dQ1eQ16f0Q1aQ1cQ1bQ16f1Q1aQ1bQ1bQ16f1Q13Q16Q1lQ1vQ17Q1fQ16Q1zQ1aQ1dQ1eQ16f0Q1aQ1cQ1bQ16f1Q1aQ1bQ1bQ16f1Q13Q16Q1lQ22Q13Q16Q1Ng01>1S2=fDO1g01?OS2>O2Q27Q29n0100000020101n0100000020101n2001121000121122123n2001124000121121125n2001126000121124127Q1Mn10112800021112600n0100000020101n200112100012112912:n200112400012112112;n200112600012112412<Q1Mn10112800021112600n0100000020001Q2:Q2;Q1Mn0112=00051012>1112>2012>12?1012>00Q1Mn10112800021112=00O3i2@1bpB012@Q12Q13Q14Q13Q15Q16Q17Q18Q16Q1LQ18Q16f0Q1MQ13Q16Q1UQ1`Q17Q1fQ16Q1kQ1aQ1dQ1eQ16f0Q1aQ1cQ1bQ16f1Q1aQ1bQ1bQ16f1Q13Q16Q1lQ1vQ17Q1fQ16Q1zQ1aQ1dQ1eQ16f0Q1aQ1cQ1bQ16f1Q1aQ1bQ1bQ16f1Q13Q16Q1lQ22Q29n0100000020101n2001121000121122123n2001124000121121125n2001126000121124127Q1Mn10112800021112600n0100000020101n200112100012112912:n200112400012112112;n200112600012112412<Q1Mn10112800021112600n0100000020001Q2:Q2;Q1Mn0112=00051012>1112>2012>12?1012>00Q1Mn10112800021112=00Q2<O3pB012@g01@mQ16Q17Q18Q16Q19Q1:Q1;Q1<Q1=Q1>Q1?f2O1O1S2?O1Q1AQ2?O1O2S2@O1O1Q1CQ1?f2O1Q1DQ1EQ1?f2O1O1S2AO1O2Q1GQ2AO1Q2@Q1HQ1IQ2?O1Q1JQ2?O1Q1Kf2O1O3O5Q18Q16f0Q1MQ13Q16Q1UQ1VQ1WQ1XQ1Yf4Q1ZQ1[Q1?f4O1Q1\f0O1O2Q1Of0O1O2O2Q1]f0O1O2S2BQ1_O2O1Q17Q1fQ16Q1gQ1?Q2BO1Q1hQ1Of0O1Q1=Q1>Q1?f4O1O1O1Q1jQ1TO6Q1aQ1dQ1eQ16f0Q1aQ1cQ1bQ16f1Q1aQ1bQ1bQ16f1Q13Q16Q1lQ1VQ1WQ1mQ1YQ1XQ1Yf;Q1ZQ1[Q1?f;O1Q1\f7O1O2Q1Of7O1O2O2Q1]f7O1O2S2CQ1oQ1pQ1qQ1rQ1?Q2CO1Q1sQ1TO1O2f0O2f2O2f4O2S2DO2f1O2Q1uO2O1Q17Q1fQ16Q1gQ2DQ1wQ1bQ1Of8Q1<f0Q1=Q1xO1O2O2pB0120Q1AQ1>Q1?f;O1O1O1Q1yf2O6Q1aQ1dQ1eQ16f0Q1aQ1cQ1bQ16f1Q1aQ1bQ1bQ16f1Q13Q16Q1lQ1VQ1WQ1mQ1YQ1mQ1YQ1XQ1YfBQ1ZQ1[Q1?fBO1Q1\f>O1O2Q1Of>O1O2O2Q1]f>O1O2S2EQ1oQ1pQ1qQ1rQ1?Q2EO1Q1sQ1TO1O2f7O2f9O2f;O2S2FO2f8O2Q1oQ1pQ1}Q1~Q2FQ1sf9O1O2f0O2f2O2f4O2O2f1O2S2GQ21O2O1Q28Q24Q2GQ25O2O1n0100000020101n2001121000121122123n2001124000121121125n2001126000121124127Q1Mn10112800021112600n0100000020101n200112100012112912:n200112400012112112;n200112600012112412<Q1Mn10112800021112600n0100000020001Q1VQ1WQ1XQ1Yf5Q1ZQ1[Q1?f5O1Q1\f1O1O2Q1Of1O1O2O2Q1]f1O1O2f0O2O1Q23Q2BO1Q1Mn0112=00051012>1112>2012>12?1012>00Q1Mn10112800021112=00O2Q1NQ2=f3O1Q2>O2g01AGS2Hf3f0O2O6Q1NQ2=f4O1Q2>O2Q2Hf4f1O2O6Q15Q16g01B[S2If4f2O2Q2If3f2O2O3ei2A2H2pB012Ai2B2H1pB012Bi2C1qpB012Ci2D2c2pB012Di2E2c1pB012Eo").
Qed.

Lemma zr_LENLENS_ctx : forall c1 c2 q,
  zr_cflush_ok c1 -> zr_cflush_ok c2 ->
  inf_LENLENS c1 q = inf_LENLENS c2 q.
Proof.
  intros c1 c2 q H1 H2. unfold inf_LENLENS. cbv zeta.
  match goal with |- context [ll_go ?a ?b ?c ?d ?e] =>
    destruct (ll_go a b c d e) end; cbv beta iota; [|reflexivity].
  match goal with |- context [ll_zero ?a ?b ?c] =>
    destruct (ll_zero a b c) end; cbv beta iota.
  match goal with |- context [inf_table ?a ?b ?c ?d ?e ?f] =>
    destruct (inf_table a b c d e f) as [[[[rc bc] nx] cd]|] end;
    cbv beta iota; [|reflexivity].
  destruct (negb (rc =? 0)); cbv beta iota;
    [reflexivity | apply zr_CODELENS_ctx; assumption].
Qed.

Lemma zr_TABLE_ctx : forall c1 c2 q,
  zr_cflush_ok c1 -> zr_cflush_ok c2 ->
  inf_TABLE c1 q = inf_TABLE c2 q.
Proof.
  intros c1 c2 q H1 H2. unfold inf_TABLE. cbv zeta.
  match goal with |- context [inf_nb ?a ?b] =>
    destruct (inf_nb a b) end; cbv beta iota; [|reflexivity].
  match goal with |- context [if ?b then _ else _] =>
    destruct b end; cbv beta iota;
    [reflexivity | apply zr_LENLENS_ctx; assumption].
Qed.

Lemma zr_STORED_ctx : forall c1 c2 q,
  zr_cflush_ok c1 -> zr_cflush_ok c2 ->
  inf_STORED c1 q = inf_STORED c2 q.
Proof.
  intros c1 c2 q H1 H2. unfold inf_STORED.
  now rewrite (zr_eqb_nT c1), (zr_eqb_nT c2) by assumption.
Qed.

Lemma zr_TYPEDO_ctx : forall c1 c2 q,
  zr_cflush_ok c1 -> zr_cflush_ok c2 ->
  inf_TYPEDO c1 q = inf_TYPEDO c2 q.
Proof.
  intros c1 c2 q H1 H2. unfold inf_TYPEDO.
  now rewrite (zr_eqb_nT c1), (zr_eqb_nT c2) by assumption.
Qed.

Lemma zr_TYPE_ctx : forall c1 c2 q,
  zr_cflush_ok c1 -> zr_cflush_ok c2 ->
  inf_TYPE c1 q = inf_TYPE c2 q.
Proof.
  intros c1 c2 q H1 H2. unfold inf_TYPE.
  rewrite (zr_eqb_nB c1), (zr_eqb_nB c2),
          (zr_eqb_nT c1), (zr_eqb_nT c2) by assumption.
  cbn [orb]. cbv beta iota. apply zr_TYPEDO_ctx; assumption.
Qed.

Lemma zr_DICT_ctx : forall c1 c2 q,
  zr_cflush_ok c1 -> zr_cflush_ok c2 ->
  inf_DICT c1 q = inf_DICT c2 q.
Proof.
  intros c1 c2 q H1 H2. unfold inf_DICT.
  match goal with |- context [if ?b then _ else _] =>
    destruct b end; cbv beta iota;
    [reflexivity | apply zr_TYPE_ctx; assumption].
Qed.

Lemma zr_DICTID_ctx : forall c1 c2 q,
  zr_cflush_ok c1 -> zr_cflush_ok c2 ->
  inf_DICTID c1 q = inf_DICTID c2 q.
Proof.
  intros c1 c2 q H1 H2. unfold inf_DICTID.
  match goal with |- context [inf_nb ?a ?b] =>
    destruct (inf_nb a b) end; cbv beta iota;
    [apply zr_DICT_ctx; assumption | reflexivity].
Qed.

Lemma zr_HEAD_ctx : forall c1 c2 q,
  zr_cflush_ok c1 -> zr_cflush_ok c2 ->
  inf_HEAD c1 q = inf_HEAD c2 q.
Proof.
  intros c1 c2 q H1 H2. unfold inf_HEAD. cbv zeta.
  match goal with |- context [if ?b then _ else _] =>
    destruct b end; cbv beta iota;
    [apply zr_TYPEDO_ctx; assumption | reflexivity].
Qed.

Lemma zr_step_ctx : forall c1 c2 q,
  zr_cflush_ok c1 -> zr_cflush_ok c2 ->
  inf_step c1 q = inf_step c2 q.
Proof.
  intros c1 c2 q H1 H2. unfold inf_step.
  (* bullets keyed to Mode's constructor order (Inflate.v:200-206) *)
  destruct (q_mode q);
    [ apply zr_HEAD_ctx; assumption
    | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity | reflexivity | reflexivity
    | apply zr_DICTID_ctx; assumption
    | apply zr_DICT_ctx; assumption
    | apply zr_TYPE_ctx; assumption
    | apply zr_TYPEDO_ctx; assumption
    | apply zr_STORED_ctx; assumption
    | reflexivity | reflexivity
    | apply zr_TABLE_ctx; assumption
    | apply zr_LENLENS_ctx; assumption
    | apply zr_CODELENS_ctx; assumption
    | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity | reflexivity | reflexivity ].
Qed.

Lemma zr_loop_ctx : forall c1 c2 n q,
  zr_cflush_ok c1 -> zr_cflush_ok c2 ->
  inf_loop n c1 q = inf_loop n c2 q.
Proof.
  intros c1 c2 n q H1 H2. revert q.
  induction n as [|n IH]; intro q; [reflexivity|].
  cbn [inf_loop]. rewrite (zr_step_ctx c1 c2 q H1 H2).
  destruct (inf_step c2 q); try reflexivity. apply IH.
Qed.

(* ==========================================================================
   2.  Leave observations.
   ========================================================================== *)

(** [uw] with the allocation flag set never fails, and touches only the
    window: the header record and bit count survive. *)
Lemma zr_uw_some : forall fresh s o copy,
  exists s', uw true fresh s o copy = Some s'
             /\ s_hdr s' = s_hdr s /\ s_bits s' = s_bits s.
Proof.
  intros fresh s o copy. unfold uw. cbv zeta.
  destruct (w_alloc (s_win s)); cbv beta iota;
    repeat match goal with
           | |- context [if ?b then _ else _] => destruct b
           end;
    eexists; (split; [reflexivity | split; reflexivity]).
Qed.

(** The tail's output buffer is whatever came in. *)
Lemma zr_tail_ob : forall c Q wrote,
  q_ob (fst (inf_leave_tail c Q wrote)) = q_ob Q.
Proof.
  intros c Q wrote. unfold inf_leave_tail. cbv zeta.
  (* lazy kernel conversion projects through the setter tower with
     sharing; strong reduction (unfold+cbn) materializes it 8^depth *)
  match goal with |- context [if ?b then _ else _] => destruct b end;
    reflexivity.
Qed.

(** The tail's return code, as a closed formula over the fields it reads:
    the flush enters ONLY through the [=? Z_FINISH] disjunct of the
    Z_BUF_ERROR condition, and that condition is guarded by
    [q_ret Q =? Z_OK]. *)
Lemma zr_tail_ret : forall c Q wrote,
  snd (inf_leave_tail c Q wrote)
  = if ((q_in Q - br_have (q_br Q) =? 0) && (wrote =? 0)
        || (n_flush c =? Z_FINISH)) && (q_ret Q =? Z_OK)
    then Z_BUF_ERROR else q_ret Q.
Proof.
  intros c Q wrote. unfold inf_leave_tail. cbv zeta.
  match goal with |- context [if ?b then _ else _] => destruct b end;
    reflexivity.
Qed.

(** Every branch of [inf_leave] (window update taken or not) lands on the
    same return formula and leaves the output buffer alone — provided the
    window allocation flag is live, which kills the Z_MEM_ERROR arm. *)
Lemma zr_leave_shape : forall c q0,
  n_walloc c = true ->
  snd (inf_leave c q0)
  = (let Q := q_restore q0 in
     let wrote := q_out Q - o_left (q_ob Q) in
     if ((q_in Q - br_have (q_br Q) =? 0) && (wrote =? 0)
         || (n_flush c =? Z_FINISH)) && (q_ret Q =? Z_OK)
     then Z_BUF_ERROR else q_ret Q)
  /\ q_ob (fst (inf_leave c q0)) = q_ob (q_restore q0).
Proof.
  intros c q0 HW.
  unfold inf_leave. cbv zeta. rewrite HW.
  set (Q := q_restore q0).
  set (wrote := q_out Q - o_left (q_ob Q)).
  destruct (negb _ || _).
  - destruct (zr_uw_some (n_wfresh c) (q_st Q) (q_ob Q) wrote)
      as [st' [EU _]].
    rewrite EU.
    rewrite zr_tail_ret, zr_tail_ob.
    unfold qset_st. cbn [q_in q_br q_ret q_ob].
    split; reflexivity.
  - rewrite zr_tail_ret, zr_tail_ob.
    split; reflexivity.
Qed.

(** The transfer at the leave: a Z_STREAM_END verdict moves across
    contexts, with the output buffer intact. *)
Lemma zr_leave_obs : forall c1 c2 q0,
  n_walloc c1 = true -> n_walloc c2 = true ->
  snd (inf_leave c2 q0) = Z_STREAM_END ->
  snd (inf_leave c1 q0) = Z_STREAM_END
  /\ q_ob (fst (inf_leave c1 q0)) = q_ob (fst (inf_leave c2 q0)).
Proof.
  intros c1 c2 q0 HW1 HW2 H2.
  destruct (zr_leave_shape c1 q0 HW1) as [R1 O1].
  destruct (zr_leave_shape c2 q0 HW2) as [R2 O2].
  rewrite R2 in H2. rewrite R1, O1, O2. cbv zeta in *.
  split; [|reflexivity].
  destruct (q_ret (q_restore q0) =? Z_OK) eqn:EOK.
  - exfalso. apply Z.eqb_eq in EOK.
    rewrite andb_true_r in H2.
    destruct (_ || _) in H2;
      unfold Z_BUF_ERROR, Z_STREAM_END, Z_OK in *; lia.
  - rewrite andb_false_r in *. exact H2.
Qed.

(* ==========================================================================
   3.  The call-level transfer.
   ========================================================================== *)

Lemma zr_inf_call_transfer : forall f s z inb cap r4 u4 st4 z4 out4,
  f <> Z_BLOCK -> f <> Z_TREES ->
  zr_inf_call Z_FINISH s z inb cap = Some (r4, u4, st4, z4, out4) ->
  r4 = Z_STREAM_END ->
  exists u1 st1 z1,
    zr_inf_call f s z inb cap = Some (r4, u1, st1, z1, out4).
Proof.
  intros f s z inb cap r4 u4 st4 z4 out4 HB HT H4 HSE.
  assert (OKf : zr_cflush_ok {| n_flush := f; n_walloc := true;
                                n_wfresh := zzero |})
    by (split; cbn [n_flush]; assumption).
  assert (OK4 : zr_cflush_ok {| n_flush := Z_FINISH; n_walloc := true;
                                n_wfresh := zzero |})
    by (split; cbn [n_flush];
        unfold Z_FINISH, Z_BLOCK, Z_TREES; lia).
  unfold zr_inf_call, inflate_model in H4 |- *.
  cbv beta iota zeta
      delta [inf_ctx inf_st0 g_st g_state_null g_z g_inbuf g_next_in
             g_avail_in g_in_null g_outbuf g_next_out g_avail_out
             g_out_null g_flush g_walloc g_wfresh orb andb negb]
      in H4 |- *.
  rewrite (zr_loop_ctx {| n_flush := f; n_walloc := true;
                          n_wfresh := zzero |}
                       {| n_flush := Z_FINISH; n_walloc := true;
                          n_wfresh := zzero |})
    by assumption.
  destruct (inf_loop _ _ _) as [step|] eqn:EL;
    [| cbv beta iota in H4; discriminate ].
  (* NOTE: this destruct substitutes into H4 as well (the
     hypothesis then carries [Some step]/[None] afterwards). *)
  destruct step as [q'|q'|q' r'|m'|];
    cbv beta iota in H4;
    try discriminate.
  - (* InfLeave: transfer the leave observations *)
    destruct (inf_leave {| n_flush := Z_FINISH; n_walloc := true;
                           n_wfresh := zzero |} q') as [q2 r2] eqn:E4.
    cbv beta iota delta [r_ret r_q] in H4.
    injection H4 as <- <- <- <- <-.
    destruct (zr_leave_obs {| n_flush := f; n_walloc := true;
                              n_wfresh := zzero |}
                           {| n_flush := Z_FINISH; n_walloc := true;
                              n_wfresh := zzero |} q'
                eq_refl eq_refl
                ltac:(rewrite E4; cbn [snd]; exact HSE))
      as [R1 O1].
    destruct (inf_leave {| n_flush := f; n_walloc := true;
                           n_wfresh := zzero |} q') as [q1 r1] eqn:E1.
    rewrite ?E4 in O1.
    cbn [fst snd] in R1, O1.
    cbv beta iota delta [r_ret r_q].
    do 3 eexists.
    rewrite R1, HSE, O1. reflexivity.
  - (* InfRet: flush-free result *)
    injection H4 as <- <- <- <- <-.
    do 3 eexists. reflexivity.
Qed.

(* ==========================================================================
   4.  The faces: the transfer at [zr_inflate], and the pump face.
   ========================================================================== *)

Theorem zr_inflate_transfer : forall f wb cap enc y,
  f <> Z_BLOCK -> f <> Z_TREES ->
  zr_inflate Z_FINISH wb cap enc = Some y ->
  zr_inflate f wb cap enc = Some y.
Proof.
  intros f wb cap enc y HB HT H.
  unfold zr_inflate in H |- *.
  destruct (inflateInit2 z_fresh state_fresh wb) as [[z s]|]; [|discriminate].
  destruct (zr_inf_call Z_FINISH s z enc cap)
    as [[[[[r4 u4] st4] z4] out4]|] eqn:EC; [|discriminate].
  destruct (Z.eqb r4 Z_STREAM_END) eqn:ER; [|discriminate].
  apply Z.eqb_eq in ER.
  destruct (zr_inf_call_transfer f s z enc cap r4 u4 st4 z4 out4
              HB HT EC ER) as (u1 & st1 & z1 & EC1).
  rewrite EC1. rewrite <- H. now rewrite (proj2 (Z.eqb_eq _ _) ER).
Qed.

Theorem ZRepro_Pump_l0_zlib_holds : ZRepro_Pump_l0_zlib.
Proof.
  unfold ZRepro_Pump_l0_zlib, ZR_PumpSucceeds.
  intros x enc flush cap Hx Hdef HF Hcap Hcap32.
  rewrite zr_deflate_l0_shape in Hdef. injection Hdef as <-.
  exists (map u8 x).
  destruct HF as [-> | ->].
  - apply zr_inflate_transfer;
      [ unfold Z_NO_FLUSH, Z_BLOCK; lia
      | unfold Z_NO_FLUSH, Z_TREES; lia
      | exact (zr_inflate_l0_stream x cap Hcap) ].
  - exact (zr_inflate_l0_stream x cap Hcap).
Qed.

(* ==========================================================================
   5.  Controls.  Positive: the NO_FLUSH one-shot read computes end-to-end
       on an emitted stream.  Negative: at Z_BLOCK the loop leaves at the
       first block boundary with Z_OK and the one-shot gate fails — the
       face's ZR_Flush1 restriction is load-bearing, not decorative.
   ========================================================================== *)

Example zr_l0e_control_noflush :
  zr_inflate Z_NO_FLUSH 15 3 (zr_l0_stream [72; 105]) = Some [72; 105].
Proof. vm_compute. reflexivity. Qed.

Example zr_l0e_control_zblock_fails :
  zr_inflate Z_BLOCK 15 3 (zr_l0_stream [72; 105]) = None.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions ZRepro_Pump_l0_zlib_holds.
Print Assumptions zr_inflate_transfer.
