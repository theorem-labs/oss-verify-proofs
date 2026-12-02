(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require UpdWin6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.

Lemma uwc_shape : forall s src e copy, exists ws' wh' wn' win',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.UpdWin6.uwc s src e copy = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_wnext (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_whave (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_wsize s ws') wh') wn') win'.
Proof.
  intros s src e copy.
  set (X := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.UpdWin6.uwc s src e copy).
  exists (is_wsize X), (is_whave X), (is_wnext X), (is_window X).
  subst X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.UpdWin6.uwc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.UpdWin6.uw_s1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.UpdWin6.uw_dist, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.UpdWin6.uw_ws. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; destruct s; reflexivity.
Qed.

Lemma isl_win_upd : forall (M M' : word -> option byte) (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges) S p s ws' wh' wn' win',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.isl_scalars OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_LENFIX OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_DISTFIX M S p s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out F M M' ->
  (forall o (w : nat), In (o, w) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.isl_layout -> (o + Z.of_nat w <= 68 \/ 96 <= o) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges F (S + o) (Z.of_nat w)) ->
  0 <= S -> S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.isl_SIZE <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 68) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits s) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 72) 4 ws' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 76) 4 wh' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 80) 4 wn' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 88) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.q_window p) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.isl_scalars OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_LENFIX OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_DISTFIX M' S p
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_wnext (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_whave (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_wsize s ws') wh') wn') win').
Proof.
  intros M M' F S p s ws' wh' wn' win' H HA DJ H0 H1 C56 C60 C64 C68 C72.
  unfold isl_scalars, isl_SIZE in *. destruct s. unfold isl_vals in *.
  cbn [fields isl_layout iset_window iset_wnext iset_whave iset_wsize] in H |- *.
  repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end.
  repeat split;
    first [ eassumption
          | eapply (cell_agree_out _ _ _ _ _ _ _ HA);
              [ apply DJ; [unfold isl_layout; cbn [In]; repeat (first [left; reflexivity | right]) | cbn; lia]
              | lia | cbn; lia | eassumption ] ].
Qed.
