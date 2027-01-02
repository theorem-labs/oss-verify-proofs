(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiResetU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import H_reset2U ZiReset2Rep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma is6_reqbits_cell : forall (m : mem) S p s, IS6.is6_scalars m S p s -> MemRel.cell psegsUS m (S + 64) 4 (is_reqbits s).
Proof. intros m S p s H. exact (MemRel.fields_nth Segs6u.s6u_segs m S _ _ 33 64 4%nat _ H eq_refl eq_refl). Qed.



Definition ir2_set_W (pv S : Z) : list (Z * Z) := (S + 16, S + 24) :: (S + 64, S + 72) :: ir_body_W pv S.

Lemma is6_set_ir2 : forall (m m' : mem) S pv W s h wr w e1 e2,
  IS6.is6_scalars m S (ISLayout.ISP pv W) (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (e2 <= S \/ S + 7176 <= e1) -> (pv + 112 <= S \/ S + 7176 <= pv) ->
  (forall x, 0 <= x < 2^64 -> outside ((e1, e2) :: ir2_set_W pv S) x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegsUS m' (S + 8) 4 HEAD -> MemRel.cell psegsUS m' (S + 12) 4 0 ->
  MemRel.cell psegsUS m' (S + 16) 4 wr -> MemRel.cell psegsUS m' (S + 20) 4 wr ->
  MemRel.cell psegsUS m' (S + 24) 4 0 -> MemRel.cell psegsUS m' (S + 28) 4 (-1) -> MemRel.cell psegsUS m' (S + 32) 4 32768 ->
  MemRel.cell psegsUS m' (S + 48) 8 0 -> MemRel.cell psegsUS m' (S + 56) 8 0 ->
  MemRel.cell psegsUS m' (S + 64) 4 w -> MemRel.cell psegsUS m' (S + 68) 4 w ->
  MemRel.cell psegsUS m' (S + 72) 4 0 -> MemRel.cell psegsUS m' (S + 76) 4 0 -> MemRel.cell psegsUS m' (S + 80) 4 0 ->
  MemRel.cell psegsUS m' (S + 96) 8 0 -> MemRel.cell psegsUS m' (S + 104) 4 0 ->
  MemRel.cell psegsUS m' (S + 120) 8 (ISLayout.codeptr_addr AddrUS.d_inflate__fixedtables__lenfix AddrUS.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegsUS m' (S + 128) 8 (ISLayout.codeptr_addr AddrUS.d_inflate__fixedtables__lenfix AddrUS.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegsUS m' (S + 160) 8 (S + 1384 + 4 * 0) ->
  MemRel.cell psegsUS m' (S + 7160) 4 1 -> MemRel.cell psegsUS m' (S + 7164) 4 (-1) ->
  IS6.is6_scalars m' S (ISLayout.ISP pv W) (iset_head (ir2_post s wr w) 0).
Proof.
  intros m m' S pv W s h wr w e1 e2 SC S0 S1 E PVS AG C8 C12 C16 C20 C24 C28 C32 C48 C56 C64 C68 C72 C76 C80 C96 C104
    C120 C128 C160 C7160 C7164.
  eapply is6_fupdW; [exact SC| exact S0| exact S1| intros x Hx Ho; apply AG; [unfold IS_SIZE, ISLayout.isl_SIZE in *; lia| exact Ho]|].
  unfold IS6.is6_layout, IS6.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals, ir2_set_W, ir_body_W. cbn [fupdW].
  fupdW_go ltac:(first [exact C8| exact C12| exact C16| exact C20| exact C24| exact C28| exact C32| exact C48| exact C56
                        | exact C64| exact C68| exact C72| exact C76| exact C80| exact C96| exact C104| exact C120
                        | exact C128| exact C160| exact C7160| exact C7164]).
Qed.

Lemma is6_set_ir2_f : forall (m m' : mem) S pv W s h wr w e1 e2,
  IS6.is6_scalars m S (ISLayout.ISP pv W) (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (e2 <= S \/ S + 7176 <= e1) -> (pv + 112 <= S \/ S + 7176 <= pv) ->
  (forall x, 0 <= x < 2^64 -> outside ((S + 88, S + 96) :: (e1, e2) :: ir2_set_W pv S) x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegsUS m' (S + 8) 4 HEAD -> MemRel.cell psegsUS m' (S + 12) 4 0 ->
  MemRel.cell psegsUS m' (S + 16) 4 wr -> MemRel.cell psegsUS m' (S + 20) 4 wr ->
  MemRel.cell psegsUS m' (S + 24) 4 0 -> MemRel.cell psegsUS m' (S + 28) 4 (-1) -> MemRel.cell psegsUS m' (S + 32) 4 32768 ->
  MemRel.cell psegsUS m' (S + 48) 8 0 -> MemRel.cell psegsUS m' (S + 56) 8 0 ->
  MemRel.cell psegsUS m' (S + 64) 4 w -> MemRel.cell psegsUS m' (S + 68) 4 w ->
  MemRel.cell psegsUS m' (S + 72) 4 0 -> MemRel.cell psegsUS m' (S + 76) 4 0 -> MemRel.cell psegsUS m' (S + 80) 4 0 ->
  MemRel.cell psegsUS m' (S + 88) 8 0 ->
  MemRel.cell psegsUS m' (S + 96) 8 0 -> MemRel.cell psegsUS m' (S + 104) 4 0 ->
  MemRel.cell psegsUS m' (S + 120) 8 (ISLayout.codeptr_addr AddrUS.d_inflate__fixedtables__lenfix AddrUS.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegsUS m' (S + 128) 8 (ISLayout.codeptr_addr AddrUS.d_inflate__fixedtables__lenfix AddrUS.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegsUS m' (S + 160) 8 (S + 1384 + 4 * 0) ->
  MemRel.cell psegsUS m' (S + 7160) 4 1 -> MemRel.cell psegsUS m' (S + 7164) 4 (-1) ->
  IS6.is6_scalars m' S (ISLayout.ISP pv 0) (iset_head (ir2_post (ir2_free_st s) wr w) 0).
Proof.
  intros m m' S pv W s h wr w e1 e2 SC S0 S1 E PVS AG C8 C12 C16 C20 C24 C28 C32 C48 C56 C64 C68 C72 C76 C80 C88 C96 C104
    C120 C128 C160 C7160 C7164.
  unfold IS6.is6_scalars, Segs6u.s6u_segs in *. unfold IS_SIZE, ISLayout.isl_SIZE in S1.
  eapply (fields_fupdW m m' _ S _ _ _ 7176 SC IS6.is6_layout_within); [intros x Hx Ho; apply AG; [lia| exact Ho]| | exact S0| exact S1].
  unfold IS6.is6_layout, IS6.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals, ir2_set_W, ir_body_W. cbn [fupdW].
  fupdW_go ltac:(first [exact C8| exact C12| exact C16| exact C20| exact C24| exact C28| exact C32| exact C48| exact C56
                        | exact C64| exact C68| exact C72| exact C76| exact C80| exact C88| exact C96| exact C104| exact C120
                        | exact C128| exact C160| exact C7160| exact C7164]).
Qed.
