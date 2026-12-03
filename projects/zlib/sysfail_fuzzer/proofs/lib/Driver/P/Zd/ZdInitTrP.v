(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec CatSim StoreOk Frame Hoare RefMemcpyLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require Import RegsFull BridgeKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg U2Kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout MemRel BitsLib SymEx2Tac SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Segs6p TreesApi6p TrInit6p TrFlushBits6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import ZdBrP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitRstP.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module OS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StoreOk.
Module OH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Hoare.

#[local] Abbreviation mem := (word -> option byte).

Lemma tr_init_evtI : forall (F : bvmap 5 word) (fc : bv 32) (m : mem) S p ds PBL
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  arr_len (ds_pending_buf ds) = PBL ->
  ZdInitRstP.ds6u_scalarsI m S p ds -> DS6p.ds6p_arrays m S ds -> tree_lens ds -> DS6p.ds6p_pendA m p ds ->
  wr_at psegsS m S 5968 -> wr_at psegsS m (DSLayout.p_pending_buf p) PBL ->
  ((0 < S /\ S + 5968 <= AddrPS.img_lo) \/ AddrPS.img_hi <= S) -> S + 5968 <= 2^47 -> S mod 8 = 0 ->
  ((0 < DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + PBL <= AddrPS.img_lo)
   \/ AddrPS.img_hi <= DSLayout.p_pending_buf p) -> DSLayout.p_pending_buf p + PBL <= 2^47 ->
  (S + 5968 <= DSLayout.p_pending_buf p \/ DSLayout.p_pending_buf p + PBL <= S) ->
  0 < DSLayout.p_window p -> 0 < DSLayout.p_strm p -> DSLayout.p_strm p mod 8 = 0 ->
  mem_inv psegsS m -> OH.ret_ok x1 -> x10 = Z_to_bv 64 S ->
  evt psegsS (fun ms' => exists (y10 y11 y12 y13 y14 y15 y16 y17 : word) (m' : mem),
      ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               F x1 fc None m' (seg_rom psegsS)
      /\ munch [(S, S + 5968); (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + PBL)] m m'
      /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ OS.mem_grows m m'
      /\ DS6p.ds6p_scalars m' S p (tr_init ds) /\ DS6p.ds6p_arrays m' S (tr_init ds) /\ tree_lens (tr_init ds)
      /\ DS6p.ds6p_pendA m' p (tr_init ds) /\ arr_len (ds_pending_buf (tr_init ds)) = PBL)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f__tr_init) fc None m (seg_rom psegsS)).
Proof.
  intros F fc m S p ds PBL x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    EL SC AR TL PB WS WB IS SH S8 IP PH DJ PW PS PS8 MI RET E10.
  subst PBL x10.
  set (R0 := mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 S) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  assert (HB : BitsLib.BRH (brF S (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))) S p (arr_len (ds_pending_buf ds)))
    by (apply brh_of; unfold DSLayout.dsl_SIZE; lia).
  assert (HS : MemRel.sub_franges (brF S (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))) S DSLayout.dsl_SIZE)
    by (apply MemRel.sub_franges_here; unfold DSLayout.dsl_SIZE; lia).
  assert (BRI : TrInit6p.BRi6p (brF S (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))) m S p
                  (arr_len (ds_pending_buf ds)) m ds).
  { split; [exact SC|]. split; [exact AR|]. split; [exact TL|]. split; [exact PB|]. split; [reflexivity|].
    split; [apply MemRel.agree_out_refl|].
    split; [apply mapped_of_wr; [exact WS | exact IS]|]. split; [apply mapped_of_wr; [exact WB | exact IP]|].
    intros x Hx. exact Hx. }

  destruct (@TrInit6p.tr_init_run6p_ok (OP.mkFP F fc) _ m m S p _ ds x1 R0 HB HS RET BRI eq_refl eq_refl)
    as (R' & m' & RUN & BR' & KEEP).
  eapply (evt_of_msteps_mkR psegsS _ R0 F _ _ fc m m' (seg_rom psegsS) R'); [apply rfull_mkR | exact RUN |].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. subst R0. apply keep_ti_mkR in KEEP.
  destruct KEEP as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
  destruct (du_of_br m m' S p ds (tr_init ds) BR' IS IP MI) as (MU & G & WM & MI' & SC' & AR' & TL' & PB' & LEN').
  exists y10, y11, y12, y13, y14, y15, y16, y17, m'.
  split; [reflexivity|]. unfold DS6p.ds6p_SIZE in MU.
  repeat match goal with |- _ /\ _ => split end; assumption.
Qed.
