(*                              SITE THEME FILE LibRepDef2_r2 (        R3,    ,    ,    ,    ;       's word of         one new
   theme file, names as written,        owns the proofs at the concrete librepP): three K_DEF slot facts that the 11-15 arm-4
   proof took from the concrete LibRepP.librepP and that no published theme file holds (LibRepDef_r2, LibRepMsg_r2,
   LibRepCurDef_r2, LibRepCur_r2, LibRepGz_r2, LibRepWin_r2 checked at       ). Stated generically over the FREE librep, named
   after their role. 11-15 sources (w2 D17b/DP/Sp/P_dparams.v, plain text of the graded package file, Section Arm4O):
   - LR_DEF_HN_SET : lrx_set_n4 (l.357-362; used l.713 with A_deffU.dho_set_used for the def_hdr_ok step) at n' = n | DEF_USED:
     the arm's inlined dsl_hset (r2 arm 4: target_run+0x14c4 .. +0x2584; dsl.c fa6ddf48 l.908) re-files the slot's n with
     DEF_USED set, and the representation does not see it. Premises as lrx_set_n4's (the heap and the block table's NoDup).
   - LR_DEF_BLK : LibRepP.lux_slot_blk (l.829-830): a represented K_DEF stream has the block fact ZdRdiBlkDefU.dsk_blk (arm 4's
     model: the patch-D2 and patch-C1 guards are false by ZdRdiBlkDefU.lf2_d2_false / symlo_c1_false, l.831-832).
   - LR_DEF_MSG : the K_DEF twin of LibRepMsg_r2.LR_INF_MSG (         's text with K_INF -> K_DEF, ZO_inf z st -> ZO_def z ds):
     11-15 SREP_DEF_ZS_P's msg cell and the slot word's 8-alignment (l.1150-1151, from PA_defslotO.def_slot_lowO and
     ZRepP.zsrep), the premises of note_msg_siteO_r2 at a deflate slot. The message map is note_msg_siteO_r2.zmsgP_r2.
   Use as Section Hypotheses  LR_DEF_HN_SET : LR_DEF_HN_SET_stmt librep,  LR_DEF_BLK : LR_DEF_BLK_stmt librep,
   LR_DEF_MSG : LR_DEF_MSG_stmt librep.  Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef2_r2. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.   (* dsk_blk; image free, built *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.   (* def_slot_set *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require note_msg_siteO_r2.   (* zmsgP_r2, qualified only; LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

Section LibRepDef2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.

  (** setting DEF_USED in a K_DEF slot's n is invisible to the representation (11-15 lrx_set_n4 at n' = n | DEF_USED) *)
  Definition LR_DEF_HN_SET_stmt : Prop :=
    forall m d ps LA LBL (slot : N) z ds n (s : PState) (LB : list block), librep m d ps LA LBL ->
      RHEAP s (LB ++ LA ++ LBL) m -> List.NoDup (map fst (d_blocks d)) -> (slot < 16)%N ->
      nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
      librep m (def_slot_set d slot z ds (Z.lor n DEF_USED)) ps LA LBL.

  (** a represented K_DEF stream has the block fact (11-15 LibRepP.lux_slot_blk) *)
  Definition LR_DEF_BLK_stmt : Prop :=
    forall m d ps LA LBL (slot : N) z ds, librep m d ps LA LBL -> (slot < 16)%N ->
      h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) -> ZdRdiBlkDefU.dsk_blk ds.

  (** a K_DEF slot's stream: its msg cell holds the table address of the model's message id, and the slot's z_stream word
      is 8-aligned (the K_DEF twin of LibRepMsg_r2.LR_INF_MSG) *)
  Definition LR_DEF_MSG_stmt : Prop :=
    forall (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) (i : N) (z : zstrm) (ds : deflate_state) (hn : Z),
      librep m d ps LA LBL -> (i < 16)%N ->
      nthN i (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
      exists ma, note_msg_siteO_r2.zmsgP_r2 (zs_msg z) = Some ma
                 /\ rw_cells psegs m (nthN i ps 0 + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]
                 /\ nthN i ps 0 mod 8 = 0.
End LibRepDef2.
