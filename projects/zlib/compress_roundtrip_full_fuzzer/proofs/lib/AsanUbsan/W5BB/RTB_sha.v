(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5BB/RTB_sha.v from live W5AB/RTB_sha.v, md5                                  *)
(* g-residue (          ):       's ART_sha at the product runtime RTB.  NEW.
   sha_consts (RtM2ShB, asan r11) = the shadow-offset GOT cell and its value, the use-after-return flag through its GOT
   cell, and the three plan tables' addressability.  The first two come from ART_A's consts_rep.client_consts (the same
   addresses: rtb_got_shadow = g_GOT_shadow_offset_cell =        , rtb_shadow_dyn =        , rta_flag_got =
   g_GOT_detect_uar =        , the flag at        ).  The tables' 20-byte addressability is NOT in the carried
   static_acc (CS_ACC lists (       , 12), (       , 16) and nothing at        ): it stays a NAMED premise, a carry
   item for              (CS_ACC / ACC_LITS re-measured against the round trip's image). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.SysStep ubsan_halts.Lib.Frame
  ubsan_halts.Lib.Exec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB
  AsanUbsan.ZL2W.UB_run_end AsanUbsan.ZL2W.RtM2ShB.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.

Theorem ART_sha_RTB :
  (forall (B : rts RTB) (m : mem), ART RTB B m -> RtM2ShB.sha_tables m) ->
  forall (B : rts RTB) (m : mem), ART RTB B m -> RtM2ShB.sha_consts m.
Proof.
  intros TBL B m HB. pose proof HB as ((_ & CR & _) & _).
  destruct CR as (_ & _ & _ & _ & _ & _ & CC & _).
  destruct CC as (C1 & C2 & C3 & C4).
  unfold RtM2ShB.sha_consts. split; [| split; [| exact (TBL B m HB)]].
  - unfold UB_rt_cur.rtb_shadow_cells. split; [exact C1| exact C2].
  - exists g_detect_stack_use_after_return. split; [exact C3|]. split; [exact C4|].
    unfold RtM2ShB.rta_img_lo, RtM2ShB.rta_img_hi, g_detect_stack_use_after_return. lia.
Qed.
