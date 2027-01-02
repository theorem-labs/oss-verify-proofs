(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR twin (       ,           ;           s1 (a)):                    MERGE3 from                                md5                                 , A_D                                md5                                 , A_R                                md5                                  *)
(*                    (          s1; unit-d's hdr17 list row 16): NEW. The B form of A's W5AD/AI/Zg_infl_loop_closedA
   (4ac0143f), the same section with the A modules read at B (W5A.A -> W5B.A, W5AD.AI -> W5BR.AI): the B inflate loop
   (W5BC.AI.Zg_infl_loopLA, invariant LINV) closed at every flush 0..6 under the runtime contracts, by
   W5BC.AI.Zg_infl_arms_haveA.inf_loopL_fl with the arm cores closed as A closes them.
   The header arms stay Section hypotheses here, exactly as in A: A's consumer, W5AD/AI/Zg_zlib_infl_closed_flA, takes
   them from hdr_arms_okA (destruct HDR) and passes them in this order, so the B port of that top does the same with
   W5BC.AI.Zg_infl_hdr_okA.hdr_arms_okA (row 15).  This text does not Require the header walks. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_zriA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_itabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_adler32_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_adler32A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_storedA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_arms_haveA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_arms_codeA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_codelensA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_copyA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_inffastA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_headA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_loopLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateFast ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_ifaceVF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.  (* kit at zero:
  stack_malloc_contractVF *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithRT.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis RCV : rt_contractsV RT.
Hypothesis RCI : rt_contractsVI RT.

Let AF : art_facts RT := rcv_facts RT RCV.
Let INFFAST : inflate_fast_specA RT := inflate_fast_proofA RT AF.
(** kit at zero: inflate_table's frame by the credit-free contract, a named premise as in A *)
Hypothesis SMF2 :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_ifaceVF.stack_malloc_contractVF RT 2.
Let ITAB : inflate_table_cpsA RT := inflate_table_proofA RT AF SMF2 (rcv_asan_memset RT RCV).

(** HEAD's gzip branch and the header arms, in A's order (the top passes them from hdr_arms_okA) *)
Hypothesis HGZ : headA_gz_stmt RT.
Hypothesis Z_FLAGS : forall fl, arm_stmtzA RT fl FLAGS PC_FLAGS arm_FLAGS.
Hypothesis Z_TIME : forall fl, arm_stmtzA RT fl TIME PC_TIME arm_TIME.
Hypothesis Z_OS : forall fl, arm_stmtzA RT fl OS PC_OS arm_OS.
Hypothesis Z_EXLEN : forall fl, arm_stmtzA RT fl EXLEN PC_EXLEN arm_EXLEN.
Hypothesis Z_EXTRA : forall fl, arm_stmtzA RT fl EXTRA PC_EXTRA arm_EXTRA.
Hypothesis Z_NAME : forall fl, arm_stmtzA RT fl NAME PC_NAME arm_NAME.
Hypothesis Z_COMMENT : forall fl, arm_stmtzA RT fl COMMENT PC_COMMENT arm_COMMENT.
Hypothesis Z_HCRC : forall fl, arm_stmtzA RT fl HCRC PC_HCRC arm_HCRC.
Hypothesis Z_BAD : forall fl, arm_stmtzA RT fl BAD PC_BAD arm_BAD.
Hypothesis O_HEAD : forall fl, arm_stmt0A RT fl HEAD PC_HEAD (arm_HEAD ivar_ref).
Hypothesis O_BAD : forall fl, arm_stmt0A RT fl BAD PC_BAD arm_BAD.

Definition inf_loopL_closed (fl : Z) (RFL : 0 <= fl <= 6) : loopL_okA RT fl :=
  inf_loopL_fl RT AF ITAB adler32_gA fl RFL
    (codelensG_core RT AF fl RFL ITAB (lenG__coreC RT AF INFFAST)) (copy_coreG_ok RT AF (rcv_asan_memcpy RT RCV) fl)
    (aG_LEN__ok RT AF INFFAST fl) (aG_LEN_ok RT AF INFFAST fl) (aG_LENEXT_ok RT AF fl)
    (aG_DIST_ok RT AF fl) (aG_DISTEXT_ok RT AF fl) (aG_MATCH_ok RT AF fl)
    HGZ (Z_FLAGS fl) (Z_TIME fl) (Z_OS fl) (Z_EXLEN fl) (Z_EXTRA fl) (Z_NAME fl) (Z_COMMENT fl) (Z_HCRC fl) (Z_BAD fl)
    (O_HEAD fl) (O_BAD fl).
End WithRT.
