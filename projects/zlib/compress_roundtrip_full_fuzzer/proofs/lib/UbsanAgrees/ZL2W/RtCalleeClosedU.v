(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (date -u read          ), r1 (          s1, plan of record (a): route E leaves the UBSan
   row's cone): r0 (      ,         ) minus its last route E Require, W5U/U/Zg_updwinS, and the two stack-destination
   alternatives updwin_have_gS / updwin_ret_block_gS in INFL0's discharge list; the general inflate_okG0 never asks for
   them. Edit table                                               *)
(* zlib 1.4 (                  , DEV draft r0;                       ;           s1): plain 1.4 RtCalleeClosed's c2fam
   delta at U: uncompress2 through the wrapper walk (W5U/U/Zc_uncompress2W.uncompress2w_proof), one general INFL0
   (inflate_stmtG0 from the derived W5U/U/Zg_inflate_okG0;                 route (E) leaves the cone), UW0 / CU0 gone,
   CSTKU = ZC_U2W_STACK, 1.4's saturating compressBound. Needs the U bridges at 1.4 (RtCalleeBr2U's br5 over the
   wrapper statement;               ). *)
(** * W5U.U.RtCalleeClosedU - the U twin (UBSan round-trip image RtImageU) of plain live                       (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(* unit-d            (          s1 (a): the compress2 / uncompress2 / compressBound family into live, its premises
   discharged): the three callee contracts of           's RtM2Defs r5 (        ) CLOSED at the round trip's model
   instance (RtMSpec.rzc_spec cu u2win) and RtEnvLX r3:
     rt_compress2_closed   : rt_compress2_spec
     rt_uncompress2_closed : rt_uncompress2_spec (every destLen, 0 included)
     rt_bound_closed       : rt_bound_spec
   from W5P's walks of the round-trip image (Zlib_closed, Zc_compress2, Zc_uncompress2, Zc_uncompress2_0, Z_cboundR)
   through the bridges (RtCalleeBr, RtCalleeBr2), with the model's compress2 / uncompress2 arms equal to rzc_spec's by
   conversion and its compressBound W5P's (zb_eq_inst, ZRepro's agreement).
   Named premises left:               's model equalities (c2_eq of D5Compress2.rt_compress2; u2win_eq / cu_eq at
   destLen > 0, u2win_eq0 / cu_eq0 at destLen = 0) and the instance's two stack budgets (cstk). *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZApiC
  ubsan_halts.Spec.ZHarnessC ubsan_halts.Spec.ZInstC ubsan_halts.Spec.Target ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZApiInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RF_malloc_spec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RF_free_spec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zc_ifaceR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zc_compress2R.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zc_uncompress2R.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5U.U.Zc_uncompress2W.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_zlib_iface0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_inflate_okG0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_inffast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_updwin.
(* r1: no W5U/U/Zg_updwinS (route E's stack-destination updatewindow facts): the general inflate_okG0 takes updwin_have_stmt / updwin_ret_block_stmt, closed by Zg_updwin's updwin_have_g / updwin_ret_block_g *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_closed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_itab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_infl_arms_have.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zlib_closedR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Z_cboundR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMProg Core.ZL2.D5Compress2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtEnvLXU Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtCalleeBrU Core.ZL2W.RtMsim Ubsan.ZL2W.RtCalleeRefU
  Ubsan.ZL2W.RtC2ArmU Ubsan.ZL2W.RtU2ArmU Ubsan.ZL2W.RtCalleeBr2U.
Open Scope Z_scope.
Local Transparent the_zapi the_zapiC.

Section Closed.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Variable cstk : rt_callee -> Z.
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.rzc_spec cu u2win).

(**               's model equalities (named) *)
Hypothesis C2EQ : c2_eq rt_compress2.
Hypothesis UW : u2win_eq u2win.
Hypothesis CU : cu_eq cu.
(** the instance's stack budgets (named) *)
Hypothesis CSTK : cstk RCCompress2 = ZC_WRAP_STACK.
Hypothesis CSTKU : cstk RCUncompress2 = ZC_U2W_STACK.

(** the model's compressBound is W5P's on the harness's sizes *)
Lemma zb_eq_inst : zb_eq z.
Proof.
  intros n Hn.
  change (zc_bound z n) with (rt_cbound n). unfold rt_cbound. rewrite ZRepro.zr_compress_bound_agrees.
  change (ZApiC.zc_bound the_zapiC n) with (ZApiC.zc_bound
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZApiInstC.zinstC n).
  cbn [ZApiC.zc_bound OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZApiInstC.zinstC].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.compressBound_m,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.sat_bound64.
  rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 12) with 4096. change (2 ^ 14) with 16384. change (2 ^ 25) with 33554432.
  assert (A : 0 <= n / 4096 <= 65536) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  assert (B : 0 <= n / 16384 <= 16384) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  assert (C : 0 <= n / 33554432 <= 8) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  rewrite !OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.wrap64_id by lia.
  (* zlib 1.4: compressBound saturates; on this range the sum is at least n, so it does not *)
  match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end; [lia| reflexivity].
Qed.

Theorem rt_compress2_closed : rt_compress2_spec z raddr rt_env rt_frame rt_client cstk.
Proof.
  assert (C2REF : c2_refines z).
  { apply c2_refines_of_msim. intros data bound level LV DL EB SF.
    exact (c2_arm_msim rt_compress2 C2EQ data bound level LV DL EB SF). }
  apply rt_compress2_br;
    first [ exact RHEAP_blocks_nodup_proof | exact RHEAP_blocks_disjoint_proof | exact RHEAP_block_range_proof
          | exact (compress2_proof zR zlib_closedR RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof
                     RHEAP_blocks_disjoint_proof)
          | exact zb_eq_inst | assumption ].
Qed.

Theorem rt_bound_closed : rt_bound_spec z raddr rt_env rt_frame cstk.
Proof. apply rt_bound_br; first [ exact compressBound_proofR | exact zb_eq_inst ]. Qed.

Theorem rt_uncompress2_closed : rt_uncompress2_spec z raddr rt_env rt_frame rt_client cstk.
Proof.
  assert (U2REF : u2_refines2 z).
  { apply u2_refines2_of_msim. intros cb n DL CL CF. exact (u2_arm_msim cu u2win UW CU cb n DL CL CF). }
  assert (INFL0 : inflate_stmtG0 zR).
  { eapply inflate_okG0;
      first [ exact rmalloc_spec | exact RHEAP_frame_proof | exact RHEAP_block_range_proof | exact RHEAP_blocks_nodup_proof
            | exact RHEAP_blocks_disjoint_proof | exact inflate_fast_proof | exact adler32_g | exact updwin_have_g
            | exact updwin_ret_block_g
              | exact (arms_okg_of 0 ltac:(lia) inflate_table_proof inflate_fast_g adler32_g) | reflexivity ]. }
  apply (rt_uncompress2_br5 z cstk);
    first [ exact RHEAP_blocks_nodup_proof | exact RHEAP_blocks_disjoint_proof | exact RHEAP_block_range_proof
          | exact (Zc_uncompress2W.uncompress2w_proof zR zlib_closedR INFL0 RHEAP_frame_proof RHEAP_block_range_proof
                     RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof)
          | assumption ].
Qed.

End Closed.
