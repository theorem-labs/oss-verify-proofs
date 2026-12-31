(* SPDX-License-Identifier: MIT *)
(** * ck/AsanWalkADRV: the ASan walk statement W5 from the driver's walk

    [asan_walk_adrv] is [ARouteW.asan_walk_stmt], from [AsanModelOK.asan_walk_of_adrv] and
    [PAMain_closedI.adrv_closedI].

    No axiom, no parameter, no unfinished proof. *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require ARouteW.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require C7.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require AsanHandoff_Main.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts Bf ::= pose
  proof C7_2.I_read.BND_ok as Bf; unfold C7_2.I_read.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in Bf.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Theorem asan_walk_adrv : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.ARouteW.asan_walk_stmt.
Proof. exact (C7.AsanModelOK.asan_walk_of_adrv (fun rc => @AsanHandoff_Main.PAMain_closedI.adrv_closedI rc)). Qed.
