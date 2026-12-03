(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/colorfill_fuzzer/proofs/lib/K5/A08/I_pcmsg2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 13 of its 46 lines of code are new or changed and 226 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_ubsan_halts_any_exit/GzFPB/A/I_pcmsg2.v of this fuzz target, with its module paths changed; 2 of its 46 lines of code are new or changed and 2 lines of the source are left out. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import ImageA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P Require Import Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import R_small R_m2s R_thread I_consts I_qck X_atexit D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import I_pck I_pcrr I_pcbits I_pcseg I_pchead I_pcdint I_pcdstr I_pcfmt I_pcdzu
  I_pcmsg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Lemma bytes_at_sub : forall m A (bs : list byte) i k, bytes_at bsegs m A bs -> (i + k <= length bs)%nat ->
  bytes_at bsegs m (A + Z.of_nat i) (firstn k (skipn i bs)).
Proof.
  intros m A bs i k H Hik. rewrite <- (firstn_skipn i bs) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite firstn_length, Nat.min_l in H by lia.
  rewrite <- (firstn_skipn k (skipn i bs)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.

Definition MSG_PRE : list Z := [37; 115; 58; 37; 122; 117; 58; 32].
Definition FMA (t1 : list Z) : list Z := MSG_PRE ++ t1 ++ [37; 115].


Definition FMB (t1 t2 : list Z) : list Z := MSG_PRE ++ t1 ++ [37; 115] ++ t2 ++ [37; 115].


Section WithRIP.
Hypothesis RIP : rip_stmt.


Local Ltac tr_below B MU := apply (bytes_at_agree bsegs _ _ _ _ B); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx;
  cbn [outside]; rewrite ?length_zb8, ?length_app in Hx; cbn [length zb8 map] in Hx; lia.


Local Ltac str_facts m MU SLOT CSS CHKS PCX SLOT1 CS1 CHK1 PCX1 :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SLOT1 : ro_cells bsegs mm _ _) by
      (apply (ro_cells_agree bsegs m mm _ _ SLOT); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside cells_size csize Nat.add] in *; lia);
    assert (CS1 : cstr_at mm _ _) by
      (apply (cstr_agree m mm _ _ CSS); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside]; lia);
    assert (CHK1 : chk_ok mm _ _) by
      (eapply chk_ok_agree; [exact CHKS | lia | lia | apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside]; unfold SHB in *; lia]);
    assert (PCX1 : pctx mm) by
      (apply (pctx_munch _ m mm PCX MU); [assumption| intros ?x ?Hx; unfold in_PCR in Hx; cbn [outside]; lia]) end.



End WithRIP.
