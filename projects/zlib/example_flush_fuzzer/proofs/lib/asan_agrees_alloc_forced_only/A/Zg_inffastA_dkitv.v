(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/ubsan_halts_any_exit/U9Startup4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_c_tab Zg_infl_defs Zg_infl_iface Zg_inffast_defs Zg_inffast_exit Zg_inffast_copy Zg_inffast_win.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Zg_infl_defsA Zg_infl_ifaceA Zg_inffastA_defs.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_inffastA_dkit Zg_inffastA_pro.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).

Section RTV.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma FSTATv_munch : forall v504 X Σ s r (m m' : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> FSTATv v504 X s r m -> munch (ffWbA X) m m' -> wmono asegs m m' -> FSTATv v504 X s r m'.
Proof.
  intros v504 X Σ s r m m' XO HSg HA (FRK & SAV & FAK & STK & Gl & Gw) MU WM.
  pose proof (ix_fr_apart RT AF X Σ m XO HSg HA) as (FA1 & FA2 & FA3 & FA4). ix_open XO.
  destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). destruct XLay as (S0 & S8 & SLO & STOP & SA & _). unfold OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P.Z_drep.apart in SA.
  destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _). pose proof (FA3 q l INq) as FA3q. pose proof (FA4 q l INq) as FA4q. clear FA3 FA4.
  pose proof (shad_range (ix_Fr X) ltac:(lia)) as SRF. unfold SHB, K_HIGH_SHADOW_hi in SRF.
  unfold ffWbA, ff_spA in MU. unfold FSTATv.
  split.
  { destruct FRK as (r0 & j0 & j112 & j512 & j520 & EQS & FRK). exists r0, j0, j112, j512, j520. split; [exact EQS|].
    eapply rw_cells_transport; [exact FRK| exact MU| exact WM|]. unfold iframe_cells, islots.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ app length disjoint_from]. repeat split; try exact I; lia. }
  split; [eapply isaved_munch; [exact SAV| exact MU| exact WM| intros lo hi [E|[E|[E|[E|[]]]]]; injection E as <- <-; left; lia| lia]|].
  split.
  { eapply ifake_munch; [exact FAK| exact MU| exact WM|]. destruct XFr as (F0 & F32 & FLO & _ & FAs & FS & _). unfold OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P.Z_drep.apart in FAs, FS.
    intros lo hi [E|[E|[E|[E|[]]]]]; injection E as <- <-; split; lia. }
  split; [eapply stk_transport_disjoint; [exact STK| exact MU| exact WM| unfold ff_spA; cbn [disjoint_from]; lia]|].
  clear FA1 FA2 FA3q FA4q XFr SRF FRK SAV FAK STK INq Q1 Q2. zhide.
  itr_groupsA MU WM. split; [exact Gl| exact Gw].
Qed.
End RTV.
