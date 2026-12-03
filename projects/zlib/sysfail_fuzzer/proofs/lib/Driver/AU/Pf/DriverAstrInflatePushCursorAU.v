(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushCursorSetupA InflatePushCursorFrameA
  InflatePushStreamReadyA DriverAstrRepAU DriverAstrImageAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import ListNotations.
Local Open Scope Z_scope.
Module Setup := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorSetupA.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Definition writes := Setup.writes.

Theorem effects {rc:runConstT} :
  ltac:(let T:=type of (@Setup.effects rc) in
        let U:=eval pattern OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA in T in
        lazymatch U with ?body _ => exact (body DriverAstrRepAU.rep) end).
Proof.
  intros resv F FB sv R d s m c slot hn z ist pv inp outp hw input cap ceiling fs ctx strong.
  apply DriverAstrRepAU.cells in strong as [ordinary _].
  exact (Setup.effects resv F FB sv R d s m c slot hn z ist pv inp outp hw input cap ceiling fs ctx ordinary).
Qed.

Theorem restore {rc:runConstT} :
  ltac:(let T:=type of (@Setup.restore rc) in
        let U:=eval pattern OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA in T in
        lazymatch U with ?body _ => exact (body DriverAstrRepAU.rep) end).
Proof.
  intros resv F FB sv R d s m mx c slot hn z ist pv inp outp hw input cap ceiling
    ctx strong valid selected buffers limit changes mono memory in_pair out_pair.
  apply DriverAstrRepAU.cells in strong as [ordinary string].
  destruct (Setup.restore resv F FB sv R d s m mx c slot hn z ist pv inp outp hw input cap ceiling
    ctx ordinary valid selected buffers limit changes mono memory in_pair out_pair) as (after & other).
  split;[|exact other]. apply DriverAstrRepAU.cells. split;[exact after|].
  destruct ordinary as (la & lbl & err & _ & _ & _ & _ & scratch & heap & (ha & library) & _).
  destruct selected as (_ & _ & small & _ & handle & pointer).
  destruct buffers as (ip & _ & _ & _ & _ & in_cell & _ & size & _).
  pose proof ctx as (context & top & _). pose proof context as (_ & floor & space & _).
  unfold ARM_STACK_A in space. unfold SAU_DS_FRAME in top.
  destruct (InflatePushStreamReadyA.from_driver (arm_ctxA F FB) R d s m c la lbl ha slot z ist hn pv inp
    (zlength input) (ac_lo F) (wz (ac_s1 F)) heap library ltac:(lia) small handle pointer scratch in_cell ltac:(lia) size)
    as (_ & _ & (b & member & base & _) & _).
  rewrite <-app_assoc in member.
  destruct (Heap.blkA_range AI _ _ _ (arm_ctxA F FB) la lbl m b heap member) as (bounds & _).
  pose proof (proj1 (Block.ablk_lin _ _ bounds)) as low. unfold Block.AIMG_HI in low.
  eapply DriverAstrImageAU.preserved;[exact changes|exact mono| |exact string].
  unfold Setup.writes,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.writes.
  cbn [app disjoint_from].
  pose proof (@ATOP_lo rc). unfold ATOP_MIN in *. intuition lia.
Qed.
