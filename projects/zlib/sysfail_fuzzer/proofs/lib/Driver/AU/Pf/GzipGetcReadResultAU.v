(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AFakeOkAU GzReadSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcReadAU GzipPrintfNestedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Fk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Local Notation marker z := (C1 (Z_to_bv 8 z)).
Local Notation fake f := (B.mkABlock (B.ABFake 0) f 64).
Local Open Scope Z_scope.
Section Refill.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Theorem run R Q (fr:bvmap 5 word) (fc:bv 32) m L st blocks fb p bytes
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) :
  let regs a0 v1:=mkR ra sp gp tp t0 t1 t2 s0 s1 a0 v1 a2 a3 a4 a5 a6 a7
    s2 (wz p) (wz (fb+32)) (wz fb) (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6 in
  heap L R st (fake fb::blocks) m ->
  rw_cells image m (shadow_of fb) (map (fun z=>marker z) [241;241;241;241;1;243;243;243]) ->
  GzReadSAU.buf_bytesA (fb+32) bytes m -> Z.of_nat (length bytes)<=1 -> Forall (fun b=>0<=b<256) bytes ->
  (forall scratch,evtF image R Q (MS (regs (wz (hd (-1) bytes)) scratch) fr (pc 0x264) fc None m (seg_rom image))) ->
  evtF image R Q (MS (regs (wz (Z.of_nat (length bytes))) a1) fr (pc 0x244) fc None m (seg_rom image)).
Proof.
  intros regs hp shadow data count values next. pose proof hp as native.
  rewrite AInstanceFSAU.AI_SA_E in native.
  pose proof (proj1 (AFakeOkAU.afake_factsAU _ _ _ _ _ _ native)) as ranges.
  destruct native as (_ & _ & _ & active).
  destruct (Fk.afake_lb _ _ _ 0 fb 64 active (or_introl eq_refl)) as (_ & _ & _ & align & beg & last & geo & _).
  pose proof (B.ablk_lin _ _ geo) as (_ & pos & _ & high).
  destruct (GzipPrintfNestedAU.fake_ranges L R fb ltac:(lia) last ranges) as (data_rng & shadow_rng).
  assert (eq:shadow_of (fb+32)=shadow_of fb+4) by (unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  pose proof (rw_cells_bytes_at image m _ _ shadow) as stripe.
  pose proof (bytes_at_ov_read image m _ _ 4 1 stripe ltac:(reflexivity || cbn;lia)) as selected.
  change (ov_read_bytes image m (wa (shadow_of fb+4)) 1=Some [Z_to_bv 8 1]) in selected.
  unfold regs in *.
  eapply GzipGetcReadAU.read_count with (count:=Z.of_nat (length bytes));[lia| |].
  - intros empty. destruct bytes as [|b rest];[apply next|cbn [length] in empty;lia].
  - intros nonempty. destruct bytes as [|b rest];[contradiction|]. destruct rest as [|other rest];[|cbn [length] in count;lia].
    inversion values as [|? ? small _];subst. change (rw_cells image m (fb+32) [CB 1 [Z_to_bv 8 b]]) in data.
    eapply GzipGetcReadAU.byte_result with (addr:=fb+32) (marker:=1) (b:=Z_to_bv 8 b).
    + lia.
    + lia.
    + right;Z.div_mod_to_equations;lia.
    + eapply Stdio_pure.rw_cells_recast;[exact data|cbn;tauto|reflexivity|reflexivity].
    + now rewrite eq.
    + eapply rng_sub;[exact data_rng|lia|lia].
    + rewrite eq. eapply rng_sub;[exact shadow_rng|lia|lia].
    + intros scratch;rewrite unsigned_lit8 by lia;apply next.
Qed.
End Refill.
