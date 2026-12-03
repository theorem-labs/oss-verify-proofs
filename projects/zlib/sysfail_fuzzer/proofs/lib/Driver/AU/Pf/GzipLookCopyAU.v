(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Cells Mem PropExec MState Step ZBridge InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA StackA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookCopyDataAU GzipLookCopyTransferAU GzipLookMagicAU GzLookWalkPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookCopyFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module W:=GzLookWalkPfAU.
Module Data:=GzipLookCopyDataAU.
Local Notation image:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation frame:=112.
Definition saved:=GzipLookCopyFrameAU.saved.
Definition effects:=GzipLookCopyFrameAU.effects.
Definition result:=GzipLookCopyFrameAU.result.

Theorem call {rc:runConstT} R m p n src dst oldptr bytes old top lo hv hw pad ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    c2 c3 c4 c5 c7 (c8 c9:word) c10 link t0 t1 t2 b6 b7 t3 t4 t5 t6 fr fc ms :
  let q:=top-frame in let spill:=saved pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  Data.buffers m R p n src dst oldptr bytes old ->
  AddrAUS.img_hi<=p -> p+248<=ATOP -> ATOP<=lo -> lo<=q-4096 -> top<=2^47 ->
  RtCellsA.rt_cellsA m -> stk_shz0 image m q 4096 -> rng R (q-4096) 4096 ->
  W.glk_st_preAU p m R top lo spill ->
  rw_cells image m (p+144) [C4 (wz n)] -> rw_cells image m p [C4 (wz hv)] -> rw_cells image m (p+72) [C4 (wz hw)] ->
  GzipLookMagicAU.destination false p n c2 c3 c4 c5 c7 c8 (wz (shadow_of p+18)) c10 s11 link gp tp t0 t1 t2 b6 b7 t3 t4 t5 t6 fr fc m top ms ->
  evtF image R (result m p dst n top lo bytes old ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc) ms.
Proof.
  intros q spill data address cap page room high rt sz footprint frame0 count have mode native.
  eapply (GzipLookCopyFrameAU.call_frame R m p n src dst oldptr bytes old top lo hv hw pad ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    c2 c3 c4 c5 c7 c8 c9 c10 link t0 t1 t2 b6 b7 t3 t4 t5 t6 fr fc ms s11);first [intros;reflexivity|assumption].
Qed.
