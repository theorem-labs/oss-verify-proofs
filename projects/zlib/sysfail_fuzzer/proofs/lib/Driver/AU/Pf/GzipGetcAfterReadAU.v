(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadFuel GzRdSFuel GzErrorS StrError ZHooksS GzBoundS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAU GzReadSAUW2 GzCallAU GzCallInstSAU GzWriteSAU GzRepsCAU GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcNestedAU GzipGetcScratchAU GzipGetcHeadAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Contracts := GzReadSAUW2.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation fake f := (B.mkABlock (B.ABFake 0) f 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).
Local Notation thread := (wz C.gzc_RATPA).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation blocks := GzCallAU.gz_blocksA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharPrivateFrameAU WriterHandleAU GzipPrintfNestedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstFkSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface FsKit ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
Module Private := CharPrivateFrameAU.
Local Notation sh := ShadowA.shadow_of.
Local Notation marker z := (C1 (Z_to_bv 8 z)).
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcReadTraceAU GzipGetcReadResultAU
  GzipGetcCallFrameAU GzipGetcUnwindAU GzipGetcFramePostAU.
Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Theorem run outer_depth child_depth ticks L R R' m first now st st' d d' lb lib lib' fk lo bound fb p g g' bytes
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc fc':bv 32) (Q:machine_state->Prop) :
  let top:=bv_unsigned sp in let q:=32*((top-96)/32) in let ret:=pc 0x244 in
  4224<=outer_depth -> 0<child_depth<=outer_depth-112 -> GzReadPW2.GZREAD_TICKS_W<=ticks ->
  pre outer_depth ticks L R m st d lb lib fk ra sp tp fc lo bound -> pin m tp -> handle m d lib p g ->
  GzipGetcHeadAU.ready L R m first (ModelA.psa_m st) (blocks lb lib fk) top lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
  post child_depth (wz q) tp L R lb lib (fake fb::fk) (fun a=>fp d lib p g a \/ GzReadP.in_buf (fb+32) 1 a)
      lo first st' d' now lib' fc' bound R' ->
  GzStateBlkA.gz_in_heapA (table d' lib') g' lib' -> Contracts.rd_hpostW2A gd gi snd p (bytes,g') now (table d' lib') ->
  GzReadRun.gz_rdWB g' -> GzReadSAU.buf_bytesA (fb+32) bytes now ->
  Z.of_nat (length bytes)<=1 -> Forall (fun b=>0<=b<256) bytes ->
  (forall mf, post outer_depth sp tp L R lb lib fk (fp d lib p g) lo m st' d' mf lib' fc' bound R' ->
     handle mf d' lib' p g' ->
     Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (hd (-1) bytes)) (wz (AFake_iface.fflag L 0 fb)) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc' None mf (seg_rom image))) ->
  evtF image R' Q (MS (mkR ret (wz q) gp tp t0 t1 t2 (wz top) (wz q) (wz (Z.of_nat (length bytes))) a1 a2 a3 a4 a5 a6 a7
    (wz fb) (wz p) (wz (fb+32)) (wz fb) (wz ShadowA.SHB) (wz (sh fb)) (wz (sh p)) s9 s10 s11
    t3 t4 t5 t6) fr ret fc' None now (seg_rom image)).
Proof.
  intros top q ret deep fits budget orig pinned hand frame after owned rep wb data count values next.
  destruct (GzipGetcNestedAU.push resv outer_depth ticks L R m first st d lb lib fk lo bound fb ra sp tp fc
    s0 s1 s2 s3 s4 s5 s6 s7 s8 p g child_depth GzReadPW2.GZREAD_TICKS_W ret deep fits budget eq_refl orig pinned hand frame)
    as (entered & _ & present & safe & high & unsigned). fold top q in safe,high,unsigned,entered.
  pose proof (GzipGetcCallFrameAU.keep resv child_depth GzReadPW2.GZREAD_TICKS_W L R R' first now st d lb lib (fake fb::fk)
    ret (wz q) tp fc lo bound p g (fb+32) st' d' lib' fc' entered (proj1 fits) present after) as same.
  rewrite unsigned in same. pose proof after as [(pk & inv & _ & _ & active & _) _].
  assert (hp:heap L R' (ModelA.psa_m st') (fake fb::blocks lb lib' fk) now).
  { unfold blocks in *. eapply H.AI_perm;[apply Permutation_sym,Permutation_middle|exact active]. }
  pose proof (GzipGetcReadTraceAU.returned_handle d' lib' now p bytes g' rep owned wb) as updated.
  pose proof orig as [(hp0 & _ & _ & _ & _ & sys & _ & _ & floor & _) (_ & al & _ & _ & _ & _ & _ & _ & _ & _ & _ & cap & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). fold top in al,room,cap.
  change (ATOP+4096<=lo) in floor.
  assert (qr:top-112<=q<=top-96) by (unfold q;Z.div_mod_to_equations;lia).
  assert (limit:top<2^47) by (pose proof (ALayout.ao_stack L (proj1 hp0)) as (_ & _ & h & _);lia).
  destruct (GzipGetcCallFrameAU.cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fk q now frame qr ltac:(lia) limit same)
    as (_ & _ & shadow & _).
  eapply GzipGetcReadResultAU.run;[exact hp|exact shadow|exact data|exact count|exact values|].
  intros scratch. eapply (GzipGetcUnwindAU.retire resv outer_depth ticks L R R' m first now st st' d d' lb lib lib' fk lo bound Q fb p g');
    try eassumption.
  intros mf valid writes stores _ released final. apply evtF_done,next;[|exact final].
  eapply (GzipGetcFramePostAU.finish resv outer_depth child_depth ticks L R R' m first now mf st st' d d' lb lib lib' fk lo bound fb);
    eassumption.
Qed.
End Frame.
