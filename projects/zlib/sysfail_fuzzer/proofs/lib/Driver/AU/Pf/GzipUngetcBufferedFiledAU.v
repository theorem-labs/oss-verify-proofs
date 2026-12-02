(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzipUngetcStoredModel GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU LibRepFullA GzRepsCAU GzRdOpsKSAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA GzRhinvCAU A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcNativeFiledAU GzipUngetcStoredAU
  GzipGetcReadTraceAU GzipGetcCallerAU GzipGetcIdleAU SAU_A42_walk.
Import ListNotations. Local Open Scope Z_scope.
Module File := GzipUngetcNativeFiledAU.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).
Local Notation thread := (wz RATP_A).
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation post := GzipGetcIdleAU.native_post.
Theorem returned {rc:runConstT} resv D T Tnext F FB R Rx m mm final s sx d dx c la lib libx fc fcx p g h ch
   t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 s8 s9 s10  t3 t4 t5 t6 fr :
  0<=D -> 0<=ch<2^31 -> gz_mode g=GZ_READ ->
  M.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI (arm_ctxA F FB) R d s m c la lib (wz(zt_errno (d_t d))) ->
  pre resv D T (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ret (wz(ac_s1 F)) thread fc (ac_lo F) (ac_ab F) -> handle m d lib p g ->
  pre resv D Tnext (ac_L F) Rx mm sx dx (ac_lb F++la) libx (win F FB) ret (wz(ac_s1 F)) thread fcx (ac_lo F) (ac_ab F) -> handle mm dx libx p h ->
  post D (wz(ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (win F FB) (fp d lib p g) (ac_lo F) m sx dx mm libx fcx (ac_ab F) Rx ->
  GzCallAU.gz_lkeepA d dx lib libx -> GzCallAU.gz_bkeepA d dx lib (fp d lib p g) ->
  gz_self h=gz_self g -> (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b) -> d_alloc_n d<=d_alloc_n dx ->
  GzRdOpsKSAU.rdo_hpostWRKA gd gi snd p (ch,GzipBufferedUngetc.pushed ch h) mm (table dx libx) final (table dx libx) ->
  post D (wz(ac_s1 F)) thread (ac_L F) Rx (ac_lb F++la) libx (win F FB) (fun a=>fp dx libx p h a \/ GzReadP.no_buf a)
    (ac_lo F) mm sx dx final libx fcx (ac_ab F) Rx ->
  File.returned_at D F FB R d s m c p g ch s9 s10  ((ch,GzipBufferedUngetc.pushed ch h),dx) sx Rx
    (MS (arm_regsSAU F FB (wz(FB+224)) ret (wz(ac_gp F)) thread t0 t1 t2 (wz ch) b1 b2 b3 b4 b5 b6 b7
      (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr (ret_pc ret) fcx None final (seg_rom image)).
Proof.
  intros depth character mode opened parent hand before rep outer listed kept self members counter now put.
  set (out:=GzipBufferedUngetc.pushed ch h) in *. pose proof (GzipUngetcStoredModel.owned ch h) as [self_out blocks_out];fold out in self_out,blocks_out.
  destruct now as (represented & rh & (wb & wq & ui) & copy). assert (heap:GzStateBlkA.gz_in_heapA (table dx libx) out libx).
  { unfold GzStateBlkA.gz_in_heapA;rewrite blocks_out;exact (proj2 rep). }
  pose proof (GzipGetcReadTraceAU.returned_handle dx libx final p [] out (conj (conj represented rh) (conj wq (conj ui copy))) heap wb) as live.
  pose proof (GzipUngetcStoredAU.join_from_kept resv D T Tnext (ac_L F) R Rx m mm final s sx d dx (ac_lb F++la) lib libx
    (win F FB) ret (wz(ac_s1 F)) thread fc fcx (ac_lo F) (ac_ab F) p g h out depth parent hand before rep outer
    listed kept self members counter self_out blocks_out put) as combined.
  exists la,lib,libx,final,fcx,fr,ret,t0,t1,t2,b1,b2,b3,b4,b5,b6,b7,s8,t3,t4,t5,t6.
  split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|]. split;[exact opened|]. split;[exact hand|].
  split;[lia|]. split;[rewrite mode;exact (proj1 rh)|]. exact (conj live (conj listed combined)).
Qed.
