(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS FrameShA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflCtx6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX5 A_infwK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipInitLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressHookStmtA.

Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.
Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.
Module FS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameShA.
Module D := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.
Local Open Scope Z_scope.

Section Layout.
  Context {rc : runConstT}.

  Lemma tables : exists iv, In iv (AM.aci I.AI_SA) /\ fst iv <= C.IA_ORDER /\ C.IA_DISTFIX + 128 <= snd iv.
  Proof.
    exists (D.img_lo, addr! (D.seg1_lo + 0x1000)). split.
    - rewrite I.AI_SA_aci. apply in_or_app. left. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AciLocaleSAU.drv_img_rangesL_incl. left. reflexivity.
    - unfold C.IA_ORDER, C.IA_DISTFIX. cbn [fst snd]. lia.
  Qed.

  Lemma errno : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressHookStmtA.zc_ci_errnoA I.AI_SA.
  Proof. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzipInitLayoutA.errno. Qed.

  Lemma shadow : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwX5.frame_sh_aX I.AI_SA.
  Proof.
    intros L R st blocks m m' W heap keep mono areas hdr flags.
    rewrite I.AI_SA_E in heap |- *. rewrite I.AI_SA_aci in areas.
    exact (I.AHI_frame_sh L R st blocks m m' W heap keep mono areas hdr flags).
  Qed.

  Lemma blocks : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwK.frame_blk_aX I.AI_SA.
  Proof.
    intros L R st blocks m block heap listed. rewrite I.AI_SA_E in heap.
    exact (I.AHI_blk_fake L R st blocks m block heap listed).
  Qed.

  Lemma heap_blocks : FS.frame_hb_a I.AI_SA.
  Proof.
    intros L R st blocks m p B n heap listed. rewrite I.AI_SA_E in heap.
    exact (I.AHI_hb_fake L R st blocks m p B n heap listed).
  Qed.

  Lemma geometry : FS.frame_geo_a I.AI_SA.
  Proof.
    intros L R st blocks m heap. rewrite I.AI_SA_E in heap. exact (I.AHI_fake_geo L R st blocks m heap).
  Qed.
End Layout.
