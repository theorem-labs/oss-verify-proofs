(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS FrameShA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflCtx6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_infwX5 A_infwK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipInitLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require UncompressHookStmtA.

Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.
Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.
Module FS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.FrameShA.
Module D := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.
Local Open Scope Z_scope.

Section Layout.
  Context {rc : runConstT}.

  Lemma tables : exists iv, In iv (AM.aci I.AI_SA) /\ fst iv <= C.IA_ORDER /\ C.IA_DISTFIX + 128 <= snd iv.
  Proof.
    exists (D.img_lo, addr! (D.seg1_lo + 0x1000)). split.
    - rewrite I.AI_SA_aci. apply in_or_app. left. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AciLocaleSA.drv_img_rangesL_incl. left. reflexivity.
    - unfold C.IA_ORDER, C.IA_DISTFIX. cbn [fst snd]. lia.
  Qed.

  Lemma errno : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc.UncompressHookStmtA.zc_ci_errnoA I.AI_SA.
  Proof. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzipInitLayoutA.errno. Qed.

  Lemma shadow : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_infwX5.frame_sh_aX I.AI_SA.
  Proof.
    intros L R st blocks m m' W heap keep mono areas hdr flags.
    rewrite I.AI_SA_E in heap |- *. rewrite I.AI_SA_aci in areas.
    exact (I.AHI_frame_sh L R st blocks m m' W heap keep mono areas hdr flags).
  Qed.

  Lemma blocks : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_infwK.frame_blk_aX I.AI_SA.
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
