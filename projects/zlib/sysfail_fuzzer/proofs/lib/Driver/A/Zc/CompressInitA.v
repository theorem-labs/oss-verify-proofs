(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA AInstMapKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipInitLayoutA ImgShKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require CompressShadowHeapA ZcHkStmtAE CompressCalleeStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdInitTopZcA2.

Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.

Section Initialization.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  Definition allocator entry := CompressShadowHeapA.allocator AI AInstMapKeepSA.AI_SA_mapkeep entry.

  Lemma entry_heap L R st blocks m : AM.AHEAP AI L R st blocks m ->
    AM.AHEAP (allocator m) L R st blocks m.
  Proof. intro HP. split; [exact HP|apply ImgShKeepSA.imgsh_keepSA_refl]. Qed.

  Lemma return_heap entry L R st blocks m : AM.AHEAP (allocator entry) L R st blocks m ->
    AM.AHEAP AI L R st blocks m /\ ImgShKeepSA.imgsh_keepSA entry m.
  Proof. exact (fun H => H). Qed.

  Theorem initialize entry (resv : list (Z * Z)) : ZcHkStmtAE.deflateInit2_zcA_e (allocator entry) resv.
  Proof.
    apply ZdInitTopZcA2.deflateInit2_zcA_e_ok.
    - exact GzipInitLayoutA.errno.
    - exact GzipInitLayoutA.tables.
    - intros L R st blocks m c b n [HP _] listed. exact (GzipInitLayoutA.fake L R st blocks m c b n HP listed).
  Qed.

  Lemma return_state entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      L rng d s lb lbl fk lo pv m level wb ml strategy errv fr result s' rng' ms' :
    ZcHkStmtAE.d2z_postA_e (allocator entry) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      L rng d s lb lbl fk lo pv m level wb ml strategy errv fr result s' rng' ms' ->
    ZcHkStmtAE.d2z_postA_e AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      L rng d s lb lbl fk lo pv m level wb ml strategy errv fr result s' rng' ms' /\
    ImgShKeepSA.imgsh_keepSA entry (ms_mem ms').
  Proof.
    apply (CompressCalleeStateA.return_state AI allocator); reflexivity.
  Qed.
End Initialization.
