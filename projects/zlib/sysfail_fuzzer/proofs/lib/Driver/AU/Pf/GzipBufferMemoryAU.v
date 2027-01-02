(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg AddrAUS GzCallInstSAU GzCallInstAhSAU ArmStmtSAU
  GzBufAsanKeepAU GzBufAsanKeepInstAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstLawsSAU AciLocaleSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WriterFakeAlignmentAU.
Local Open Scope Z_scope.

Lemma bytes_same : forall (m m' : (word -> option byte)) (a : Z) (bs : list byte),
  Mem.bytes_at DAUSImg.psegsAUS m a bs ->
  (forall i, (i < length bs)%nat -> m' (Mem.wa (a + Z.of_nat i)) = m (Mem.wa (a + Z.of_nat i))) ->
  Mem.bytes_at DAUSImg.psegsAUS m' a bs.
Proof.
  intros m m' a bs HB HS. unfold Mem.bytes_at in HB |- *. destruct HB as (A0 & A1 & A2).
  split; [exact A0 |]. split; [exact A1 |].
  intros i Hi. unfold Mem.mrd. rewrite (HS i Hi). exact (A2 i Hi).
Qed.

Section Shadow.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  Lemma buf_asan : @GzBufAsanKeepAU.GZA_BUF_ASAN_KEEP rc DAUSImg.psegsAUS AddrAUS.img_lo AddrAUS.img_hi (GzCallInstSAU.gzc_AHEAPA AI)
    (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L resv) (GzCallInstSAU.gzc_aclientA AI).
  Proof.
    apply GzBufAsanKeepInstAU.gzk_buf_asan_keepA.
    - exact WriterFakeAlignmentAU.fake_al64_AI_SA.
    - intros L R st LB m k b n heap listed low high count.
      destruct (Z.eq_dec n 0) as [->|nz];[now left|right].
      destruct (GzCallInstSAU.gzc_aheap_winA AI AciLocaleSAU.LOCP_SAU ltac:(split;apply Z.leb_le;reflexivity) L R st LB m k b n heap listed low high ltac:(lia)) as (aw & sw).
      split;[eapply (GzCallInstAhSAU.gzc_aheap_blk_shA AI);eauto;lia|]. split;[exact aw|]. split;[exact sw|].
      eapply ExecF.rng_sub;[exact (proj1 (GzCallInstSAU.gzc_aheap_fp_lawA AI L R st LB m k heap listed))|lia|lia].
    - exact AInstLawsSAU.gap_at_AI_SA.
  Qed.
End Shadow.
