(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg AddrAS GzCallInstSA GzCallInstAhSA ArmStmtSA
  GzBufAsanKeepA GzBufAsanKeepInstA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AInstLawsSA AciLocaleSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require WriterFakeAlignmentA.
Local Open Scope Z_scope.

Lemma bytes_same : forall (m m' : (word -> option byte)) (a : Z) (bs : list byte),
  Mem.bytes_at DASImg.psegsAS m a bs ->
  (forall i, (i < length bs)%nat -> m' (Mem.wa (a + Z.of_nat i)) = m (Mem.wa (a + Z.of_nat i))) ->
  Mem.bytes_at DASImg.psegsAS m' a bs.
Proof.
  intros m m' a bs HB HS. unfold Mem.bytes_at in HB |- *. destruct HB as (A0 & A1 & A2).
  split; [exact A0 |]. split; [exact A1 |].
  intros i Hi. unfold Mem.mrd. rewrite (HS i Hi). exact (A2 i Hi).
Qed.

Section Shadow.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  Lemma buf_asan : @GzBufAsanKeepA.GZA_BUF_ASAN_KEEP rc DASImg.psegsAS AddrAS.img_lo AddrAS.img_hi (GzCallInstSA.gzc_AHEAPA AI)
    (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L resv) (GzCallInstSA.gzc_aclientA AI).
  Proof.
    apply GzBufAsanKeepInstA.gzk_buf_asan_keepA.
    - exact WriterFakeAlignmentA.fake_al64_AI_SA.
    - intros L R st LB m k b n heap listed low high count.
      destruct (Z.eq_dec n 0) as [->|nz];[now left|right].
      destruct (GzCallInstSA.gzc_aheap_winA AI AciLocaleSA.LOCP_SA ltac:(split;apply Z.leb_le;reflexivity) L R st LB m k b n heap listed low high ltac:(lia)) as (aw & sw).
      split;[eapply (GzCallInstAhSA.gzc_aheap_blk_shA AI);eauto;lia|]. split;[exact aw|]. split;[exact sw|].
      eapply ExecF.rng_sub;[exact (proj1 (GzCallInstSA.gzc_aheap_fp_lawA AI L R st LB m k heap listed))|lia|lia].
    - exact AInstLawsSA.gap_at_AI_SA.
  Qed.
End Shadow.
