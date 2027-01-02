(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.


From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg SchedRepSAU ShadowA ShzHeapA GzCallAU GzCallInstSAU ArmStmtSAU GzVprintfSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AciLocaleSAU I_vsnprintf_snA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
Import ListNotations.
Open Scope Z_scope.



Lemma gzv_top_hidepA :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.I_vsnprintf_snA.ICVSN_DEPTH + 64 <= GzStackDepthsSA.ICVSN_STACK_SA.
Proof. vm_compute; first [ discriminate | (intro H; discriminate H) ]. Qed.



Lemma gzv_top_nx8A : forall lo : Z,
  orb (Z.leb (lo + 8) (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)) (Z.leb (TrampSysStmt.SYS_END AddrAUS.d_fabsent) lo) = true ->
  orb (Z.leb (lo + 8) (GzCallInstSAU.gzc_errno_addrA (Z_to_bv 64 GzCallInstSAU.gzc_RATPA))) (Z.leb (GzCallInstSAU.gzc_errno_addrA (Z_to_bv 64 GzCallInstSAU.gzc_RATPA) + 4) lo) = true ->
  orb (Z.leb (lo + 8) DAUSImg.PAEF_BLOCK) (Z.leb (DAUSImg.PAEF_BLOCK + 24) lo) = true ->
  orb (Z.leb (lo + 8) DAUSImg.PAEF_EXT) (Z.leb (DAUSImg.PAEF_EXT + 4096) lo) = true ->
  forall x, lo <= x < lo + 8 ->
  ~ GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
      (Z_to_bv 64 GzCallInstSAU.gzc_RATPA) x.
Proof.
  intros lo S E B Xr x Hx.
  apply Bool.orb_true_iff in S. apply Bool.orb_true_iff in E.
  apply Bool.orb_true_iff in B. apply Bool.orb_true_iff in Xr.
  unfold GzCallAU.gz_xsysA. intros [H | [H | H]].
  - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in H, S.
    destruct S as [S | S]; apply Z.leb_le in S; lia.
  - destruct E as [E | E]; apply Z.leb_le in E; lia.
  - unfold SchedRepSAU.sched_fpSAU in H.
    destruct B as [B | B]; apply Z.leb_le in B; destruct Xr as [Xr | Xr]; apply Z.leb_le in Xr; lia.
Qed.



Lemma gzv_top_locpin_xsysA :
  GzCallAU.GZA_LOCPIN_XSYS GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA AciLocaleSAU.LOCP_SAU.
Proof.
  unfold GzCallAU.GZA_LOCPIN_XSYS, GzCallAU.gz_locale_fpA. intros a [Ha | Ha].
  - refine (gzv_top_nx8A (bv_unsigned (Z_to_bv 64 GzCallInstSAU.gzc_RATPA) - 48) _ _ _ _ a ltac:(lia));
      vm_compute; reflexivity.
  - refine (gzv_top_nx8A (AciLocaleSAU.LOCP_SAU + 40) _ _ _ _ a ltac:(lia)); vm_compute; reflexivity.
Qed.

Module ABA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module AMI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module GSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.

Lemma gzv_shz_instA : forall {rc : runConstT} (AI : AMI.AMallocIface),
  GzVprintfSAU.GZV_SHZ_A (AMI.AHEAP AI) GzCallInstSAU.gzc_glob_shzA.
Proof.
  intros rc AI. split.
  - intros L RNG s LBs m a n Hn H (k & Hk & K1 & K2).
    destruct k as [[p A] nb].
    unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in K1, K2. cbn in K1, K2.
    change (In (ABA.mkABlock (ABA.ABHeap p) A nb) LBs) in Hk.
    destruct (AMI.AI_block AI L RNG s LBs m p A nb H Hk) as (_ & AR & _ & _ & ABS & _).
    destruct AR as (_ & _ & AT & A16).
    pose proof (AMI.AI_block_bounds AI L RNG s LBs m _ H Hk) as (BL & _ & _). cbn [ABA.ab_addr] in BL.
    assert (I0 : 0 <= ABA.AIMG_HI) by (apply Z.leb_le; vm_compute; reflexivity).
    pose proof (@ATOP_hi rc) as AH.
    assert (A8 : A mod 8 = 0) by (Z.div_mod_to_equations; lia).
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShzHeapA.shz_of_ablock_any DAUSImg.psegsAUS m A nb a n ABS ltac:(lia) ltac:(lia) A8 K1 K2 Hn).
  - intros m a n Hn G (P & k & I & NR & K1 & K2).
    unfold ArmStmtSAU.glob_shzSAU, GSA.glob_shz_tabA in G. destruct G as ((TF & _) & _).
    rewrite Forall_forall in TF. destruct (TF (P, k) I) as [R | S]; [exact (False_rect _ (NR R)) |].
    cbn [fst snd] in S.
    pose proof GSA.asan_globals_rowsA as RW. rewrite Forall_forall in RW.
    destruct (RW (P, k) I) as (R1 & _ & _ & _). cbn [fst snd] in R1.
    assert (L0 : 0 <= AddrAUS.img_lo) by (apply Z.leb_le; vm_compute; reflexivity).
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.shz_sub m P k a n S ltac:(lia) K1 Hn K2).
Qed.
