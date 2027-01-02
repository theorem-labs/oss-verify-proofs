(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA CalleeI6a RtStrlenA GlobRelroA.
Import ListNotations.
Local Open Scope Z_scope.

Section H. Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation ART := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_rtcells AI).

  Lemma rtsl_heapA : forall L RNG st LB m, AHEAPa L RNG st LB m -> CalleeI6a.rt_real_slots m.
  Proof. intros L RNG st LB m H. exact (RtStrlenA.rt_real_slotsA m (ART L RNG st LB m H)). Qed.

  Lemma cfg_shz_heapA : forall L RNG st LB m, AHEAPa L RNG st LB m -> shz0 psegsAUS m DeflPremA.CFG_TBL_A 160.
  Proof. intros L RNG st LB m H. exact (GlobRelroA.cfg_shz_artA m (ART L RNG st LB m H)). Qed.

  Lemma zerrmsg_shz_heapA : forall L RNG st LB m, AHEAPa L RNG st LB m -> shz0 psegsAUS m AddrAUS.d_z_errmsg 80.
  Proof. intros L RNG st LB m H. exact (GlobRelroA.zerrmsg_shz_artA m (ART L RNG st LB m H)). Qed.

  Lemma relro_desc_shz_heapA : forall L RNG st LB m, AHEAPa L RNG st LB m ->
    shz0 psegsAUS m AddrAUS.d_static_l_desc 32 /\ shz0 psegsAUS m AddrAUS.d_static_d_desc 32 /\ shz0 psegsAUS m AddrAUS.d_static_bl_desc 32.
  Proof. intros L RNG st LB m H. exact (GlobRelroA.relro_desc_shz_artA m (ART L RNG st LB m H)). Qed.

  Lemma stdout_sho_heapA : forall L RNG st LB m, AHEAPa L RNG st LB m ->
    u8ro psegsAUS m (shadow_of AddrAUS.d_stdout) [Z_to_bv 8 0].
  Proof. intros L RNG st LB m H. exact (GlobRelroA.stdout_sho_artA m (ART L RNG st LB m H)). Qed.
End H.
