(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require DeflPremA CalleeI6a RtStrlenA GlobRelroA.
Import ListNotations.
Local Open Scope Z_scope.

Section H. Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation ART := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_rtcells AI).

  Lemma rtsl_heapA : forall L RNG st LB m, AHEAPa L RNG st LB m -> CalleeI6a.rt_real_slots m.
  Proof. intros L RNG st LB m H. exact (RtStrlenA.rt_real_slotsA m (ART L RNG st LB m H)). Qed.

  Lemma cfg_shz_heapA : forall L RNG st LB m, AHEAPa L RNG st LB m -> shz0 psegs m DeflPremA.CFG_TBL_A 160.
  Proof. intros L RNG st LB m H. exact (GlobRelroA.cfg_shz_artA m (ART L RNG st LB m H)). Qed.

  Lemma zerrmsg_shz_heapA : forall L RNG st LB m, AHEAPa L RNG st LB m -> shz0 psegs m AddrA.d_z_errmsg 80.
  Proof. intros L RNG st LB m H. exact (GlobRelroA.zerrmsg_shz_artA m (ART L RNG st LB m H)). Qed.

  Lemma relro_desc_shz_heapA : forall L RNG st LB m, AHEAPa L RNG st LB m ->
    shz0 psegs m AddrA.d_static_l_desc 32 /\ shz0 psegs m AddrA.d_static_d_desc 32 /\ shz0 psegs m AddrA.d_static_bl_desc 32.
  Proof. intros L RNG st LB m H. exact (GlobRelroA.relro_desc_shz_artA m (ART L RNG st LB m H)). Qed.

  Lemma stdout_sho_heapA : forall L RNG st LB m, AHEAPa L RNG st LB m ->
    u8ro psegs m (shadow_of AddrA.d_stdout) [Z_to_bv 8 0].
  Proof. intros L RNG st LB m H. exact (GlobRelroA.stdout_sho_artA m (ART L RNG st LB m H)). Qed.
End H.
