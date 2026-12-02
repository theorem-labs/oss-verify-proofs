(*                         (claim              , RTSL; RULING     names kept): r2 port of the 11-15        
   D17b/D6A/GlobRelroHeapA.v (replay-free) to D17b/DUA/Tr2/D6A/GlobRelroHeapA.v = relabel_a1 + repath_a1 (          's
   tools), statements and proofs unchanged (4 symbol + 0 relabels). Imports RtStrlenA (             , this batch) and
        's placed GlobRelroA. *)
(* reloc14 c4b7dfdbeed3be630f77ea07f37a8b39 *)
(*           (ASan layer, r0           , after H31): the AHEAP forms of the laws H31 re-based on ABase.artcells, as the
   users state them after the window (H31 item 4), each the artcells lemma after AMalloc_iface.AI_rtcells. A top that
   instantiates AHEAPa := AHEAP AI fills
            's RTSL with [rtsl_heapA AI], GS_ZTAB with [zerrmsg_shz_heapA AI],
           's GS_SHO with [stdout_sho_heapA AI],
     the deflate callers' GS_CFG with [cfg_shz_heapA AI], and the static tree descriptors with [relro_desc_shz_heapA AI].
   Statements over DAUImg.psegs, the users' segment list (D6A's s6a_segs is the same list). *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec Mem Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA CalleeI6a RtStrlenA GlobRelroA.
Import ListNotations.
Local Open Scope Z_scope.

Section H. Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation ART := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells AI).

  Lemma rtsl_heapA : forall L RNG st LB m, AHEAPa L RNG st LB m -> CalleeI6a.rt_real_slots m.
  Proof. intros L RNG st LB m H. exact (RtStrlenA.rt_real_slotsA m (ART L RNG st LB m H)). Qed.

  Lemma cfg_shz_heapA : forall L RNG st LB m, AHEAPa L RNG st LB m -> shz0 psegs m DeflPremA.CFG_TBL_A 160.
  Proof. intros L RNG st LB m H. exact (GlobRelroA.cfg_shz_artA m (ART L RNG st LB m H)). Qed.

  Lemma zerrmsg_shz_heapA : forall L RNG st LB m, AHEAPa L RNG st LB m -> shz0 psegs m AddrAU.d_z_errmsg 80.
  Proof. intros L RNG st LB m H. exact (GlobRelroA.zerrmsg_shz_artA m (ART L RNG st LB m H)). Qed.

  Lemma relro_desc_shz_heapA : forall L RNG st LB m, AHEAPa L RNG st LB m ->
    shz0 psegs m AddrAU.d_static_l_desc 32 /\ shz0 psegs m AddrAU.d_static_d_desc 32 /\ shz0 psegs m AddrAU.d_static_bl_desc 32.
  Proof. intros L RNG st LB m H. exact (GlobRelroA.relro_desc_shz_artA m (ART L RNG st LB m H)). Qed.

  Lemma stdout_sho_heapA : forall L RNG st LB m, AHEAPa L RNG st LB m ->
    u8ro psegs m (shadow_of AddrAU.d_stdout) [Z_to_bv 8 0].
  Proof. intros L RNG st LB m H. exact (GlobRelroA.stdout_sho_artA m (ART L RNG st LB m H)). Qed.
End H.
