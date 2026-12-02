(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRclientLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
Import ListNotations.
Open Scope Z_scope.

Section GzRclientInstSAU.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  Lemma gzc_apres_nonclientA :
    GzRclientLawsAU.GZA_APRES_NONCLIENT (GzCallInstSAU.gzc_apresA AI)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)).
  Proof.
    unfold GzRclientLawsAU.GZA_APRES_NONCLIENT, GzCallInstSAU.gzc_apresA.
    intros LBs sp X X' m m' H XX a Ha Ca NX'.
    apply (H a Ha Ca). intro Xa.
    destruct (XX a Xa) as [X'a | NC]; [exact (NX' X'a) | exact (NC Ca)].
  Qed.

   
  Lemma gzc_aclient_fresh_hlA :
    forall (L0 L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG0 RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (s0 s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LBs LBs' : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
      (m0 m : word -> option byte) (k : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z) (sp a : Z),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L0 RNG0 s0 LBs m0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG s LBs' m -> In (GzCallAU.to_ablockS k) LBs' ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_addr k <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_addr k + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_size k ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block LBs a -> a < sp ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) LBs sp a.
  Proof.
    intros L0 L RNG0 RNG s0 s LBs LBs' m0 m [[p A] n] sp a H0 H Hk Ha NB Hsp C.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_addr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_size in Ha.
    cbn in Ha.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI L RNG s LBs' m p A n H Hk) as (Hn & AR & _).
    destruct AR as (AB & _ & AT & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI L RNG s LBs' m _ H Hk) as BB.
    cbn in BB.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L RNG s LBs' m H)
      as (LA1 & _ & LA3 & LA4 & _ & _ & LF1 & LF2).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L0 RNG0 s0 LBs m0 H0)
      as (_ & _ & _ & _ & _ & _ & LG1 & LG2).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_zone AI L0 RNG0 s0 LBs m0 H0) as [_ ZN].
    assert (IMG : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr in C.
    destruct C as [C | [C | [C | (a' & Ca' & E)]]].
    - lia.
    - destruct C as (iv & Iv & C1 & C2).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Iv). lia.
    - exact (NB C).
    - assert (R : 0 <= a' < 2 ^ 47).
      { destruct Ca' as [C | [(iv & Iv & C1 & C2) | (c & A0 & n0 & Hin & C1 & C2)]].
        - lia.
        - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Iv).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Iv). lia.
        - destruct (ZN c A0 n0 Hin) as (Z1 & Z2 & _). lia. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.shad_in_band a' R) as SB.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk in AB.
      subst a. lia.
  Qed.

   
  Lemma gzc_aclient_freshA :
    GzRclientLawsAU.GZA_ACLIENT_FRESH (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)).
  Proof. unfold GzRclientLawsAU.GZA_ACLIENT_FRESH. exact gzc_aclient_fresh_hlA. Qed.
End GzRclientInstSAU.
