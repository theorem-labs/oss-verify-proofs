(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU LayoutA PenvA SAUSpFrame ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface F_syscalls Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_mnPenvA A_zallocA ArmKeepKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
Local Open Scope Z_scope.
Local Notation AI := AInstanceFSAU.AI_SA.

Lemma env_preserved {rc : runConstT} F LB sp m m' L RNG st LB0 L' RNG' st' LB' :
  ArmStmtSAU.actx_siteA F -> A_zallocA.zpresA AI LB sp (ArmStmtSAU.V_A F) m m' ->
  AMalloc_iface.AHEAP AI L RNG st LB0 m -> AMalloc_iface.AHEAP AI L' RNG' st' LB' m' ->
  PenvA.penvA_m m -> PenvA.penvA_m m'.
Proof.
  intros site keep before after env.
  destruct site as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & vr & vi & _).
  assert (byte_range : forall a, A_mnPenvA.pv_bytes a ->
    ABase.in_ranges (AMalloc_iface.aci AI) a).
  { intros a [H|H]; rewrite AInstanceFSAU.AI_SA_aci;
    apply (GlobalShadowAU.covb_in_ranges _ _ _ _ H); vm_compute; reflexivity. }
  assert (shadow_range : forall a, A_mnPenvA.pv_shad a ->
    ABase.in_ranges (AMalloc_iface.aci AI) a).
  { intros a [H|H]; rewrite AInstanceFSAU.AI_SA_aci;
    apply (GlobalShadowAU.covb_in_ranges _ _ _ _ H); vm_compute; reflexivity. }
  eapply (A_mnPenvA.penvA_m_keepR AI m m' L RNG st LB0 L' RNG' st' LB'); try eassumption.
  - intros a H. destruct (byte_range a H) as (iv & inside & bounds).
    pose proof (AMalloc_iface.AI_aci_lo AI iv inside).
    pose proof (AMalloc_iface.AI_aci_img AI iv inside). unfold ABase.AIMG_HI in *.
    apply keep; [lia|right; left; now exists iv|lia].
  - intros a H. destruct (shadow_range a H) as (iv & inside & bounds).
    pose proof (AMalloc_iface.AI_aci_lo AI iv inside).
    pose proof (AMalloc_iface.AI_aci_img AI iv inside). unfold ABase.AIMG_HI in *.
    apply keep.
    + unfold ShadowA.shadow_of, ShadowA.SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. pose proof (Z.div_mod a 8 ltac:(lia)). pose proof (Z.mod_pos_bound a 8 ltac:(lia)). lia.
    + right; right; right. exists a. split; [right; left; now exists iv|symmetry; apply ArmKeepKitSAU.shad_shadow_of].
    + assert (Y : LayoutA.amem_rng a 1) by (left; unfold ShadowA.SHB; lia).
      pose proof (LayoutA.shadow_apart a 1 _ _ a Y vr ltac:(lia)).
      unfold SAUSpFrame.SAU_V_SIZE in *. lia.
Qed.
