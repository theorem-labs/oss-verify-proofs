(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
Import ListNotations.
Local Open Scope Z_scope.

Lemma shadow_kept {rc : runConstT} blocks q tp m m' :
  tp = Z_to_bv 64 GzCallInstSAU.gzc_RATPA ->
  GzCallInstSAU.gzc_apresA AInstanceFSAU.AI_SA blocks q
    (fun x => False \/ GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA tp x)
    m m' ->
  forall x, AddrAUS.img_lo <= x < AddrAUS.seg1_lo -> m' (wa (shadow_of x)) = m (wa (shadow_of x)).
Proof.
  intros -> keep x image.
  assert (cover : exists iv, In iv (AMalloc_iface.aci AInstanceFSAU.AI_SA) /\ fst iv <= AddrAUS.img_lo /\ AddrAUS.seg1_lo <= snd iv).
  { rewrite AInstanceFSAU.AI_SA_aci. apply GlobalShadowAU.covb_ok. vm_compute. reflexivity. }
  destruct cover as (iv & listed & low & high).
  assert (address : 0 <= shadow_of x < 2^64).
  { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
  refine (proj1 (keep (shadow_of x) address _ _)).
  - right. right. right. exists x. split.
    + right. left. exists iv. split; [exact listed|lia].
    + unfold shadow_of, SHB, AsanEmbed.shad, AsanEmbed.ASHOFF. lia.
  - intros [impossible|sys]; [exact impossible|].
    pose proof (GzCallInstSAU.gzc_xsys_imgA _ sys). unfold shadow_of, SHB, ABase.AIMG_HI in *.
    rewrite Z.shiftr_div_pow2 in * by lia. change (2^3) with 8 in *. Z.div_mod_to_equations. lia.
Qed.
