(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
Local Open Scope Z_scope.
Section Layout.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
  Lemma errno : exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= RTlsA.RERRNO_A /\ RTlsA.RERRNO_A+4 <= snd iv.
  Proof. region. Qed.
  Lemma tables : exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= AddrAUS.img_lo /\ AddrAUS.seg1_lo+4096 <= snd iv.
  Proof. region. Qed.
  Lemma fake L R st blocks m c b n : AMalloc_iface.AHEAP AI L R st blocks m ->
    In (ABase.mkABlock (ABase.ABFake c) b n) blocks -> b mod 64 = 0 /\ n mod 64 = 0.
  Proof.
    intros heap listed. rewrite AInstanceFSAU.AI_SA_E in heap. destruct heap as (_ & _ & _ & frames).
    destruct (AFake_iface.afake_lb L blocks m c b n frames listed) as (class & size & _ & aligned & _).
    split; [exact aligned|]. rewrite size. unfold AFake_iface.fk_fsize.
    rewrite Z.pow_add_r by lia. change (2^6) with 64. rewrite Z.mul_comm. apply Z.mod_mul. lia.
  Qed.
End Layout.
