(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells RunConst Mem SysStep Walk Arr Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FakeHeapAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z:=(Z_to_bv 64 z).
Section Release.
  Context {rc:runConstT}.
  Local Notation heap:=(AMalloc_iface.AHEAP AInstanceFSAU.AI_SA).
  Lemma real L R st blocks m m' fb :
    ATOP+4096<=fb -> fb+64<2^47 -> fb mod 8=0 ->
    heap L R st blocks m -> wmono psegsAUS m m' ->
    munch [(fb,fb+8);(shadow_of fb,shadow_of fb+8)] m m' ->
    heap L R st blocks m'.
  Proof.
    intros LO HI AL HP WM MU. eapply AMalloc_iface.AI_frame;[exact HP|exact MU|exact WM|].
    repeat (apply Forall_cons || apply Forall_nil);cbn [fst snd].
    - left;left;lia.
    - right;right;left. unfold shadow_of,SHB,AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia.
      Z.div_mod_to_equations;lia.
  Qed.

  Lemma grant L R st blocks m m' fb :
    let flag:=AFake_iface.fflag L 0 fb in let sh:=shadow_of fb in
    heap L R st (ABase.mkABlock (ABase.ABFake 0) fb 64::blocks) m ->
    wmono psegsAUS m m' -> munch [(fb,fb+8);(sh,sh+8);(flag,flag+1)] m m' ->
    rw_cells psegsAUS m' flag [C1 (Z_to_bv 8 0)] ->
    heap L R st blocks m'.
  Proof.
    intros flag sh HP WM MU SCORE.
    destruct (FakeHeapAU.gzv_fake_flag_SA _ _ _ _ _ 0 fb 64 HP (or_introl eq_refl))
      as (FL & RG & FB & FT & _).
    pose proof (ABase.ablk_lin _ _ FB) as (FI & F0 & FA & F47).
    pose proof HP as (_ & _ & _ & HFK).
    destruct (AFake_iface.afake_lb L _ m 0 fb 64 HFK (or_introl eq_refl)) as (_ & _ & _ & _ & _ & _ & BLK & _).
    pose proof (ABase.ablk_lin _ _ BLK) as (BI & B0 & BA & B47).
    change (AddrAUS.img_hi<=flag) in FI. change (flag+1+8<=2^47) in F47. change (AddrAUS.img_hi<=fb) in BI.
    assert (SI:AddrAUS.img_hi<=sh) by (unfold sh,shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    eapply (FakeHeapAU.gzv_frel_SA L R st blocks m m' 0 fb);[exact HP| | |].
    - intros x O. apply MU. change (~ MemRel.in_franges [(fb,64);(sh,8);(flag,1)] (bv_unsigned x)) in O.
      cbn [outside fst snd MemRel.in_franges] in *;intuition lia.
    - intros x X. destruct (Z_le_dec AddrAUS.img_hi (bv_unsigned x)) as [HI|SM].
      + pose proof (WM x) as WX. rewrite !ref_wview_overlay in WX by lia. exact (WX X).
      + rewrite MU;[exact X|cbn [outside fst snd];lia].
    - destruct (SysStep.rw_cells_bytes_at _ _ _ _ SCORE) as (_ & _ & BYTE).
      specialize (BYTE 0%nat ltac:(cbn;lia)). cbn in BYTE. rewrite Z.add_0_r in BYTE.
      rewrite ref_mrd_overlay in BYTE by (rewrite wa_unsigned by lia;lia). exact BYTE.
  Qed.
End Release.
