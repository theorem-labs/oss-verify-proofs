(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA.
Local Open Scope Z_scope.

Lemma mapped {rc : runConstT} L RNG st LB m c F n :
  AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L RNG st LB m ->
  In (ABase.mkABlock (ABase.ABFake c) F n) LB ->
  MemRel.mapped m (ShadowA.shadow_of F) (n / 8).
Proof.
  intros heap member. rewrite AInstanceFSAU.AI_SA_E in heap.
  destruct heap as (_ & _ & _ & fake).
  destruct (AFake_iface.afake_lb L LB m c F n fake member)
    as (_ & _ & size & _ & lo & hi & _).
  destruct fake as ((align & region & _) & _ & _ & _ & _ & _ & (bs & _ & wr) & _).
  pose proof (proj1 (proj2 (ABase.ablk_lin _ _ region))) as nonneg.
  cbn [Cells.cells_size Cells.csize] in wr. rewrite Nat.add_0_r, Z2Nat.id in wr by (vm_compute; discriminate).
  change (Mem.wr_at DAUSImg.psegsAUS m (AsanEmbed.shad (ABase.al_fake L)) 1446400) in wr.
  eapply (MemRel.mapped_sub m (AsanEmbed.shad (ABase.al_fake L)) 1446400).
  - eapply ZdDeflRepA.mapped_of_wr_atA; [exact wr|right].
    assert (AddrAUS.img_hi <= 0x7fff8000) by (apply Z.leb_le; reflexivity).
    unfold AsanEmbed.shad, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. lia.
  - unfold ShadowA.shadow_of, ShadowA.SHB, AsanEmbed.shad, AsanEmbed.ASHOFF.
    rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    pose proof (Z.div_le_mono (ABase.al_fake L) F 8 ltac:(lia) ltac:(lia)). lia.
  - unfold ShadowA.shadow_of, ShadowA.SHB, AsanEmbed.shad, AsanEmbed.ASHOFF.
    unfold AFake_iface.FAKESZ in hi. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    pose proof (Z.div_mod F 8 ltac:(lia)). pose proof (Z.mod_pos_bound F 8 ltac:(lia)).
    pose proof (Z.div_mod n 8 ltac:(lia)). pose proof (Z.mod_pos_bound n 8 ltac:(lia)).
    pose proof (Z.div_mod (ABase.al_fake L) 8 ltac:(lia)).
    pose proof (Z.mod_pos_bound (ABase.al_fake L) 8 ltac:(lia)). lia.
Qed.
