(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst SysStep Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg GzCallInstSAU LayoutA ShadowA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface FsKit AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a.
Import ListNotations. Local Open Scope Z_scope.
Local Notation fake f := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) f 64).
Local Notation base := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake.
Local Notation sh := AsanEmbed.shad.

Lemma interceptor {rc:runConstT} L R st blocks m fb :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L R st blocks m -> In (fake fb) blocks ->
  rng R (fb+32) 1 /\ Callee6a.asan_win m (fb+32) 1 /\ CalleeF6a.win_shad_rng R (fb+32) 1.
Proof.
  intros valid listed. rewrite AInstanceFSAU.AI_SA_E in valid.
  destruct valid as (_ & ranges & _ & live).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_lb L blocks m 0 fb 64 live listed) as
    (_ & _ & _ & aligned & lower & upper & geom & _).
  destruct ranges as (_ & _ & _ & _ & _ & _ & slab & slab_shadow & _).
  destruct live as ((alignment & _ ) & _ & _ & _ & _ & _ & shadow_writable & _).
  change (fb+64<=base L+11571200) in upper.
  assert (start:sh (base L)<=sh fb) by (apply Shadow.shad_mono;lia).
  assert (end_:sh fb+8<=sh (base L)+AsanEmbed.shlen 11571200).
  { rewrite !Shadow.shad_div. change (AsanEmbed.shlen 11571200) with 1446400. Z.div_mod_to_equations;lia. }
  split;[eapply rng_sub;[exact slab|lia|lia]|]. split.
  - split.
    + pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ geom) as (_ & nonneg & _ & high).
      unfold LayoutA.amem_rng,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,LayoutA.HIGHMEM_LO,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,ShadowA.SHB in *.
      destruct geom;[left|right];lia.
    + split;[lia|]. exists fb,(fb+64). split;[exact aligned|]. split;[rewrite Z.add_mod by lia;rewrite aligned;reflexivity|].
      split;[lia|]. split;[lia|].
      unfold ShadowWrA.shw. rewrite GzCallInstSAU.gzc_shadow_of_shad.
      assert (width:Z.of_nat (ShadowA.nshz fb (fb+64-fb))=8).
      { unfold ShadowA.nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
        rewrite Z2Nat.id by (Z.div_mod_to_equations;lia). Z.div_mod_to_equations;lia. }
      rewrite width. destruct (FsKit.dc_sub m (sh (base L)) (AsanEmbed.shlen 11571200) (sh fb) 8
        shadow_writable start ltac:(lia) end_) as [junk cells].
      eapply rw_cells_wr_at;[exact cells|reflexivity].
  - unfold CalleeF6a.win_shad_rng.
    replace (64*((fb+32)/64)) with fb by (Z.div_mod_to_equations;lia).
    replace (64*((fb+32+1+63)/64)) with (fb+64) by (Z.div_mod_to_equations;lia).
    eapply rng_sub;[exact slab_shadow|lia|].
    rewrite !Shadow.shad_div in *. change (AsanEmbed.shlen 11571200) with 1446400 in *.
    Z.div_mod_to_equations;lia.
Qed.
