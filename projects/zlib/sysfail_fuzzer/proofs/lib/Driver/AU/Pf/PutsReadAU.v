(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Image Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg PenvA LayoutA ShadowA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU AHeapSlackSAU AMallocTailI ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MessageStringAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serKeptA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation zbs := (map (Z_to_bv 8)).

Lemma arena_string {rc:runConstT} L RNG st LB m id base size a s :
  AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L RNG st LB m -> In (ABase.HB id base size) LB ->
  base <= a -> a+zlength s+1<=base+size -> bytes_at psegsAUS m a (zbs s++[Z_to_bv 8 0]) ->
  Forall (fun x=>0<x<256) s -> MessageStringAU.string_data RNG m a s.
Proof.
  intros AH BI START ENDSTR BS BY. pose proof (@ATOP_range rc) as AT.
  destruct (AMalloc_iface.AI_block AInstanceFSAU.AI_SA L RNG st LB m id base size AH BI)
    as (N & (BK & _ & TOP & A16) & RF & _ & _ & _ & _ & rlo & rhi & RL & RH & L0 & H0 & RSH & WR).
  destruct (AHeapSlackSAU.AI_SA_slack8 L RNG st LB m id base size (a+zlength s+1) AH BI ltac:(unfold zlength in *;lia))
    as (slack & S & END & PAD & RSL).
  assert (NS0:0<=zlength s) by (unfold zlength;lia).
  assert (SZ:0<a) by (unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS in BK;lia).
  split;[exact SZ|]. split;[exact BY|]. exists slack. split.
  { change (zbs s ++ Z_to_bv 8 0 :: slack) with (zbs s ++ [Z_to_bv 8 0] ++ slack).
    rewrite app_assoc. apply (proj2 (bytes_at_app _ _ _ _ _)). split;[exact BS|].
    rewrite length_app,length_map,Nat2Z.inj_add. cbn [length Z.of_nat]. unfold zlength in S. replace (a+(Z.of_nat (length s)+Z.of_nat 1)) with (a+Z.of_nat (length s)+1) by lia;exact S. }
  replace (a+(zlength s+1)) with (a+zlength s+1) by lia.
  split;[exact PAD|]. split;[clear - END TOP; Z.div_mod_to_equations;lia|]. split;[eapply (A_serKeptA.ser_heap_shzA AInstanceFSAU.AI_SA); [exact AH|exact BI|exact START|lia|lia]|]. split.
  { unfold Callee6a.asan_win. split;[unfold amem_rng,SHB,HIGHMEM_LO,ABase.ablk,ABase.KLS,ABase.AIMG_HI in *;lia|].
    split;[unfold ABase.AREQMAX in *;lia|]. exists rlo,rhi. split;[Z.div_mod_to_equations;lia|]. split;[Z.div_mod_to_equations;lia|].
    split;[lia|]. split;[lia|]. unfold shw.
    replace (shadow_of rlo) with (shad rlo) by (unfold shadow_of,shad,SHB,ASHOFF;lia). replace (Z.of_nat (nshz rlo (rhi-rlo))) with (shlen (rhi-rlo));[exact WR|].
    unfold nshz,shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations;lia). Z.div_mod_to_equations;lia. }
  split.
  - destruct (AMallocTailI.AI_SA_tail8 L RNG st LB m id base size AH BI) as (tail & _ & LT & FULL). eapply ExecF.rng_sub;[exact FULL|lia|unfold zlength in *;lia].
  - unfold CalleeF6a.win_shad_rng. eapply ExecF.rng_sub;[exact RSH| |].
    all: unfold shad,shlen,ASHOFF;rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations;lia.
Qed.
