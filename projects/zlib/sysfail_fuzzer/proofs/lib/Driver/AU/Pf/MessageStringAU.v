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
Import ListNotations.
Local Open Scope Z_scope.
Local Notation zbs := (map (Z_to_bv 8)).

Definition string_data {rc:runConstT} RNG m a (s:list Z) :=
  let n:=zlength s+1 in
  0<a /\ Forall (fun x=>0<x<256) s /\
  exists slack:list byte,
    bytes_at psegsAUS m a (zbs s ++ Z_to_bv 8 0 :: slack)
    /\ (-(a+n)) mod 8 <= zlength slack /\ a+n+zlength slack<=ATOP+8
    /\ shz psegsAUS m a n /\ Callee6a.asan_win m a n
    /\ ExecF.rng RNG a (n+zlength slack) /\ CalleeF6a.win_shad_rng RNG a n.

Lemma heap_string {rc:runConstT} L RNG st LB m id a size s :
  AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L RNG st LB m -> In (ABase.HB id a size) LB ->
  zlength s+1<=size -> bytes_at psegsAUS m a (zbs s++[Z_to_bv 8 0]) ->
  shz psegsAUS m a (zlength s+1) -> Forall (fun x=>0<x<256) s -> string_data RNG m a s.
Proof.
  intros AH BI NS BS SH BY. pose proof (@ATOP_range rc) as AT.
  destruct (AMalloc_iface.AI_block AInstanceFSAU.AI_SA L RNG st LB m id a size AH BI)
    as (N & (BK & _ & TOP & A16) & RF & _ & _ & _ & _ & rlo & rhi & RL & RH & L0 & H0 & RSH & WR).
  destruct (AHeapSlackSAU.AI_SA_slack8 L RNG st LB m id a size (a+zlength s+1) AH BI ltac:(unfold zlength in *;lia))
    as (slack & S & END & PAD & RSL).
  assert (NS0:0<=zlength s) by (unfold zlength;lia).
  assert (SZ:0<a) by (unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS in BK;lia).
  split;[exact SZ|]. split;[exact BY|]. exists slack. split.
  { change (zbs s ++ Z_to_bv 8 0 :: slack) with (zbs s ++ [Z_to_bv 8 0] ++ slack).
    rewrite app_assoc. apply (proj2 (bytes_at_app _ _ _ _ _)). split;[exact BS|].
    rewrite length_app,length_map,Nat2Z.inj_add. cbn [length Z.of_nat]. unfold zlength in S. replace (a+(Z.of_nat (length s)+Z.of_nat 1)) with (a+Z.of_nat (length s)+1) by lia;exact S. }
  replace (a+(zlength s+1)) with (a+zlength s+1) by lia.
  split;[exact PAD|]. split;[clear - END TOP; Z.div_mod_to_equations;lia|]. split;[exact SH|]. split.
  { unfold Callee6a.asan_win. split;[unfold amem_rng,SHB,HIGHMEM_LO,ABase.ablk,ABase.KLS,ABase.AIMG_HI in *;lia|].
    split;[unfold ABase.AREQMAX in *;lia|]. exists rlo,rhi. split;[Z.div_mod_to_equations;lia|]. split;[Z.div_mod_to_equations;lia|].
    split;[lia|]. split;[lia|]. unfold shw.
    replace (shadow_of rlo) with (shad rlo) by (unfold shadow_of,shad,SHB,ASHOFF;lia). replace (Z.of_nat (nshz rlo (rhi-rlo))) with (shlen (rhi-rlo));[exact WR|].
    unfold nshz,shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations;lia). Z.div_mod_to_equations;lia. }
  split.
  - destruct (AMallocTailI.AI_SA_tail8 L RNG st LB m id a size AH BI) as (tail & _ & LT & FULL). eapply ExecF.rng_sub;[exact FULL|lia|unfold zlength in *;lia].
  - unfold CalleeF6a.win_shad_rng. eapply ExecF.rng_sub;[exact RSH| |].
    all: unfold shad,shlen,ASHOFF;rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations;lia.
Qed.

Definition static_check a s := let n:=zlength s+1 in
  let pad:= (-(a+n)) mod 8 in
  ro_bytes_b psegsAUS a (zbs s++Z_to_bv 8 0::repeat (Z_to_bv 8 0) (Z.to_nat pad))
  && existsb (fun g=>(fst g=?a) && (snd g=?n)) GlobShzA.ASAN_GLOBALS_A
  && (a <? AddrAUS.d_switch__table__dsl_op_name) && (AddrAUS.img_lo <=? a) && (a+n+pad <=? AddrAUS.img_hi)
  && (shadow_of AddrAUS.img_lo <=? shad (64*(a/64)))
  && (shad (64*((a+n+63)/64)) <=? shadow_of AddrAUS.img_hi).

Lemma static_string {rc:runConstT} RNG m a s :
  static_check a s=true -> Forall (fun x=>0<x<256) s -> mem_inv psegsAUS m -> GlobShzA.glob_shz_tabA m ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  ExecF.rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi-shadow_of AddrAUS.img_lo) ->
  string_data RNG m a s.
Proof.
  intros HC BY MI GS IM ISH. unfold static_check in HC. repeat rewrite andb_true_iff in HC.
  destruct HC as ((((((RO & ROW) & REL) & LO) & HI) & SLO) & SHI).
  apply Z.ltb_lt in REL. repeat match goal with H:(_<=?_) =true |- _=>apply Z.leb_le in H end.
  assert (IN:In (a,zlength s+1) GlobShzA.ASAN_GLOBALS_A) by (apply existsb_exists in ROW as ([b l] & IN & EQ);apply andb_true_iff in EQ as (B & L);apply Z.eqb_eq in B,L;cbn in B,L;subst;exact IN).
  destruct (GlobShzA.glob_okA m a _ GS IN ltac:(unfold GlobShzA.relro_globA;lia)) as (SH & AW).
  set (pad:=(-(a+(zlength s+1))) mod 8) in *. assert (RP:0<=pad<8) by (unfold pad;apply Z.mod_pos_bound;lia).
  pose proof (@ATOP_lo rc) as AT. unfold ATOP_MIN in AT.
  assert (BP:0<AddrAUS.img_lo) by (vm_compute;reflexivity).
  assert (BT:AddrAUS.img_hi < 2^31) by (vm_compute;reflexivity).
  split;[lia|]. split;[exact BY|]. exists (repeat (Z_to_bv 8 0) (Z.to_nat pad)). split.
  - eapply ro_bytes_at;[exact MI|lia| |apply ro_bytes_b_sound;exact RO].
    rewrite length_app,length_map. cbn [length]. rewrite repeat_length. unfold zlength in *. lia.
  - assert (LEN:zlength (repeat (Z_to_bv 8 0) (Z.to_nat pad))=pad) by (unfold zlength;rewrite repeat_length,Z2Nat.id;lia). rewrite !LEN.
    split;[lia|]. split;[lia|]. split;[exact SH|]. split;[exact AW|]. split;[eapply ExecF.rng_sub;[exact IM|lia|lia]|].
    unfold CalleeF6a.win_shad_rng. eapply ExecF.rng_sub;[exact ISH|lia|lia].
Qed.
Lemma oom_static : static_check AddrAUS.d_gzlib____str__1 GzqS.gz_oom_bytes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma empty_static : static_check AddrAUS.d_gzlib____str__2 []=true.
Proof. vm_compute;reflexivity. Qed.
