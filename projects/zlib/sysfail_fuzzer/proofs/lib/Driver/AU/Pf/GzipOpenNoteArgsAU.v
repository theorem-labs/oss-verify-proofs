(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Arr Step InitMem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A35_note SU_A36_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA ShadowWrA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a Callee6a CalleeSnp6a GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vnvDA A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFormatLiteralsAU GzipOpenReportWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module V := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvDA.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Arguments.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Lemma formats F R m :
  fpA F R -> mem_inv psegsAUS m -> GlobShzA.glob_shz_tabA m ->
  CalleeSnp6a.astr_ok R m GzipOpenReportWalkAU.path_message (removelast SU_A35_note.ZF_gz_open35) /\
  CalleeSnp6a.astr_ok R m GzipOpenReportWalkAU.fd_message (removelast SU_A36_note.ZF_gz_dopen36).
Proof.
  intros (_ & _ & _ & shadow & _) mi gs. split;apply GzipFormatLiteralsAU.read_literal;try assumption.
  all: first [apply RoLitSAU.ro_lit_of_b;vm_compute;reflexivity|GlobShzA.row_in|
    unfold GlobShzA.relro_globA,GzipOpenReportWalkAU.path_message,GzipOpenReportWalkAU.fd_message;vm_compute;intuition discriminate|
    split;apply Z.leb_le;vm_compute;reflexivity].
Qed.
Lemma mode F fb R st m LB j s body :
  let a:=fb+8*j in let n:=Z.of_nat (length s)+1 in
  fb mod 64=0 -> (j=96 \/ j=100) -> B.ablk fb (fb+1024) -> fpA F R ->
  H.AHEAP AI (ac_L F) R st LB m -> In (B.mkABlock (B.ABFake SAU_DS_FKC) fb 1024) LB ->
  n<=8 -> Forall (fun x=>0<x<256) s -> bytes_at psegsAUS m a (map (Z_to_bv 8) s++[Z_to_bv 8 0]) ->
  rw_cells psegsAUS m (fb+32) [CB 832 body] ->
  bytes_at psegsAUS m (shadow_of fb+j) [Z_to_bv 8 0] -> wr_at psegsAUS m (shadow_of fb) 108 ->
  forall blocks,In (B.mkABlock (B.ABFake SAU_DS_FKC) fb 1024) blocks -> V.astr_okV R m blocks a s.
Proof.
  intros a n aligned index frame (_ & _ & _ & _ & fake & _) heap member small chars data locals zero shadow blocks atframe.
  destruct (B.ablk_lin _ _ frame) as (image & low & top & bound).
  destruct (proj2 (H.AI_zone AI _ _ _ _ _ heap) _ _ _ member) as (fmin & fmax & _).
  destruct fake as (data_rng & sh_rng & _).
  set (pad:=(-(a+n)) mod 8).
  assert (al:a mod 8=0) by (unfold a;Z.div_mod_to_equations;lia).
  assert (total:n+pad=8) by (unfold pad,n in *;Z.div_mod_to_equations;lia).
  assert (pr:0<=pad<8) by (unfold pad;apply Z.mod_pos_bound;lia).
  assert (base_sh:shadow_of a=shadow_of fb+j) by (unfold a;rewrite !ShzArithA.shadow_of_div;Z.div_mod_to_equations;lia).
  destruct locals as [[(lb & _) bs] wr]. change (length body=832%nat) in lb.
  change (bytes_at psegsAUS m (fb+32) (body++[])) in bs;rewrite app_nil_r in bs.
  pose proof (InitMem.bytes_at_slice psegsAUS m (fb+32) body (Z.to_nat (a+n-(fb+32))) (Z.to_nat pad) bs
    ltac:(unfold a in *;lia)) as tail.
  rewrite Z2Nat.id in tail by (unfold a;lia). replace (fb+32+(a+n-(fb+32))) with (a+n) in tail by ring.
  unfold V.astr_okV. cbv zeta. replace (a+zlength s+1) with (a+n) by (unfold n,zlength;lia). change (zlength s+1) with n. fold pad. rewrite total.
  split.
  - set (slack:=firstn (Z.to_nat pad) (skipn (Z.to_nat (a+n-(fb+32))) body)).
    exists slack;split.
    + change (bytes_at psegsAUS m a (map (Z_to_bv 8) s++([Z_to_bv 8 0]++slack))). rewrite app_assoc.
      apply bytes_at_app;split;[exact data|]. rewrite app_length,map_length;cbn [length]. replace (Z.of_nat (length s + 1)) with n by (unfold n;lia). exact tail.
    + unfold zlength,slack. rewrite firstn_length,skipn_length,lb. unfold a,n,pad in *;lia.
  - split;[exact chars|]. split;[unfold a,B.AIMG_HI in *;lia|]. split;[unfold a in *;lia|].
    assert (count:nshz a 8=1%nat) by (apply Nat2Z.inj;rewrite ShzArithA.nshz_val by lia;Z.div_mod_to_equations;lia).
    split;[unfold shz0;rewrite base_sh,count;exact zero|]. split.
    + split;[destruct frame as [[ll hh]|[ll hh]];[left|right];unfold B.KLS,B.AIMG_HI,HIGHMEM_LO,SHB,a in *;lia|].
      split;[lia|]. exists (fb+768),(fb+832). split;[Z.div_mod_to_equations;lia|]. split;[Z.div_mod_to_equations;lia|].
      split;[unfold a;lia|]. split;[unfold a;lia|]. unfold shw.
      eapply InitMem.wr_at_sub;[exact shadow| |];rewrite !ShzArithA.shadow_of_div,?ShzArithA.nshz_val by lia;Z.div_mod_to_equations;lia.
    + split.
      * unfold CalleeF6a.win_shad_rng. eapply rng_sub;[exact sh_rng| |].
        all: unfold AsanEmbed.shad,AsanEmbed.shlen,AsanEmbed.ASHOFF,AFake_iface.FAKESZ,a in *;
          rewrite ?Z.shiftr_div_pow2 in * by lia;change (2^3) with 8 in *;Z.div_mod_to_equations;lia.
      * split;[eapply rng_sub;[exact data_rng|unfold a;lia|unfold a,AFake_iface.FAKESZ;lia]|].
        exists SAU_DS_FKC,fb,1024;split;[exact atframe|unfold a;lia].
Qed.
Lemma pathname F fb R m j s plen ok fds x16 x17 :
  0<=plen<2^64 -> -2^31<=ok<2^31 -> -2^31<=fds<2^31 -> 0<=fb+8*j<2^64 ->
  (forall blocks,In (B.mkABlock (B.ABFake SAU_DS_FKC) fb 1024) blocks -> V.astr_okV R m blocks (fb+8*j) s) ->
  forall la lbl,V.aargs_okV R m (Inv.LBa (arm_ctxA F fb) la lbl)
    [wz (fb+8*j);wz plen;wz ok;wz fds;x16;x17] (SU_A35_note.go35_args s plen ok fds).
Proof.
  intros pl or fr addr arg la lbl. cbn [SU_A35_note.go35_args V.aargs_okV V.aarg_okV]. rewrite unsigned_lit by lia.
  split;[apply arg;apply in_or_app;right;now left|]. split;[apply SU_A35_note.arg_lu35;exact pl|].
  split;[apply SU_A35_note.arg_i35;exact or|]. split;[apply SU_A35_note.arg_i35;exact fr|exact I].
Qed.
Lemma descriptor F fb R m j s src fd ok x16 x17 :
  (src<4)%N -> -2^31<=fd<2^31 -> -2^31<=ok<2^31 -> 0<=fb+8*j<2^64 ->
  (forall blocks,In (B.mkABlock (B.ABFake SAU_DS_FKC) fb 1024) blocks -> V.astr_okV R m blocks (fb+8*j) s) ->
  forall la lbl,V.aargs_okV R m (Inv.LBa (arm_ctxA F fb) la lbl)
    [wz (Z.of_N src);wz fd;wz (fb+8*j);wz ok;x16;x17] (SU_A36_note.gd36_args src fd s ok).
Proof.
  intros sr f o addr arg la lbl. cbn [SU_A36_note.gd36_args V.aargs_okV V.aarg_okV]. split;[apply SU_A36_note.arg_u36;lia|].
  split;[apply SU_A36_note.arg_i36;exact f|]. split;[rewrite unsigned_lit by lia;apply arg;apply in_or_app;right;now left|].
  split;[apply SU_A36_note.arg_i36;exact o|exact I].
Qed.
End Arguments.
