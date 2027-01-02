(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sys_lseek_k.
 
Lemma lseek_rest_end : lseek_rest_P (fun s fd w => desc_of s fd <> None /\ w = 2).
Proof.
  unfold lseek_rest_P. intros until lo. intros XP SC ERR ST LO -> FD -> OFF -> WH -> EN -> MI SEP1 SEP2 SEP3 TP. intros RIMG RSTK RERR.
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3.
  destruct (lseek_body s (bv_unsigned errv) fd off whence en) as [[r e'] s'] eqn:MODEL.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  destruct XP as [XN XW].
  assert (FIN : 3 <= fd < 67).
  { destruct (desc_of s fd) as [d0|] eqn:E; [| congruence].
    destruct (desc_of_some s fd d0 E) as [R _]. unfold FD_BASE, NFD in R. lia. }
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  match type of CSZ with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 8)) in CSZ by reflexivity end.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  pose proof (conj CD I) as CDK. clear CD.
  pose proof (conj CA (conj CL (conj CP (conj CC (conj CPRE (conj CPOST (conj CT (conj CBY CS)))))))) as KEEP.
  clear CA CL CP CC CPRE CPOST CT CBY CS.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4);
                          (AddrAUS.d_fabsent + 24 * (fd - 3) + 104, AddrAUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MU3.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep. if_cases K; zify_cond K.
  1: { exfalso. apply (proj2 (fd_range_test' fd FD)) in FIN. apply (proj1 (Z.le_ngt _ _) FIN). exact K. }
  lstep. lstep. lstep. lstep. lstep.
  match type of MU2 with munch ?W2 m ?mc =>
    pose proof (rw_cells_magree psegsAUS _ m mc _ _ (magree_of_munch psegsAUS W2 m mc MU2 WM) (proj1 CDK)) as CD';
    assert (CDR : forall a, AddrAUS.d_fabsent + 88 + 24 * (fd - 3) <= a < AddrAUS.d_fabsent + 88 + 24 * (fd - 3) + 24 -> outside W2 a)
      by (intros a Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia);
    specialize (CD' CDR)
  end.
  rewrite (slot_off_eq fd FIN).
  replace (AddrAUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrAUS.d_fabsent + 24 * (fd - 3) + 88) in CD' by lia.
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite <- DS in OKD. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  lstep.
  lstep. if_cases K2; zify_cond K2.
  1: {  
    exfalso. apply XN.
    assert (DU0 : du = 0).
    { rewrite sx32_small in K2 by lia. rewrite unsigned_lit_wrap in K2.
      change (2 ^ 64) with 18446744073709551616 in K2. Z.div_mod_to_equations. lia. }
    unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. rewrite DU0. reflexivity. }
  assert (DUN : du <> 0) by (intro E; subst du; apply K2; reflexivity).
  assert (DS2 : desc_of s fd = Some {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}).
  { unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. replace (du =? 0) with false by (symmetry; apply Z.eqb_neq; exact DUN). reflexivity. }
  lstep. if_cases KW0; zify_cond KW0.
  1: { exfalso. first [apply (proj1 (land_ones_eq_small whence 0 WH ltac:(lia))) in KW0 | idtac]. lia. }
  lstep. lstep. if_cases KW2; zify_cond KW2.
  2: { exfalso. apply KW2. first [exact XW | apply (proj2 (land_ones_eq_small whence 2 WH ltac:(lia))); exact XW]. }
  first [apply (proj1 (land_ones_eq_small whence 2 WH ltac:(lia))) in KW2 | idtac]. subst whence.
  unfold lseek_body in MODEL. rewrite DS2 in MODEL. cbv beta iota zeta in MODEL.
  replace (2 =? SEEK_SET) with false in MODEL by reflexivity.
  replace (2 =? SEEK_CUR) with false in MODEL by reflexivity.
  replace (2 =? SEEK_END) with true in MODEL by reflexivity. cbv beta iota zeta in MODEL.
  rewrite (s64_land (s_size s) off ltac:(pose proof WF as WFc; destruct WFc as (_ & _ & _ & _ & _ & _ & _ & _ & SZ & _); lia))
    in MODEL.
  repeat lstep.
  pose proof (land_ones_range (s_size s + off)) as LR. cbv zeta in MODEL.
  if_cases KN; zify_cond KN.
  - t_neg (s_size s + off) MODEL.
    hide_arith.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    unhide.
    close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
  - t_pos (s_size s + off) MODEL.
    lstep. if_cases KE; zify_cond KE.
    + t_em1 en EN KE MODEL.
      clear MU2.
      hide_arith.
      lstep. lstep. lstep. lstep. lstep.
      unhide.
      close_ok FR ST sp m MU MU3 WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD' s fd.
    + t_byte en EN KE EN' MODEL.
      lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
      if_cases KC2; zify_cond KC2.
      * t_cls2 KC2 en EN' MODEL.
        hide_arith.
        lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
        unhide.
        close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
      * cls3_in KC2 en EN'.
        lstep. lstep. if_cases KC1; zify_cond KC1.
        -- t_cls0 KC1 KC2 en EN' MODEL.
           clear MU2.
           hide_arith.
           lstep. lstep. lstep. lstep. lstep.
           unhide.
           close_ok FR ST sp m MU MU3 WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD' s fd.
        -- t_cls1 KC1 en EN' MODEL.
           hide_arith.
           lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
           unhide.
           close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

 
Lemma lseek_rest_inv : lseek_rest_P (fun s fd w => desc_of s fd <> None /\ w <> 0 /\ w <> 1 /\ w <> 2).
Proof.
  unfold lseek_rest_P. intros until lo. intros XP SC ERR ST LO -> FD -> OFF -> WH -> EN -> MI SEP1 SEP2 SEP3 TP. intros RIMG RSTK RERR.
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3.
  destruct (lseek_body s (bv_unsigned errv) fd off whence en) as [[r e'] s'] eqn:MODEL.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  destruct XP as [XN XW].
  assert (FIN : 3 <= fd < 67).
  { destruct (desc_of s fd) as [d0|] eqn:E; [| congruence].
    destruct (desc_of_some s fd d0 E) as [R _]. unfold FD_BASE, NFD in R. lia. }
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  match type of CSZ with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 8)) in CSZ by reflexivity end.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  pose proof (conj CD I) as CDK. clear CD.
  pose proof (conj CA (conj CL (conj CP (conj CC (conj CPRE (conj CPOST (conj CT (conj CBY CS)))))))) as KEEP.
  clear CA CL CP CC CPRE CPOST CT CBY CS.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4);
                          (AddrAUS.d_fabsent + 24 * (fd - 3) + 104, AddrAUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MU3.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep. if_cases K; zify_cond K.
  1: { exfalso. apply (proj2 (fd_range_test' fd FD)) in FIN. apply (proj1 (Z.le_ngt _ _) FIN). exact K. }
  lstep. lstep. lstep. lstep. lstep.
  match type of MU2 with munch ?W2 m ?mc =>
    pose proof (rw_cells_magree psegsAUS _ m mc _ _ (magree_of_munch psegsAUS W2 m mc MU2 WM) (proj1 CDK)) as CD';
    assert (CDR : forall a, AddrAUS.d_fabsent + 88 + 24 * (fd - 3) <= a < AddrAUS.d_fabsent + 88 + 24 * (fd - 3) + 24 -> outside W2 a)
      by (intros a Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia);
    specialize (CD' CDR)
  end.
  rewrite (slot_off_eq fd FIN).
  replace (AddrAUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrAUS.d_fabsent + 24 * (fd - 3) + 88) in CD' by lia.
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite <- DS in OKD. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  lstep.
  lstep. if_cases K2; zify_cond K2.
  1: {  
    exfalso. apply XN.
    assert (DU0 : du = 0).
    { rewrite sx32_small in K2 by lia. rewrite unsigned_lit_wrap in K2.
      change (2 ^ 64) with 18446744073709551616 in K2. Z.div_mod_to_equations. lia. }
    unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. rewrite DU0. reflexivity. }
  assert (DUN : du <> 0) by (intro E; subst du; apply K2; reflexivity).
  assert (DS2 : desc_of s fd = Some {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}).
  { unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. replace (du =? 0) with false by (symmetry; apply Z.eqb_neq; exact DUN). reflexivity. }
  lstep. if_cases KW0; zify_cond KW0.
  1: { exfalso. first [apply (proj1 (land_ones_eq_small whence 0 WH ltac:(lia))) in KW0 | idtac]. lia. }
  lstep. lstep. if_cases KW2; zify_cond KW2.
  1: { exfalso. first [apply (proj1 (land_ones_eq_small whence 2 WH ltac:(lia))) in KW2 | idtac]. lia. }
  lstep. lstep. if_cases KW1; zify_cond KW1.
  2: { exfalso. first [apply (proj1 (land_ones_eq_small whence 1 WH ltac:(lia))) in KW1 | idtac]. lia. }
  destruct XW as (W0 & W1 & W2).
  unfold lseek_body in MODEL. rewrite DS2 in MODEL. cbv beta iota zeta in MODEL.
  replace (whence =? SEEK_SET) with false in MODEL by (symmetry; apply Z.eqb_neq; unfold SEEK_SET; lia).
  replace (whence =? SEEK_CUR) with false in MODEL by (symmetry; apply Z.eqb_neq; unfold SEEK_CUR; lia).
  replace (whence =? SEEK_END) with false in MODEL by (symmetry; apply Z.eqb_neq; unfold SEEK_END; lia).
  injection MODEL as <- <- <-.
  hide_arith.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  unhide.
  close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.
