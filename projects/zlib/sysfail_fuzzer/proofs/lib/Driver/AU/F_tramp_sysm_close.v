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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


 
Lemma sx32_int_zero : forall u, - 2 ^ 31 <= u < 2 ^ 31 -> bv_unsigned (sx32 (Z_to_bv 64 u)) = 0 -> u = 0.
Proof.
  intros u Hu H. unfold sx32 in H. rewrite Z_to_bv_unsigned, Z_to_bv_unsigned in H.
  rewrite swrap32_eqL in H. unfold bv_wrap, bv_modulus in H. change (2 ^ Z.of_N 64) with (2 ^ 64) in H.
  Z.div_mod_to_equations. lia.
Qed.

Theorem tramp_sysm_closeSAU_spec : TrampSysStmtSAU.tramp_sysm_closeSAU_stmt.
Proof.
  unfold TrampSysStmtSAU.tramp_sysm_closeSAU_stmt, TrampSysStmtF.tramp_sysm_close_stmtF. intros until lo. intros PRE EPRE -> FD. intros RIMG RSTK RERR.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  destruct EPRE as (ERR & SEP1 & SEP3).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  unfold SYS_END, PLAN_TAB in SEP, SEP3.
  destruct (sysm_close s (bv_unsigned errv) fd) as [[r e'] s'] eqn:MODEL.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp);
                          (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  unfold entry_ms.
  assert (FR' : (3 <= fd < 67) \/ ~ (3 <= fd < 67)) by lia.
  destruct FR' as [FIN | FOUT].
  2: {  
    unfold sysm_close, desc_of, FD_BASE, NFD in MODEL.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with true in MODEL
      by (symmetry; apply Bool.orb_true_iff; destruct (Z_lt_le_dec fd 3); [left; apply Z.ltb_lt; lia |
          right; rewrite Z.geb_leb; apply Z.leb_le; lia]).
    injection MODEL as <- <- <-.
    lstep. lstep. lstep. if_cases K; zify_cond K.
    2: { exfalso. apply FOUT. first [exact (proj1 (fd_range_test fd FD) K) | exact (proj1 (fd_range_test' fd FD) K)]. }
    carve_frame 16%nat ST.
    repeat lstep.
    release_frame FR ST (bv_unsigned sp).
    apply evtF_done. unfold sys_post.
    do 15 eexists. split; [reflexivity |].
    split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |]. split; [| exact ERR].
    apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MU2 WM)); [| exact (proj1 SCK)].
    intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP, SEP1, SEP3; lia. }
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & _ & _ & _ & _ & _ & CD & _).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_ok in OKD. cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  lstep. lstep. lstep. if_cases K; zify_cond K.
  1: { exfalso. apply (proj2 (fd_range_test' fd FD)) in FIN. apply (proj1 (Z.le_ngt _ _) FIN). exact K. }
  lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  replace (AddrAUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrAUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  pose proof (munch_refl [(AddrAUS.d_fabsent + 24 * (fd - 3) + 88, AddrAUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MU3.
  lstep. lstep. if_cases K2; zify_cond K2.
  -  
    assert (DUZ : du = 0) by (destruct OKD as (O1 & _); exact (sx32_int_zero du O1 K2)).
    unfold sysm_close, desc_of, FD_BASE, NFD in MODEL.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false in MODEL
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS in MODEL. cbn [d_used] in MODEL. rewrite DUZ in MODEL. cbn [Z.eqb] in MODEL.
    injection MODEL as <- <- <-.
    clear MU3.
    carve_frame 16%nat ST.
    repeat lstep.
    release_frame FR ST (bv_unsigned sp).
    apply evtF_done. unfold sys_post.
    do 15 eexists. split; [reflexivity |].
    split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |]. split; [| exact ERR].
    apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MU2 WM)); [| exact (proj1 SCK)].
    intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP, SEP1, SEP3; lia.
  -  
    assert (DUN : du <> 0) by (intro E; subst du; apply K2; reflexivity).
    unfold sysm_close, desc_of, FD_BASE, NFD in MODEL.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false in MODEL
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS in MODEL. cbn [d_used d_acc d_status d_cloexec d_off] in MODEL.
    replace (du =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact DUN).
    injection MODEL as <- <- <-.
    clear MU2.
    pose proof (conj ERR I) as ERRK. clear ERR.
    lstep. lstep. lstep.
    apply evtF_done. unfold sys_post.
    do 15 eexists. split; [reflexivity |].
    split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
    split.
    + refine (sys_cells_set_slot psegsAUS AddrAUS.d_fabsent _ m _ s (fd - 3) _ WF Hi _
                (magree_of_munch psegsAUS _ m _ MU3 WM) _ (proj1 SCK) _).
      * unfold desc_ok. cbn [d_used d_acc d_status d_cloexec d_off].
        destruct OKD as (O1 & O2 & O3 & O4 & O5). repeat split; lia.
      * intros a Ha Hn. unfold PLAN_TAB, SYS_END in Ha. cbn [outside]. repeat split; try exact I; lia.
      * unfold desc_cells. cbn [d_used d_acc d_status d_cloexec d_off]. refine (rwc_at _ _ _ _ _ _ CD). lia.
    + refine (rw_cells_magree psegsAUS _ m _ _ _ (magree_of_munch psegsAUS _ m _ MU3 WM) (proj1 ERRK) _).
      intros a Ha. cbn [cells_size csize] in Ha. cbn [outside]. split; [destruct SEP3; lia | exact I].
Qed.
