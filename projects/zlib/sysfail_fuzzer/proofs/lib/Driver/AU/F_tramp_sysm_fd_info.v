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

 
Lemma fdi_int_zero : forall u, - 2 ^ 31 <= u < 2 ^ 31 -> bv_unsigned (sx32 (Z_to_bv 64 u)) = 0 -> u = 0.
Proof.
  intros u Hu H. unfold sx32 in H. rewrite Z_to_bv_unsigned, Z_to_bv_unsigned in H.
  rewrite swrap32_eqL in H. unfold bv_wrap, bv_modulus in H. change (2 ^ Z.of_N 64) with (2 ^ 64) in H.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma fdi_sx32_low : forall u, bv_unsigned (sx32 (Z_to_bv 64 u)) mod 2 ^ 32 = u mod 2 ^ 32.
Proof.
  intros u. unfold sx32. rewrite Z_to_bv_unsigned, Z_to_bv_unsigned, swrap32_eqL.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ 32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

Lemma fdi_lor_low : forall a b, Z.lor a b mod 2 ^ 32 = Z.lor (a mod 2 ^ 32) (b mod 2 ^ 32).
Proof.
  intros a b. rewrite <- (Z.land_ones (Z.lor a b) 32), <- (Z.land_ones a 32), <- (Z.land_ones b 32) by lia.
  apply Z.land_lor_distr_l.
Qed.

 
Lemma fdi_flags_low : forall da dst,
  Z.lor (Z.lor (bv_unsigned (sx32 (Z_to_bv 64 da))) (bv_unsigned (sx32 (Z_to_bv 64 dst)))) 32768 mod 2 ^ 32 =
  Z.lor (Z.lor da dst) O_LARGEFILE mod 2 ^ 32.
Proof. intros da dst. unfold O_LARGEFILE. rewrite !fdi_lor_low, !fdi_sx32_low. reflexivity. Qed.

 
Definition fdi_hid (P : Prop) : Prop := P.
Local Ltac hide H := let T := type of H in change (fdi_hid T) in H.
Local Ltac unhide H := unfold fdi_hid in H.



Local Ltac vstore p :=
  match goal with C : rw_cells psegsAUS ?mm (bv_unsigned p) [C4 ?j] |- _ =>
    let SOK := fresh "SOK" in
    assert (SOK : store_ok psegsAUS mm p 4 = true)
      by (refine (rw_cells_store_ok_at psegsAUS mm (bv_unsigned p) [C4 j] 0 (C4 j) 4 p C eq_refl eq_refl _); addr_eq_tac);
    lstep; clear SOK;
    match goal with |- context [write_to_mem mm p ?bs] =>
      replace (write_to_mem mm p bs) with (write_to_mem mm (wa (bv_unsigned p + Z.of_nat 0)) bs)
        by (f_equal; symmetry; addr_eq_tac)
    end;
    mem_after_store
  end.

Theorem tramp_sysm_fd_infoSAU_spec : TrampSysStmtSAU.tramp_sysm_fd_infoSAU_stmt.
Proof.
  unfold TrampSysStmtSAU.tramp_sysm_fd_infoSAU_stmt, TrampSysStmtF.tramp_sysm_fd_info_stmtF. intros until lo. intros j1 j2 j3 PRE -> FD P1 P2 P3 D12 D13 D23. intros RIMG RA1 RA2 RA3.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  unfold SYS_END, PLAN_TAB in SEP.
  destruct (sysm_fd_info s fd) as [r info] eqn:MODEL.
  pose proof (munch_refl [(bv_unsigned sp - 0, bv_unsigned sp);
                          (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (bv_unsigned a1, bv_unsigned a1 + 8); (bv_unsigned a2, bv_unsigned a2 + 4);
                          (bv_unsigned a3, bv_unsigned a3 + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  unfold entry_ms.
  assert (FR' : (3 <= fd < 67) \/ ~ (3 <= fd < 67)) by lia.
  destruct FR' as [FIN | FOUT].
  2: {  
    unfold sysm_fd_info, desc_of, FD_BASE, NFD in MODEL.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with true in MODEL
      by (symmetry; apply Bool.orb_true_iff; destruct (Z_lt_le_dec fd 3); [left; apply Z.ltb_lt; lia |
          right; rewrite Z.geb_leb; apply Z.leb_le; lia]).
    injection MODEL as <- <-.
    lstep. lstep. lstep. lstep. lstep. if_cases K; zify_cond K.
    2: { exfalso. apply FOUT. first [exact (proj1 (fd_range_test fd FD) K) | exact (proj1 (fd_range_test' fd FD) K)]. }
    lstep.
    apply evtF_done. unfold sys_post.
    do 15 eexists. split; [reflexivity |].
    split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |]. split; [exact (proj1 SCK) | exact I]. }
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & _ & _ & _ & _ & _ & CD & _).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_ok in OKD. cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  lstep. lstep. lstep. lstep. lstep. if_cases K; zify_cond K.
  1: { exfalso. apply (proj2 (fd_range_test' fd FD)) in FIN. apply (proj1 (Z.le_ngt _ _) FIN). exact K. }
  lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  replace (AddrAUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrAUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  lstep. lstep. if_cases K2; zify_cond K2.
  -  
    assert (DUZ : du = 0) by (destruct OKD as (O1 & _); exact (fdi_int_zero du O1 K2)).
    unfold sysm_fd_info, desc_of, FD_BASE, NFD in MODEL.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false in MODEL
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS in MODEL. cbn [d_used] in MODEL. rewrite DUZ in MODEL. cbn [Z.eqb] in MODEL.
    injection MODEL as <- <-.
    lstep.
    apply evtF_done. unfold sys_post.
    do 15 eexists. split; [reflexivity |].
    split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |]. split; [exact (proj1 SCK) | exact I].
  -  
    assert (DUN : du <> 0) by (intro E; subst du; apply K2; reflexivity).
    unfold sysm_fd_info, desc_of, FD_BASE, NFD in MODEL.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false in MODEL
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS in MODEL. cbn [d_used d_acc d_status d_cloexec d_off] in MODEL.
    replace (du =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact DUN).
    injection MODEL as <- <-.
    unfold getfl_of. cbn [d_acc d_status].
    pose proof (munch_refl [(bv_unsigned a1, bv_unsigned a1 + 8); (bv_unsigned a2, bv_unsigned a2 + 4);
                            (bv_unsigned a3, bv_unsigned a3 + 4)]%Z m) as MUo.
    destruct (Z.eq_dec (bv_unsigned a1) 0) as [Z1 | N1];
    destruct (Z.eq_dec (bv_unsigned a2) 0) as [Z2 | N2];
    destruct (Z.eq_dec (bv_unsigned a3) 0) as [Z3 | N3];
    try (pose proof (RA1 N1) as RG1); try (pose proof (RA2 N2) as RG2); try (pose proof (RA3 N3) as RG3).
    +  
      hide P1. hide P2. hide P3. hide D12. hide D13. hide D23. hide SEP. hide K2. hide DUN. hide K.
      lstep. if_cases KA; zify_cond KA. 2: contradiction.
      lstep. if_cases KB; zify_cond KB. 2: contradiction.
      lstep.
      lstep. if_cases KC; zify_cond KC. 2: contradiction.
      lstep.
      apply evtF_done. unfold sys_post.
      do 15 eexists. split; [reflexivity |].
      split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
      split.
      { apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MUo WM)); [| exact (proj1 SCK)].
        intros ? Ha. unfold PLAN_TAB, SYS_END in Ha. cbn [outside]. repeat split; try exact I; clear - Ha Z1 Z2 Z3; lia. }
      split; [intros E; exfalso; exact (E Z1) |].
      split; [intros E; exfalso; exact (E Z2) |].
      intros E; exfalso; exact (E Z3).
    +  
      destruct (P3 N3) as (C3 & BA3). unfold buf_apart, PLAN_TAB, SYS_END in BA3.
      assert (S3 : bv_unsigned a3 + 4 <= addr! (AddrAUS.d_fabsent - 1054208) \/
                    addr! (AddrAUS.d_fabsent + 1624) <= bv_unsigned a3) by (clear - BA3; lia).
      hide P1. hide P2. hide P3. hide D12. hide D13. hide D23. hide SEP. hide K2. hide DUN. hide K. hide BA3. hide S3. hide N3.
      lstep. if_cases KA; zify_cond KA. 2: contradiction.
      lstep. if_cases KB; zify_cond KB. 2: contradiction.
      lstep.
      unhide N3. lstep. if_cases KC; zify_cond KC. 1: contradiction. hide KC. hide N3.
      unhide S3.
      lstep.
      vstore a3.
      lstep.
      apply evtF_done. unfold sys_post.
      do 15 eexists. split; [reflexivity |].
      split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
      unhide S3.
      split.
      { apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MUo WM)); [| exact (proj1 SCK)].
        intros ? Ha. unfold PLAN_TAB, SYS_END in Ha. cbn [outside]. repeat split; try exact I; clear - Ha Z1 Z2 S3; lia. }
      split; [intros E; exfalso; exact (E Z1) |].
      split; [intros E; exfalso; exact (E Z2) |].
      intros _; refine (rw_cells_C4_low psegsAUS _ _ [] [] (bv_unsigned (sx32 (Z_to_bv 64 dcx))) dcx (fdi_sx32_low dcx) _); rewrite Z_to_bv_unsigned_id; exact C3.
    +  
      destruct (P2 N2) as (C2 & BA2). unfold buf_apart, PLAN_TAB, SYS_END in BA2.
      assert (S2 : bv_unsigned a2 + 4 <= addr! (AddrAUS.d_fabsent - 1054208) \/
                    addr! (AddrAUS.d_fabsent + 1624) <= bv_unsigned a2) by (clear - BA2; lia).
      hide P1. hide P2. hide P3. hide D12. hide D13. hide D23. hide SEP. hide K2. hide DUN. hide K. hide BA2. hide S2. hide N2.
      lstep. if_cases KA; zify_cond KA. 2: contradiction.
      unhide N2. lstep. if_cases KB; zify_cond KB. 1: contradiction. hide KB. hide N2.
      unhide S2.
      lstep. lstep. lstep. lstep. lstep.
      vstore a2.
      hide S2.
      lstep.
      lstep. if_cases KC; zify_cond KC. 2: contradiction.
      lstep.
      apply evtF_done. unfold sys_post.
      do 15 eexists. split; [reflexivity |].
      split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
      unhide S2.
      split.
      { apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MUo WM)); [| exact (proj1 SCK)].
        intros ? Ha. unfold PLAN_TAB, SYS_END in Ha. cbn [outside]. repeat split; try exact I; clear - Ha Z1 S2 Z3; lia. }
      split; [intros E; exfalso; exact (E Z1) |].
      split; [intros _; exact (rw_cells_C4_low psegsAUS _ _ [] [] _ _ (fdi_flags_low da dst) C2) |].
      intros E; exfalso; exact (E Z3).
    +  
      destruct (P2 N2) as (C2 & BA2). unfold buf_apart, PLAN_TAB, SYS_END in BA2.
      assert (S2 : bv_unsigned a2 + 4 <= addr! (AddrAUS.d_fabsent - 1054208) \/
                    addr! (AddrAUS.d_fabsent + 1624) <= bv_unsigned a2) by (clear - BA2; lia).
      destruct (P3 N3) as (C3 & BA3). unfold buf_apart, PLAN_TAB, SYS_END in BA3.
      assert (S3 : bv_unsigned a3 + 4 <= addr! (AddrAUS.d_fabsent - 1054208) \/
                    addr! (AddrAUS.d_fabsent + 1624) <= bv_unsigned a3) by (clear - BA3; lia).
      assert (E23 : bv_unsigned a2 + 4 <= bv_unsigned a3 \/ bv_unsigned a3 + 4 <= bv_unsigned a2)
        by (clear - D23 N2 N3; lia).
      hide P1. hide P2. hide P3. hide D12. hide D13. hide D23. hide SEP. hide K2. hide DUN. hide K. hide BA2. hide BA3. hide S2. hide S3. hide E23. hide N2. hide N3.
      lstep. if_cases KA; zify_cond KA. 2: contradiction.
      unhide N2. lstep. if_cases KB; zify_cond KB. 1: contradiction. hide KB. hide N2.
      unhide S2. unhide E23.
      lstep. lstep. lstep. lstep. lstep.
      vstore a2.
      hide S2. hide E23.
      lstep.
      unhide N3. lstep. if_cases KC; zify_cond KC. 1: contradiction. hide KC. hide N3.
      unhide S3. unhide E23.
      lstep.
      vstore a3.
      lstep.
      apply evtF_done. unfold sys_post.
      do 15 eexists. split; [reflexivity |].
      split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
      unhide S2. unhide S3.
      split.
      { apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MUo WM)); [| exact (proj1 SCK)].
        intros ? Ha. unfold PLAN_TAB, SYS_END in Ha. cbn [outside]. repeat split; try exact I; clear - Ha Z1 S2 S3; lia. }
      split; [intros E; exfalso; exact (E Z1) |].
      split; [intros _; exact (rw_cells_C4_low psegsAUS _ _ [] [] _ _ (fdi_flags_low da dst) C2) |].
      intros _; refine (rw_cells_C4_low psegsAUS _ _ [] [] (bv_unsigned (sx32 (Z_to_bv 64 dcx))) dcx (fdi_sx32_low dcx) _); rewrite Z_to_bv_unsigned_id; exact C3.
    +  
      destruct (P1 N1) as (C1 & BA1). unfold buf_apart, PLAN_TAB, SYS_END in BA1.
      assert (S1 : bv_unsigned a1 + 8 <= addr! (AddrAUS.d_fabsent - 1054208) \/
                    addr! (AddrAUS.d_fabsent + 1624) <= bv_unsigned a1) by (clear - BA1; lia).
      hide P1. hide P2. hide P3. hide D12. hide D13. hide D23. hide SEP. hide K2. hide DUN. hide K. hide BA1. hide S1.
      lstep. if_cases KA; zify_cond KA. 1: contradiction. hide KA. hide N1.
      unhide S1. lstep. lstep. hide S1.
      lstep. if_cases KB; zify_cond KB. 2: contradiction.
      lstep.
      lstep. if_cases KC; zify_cond KC. 2: contradiction.
      lstep.
      apply evtF_done. unfold sys_post.
      do 15 eexists. split; [reflexivity |].
      split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
      unhide S1.
      split.
      { apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MUo WM)); [| exact (proj1 SCK)].
        intros ? Ha. unfold PLAN_TAB, SYS_END in Ha. cbn [outside]. repeat split; try exact I; clear - Ha S1 Z2 Z3; lia. }
      split; [intros _; exact C1 |].
      split; [intros E; exfalso; exact (E Z2) |].
      intros E; exfalso; exact (E Z3).
    +  
      destruct (P1 N1) as (C1 & BA1). unfold buf_apart, PLAN_TAB, SYS_END in BA1.
      assert (S1 : bv_unsigned a1 + 8 <= addr! (AddrAUS.d_fabsent - 1054208) \/
                    addr! (AddrAUS.d_fabsent + 1624) <= bv_unsigned a1) by (clear - BA1; lia).
      destruct (P3 N3) as (C3 & BA3). unfold buf_apart, PLAN_TAB, SYS_END in BA3.
      assert (S3 : bv_unsigned a3 + 4 <= addr! (AddrAUS.d_fabsent - 1054208) \/
                    addr! (AddrAUS.d_fabsent + 1624) <= bv_unsigned a3) by (clear - BA3; lia).
      assert (E13 : bv_unsigned a1 + 8 <= bv_unsigned a3 \/ bv_unsigned a3 + 4 <= bv_unsigned a1)
        by (clear - D13 N1 N3; lia).
      hide P1. hide P2. hide P3. hide D12. hide D13. hide D23. hide SEP. hide K2. hide DUN. hide K. hide BA1. hide BA3. hide S1. hide S3. hide E13. hide N3.
      lstep. if_cases KA; zify_cond KA. 1: contradiction. hide KA. hide N1.
      unhide S1. unhide E13. lstep. lstep. hide S1. hide E13.
      lstep. if_cases KB; zify_cond KB. 2: contradiction.
      lstep.
      unhide N3. lstep. if_cases KC; zify_cond KC. 1: contradiction. hide KC. hide N3.
      unhide S3. unhide E13.
      lstep.
      vstore a3.
      lstep.
      apply evtF_done. unfold sys_post.
      do 15 eexists. split; [reflexivity |].
      split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
      unhide S1. unhide S3.
      split.
      { apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MUo WM)); [| exact (proj1 SCK)].
        intros ? Ha. unfold PLAN_TAB, SYS_END in Ha. cbn [outside]. repeat split; try exact I; clear - Ha S1 Z2 S3; lia. }
      split; [intros _; exact C1 |].
      split; [intros E; exfalso; exact (E Z2) |].
      intros _; refine (rw_cells_C4_low psegsAUS _ _ [] [] (bv_unsigned (sx32 (Z_to_bv 64 dcx))) dcx (fdi_sx32_low dcx) _); rewrite Z_to_bv_unsigned_id; exact C3.
    +  
      destruct (P1 N1) as (C1 & BA1). unfold buf_apart, PLAN_TAB, SYS_END in BA1.
      assert (S1 : bv_unsigned a1 + 8 <= addr! (AddrAUS.d_fabsent - 1054208) \/
                    addr! (AddrAUS.d_fabsent + 1624) <= bv_unsigned a1) by (clear - BA1; lia).
      destruct (P2 N2) as (C2 & BA2). unfold buf_apart, PLAN_TAB, SYS_END in BA2.
      assert (S2 : bv_unsigned a2 + 4 <= addr! (AddrAUS.d_fabsent - 1054208) \/
                    addr! (AddrAUS.d_fabsent + 1624) <= bv_unsigned a2) by (clear - BA2; lia).
      assert (E12 : bv_unsigned a1 + 8 <= bv_unsigned a2 \/ bv_unsigned a2 + 4 <= bv_unsigned a1)
        by (clear - D12 N1 N2; lia).
      hide P1. hide P2. hide P3. hide D12. hide D13. hide D23. hide SEP. hide K2. hide DUN. hide K. hide BA1. hide BA2. hide S1. hide S2. hide E12. hide N2.
      lstep. if_cases KA; zify_cond KA. 1: contradiction. hide KA. hide N1.
      unhide S1. unhide E12. lstep. lstep. hide S1. hide E12.
      unhide N2. lstep. if_cases KB; zify_cond KB. 1: contradiction. hide KB. hide N2.
      unhide S2. unhide E12.
      lstep. lstep. lstep. lstep. lstep.
      vstore a2.
      hide S2. hide E12.
      lstep.
      lstep. if_cases KC; zify_cond KC. 2: contradiction.
      lstep.
      apply evtF_done. unfold sys_post.
      do 15 eexists. split; [reflexivity |].
      split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
      unhide S1. unhide S2.
      split.
      { apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MUo WM)); [| exact (proj1 SCK)].
        intros ? Ha. unfold PLAN_TAB, SYS_END in Ha. cbn [outside]. repeat split; try exact I; clear - Ha S1 S2 Z3; lia. }
      split; [intros _; exact C1 |].
      split; [intros _; exact (rw_cells_C4_low psegsAUS _ _ [] [] _ _ (fdi_flags_low da dst) C2) |].
      intros E; exfalso; exact (E Z3).
    +  
      destruct (P1 N1) as (C1 & BA1). unfold buf_apart, PLAN_TAB, SYS_END in BA1.
      assert (S1 : bv_unsigned a1 + 8 <= addr! (AddrAUS.d_fabsent - 1054208) \/
                    addr! (AddrAUS.d_fabsent + 1624) <= bv_unsigned a1) by (clear - BA1; lia).
      destruct (P2 N2) as (C2 & BA2). unfold buf_apart, PLAN_TAB, SYS_END in BA2.
      assert (S2 : bv_unsigned a2 + 4 <= addr! (AddrAUS.d_fabsent - 1054208) \/
                    addr! (AddrAUS.d_fabsent + 1624) <= bv_unsigned a2) by (clear - BA2; lia).
      destruct (P3 N3) as (C3 & BA3). unfold buf_apart, PLAN_TAB, SYS_END in BA3.
      assert (S3 : bv_unsigned a3 + 4 <= addr! (AddrAUS.d_fabsent - 1054208) \/
                    addr! (AddrAUS.d_fabsent + 1624) <= bv_unsigned a3) by (clear - BA3; lia).
      assert (E12 : bv_unsigned a1 + 8 <= bv_unsigned a2 \/ bv_unsigned a2 + 4 <= bv_unsigned a1)
        by (clear - D12 N1 N2; lia).
      assert (E13 : bv_unsigned a1 + 8 <= bv_unsigned a3 \/ bv_unsigned a3 + 4 <= bv_unsigned a1)
        by (clear - D13 N1 N3; lia).
      assert (E23 : bv_unsigned a2 + 4 <= bv_unsigned a3 \/ bv_unsigned a3 + 4 <= bv_unsigned a2)
        by (clear - D23 N2 N3; lia).
      hide P1. hide P2. hide P3. hide D12. hide D13. hide D23. hide SEP. hide K2. hide DUN. hide K. hide BA1. hide BA2. hide BA3. hide S1. hide S2. hide S3. hide E12. hide E13. hide E23. hide N2. hide N3.
      lstep. if_cases KA; zify_cond KA. 1: contradiction. hide KA. hide N1.
      unhide S1. unhide E12. unhide E13. lstep. lstep. hide S1. hide E12. hide E13.
      unhide N2. lstep. if_cases KB; zify_cond KB. 1: contradiction. hide KB. hide N2.
      unhide S2. unhide E12. unhide E23.
      lstep. lstep. lstep. lstep. lstep.
      vstore a2.
      hide S2. hide E12. hide E23.
      lstep.
      unhide N3. lstep. if_cases KC; zify_cond KC. 1: contradiction. hide KC. hide N3.
      unhide S3. unhide E13. unhide E23.
      lstep.
      vstore a3.
      lstep.
      apply evtF_done. unfold sys_post.
      do 15 eexists. split; [reflexivity |].
      split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
      unhide S1. unhide S2. unhide S3.
      split.
      { apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MUo WM)); [| exact (proj1 SCK)].
        intros ? Ha. unfold PLAN_TAB, SYS_END in Ha. cbn [outside]. repeat split; try exact I; clear - Ha S1 S2 S3; lia. }
      split; [intros _; exact C1 |].
      split; [intros _; exact (rw_cells_C4_low psegsAUS _ _ [] [] _ _ (fdi_flags_low da dst) C2) |].
      intros _; refine (rw_cells_C4_low psegsAUS _ _ [] [] (bv_unsigned (sx32 (Z_to_bv 64 dcx))) dcx (fdi_sx32_low dcx) _); rewrite Z_to_bv_unsigned_id; exact C3.
Qed.
